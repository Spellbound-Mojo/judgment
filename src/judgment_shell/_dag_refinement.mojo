"""Typed partial recipes over the session, without granting evidence to their holes.

The authoring contract (library/spec/authoring.md, Reuse, inference, recipes, and tactics) checks every rule and
the selected conclusion before publishing named obligations. Temporary hole assumptions are discharged into
an implication; the existing application reconstruction later eliminates it with the holes' checked solutions.
"""
from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import (
    BorrowVisitor,
    Cases,
    FoldHandler,
    Indirect,
    InductiveUnion,
    Value,
    borrowed_visit,
    bottom_up_fold_memoized_mut,
)

from .errors import LibError, LibErrorKind
from ._ws_state import _DagState, _rollback
from ._ws_rows import _same
from ._ws_handles import Expr, Fact, Frame, Step, _dag_convertible
from .ws_session import Session
from ._dag_proof_state import (
    _BY_APPLICATION, _GOAL_SOLVED, _ApplyGoal, _DagApplyStep, _DagGoalState, _DagProofState, _DagRule, _at,
)


@fieldwise_init
struct _RStep(Movable):
    var step: Step


@fieldwise_init
struct _RFact(Movable):
    var fact: Fact


@fieldwise_init
struct _RHole(Movable):
    var name: String
    var proposition: Expr


@fieldwise_init
struct _RConjoin(Movable):
    var left: Indirect[_DagRecipe]
    var right: Indirect[_DagRecipe]


@fieldwise_init
struct _RLeft(Movable):
    var body: Indirect[_DagRecipe]


@fieldwise_init
struct _RRight(Movable):
    var body: Indirect[_DagRecipe]


@fieldwise_init
struct _RApply(Movable):
    var implication: Indirect[_DagRecipe]
    var premise: Indirect[_DagRecipe]


@fieldwise_init
struct _RSymm(Movable):
    var equality: Indirect[_DagRecipe]


@fieldwise_init
struct _RTrans(Movable):
    var first: Indirect[_DagRecipe]
    var second: Indirect[_DagRecipe]


struct _DagRecipe(InductiveUnion, Movable):
    # Immutable shared recipe nodes with iterative teardown; refinement checks each distinct node once.
    comptime Cases = Cases[_RStep, _RFact, _RHole, _RConjoin, _RLeft, _RRight, _RApply, _RSymm, _RTrans]
    comptime Child = Indirect[Self]
    var _value: Self.Cases.Subject

    @always_inline
    def __init__[C: Value](out self, var value: C):
        self._value = Self.Cases.Subject(value^)

    @always_inline
    def tag(self) -> Int:
        return Self.Cases.tag(self._value)

    @always_inline
    def get[o: ImmOrigin, //, i: Int](ref[o] self) -> ref[o] Self.Cases.Case[i]:
        return Self.Cases.project[i](self)


def _recipe_arity[C: Value]() -> UInt64:
    comptime if C == _RConjoin or C == _RApply or C == _RTrans:
        return 2
    elif C == _RLeft or C == _RRight or C == _RSymm:
        return 1
    return 0


def _recipe_weight(a: UInt64, b: UInt64) -> UInt64:
    return UInt64.MAX if a > UInt64.MAX - b else a + b


struct _RecipeCharger[so: ImmOrigin](BorrowVisitor, Movable):
    comptime Error = LibError
    var state: Pointer[ArcPointer[_DagState], Self.so]

    def __init__(out self, state: Pointer[ArcPointer[_DagState], Self.so]):
        self.state = state

    @always_inline
    def visit[C: Value](mut self, ref payload: C) raises LibError:
        comptime if C == _RHole:
            self.state[][].fmt_charge(UInt64(rebind[_RHole](payload).name.byte_length()) + 1)
        else:
            self.state[][].fmt_charge(1)


def _charge_recipe(state: ArcPointer[_DagState], tree: Indirect[_DagRecipe], weight: UInt64) raises LibError:
    # Construction charges shared recipes as copies. The slow path pays each visit before growing its stack, so
    # even a deep unary recipe is bounded by the remaining allowance. Exhaustion follows deterministic preorder.
    if weight != UInt64.MAX and state[].budget.remaining >= weight:
        state[].fmt_charge(weight)
        return
    var charger = _RecipeCharger(Pointer(to=state))
    borrowed_visit(tree.deref(), charger)


struct ProofRecipe(ImplicitlyCopyable):
    """An immutable partial derivation; only refinement checks its rules and exposes its missing proofs."""

    var _session: ArcPointer[_DagState]
    var _tree: Indirect[_DagRecipe]
    var _weight: UInt64

    def __init__(out self, session: ArcPointer[_DagState], var tree: Indirect[_DagRecipe], weight: UInt64):
        """Internal constructor; use `recipe` or `hole`.

        Args:
            session: The owning session.
            tree: The immutable recipe tree.
            weight: Its saturating construction charge.
        """
        self._session = session.copy()
        self._tree = tree^
        self._weight = weight

    def _charged(self, other: Optional[Self] = None) raises LibError -> UInt64:
        _charge_recipe(self._session, self._tree, self._weight)
        var weight = _recipe_weight(self._weight, 1)
        if other:
            _same(self._session, other.value()._session)
            _charge_recipe(self._session, other.value()._tree, other.value()._weight)
            weight = _recipe_weight(weight, other.value()._weight)
        self._session[].fmt_charge(1)
        return weight

    def conjoin(self, other: Self) raises LibError -> Self:
        """Compose conjunction introduction.

        Args:
            other: The right conjunct's recipe.

        Returns:
            A partial conjunction derivation, still without checked authority.

        Raises:
            LibError: For foreign ownership or exhausted work.
        """
        var weight = self._charged(other)
        return Self(self._session, Indirect(_DagRecipe(_RConjoin(self._tree, other._tree))), weight)

    def left(self) raises LibError -> Self:
        """Compose left conjunction projection.

        Returns:
            A partial derivation whose premise shape is checked by refine.

        Raises:
            LibError: On exhausted work.
        """
        return Self(self._session, Indirect(_DagRecipe(_RLeft(self._tree))), self._charged())

    def right(self) raises LibError -> Self:
        """Compose right conjunction projection.

        Returns:
            A partial derivation whose premise shape is checked by refine.

        Raises:
            LibError: On exhausted work.
        """
        return Self(self._session, Indirect(_DagRecipe(_RRight(self._tree))), self._charged())

    def apply(self, premise: Self) raises LibError -> Self:
        """Compose implication elimination.

        Args:
            premise: The antecedent's partial derivation.

        Returns:
            A partial derivation of the consequent, checked by refine.

        Raises:
            LibError: For foreign ownership or exhausted work.
        """
        var weight = self._charged(premise)
        return Self(self._session, Indirect(_DagRecipe(_RApply(self._tree, premise._tree))), weight)

    def symm(self) raises LibError -> Self:
        """Compose equality symmetry.

        Returns:
            A partial derivation of the reversed equality, checked by refine.

        Raises:
            LibError: On exhausted work.
        """
        return Self(self._session, Indirect(_DagRecipe(_RSymm(self._tree))), self._charged())

    def trans(self, other: Self) raises LibError -> Self:
        """Compose equality transitivity.

        Args:
            other: The next equality's recipe.

        Returns:
            A partial derivation whose middle terms are checked by refine.

        Raises:
            LibError: For foreign ownership or exhausted work.
        """
        var weight = self._charged(other)
        return Self(self._session, Indirect(_DagRecipe(_RTrans(self._tree, other._tree))), weight)


def recipe(fact: Step) raises LibError -> ProofRecipe:
    """Wrap a checked step as a proof recipe.

    Args:
        fact: Checked step.

    Returns:
        Proof recipe discharging the matching goal.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    fact._state[].fmt_charge(1)
    return ProofRecipe(fact._state, Indirect(_DagRecipe(_RStep(fact))), 1)


def recipe(fact: Fact) raises LibError -> ProofRecipe:
    """Wrap a declared fact as a proof recipe.

    Args:
        fact: Declared fact.

    Returns:
        Proof recipe discharging the matching goal.

    Raises:
        LibError: On invalid handle or exhaustion.
    """
    fact._state[].fmt_charge(1)
    return ProofRecipe(fact._state, Indirect(_DagRecipe(_RFact(fact))), 1)


def hole(name: String, proposition: Expr) raises LibError -> ProofRecipe:
    """Create a named proof-recipe hole for `proposition`.

    Args:
        name: Hole name.
        proposition: Goal proposition.

    Returns:
        Proof recipe leaving an open hole.

    Raises:
        LibError: On invalid proposition or exhaustion.
    """
    var weight = UInt64(name.byte_length()) + 1
    proposition._state[].fmt_charge(weight)
    return ProofRecipe(proposition._state, Indirect(_DagRecipe(_RHole(name, proposition))), weight)


struct _DagRefinement(Movable):
    # The private payload of the author-facing Refinement wrapper, without an import cycle with _DagProof.
    var proof: ArcPointer[_DagProofState]
    var labels: List[String]
    var goals: List[Int]

    def __init__(out self, proof: ArcPointer[_DagProofState]):
        self.proof = proof.copy()
        self.labels = List[String]()
        self.goals = List[Int]()

    def goal(self, name: String) raises LibError -> Int:
        for i in range(len(self.labels)):
            self.proof[]._charge(UInt64(name.byte_length()) + 1)
            if name == self.labels[i]:
                return self.goals[i]
        raise LibError(LibErrorKind.NO_MATCH, "recipe hole name was not found")

    def names(self) raises LibError -> List[String]:
        for name in self.labels:
            self.proof[]._charge(UInt64(name.byte_length()) + 1)
        return self.labels.copy()


def _p_refine(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
              plan: ProofRecipe) raises LibError -> _DagRefinement:
    var mismatch = False
    return _p_refine_checked(proof, sel, root, plan, False, mismatch)


struct _RecipeHoleCollector[
    po: ImmOrigin,
    so: ImmOrigin,
    do: ImmOrigin,
    co: MutOrigin,
    no: MutOrigin,
    pro: MutOrigin,
    ho: MutOrigin,
    io: MutOrigin,
](FoldHandler, Movable):
    comptime Result = UInt8
    comptime Error = LibError
    var proof: Pointer[ArcPointer[_DagProofState], Self.po]
    var state: Pointer[ArcPointer[_DagState], Self.so]
    var d: Pointer[Session, Self.do]
    var parent: Frame
    var entry: Int
    var context: Pointer[Frame, Self.co]
    var names: Pointer[List[String], Self.no]
    var propositions: Pointer[List[Expr], Self.pro]
    var hypotheses: Pointer[List[Frame], Self.ho]
    var indices: Pointer[Dict[String, Int], Self.io]

    def __init__(
        out self,
        proof: Pointer[ArcPointer[_DagProofState], Self.po],
        state: Pointer[ArcPointer[_DagState], Self.so],
        d: Pointer[Session, Self.do],
        parent: Frame,
        entry: Int,
        context: Pointer[Frame, Self.co],
        names: Pointer[List[String], Self.no],
        propositions: Pointer[List[Expr], Self.pro],
        hypotheses: Pointer[List[Frame], Self.ho],
        indices: Pointer[Dict[String, Int], Self.io],
    ):
        self.proof = proof
        self.state = state
        self.d = d
        self.parent = parent
        self.entry = entry
        self.context = context
        self.names = names
        self.propositions = propositions
        self.hypotheses = hypotheses
        self.indices = indices

    @always_inline
    def enter[C: Value](mut self, ref payload: C) raises LibError -> Optional[UInt8]:
        # Pay before descending, independently of the tree's depth.
        self.proof[][]._charge(1 + _recipe_arity[C]())
        return None

    @always_inline
    def fold[C: Value](mut self, ref payload: C, children: Span[UInt8, _]) raises LibError -> UInt8:
        comptime if C == _RHole:
            ref h = rebind[_RHole](payload)
            self.proof[][]._proposition(h.proposition, self.parent)
            self.proof[][]._charge(UInt64(h.name.byte_length()))
            if h.name in self.indices[]:
                var i = self.indices[].get(h.name).value()
                if self.state[][].syntax[self.propositions[][i]._row].node != self.state[][].syntax[h.proposition._row].node:
                    raise LibError(LibErrorKind.SHAPE, "recipe hole name has conflicting statements")
            else:
                self.proof[][]._name(h.name, context=self.entry)
                self.context[] = self.d[].assume(self.context[], h.proposition)
                self.hypotheses[].append(self.context[])
                self.indices[][h.name] = len(self.names[])
                self.names[].append(h.name.copy())
                self.propositions[].append(h.proposition)
        return 0


struct _RecipeEvaluator[
    po: ImmOrigin,
    do: ImmOrigin,
    ho: ImmOrigin,
    io: ImmOrigin,
](FoldHandler, Movable):
    comptime Result = Step
    comptime Error = LibError
    var proof: Pointer[ArcPointer[_DagProofState], Self.po]
    var d: Pointer[Session, Self.do]
    var sel: Int
    var parent: Frame
    var context: Frame
    var hypotheses: Pointer[List[Frame], Self.ho]
    var indices: Pointer[Dict[String, Int], Self.io]

    def __init__(
        out self,
        proof: Pointer[ArcPointer[_DagProofState], Self.po],
        d: Pointer[Session, Self.do],
        sel: Int,
        parent: Frame,
        context: Frame,
        hypotheses: Pointer[List[Frame], Self.ho],
        indices: Pointer[Dict[String, Int], Self.io],
    ):
        self.proof = proof
        self.d = d
        self.sel = sel
        self.parent = parent
        self.context = context
        self.hypotheses = hypotheses
        self.indices = indices

    @always_inline
    def enter[C: Value](mut self, ref payload: C) raises LibError -> Optional[Step]:
        self.proof[][]._charge(1 + _recipe_arity[C]())
        return None

    @always_inline
    def fold[C: Value](mut self, ref payload: C, children: Span[Step, _]) raises LibError -> Step:
        comptime if C == _RStep:
            var step = self.proof[][]._evidence(self.sel, rebind[_RStep](payload).step)
            self.proof[][]._proposition(step.statement(), self.parent)
            return _at(self.d[], step, self.context)
        elif C == _RFact:
            var step = self.proof[][]._evidence(self.sel, rebind[_RFact](payload).fact)
            self.proof[][]._proposition(step.statement(), self.parent)
            return _at(self.d[], step, self.context)
        elif C == _RHole:
            return self.d[].hypothesis(
                self.hypotheses[][self.indices[].get(rebind[_RHole](payload).name).value()],
                self.context,
            )
        elif C == _RConjoin:
            return self.d[].and_intro(children[0], children[1])
        elif C == _RLeft:
            return self.d[].and_left(children[0])
        elif C == _RRight:
            return self.d[].and_right(children[0])
        elif C == _RApply:
            return self.d[].imp_elim(children[0], children[1])
        elif C == _RSymm:
            return self.d[].eq_sym(children[0])
        else:
            return self.d[].eq_trans(children[0], children[1])


def _p_refine_checked(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, plan: ProofRecipe,
                      check: Bool, mut target_mismatch: Bool) raises LibError -> _DagRefinement:
    # `check` is the tactic entry: only a well-typed recipe of another conclusion sets target_mismatch. Malformed
    # rules and unavailable evidence remain errors. Every refusal or mismatch rolls back all temporary rows.
    target_mismatch = False
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "refine requires a declared goal")
    var state = proof[].session.copy()
    _same(state, plan._session)
    var d = proof[]._session()
    var marks = d._marks()
    var selected = proof[].goals[sel].copy()
    var parent = selected.frame
    var context = parent
    var names = List[String]()
    var propositions = List[Expr]()
    var hypotheses = List[Frame]()
    var indices = Dict[String, Int]()
    var children = List[_DagGoalState]()
    var rule = _DagRule(_BY_APPLICATION, List[Int]())
    var result = _DagRefinement(proof)
    var solution = Optional[Step]()
    try:
        # Left-to-right post-order determines names and goal identities; lookup order never allocates identities.
        var collector = _RecipeHoleCollector(
            Pointer(to=proof),
            Pointer(to=state),
            Pointer(to=d),
            parent,
            selected.entry,
            Pointer(to=context),
            Pointer(to=names),
            Pointer(to=propositions),
            Pointer(to=hypotheses),
            Pointer(to=indices),
        )
        _ = bottom_up_fold_memoized_mut(plan._tree.deref(), collector)

        # All holes are now known. Every cached judgment belongs to this transaction and final context.
        var evaluator = _RecipeEvaluator(
            Pointer(to=proof),
            Pointer(to=d),
            sel,
            parent,
            context,
            Pointer(to=hypotheses),
            Pointer(to=indices),
        )
        var judgment = bottom_up_fold_memoized_mut(plan._tree.deref(), evaluator)
        proof[]._charge(UInt64(len(hypotheses)))
        if check and not _dag_convertible(d, judgment.statement(), selected.current.value()):
            _rollback(state[], marks)
            target_mismatch = True
            return result^
        judgment = d.convert(judgment, selected.current.value())
        for i in range(len(hypotheses) - 1, -1, -1):
            judgment = d.imp_intro(hypotheses[i], judgment)
        if len(names) == 0:
            solution = proof[]._close(sel, judgment)
        else:
            var first = len(proof[].goals)
            var label = len(proof[].goal_labels)
            if len(names) > Int.MAX - first or len(names) > Int.MAX - label:
                raise LibError(LibErrorKind.LIMIT, "recipe goal capacity exhausted")
            for i in range(len(names)):
                proof[]._charge(UInt64(names[i].byte_length()) + 6)
                children.append(_DagGoalState(parent, selected.entry, propositions[i], label + i))
                rule.children.append(first + i)
                rule.steps.append(_DagApplyStep(_ApplyGoal(first + i)))
                result.labels.append(names[i].copy())
                result.goals.append(first + i)
            rule.step = judgment
    except e:
        _rollback(state[], marks)
        raise e^
    # All checks and input-sized charges precede publication. A hole labels a goal; it binds no premise name.
    if solution:
        proof[].goals[sel].status = _GOAL_SOLVED
        proof[].goals[sel].solution = solution
    else:
        for child in children:
            proof[].goals.append(child.copy())
        for name in names:
            proof[].goal_labels.append(name.copy())
        proof[].goals[sel].refine(rule^)
    return result^
