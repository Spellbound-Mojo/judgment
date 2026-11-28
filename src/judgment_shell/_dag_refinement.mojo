"""Typed partial recipes over the session, without granting evidence to their holes.

The authoring contract (library/spec/authoring.md, Reuse, inference, recipes, and tactics) checks every rule and
the selected conclusion before publishing named obligations. Temporary hole assumptions are discharged into
an implication; the existing application reconstruction later eliminates it with the holes' checked solutions.
"""
from std.collections import Dict
from std.memory import ArcPointer

from .errors import LibError, LibErrorKind
from ._ws_state import _DagState, _rollback
from ._ws_rows import _same
from ._ws_handles import Expr, Fact, Frame, Step, _dag_convertible
from ._dag_proof_state import (
    _BY_APPLICATION, _GOAL_SOLVED, _DagApplyStep, _DagGoalState, _DagProofState, _DagRule, _at,
)


comptime _RECIPE_STEP = 0
comptime _RECIPE_FACT = 1
comptime _RECIPE_HOLE = 2
comptime _RECIPE_CONJOIN = 3
comptime _RECIPE_LEFT = 4
comptime _RECIPE_RIGHT = 5
comptime _RECIPE_APPLY = 6
comptime _RECIPE_SYMM = 7
comptime _RECIPE_TRANS = 8


@fieldwise_init
struct _DagRecipeNode(Movable):
    # Immutable shared nodes; refinement checks each distinct node in one fixed evidence context.
    var kind: Int
    var step: Optional[Step]
    var fact: Optional[Fact]
    var proposition: Optional[Expr]
    var name: String
    var children: List[ArcPointer[_DagRecipeNode]]


@always_inline
def _recipe_identity(node: ArcPointer[_DagRecipeNode]) -> Int:
    # Owners stay live for the traversal. Addresses supply equality only, never ordering or persistent ids.
    return Int(Pointer(to=node[]))


def _recipe_weight(a: UInt64, b: UInt64) -> UInt64:
    return UInt64.MAX if a > UInt64.MAX - b else a + b


def _charge_recipe(state: ArcPointer[_DagState], tree: ArcPointer[_DagRecipeNode], weight: UInt64) raises LibError:
    # Construction charges shared recipes as copies. The slow path pays each visit before growing its stack, so
    # even a deep unary recipe is bounded by the remaining allowance. Exhaustion follows deterministic preorder.
    if weight != UInt64.MAX and state[].budget.remaining >= weight:
        state[].fmt_charge(weight)
        return
    var work: List[ArcPointer[_DagRecipeNode]] = [tree]
    while len(work):
        var node = work.pop()
        state[].fmt_charge(UInt64(node[].name.byte_length()) + 1 if node[].kind == _RECIPE_HOLE else 1)
        for i in range(len(node[].children) - 1, -1, -1):
            work.append(node[].children[i])


struct ProofRecipe(ImplicitlyCopyable):
    """An immutable partial derivation; only refinement checks its rules and exposes its missing proofs."""

    var _session: ArcPointer[_DagState]
    var _tree: ArcPointer[_DagRecipeNode]
    var _weight: UInt64

    def __init__(out self, session: ArcPointer[_DagState], var tree: ArcPointer[_DagRecipeNode], weight: UInt64):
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

    def _combine(self, kind: Int, var children: List[ArcPointer[_DagRecipeNode]], weight: UInt64) -> Self:
        return Self(self._session, ArcPointer(_DagRecipeNode(kind, None, None, None, String(), children^)), weight)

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
        return self._combine(_RECIPE_CONJOIN, [self._tree, other._tree], weight)

    def left(self) raises LibError -> Self:
        """Compose left conjunction projection.

        Returns:
            A partial derivation whose premise shape is checked by refine.

        Raises:
            LibError: On exhausted work.
        """
        return self._combine(_RECIPE_LEFT, [self._tree], self._charged())

    def right(self) raises LibError -> Self:
        """Compose right conjunction projection.

        Returns:
            A partial derivation whose premise shape is checked by refine.

        Raises:
            LibError: On exhausted work.
        """
        return self._combine(_RECIPE_RIGHT, [self._tree], self._charged())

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
        return self._combine(_RECIPE_APPLY, [self._tree, premise._tree], weight)

    def symm(self) raises LibError -> Self:
        """Compose equality symmetry.

        Returns:
            A partial derivation of the reversed equality, checked by refine.

        Raises:
            LibError: On exhausted work.
        """
        return self._combine(_RECIPE_SYMM, [self._tree], self._charged())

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
        return self._combine(_RECIPE_TRANS, [self._tree, other._tree], weight)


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
    return ProofRecipe(fact._state, ArcPointer(_DagRecipeNode(_RECIPE_STEP, fact, None, None, String(),
                                                               List[ArcPointer[_DagRecipeNode]]())), 1)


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
    return ProofRecipe(fact._state, ArcPointer(_DagRecipeNode(_RECIPE_FACT, None, fact, None, String(),
                                                               List[ArcPointer[_DagRecipeNode]]())), 1)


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
    return ProofRecipe(proposition._state, ArcPointer(_DagRecipeNode(_RECIPE_HOLE, None, None, proposition,
                                                                       name, List[ArcPointer[_DagRecipeNode]]())),
                          weight)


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
    var nodes = List[ArcPointer[_DagRecipeNode]]()
    var visited = Dict[Int, Bool]()
    var children = List[_DagGoalState]()
    var rule = _DagRule(_BY_APPLICATION, List[Int]())
    var result = _DagRefinement(proof)
    var solution = Optional[Step]()
    try:
        # Left-to-right post-order determines names and goal identities; lookup order never allocates identities.
        var work: List[Tuple[ArcPointer[_DagRecipeNode], Bool]] = [(plan._tree, False)]
        while len(work):
            var task = work.pop()
            var node = task[0]
            var identity = _recipe_identity(node)
            if not task[1]:
                # Pay before descending or appending pending work, independently of the tree's depth.
                proof[]._charge()
                if identity in visited:
                    continue
                visited[identity] = True
                if len(node[].children):
                    work.append((node, True))
                    for i in range(len(node[].children) - 1, -1, -1):
                        proof[]._charge()
                        work.append((node[].children[i], False))
                    continue
            nodes.append(node)
            if node[].kind != _RECIPE_HOLE:
                continue
            var proposition = node[].proposition.value()
            proof[]._proposition(proposition, parent)
            proof[]._charge(UInt64(node[].name.byte_length()))
            if node[].name in indices:
                var i = indices.get(node[].name).value()
                if state[].syntax[propositions[i]._row].node != state[].syntax[proposition._row].node:
                    raise LibError(LibErrorKind.SHAPE, "recipe hole name has conflicting statements")
                continue
            proof[]._name(node[].name, context=selected.entry)
            context = d.assume(context, proposition)
            hypotheses.append(context)
            indices[node[].name] = len(names)
            names.append(node[].name.copy())
            propositions.append(proposition)

        # All holes are now known. Every cached judgment belongs to this transaction and final context.
        var checked = Dict[Int, Step]()
        for node in nodes:
            proof[]._charge()
            var values = List[Step]()
            for child in node[].children:
                proof[]._charge()
                values.append(checked.get(_recipe_identity(child)).value())
            match node[].kind:
                case == _RECIPE_STEP:
                    var step = proof[]._evidence(sel, node[].step.value())
                    proof[]._proposition(step.statement(), parent)
                    values.append(_at(d, step, context))
                case == _RECIPE_FACT:
                    var step = proof[]._evidence(sel, node[].fact.value())
                    proof[]._proposition(step.statement(), parent)
                    values.append(_at(d, step, context))
                case == _RECIPE_HOLE:
                    values.append(d.hypothesis(hypotheses[indices.get(node[].name).value()], context))
                case == _RECIPE_CONJOIN:
                    var right = values.pop()
                    var left = values.pop()
                    values.append(d.and_intro(left, right))
                case == _RECIPE_LEFT:
                    var conjunction = values.pop()
                    values.append(d.and_left(conjunction))
                case == _RECIPE_RIGHT:
                    var conjunction = values.pop()
                    values.append(d.and_right(conjunction))
                case == _RECIPE_APPLY:
                    var premise = values.pop()
                    var implication = values.pop()
                    values.append(d.imp_elim(implication, premise))
                case == _RECIPE_SYMM:
                    var equality = values.pop()
                    values.append(d.eq_sym(equality))
                case == _RECIPE_TRANS:
                    var second = values.pop()
                    var first = values.pop()
                    values.append(d.eq_trans(first, second))
                case _:
                    raise LibError(LibErrorKind.SHAPE, "unknown partial recipe rule")
            checked[_recipe_identity(node)] = values.pop()
        var judgment = checked.get(_recipe_identity(plan._tree)).value()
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
                rule.steps.append(_DagApplyStep(2, None, None, first + i, None))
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
