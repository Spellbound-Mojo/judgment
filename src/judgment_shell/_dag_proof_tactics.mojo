"""Tactics of an interactive proof over the bank session: `Tactic`, `Tactics`, `TacticReport` and `Checkpoint`,
the tactic interpreter, and the data programs (`TacticData`) a proof compiles.

A tactic is an immutable program over the session's goal rules: primitive steps, each run in every goal the program
reaches, and the combinators `then`, `or_else`, `repeat`, `all_goals` and `require_closed`. An attempt runs on a
staged copy of the draft and either installs it or changes nothing: a failed, exhausted or non-matching attempt (and
a trial) also truncates the session to its marks (G9). The steps are the rules of `_dag_proof_core` and
`_dag_proof_rules`, so a tactic adds no inference of its own. `sorry` defers a goal without evidence; `refine` checks
a typed partial recipe through `_dag_refinement` and leaves its named proof obligations active.

The steps that change a goal in place are `rw` (by evidence, a declared fact or a premise's name), `change` (with an
optional unfolding set) and `unfold` (a local or a global definition), with their data forms, whose definitions are
found by name in the goal's theory. A draft's forks (`_dag_fork`: the draft copied into a fork of its session, its
handles translated) read their stop signals before each interpreter step; checkpoints are `Checkpoint`.
"""
from std.collections import Array
from std.memory import ArcPointer
from fp.adt import Cases, Choice, Data, FoldHandler, Indirect, InductiveUnion, Value, bottom_up_fold_mut
from fp.matching import `match` as _match
from termbank import Budget
from termbank.dag import NONE, TABLES, DeclId, HeadId, DECL_DEFINITION

from .errors import LibError, LibErrorKind, _kernel_error
from .stop import StopSignal
from .tactic_status import TacticStatus
from .tactic_data import (
    _DataIntro, _DataIntroVar, _DataSplit, _DataLeft, _DataRight, _DataWitness,
    _DataCases, _DataObtain, _DataHave, _DataDefine, _DataExact, _DataApply,
    _DataRfl, _DataAssumption, _DataRw, _DataChange, _DataUnfold, _DataSorry,
    _DataSkip, _DataSimple,
    _DataPrimitive, _data_weight, _ExprApp, _ExprBinder, _ExprInfix, _ExprInt,
    _ExprName, _ExprPower, _ExprPrefix, _ExprRational, _TDAllGoals, _TDOrElse, _TDRepeat, _TDRequireClosed,
    _TDStep, _TDThen, _TypeArrow, _TypeName, _TypeProp, ExprData, TacticData, TypeData,
)
from ._ws_state import _DagState, _alive, _fact_key, _rollback
from ._ws_rows import TypeExpr, _same
from ._ws_replay import _ensure_authored
from ._ws_transactions import _fork_copy_cost
from ._ws_handles import (
    Definition, Expr, Fact, Frame, Step, _dag_convertible, dag_arrow, dag_exists, forall, dag_iff,
    implies, dag_lambda, _own,
)
from .ws_session import Session
from ._authored_format import format_type
from ._dag_proof_state import (
    _ApplyArgument, _ApplyEvidence, _ApplyGoal, _ApplyUnfold,
    _GOAL_DISCARDED, _DagApplyStep, _DagEntry, _DagGoalState, _DagProofState, _fix_variable, _goal_paths, _in_scope,
    _negative,
)
from ._dag_proof_infer import _DagInference, _Theorem, _copy_proof, _GivenFact, _GivenStep, _ResolvedEvidence
from ._dag_proof_core import _p_choose, _p_exact, _p_intro, _p_intro_var, _p_split, _p_witness_checked
from ._dag_proof_rules import (
    _exhausted, _p_apply_checked, _p_assumption, _p_cases, _p_change, _p_define, _p_fact, _p_have, _p_lhs, _p_obtain,
    _p_rfl, _p_rhs, _p_unfold, _p_variable,
)
from ._dag_refinement import ProofRecipe, _p_refine_checked


# Internal execution outcomes stay distinct from public report statuses.
@fieldwise_init
struct _RunReady(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _RunNoMatch(ImplicitlyCopyable):
    pass


struct _RunStatusForm(Data):
    comptime Layer[R: Value] = Cases[_RunReady, _RunNoMatch]


comptime _RunStatus = Choice[_RunStatusForm]


def _ready_status(value: _RunReady) -> Bool:
    return True


def _refused_status(value: _RunNoMatch) -> Bool:
    return False


def _can_continue(status: _RunStatus) -> Bool:
    return _match(status, _ready_status, _refused_status)


@fieldwise_init
struct _StepApplied(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _StepNoMatch(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _StepSkipped(ImplicitlyCopyable):
    pass


struct _StepOutcomeForm(Data):
    comptime Layer[R: Value] = Cases[_StepApplied, _StepNoMatch, _StepSkipped]


comptime _StepOutcome = Choice[_StepOutcomeForm]
comptime _APPLIED = _StepOutcome(_StepApplied())
comptime _NO_MATCH = _StepOutcome(_StepNoMatch())
comptime _SKIPPED = _StepOutcome(_StepSkipped())


# Closed evidence and primitive operands. These values are borrowed when a
# reusable tactic runs; each case carries all and only its required operands.

@fieldwise_init
struct _NamedEvidence(Copyable):
    var name: String

struct _SourceForm(Data):
    comptime Layer[R: Value] = Cases[_GivenStep, _GivenFact, _NamedEvidence]

comptime _DagSource = Choice[_SourceForm]


@fieldwise_init
struct _StepIntro(Copyable):
    var name: String
    var fresh: Bool


@fieldwise_init
struct _StepIntroVar(Copyable):
    var name: String
    var fresh: Bool


@fieldwise_init
struct _StepSplit(Copyable):
    pass


@fieldwise_init
struct _StepLeft(Copyable):
    pass


@fieldwise_init
struct _StepRight(Copyable):
    pass


@fieldwise_init
struct _StepWitness(Copyable):
    var value: Expr


@fieldwise_init
struct _StepNamedWitness(Copyable):
    var name: String


@fieldwise_init
struct _StepCases(Copyable):
    var source: _DagSource
    var left_name: String
    var right_name: String


@fieldwise_init
struct _StepObtain(Copyable):
    var source: _DagSource
    var name: String
    var property: String
    var fresh: Bool


@fieldwise_init
struct _StepHave(Copyable):
    var name: String
    var value: Expr


@fieldwise_init
struct _StepDefine(Copyable):
    var name: String
    var value: Expr


@fieldwise_init
struct _StepExact(Copyable):
    var source: _DagSource


@fieldwise_init
struct _StepApply(Copyable):
    var source: _DagSource
    var type_args: List[TypeExpr]
    var terms: List[Expr]
    var using: List[Step]


@fieldwise_init
struct _StepRfl(Copyable):
    pass


@fieldwise_init
struct _StepAssumption(Copyable):
    pass


@fieldwise_init
struct _StepRw(Copyable):
    var source: _DagSource


@fieldwise_init
struct _StepChange(Copyable):
    var target: Expr
    var definitions: List[Definition]


@fieldwise_init
struct _StepUnfoldDefinition(Copyable):
    var definition: Definition


@fieldwise_init
struct _StepUnfoldLocal(Copyable):
    var symbol: Expr


@fieldwise_init
struct _StepSorry(Copyable):
    pass


@fieldwise_init
struct _StepSkip(Copyable):
    pass


@fieldwise_init
struct _StepData(Copyable):
    var primitive: ArcPointer[_DataPrimitive]


@fieldwise_init
struct _StepRefine(Copyable):
    var plan: ProofRecipe


# Keep each closed family within the pinned matcher's sixteen-clause limit.
struct _SimpleForm(Data):
    comptime Layer[R: Value] = Cases[
        _StepSplit,
        _StepLeft,
        _StepRight,
        _StepRfl,
        _StepAssumption,
        _StepSorry,
        _StepSkip,
    ]


@fieldwise_init
struct _StepSimple(Copyable):
    var value: Choice[_SimpleForm]


struct _UnfoldForm(Data):
    comptime Layer[R: Value] = Cases[
        _StepUnfoldDefinition,
        _StepUnfoldLocal,
    ]


@fieldwise_init
struct _StepUnfold(Copyable):
    var value: Choice[_UnfoldForm]


struct _PrimitiveForm(Data):
    comptime Layer[R: Value] = Cases[
        _StepIntro,
        _StepIntroVar,
        _StepWitness,
        _StepNamedWitness,
        _StepCases,
        _StepObtain,
        _StepHave,
        _StepDefine,
        _StepExact,
        _StepApply,
        _StepRw,
        _StepChange,
        _StepData,
        _StepRefine,
        _StepSimple,
        _StepUnfold,
    ]


comptime _DagForm = Choice[_PrimitiveForm]


def _primitive_form[C: Value](var payload: C) -> _DagForm:
    comptime if C == _StepSplit or C == _StepLeft or C == _StepRight or C == _StepRfl or C == _StepAssumption or C == _StepSorry or C == _StepSkip:
        return _DagForm(_StepSimple(Choice[_SimpleForm](payload^)))
    elif C == _StepUnfoldDefinition or C == _StepUnfoldLocal:
        return _DagForm(_StepUnfold(Choice[_UnfoldForm](payload^)))
    else:
        return _DagForm(payload^)


@fieldwise_init
struct _TPrimitive(Movable):
    var form: _DagForm
    var weight: UInt64


@fieldwise_init
struct _TThen(Movable):
    var first: Indirect[_DagTacticNode]
    var second: Indirect[_DagTacticNode]


@fieldwise_init
struct _TOrElse(Movable):
    var first: Indirect[_DagTacticNode]
    var alternative: Indirect[_DagTacticNode]


@fieldwise_init
struct _TRepeat(Movable):
    var body: Indirect[_DagTacticNode]
    var bound: Int


@fieldwise_init
struct _TAllGoals(Movable):
    var body: Indirect[_DagTacticNode]


@fieldwise_init
struct _TRequireClosed(Movable):
    var body: Indirect[_DagTacticNode]


struct _DagTacticNode(InductiveUnion, Movable):
    # A primitive step or a combinator over shared subprograms, with iterative teardown.
    comptime Cases = Cases[_TPrimitive, _TThen, _TOrElse, _TRepeat, _TAllGoals, _TRequireClosed]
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


def _add_weight(a: UInt64, b: UInt64) -> UInt64:
    # Saturating: UInt64.MAX means "at least this much"; such a total is always charged step by step.
    return UInt64.MAX if a > UInt64.MAX - b else a + b


struct _TacticCharger[so: ImmOrigin](FoldHandler, Movable):
    comptime Result = UInt8
    comptime Error = LibError
    var state: Pointer[ArcPointer[_DagState], Self.so]

    def __init__(out self, state: Pointer[ArcPointer[_DagState], Self.so]):
        self.state = state

    @always_inline
    def fold[C: Value](mut self, ref payload: C, children: Span[UInt8, _]) raises LibError -> UInt8:
        comptime if C == _TPrimitive:
            self.state[][].fmt_charge(rebind[_TPrimitive](payload).weight)
        else:
            self.state[][].fmt_charge(1)
        return 0


def _charge_tactic(state: ArcPointer[_DagState], tree: Indirect[_DagTacticNode], weight: UInt64) raises LibError:
    # Charge each instruction in left-to-right post-order, as copying a program did. When the whole total is
    # affordable the one charge leaves the same remainder; otherwise the walk fails at the same instruction.
    if weight != UInt64.MAX and state[].budget.remaining >= weight:
        state[].fmt_charge(weight)
        return
    var charger = _TacticCharger(Pointer(to=state))
    _ = bottom_up_fold_mut(tree.deref(), charger)


struct Tactic(ImplicitlyCopyable):
    """A bounded explicit tactic program of a `Session`, as `Tactic`; running it adds no trusted inference."""

    var _session: ArcPointer[_DagState]
    var _tree: Indirect[_DagTacticNode]
    var _weight: UInt64

    def __init__(out self, session: ArcPointer[_DagState], var tree: Indirect[_DagTacticNode], weight: UInt64):
        """Internal constructor; obtain primitives through `_DagProof.tactics`.

        Args:
            session: The session the program belongs to.
            tree: Its immutable instructions.
            weight: The construction charge of every instruction, saturating.
        """
        self._session = session.copy()
        self._tree = tree^
        self._weight = weight

    def _charged(self, other: Optional[Self] = None) raises LibError -> UInt64:
        # Composition shares both programs; it charges what copying them charged.
        _charge_tactic(self._session, self._tree, self._weight)
        var weight = _add_weight(self._weight, 1)
        if other:
            _same(self._session, other.value()._session)
            _charge_tactic(self._session, other.value()._tree, other.value()._weight)
            weight = _add_weight(weight, other.value()._weight)
        self._session[].fmt_charge(1)
        return weight

    def then(self, next: Self) raises LibError -> Self:
        """Sequence the next tactic on every resulting active subgoal.

        Args:
            next: The tactic applied to each remaining child, in order.

        Returns:
            An atomic sequence; any no-match rolls back the whole attempt.

        Raises:
            LibError: For foreign tactics or exhausted construction work.
        """
        var weight = self._charged(next)
        return Self(self._session, Indirect(_DagTacticNode(_TThen(self._tree, next._tree))), weight)

    def or_else(self, alternative: Self) raises LibError -> Self:
        """Try an alternative only when this tactic reports no match.

        Args:
            alternative: The fallback, run from the original logical state.

        Returns:
            An alternative program. Limits and invalid evidence stay visible.

        Raises:
            LibError: For foreign tactics or exhausted construction work.
        """
        var weight = self._charged(alternative)
        return Self(self._session, Indirect(_DagTacticNode(_TOrElse(self._tree, alternative._tree))), weight)

    def repeat(self, max_steps: Int = 64) raises LibError -> Self:
        """Repeat with an explicit bound and a logical-progress check.

        Args:
            max_steps: Maximum iterations; zero performs no work on the draft.

        Returns:
            A tactic that stops on no match, no change, closure, or its bound.

        Raises:
            LibError: For negative bounds or exhausted construction work.
        """
        if max_steps < 0:
            raise LibError(LibErrorKind.SHAPE, "repeat requires a nonnegative bound")
        var weight = self._charged()
        return Self(self._session, Indirect(_DagTacticNode(_TRepeat(self._tree, max_steps))), weight)

    def all_goals(self) raises LibError -> Self:
        """Apply this tactic to every active goal in the draft.

        Returns:
            An atomic program. Deferred obligations remain deferred.

        Raises:
            LibError: On exhausted construction work.
        """
        var weight = self._charged()
        return Self(self._session, Indirect(_DagTacticNode(_TAllGoals(self._tree))), weight)

    def require_closed(self) raises LibError -> Self:
        """Require the entire draft to have no open or deferred obligations.

        Returns:
            A tactic reporting no_match and rolling back unless closure holds.

        Raises:
            LibError: On exhausted construction work.
        """
        var weight = self._charged()
        return Self(self._session, Indirect(_DagTacticNode(_TRequireClosed(self._tree))), weight)


struct Tactics(ImplicitlyCopyable):
    """Session-owned constructors for explicit tactic values, as `Tactics`."""

    var _session: ArcPointer[_DagState]

    def __init__(out self, session: ArcPointer[_DagState]):
        """Internal constructor; obtain a factory through `_DagProof.tactics`.

        Args:
            session: The session and its request budget.
        """
        self._session = session.copy()

    def _primitive[C: Value](self, var payload: C, name: String = "", extra: UInt64 = 0) raises LibError -> Tactic:
        var weight = UInt64(name.byte_length()) + extra + 1
        self._session[].fmt_charge(weight)
        var node = Indirect(_DagTacticNode(_TPrimitive(_primitive_form(payload^), weight)))
        return Tactic(self._session, node^, weight)

    def _named(self, name: String) raises LibError -> _DagSource:
        # A reference by name must name something; an empty name is refused when the tactic is built.
        self._session[].fmt_charge(1)
        if name.byte_length() == 0:
            raise LibError(LibErrorKind.SHAPE, "a tactic's premise or variable name is not empty")
        return _DagSource(_NamedEvidence(name))



    def exact(self, fact: Step) raises LibError -> Tactic:
        """Construct a tactic that checks explicit evidence against its goal.

        Args:
            fact: The evidence; invalid evidence is an error, not no_match.

        Returns:
            An exact tactic.

        Raises:
            LibError: For foreign evidence or exhausted construction work.
        """
        var tactic = self._primitive(_StepExact(_DagSource(_GivenStep(fact))))
        _same(self._session, fact._state)
        return tactic

    def exact(self, fact: Fact) raises LibError -> Tactic:
        """Construct a tactic that closes its goal with a declared fact.

        Args:
            fact: The fact, checked in each goal's context when the tactic runs.

        Returns:
            An exact tactic.

        Raises:
            LibError: For a foreign fact or exhausted construction work.
        """
        var tactic = self._primitive(_StepExact(_DagSource(_GivenFact(fact))))
        _same(self._session, fact._state)
        return tactic

    def exact(self, premise: String) raises LibError -> Tactic:
        """Construct a tactic closing its goal with the premise of this name.

        Args:
            premise: A premise name, looked up in each goal's context when the tactic runs, so it may name one an
                earlier step introduced.

        Returns:
            A tactic reporting no_match where no premise has the name; otherwise it behaves as exact with that
            premise's evidence.

        Raises:
            LibError: For an empty name or exhausted construction work.
        """
        return self._primitive(_StepExact(self._named(premise)), premise)

    def _application(self, var source: _DagSource, type_args: List[TypeExpr], terms: List[Expr],
                     using: List[Step], name: String) raises LibError -> Tactic:
        for type_arg in type_args:
            self._session[].fmt_charge(1)
            _same(self._session, type_arg._state)
        for term in terms:
            self._session[].fmt_charge(1)
            _same(self._session, term._state)
        for fact in using:
            self._session[].fmt_charge(1)
            _same(self._session, fact._state)
        var weight = UInt64(name.byte_length()) + 1
        self._session[].fmt_charge(UInt64(len(type_args)) + UInt64(len(terms)) + UInt64(len(using)) + weight)
        var form = _primitive_form(_StepApply(source^, type_args.copy(), terms.copy(), using.copy()))
        var node = Indirect(_DagTacticNode(_TPrimitive(form^, weight)))
        return Tactic(self._session, node^, weight)

    def apply(self, theorem: Fact, type_args: List[TypeExpr] = List[TypeExpr](),
              terms: List[Expr] = List[Expr](),
              using: List[Step] = List[Step]()) raises LibError -> Tactic:
        """Construct a checked application followed by explicit premise tactics.

        Args:
            theorem: The chosen theorem, checked in each execution.
            type_args: Complete declared type arguments, or omitted for inference.
            terms: Universal arguments, as for apply.
            using: Evidence for a contiguous prefix of implication premises.

        Returns:
            An immutable tactic owning copies of the argument lists. Remaining premises become active children, in
            order, for a following then. A verified conclusion mismatch is recoverable; ambiguous inference and
            invalid supplied evidence remain errors, including NO_MATCH errors.

        Raises:
            LibError: For foreign inputs or exhausted construction work. Execution also checks liveness, visibility,
                scope, and evidence.
        """
        _same(self._session, theorem._state)
        return self._application(_DagSource(_GivenFact(theorem)), type_args, terms, using, String())

    def apply(self, theorem: Step, type_args: List[TypeExpr] = List[TypeExpr](),
              terms: List[Expr] = List[Expr](),
              using: List[Step] = List[Step]()) raises LibError -> Tactic:
        """Construct a checked application of a local fact.

        Args:
            theorem: The fact, checked in each execution.
            type_args: As for apply with a theorem.
            terms: As for apply with a theorem.
            using: As for apply with a theorem.

        Returns:
            As apply with a theorem.

        Raises:
            LibError: As apply with a theorem.
        """
        _same(self._session, theorem._state)
        return self._application(_DagSource(_GivenStep(theorem)), type_args, terms, using, String())

    def apply(self, premise: String, type_args: List[TypeExpr] = List[TypeExpr](),
              terms: List[Expr] = List[Expr](),
              using: List[Step] = List[Step]()) raises LibError -> Tactic:
        """Construct a checked application of the premise of this name.

        Args:
            premise: A premise name, looked up in each goal's context when the tactic runs, so it may name one an
                earlier step introduced.
            type_args: As for apply with a theorem.
            terms: As for apply with a theorem.
            using: As for apply with a theorem.

        Returns:
            A tactic reporting no_match where no premise has the name; otherwise it behaves as apply with that
            premise's evidence.

        Raises:
            LibError: For an empty name, foreign inputs, or exhausted construction work.
        """
        return self._application(self._named(premise), type_args, terms, using, premise)

    def rfl(self) raises LibError -> Tactic:
        """Construct a reflexivity tactic with a recoverable nonmatch outcome.

        Returns:
            A tactic closing an equality whose sides convert.

        Raises:
            LibError: On exhausted construction work.
        """
        return self._primitive(_StepRfl())

    def assumption(self) raises LibError -> Tactic:
        """Construct an exact visible-assumption tactic.

        Returns:
            A tactic reporting no_match when no assumption matches.

        Raises:
            LibError: On exhausted construction work.
        """
        return self._primitive(_StepAssumption())

    def intro(self, name: String = "h", fresh: Bool = False) raises LibError -> Tactic:
        """Construct an implication- or negation-introduction tactic.

        Args:
            name: The fresh premise name.
            fresh: In each goal, use the first of name, name_1, name_2, ... that no visible name uses.

        Returns:
            A tactic exposing the premise in its continuation context.

        Raises:
            LibError: On exhausted construction work.
        """
        return self._primitive(_StepIntro(name, fresh), name)

    def split(self) raises LibError -> Tactic:
        """Construct a conjunction- or equivalence-splitting tactic.

        Returns:
            A tactic exposing both conjuncts or equivalence directions in order.

        Raises:
            LibError: On exhausted construction work.
        """
        return self._primitive(_StepSplit())

    def choose_left(self) raises LibError -> Tactic:
        """Construct a tactic selecting a disjunction's left side.

        Returns:
            The explicit left-choice tactic.

        Raises:
            LibError: On exhausted construction work.
        """
        return self._primitive(_StepLeft())

    def choose_right(self) raises LibError -> Tactic:
        """Construct a tactic selecting a disjunction's right side.

        Returns:
            The explicit right-choice tactic.

        Raises:
            LibError: On exhausted construction work.
        """
        return self._primitive(_StepRight())

    def skip(self) raises LibError -> Tactic:
        """Construct an applicable tactic that makes no logical change.

        Returns:
            A no-change tactic useful in explicit alternatives.

        Raises:
            LibError: On exhausted construction work.
        """
        return self._primitive(_StepSkip())

    def rw(self, equality: Step) raises LibError -> Tactic:
        """Construct an explicit rewrite of an equality goal's left side.

        Args:
            equality: A specialized equality whose left endpoint must match.

        Returns:
            A tactic retaining checked congruence and reporting endpoint misses as no_match.

        Raises:
            LibError: For foreign evidence or exhausted construction work.
        """
        var tactic = self._primitive(_StepRw(_DagSource(_GivenStep(equality))))
        _same(self._session, equality._state)
        return tactic

    def rw(self, equality: Fact) raises LibError -> Tactic:
        """Construct an explicit rewrite of an equality goal's left side by a declared equality.

        Args:
            equality: A monomorphic equality theorem whose left endpoint must match.

        Returns:
            A tactic retaining checked congruence and reporting endpoint misses as no_match.

        Raises:
            LibError: For a foreign fact or exhausted construction work.
        """
        var tactic = self._primitive(_StepRw(_DagSource(_GivenFact(equality))))
        _same(self._session, equality._state)
        return tactic

    def rw(self, premise: String) raises LibError -> Tactic:
        """Construct a rewrite of an equality goal's left side by the premise of this name.

        Args:
            premise: The name of an equality premise, looked up in each goal's context when the tactic runs.

        Returns:
            A tactic reporting no_match where no premise has the name; otherwise it behaves as rw with that premise's
            evidence.

        Raises:
            LibError: For an empty name or exhausted construction work.
        """
        return self._primitive(_StepRw(self._named(premise)), premise)

    def intro_var(self, name: String = "x", fresh: Bool = False) raises LibError -> Tactic:
        """Construct a universal-introduction tactic.

        Args:
            name: The fresh variable name; variable(name) finds it afterwards.
            fresh: In each goal, use the first of name, name_1, name_2, ... that no visible name uses.

        Returns:
            A tactic reporting no_match unless its goal is universal.

        Raises:
            LibError: On exhausted construction work. Running it refuses an invalid name as intro_var does.
        """
        return self._primitive(_StepIntroVar(name, fresh), name)

    def witness(self, value: Expr) raises LibError -> Tactic:
        """Construct an existential-introduction tactic with an explicit witness.

        Args:
            value: The witness, checked in each goal's context when the tactic runs.

        Returns:
            A tactic reporting no_match unless its goal is existential over the witness's type; a witness out of
            scope is an error, as for witness.

        Raises:
            LibError: For a foreign witness or exhausted construction work.
        """
        var form = _StepWitness(value)
        var tactic = self._primitive(form^)
        _same(self._session, value._state)
        return tactic

    def witness(self, variable: String) raises LibError -> Tactic:
        """Construct an existential-introduction tactic witnessed by the variable of this name.

        Args:
            variable: A variable name, looked up in each goal's context when the tactic runs.

        Returns:
            A tactic reporting no_match where no variable has the name or the goal is not existential over its type.

        Raises:
            LibError: For an empty name or exhausted construction work.
        """
        _ = self._named(variable)
        return self._primitive(_StepNamedWitness(variable.copy()), variable)

    def cases(self, disjunction: Step, left_name: String = "left",
              right_name: String = "right") raises LibError -> Tactic:
        """Construct a case analysis on disjunction evidence.

        Args:
            disjunction: The evidence, checked in each goal's context when the tactic runs.
            left_name: The left branch's assumption name.
            right_name: The right branch's assumption name.

        Returns:
            A tactic leaving the left and then the right branch active, each with the original target and its named
            assumption. Evidence that is not a visible disjunction is an error, as for cases.

        Raises:
            LibError: For foreign evidence or exhausted construction work.
        """
        _same(self._session, disjunction._state)
        var form = _StepCases(_DagSource(_GivenStep(disjunction)), left_name, right_name)
        return self._primitive(form^, left_name, extra=UInt64(right_name.byte_length()))

    def cases(self, premise: String, left_name: String = "left",
              right_name: String = "right") raises LibError -> Tactic:
        """Construct a case analysis on the disjunction premise of this name.

        Args:
            premise: A premise name, looked up in each goal's context when the tactic runs.
            left_name: The left branch's assumption name.
            right_name: The right branch's assumption name.

        Returns:
            A tactic reporting no_match where no premise has the name; otherwise it behaves as cases with that
            premise's evidence.

        Raises:
            LibError: For an empty name or exhausted construction work.
        """
        var form = _StepCases(self._named(premise), left_name, right_name)
        return self._primitive(form^, premise,
                               extra=UInt64(left_name.byte_length()) + UInt64(right_name.byte_length()))

    def obtain(self, existence: Step, name: String = "w", property: String = "",
               fresh: Bool = False) raises LibError -> Tactic:
        """Construct an existential elimination of explicit evidence.

        Args:
            existence: The evidence, checked in each goal's context when the tactic runs.
            name: The witness's fresh name; variable(name) finds it afterwards.
            property: The property assumption's name, or empty for none; fact(property) finds it.
            fresh: In each goal, freshen the witness's and the property's names as obtain(..., fresh=True) does.

        Returns:
            A tactic continuing its goal with the witness and its property in scope.

        Raises:
            LibError: For foreign evidence or exhausted construction work.
        """
        _same(self._session, existence._state)
        var form = _StepObtain(_DagSource(_GivenStep(existence)), name, property, fresh)
        return self._primitive(form^, name, extra=UInt64(property.byte_length()))

    def obtain(self, premise: String, name: String = "w", property: String = "",
               fresh: Bool = False) raises LibError -> Tactic:
        """Construct an existential elimination of the premise of this name.

        Args:
            premise: A premise name, looked up in each goal's context when the tactic runs.
            name: The witness's fresh name.
            property: The property assumption's name, or empty for none.
            fresh: In each goal, freshen the witness's and the property's names.

        Returns:
            A tactic reporting no_match where no premise has the name; otherwise it behaves as obtain with that
            premise's evidence.

        Raises:
            LibError: For an empty name or exhausted construction work.
        """
        var form = _StepObtain(self._named(premise), name, property, fresh)
        return self._primitive(form^, premise, extra=UInt64(name.byte_length()) + UInt64(property.byte_length()))

    def have(self, name: String, proposition: Expr) raises LibError -> Tactic:
        """Construct a named intermediate claim.

        Args:
            name: The claim's fresh name; fact(name) finds its premise in the continuation.
            proposition: The claim, checked in each goal's context when the tactic runs.

        Returns:
            A tactic leaving the claim and then the continuation active.

        Raises:
            LibError: For a foreign proposition or exhausted construction work.
        """
        var form = _StepHave(name, proposition)
        var tactic = self._primitive(form^, name)
        _same(self._session, proposition._state)
        return tactic

    def define(self, name: String, body: Expr) raises LibError -> Tactic:
        """Construct a local definition.

        Args:
            name: The symbol's fresh name; variable(name) finds it afterwards.
            body: The abbreviated expression, checked in each goal's context.

        Returns:
            A tactic continuing its goal in the definition's scope.

        Raises:
            LibError: For a foreign body or exhausted construction work.
        """
        var form = _StepDefine(name, body)
        var tactic = self._primitive(form^, name)
        _same(self._session, body._state)
        return tactic

    def change(self, target: Expr, unfold: List[Definition] = List[Definition]()) raises LibError -> Tactic:
        """Construct a replacement of the target by a convertible one.

        Args:
            target: The replacement proposition.
            unfold: Transparent definitions the conversion may unfold.

        Returns:
            A tactic reporting no_match where the replacement does not convert to the target; scope errors are
            errors.

        Raises:
            LibError: For foreign inputs or exhausted construction work.
        """
        _same(self._session, target._state)
        for definition in unfold:
            self._session[].fmt_charge(1)
            _same(self._session, definition._state)
        self._session[].fmt_charge(UInt64(len(unfold)))
        var form = _StepChange(target, unfold.copy())
        return self._primitive(form^)

    def unfold(self, definition: Definition) raises LibError -> Tactic:
        """Construct an expansion of a definition at the target's head.

        Args:
            definition: The definition to expand.

        Returns:
            A tactic reporting no_match where the target's head is another.

        Raises:
            LibError: For a foreign definition or exhausted construction work.
        """
        var form = _StepUnfoldDefinition(definition)
        var tactic = self._primitive(form^)
        _same(self._session, definition._state)
        return tactic

    def unfold(self, symbol: Expr) raises LibError -> Tactic:
        """Construct an expansion of a local definition at the target's head.

        Args:
            symbol: A symbol returned by define.

        Returns:
            A tactic reporting no_match where the target's head is another.

        Raises:
            LibError: For a foreign symbol or exhausted construction work.
        """
        var form = _StepUnfoldLocal(symbol)
        var tactic = self._primitive(form^)
        _same(self._session, symbol._state)
        return tactic

    def refine(self, plan: ProofRecipe) raises LibError -> Tactic:
        """Construct a checked refinement leaving its named holes active in recipe order.

        Args:
            plan: The partial recipe, checked against each selected goal when the tactic runs.

        Returns:
            A tactic reporting no_match only for a well-typed recipe with another conclusion.

        Raises:
            LibError: For foreign recipe ownership or exhausted construction work.
        """
        var form = _StepRefine(plan)
        var tactic = self._primitive(form^)
        _same(self._session, plan._session)
        return tactic

    def sorry(self) raises LibError -> Tactic:
        """Construct a tactic deferring its goal without evidence.

        Returns:
            A tactic leaving its goal deferred: not active, and blocking finish.

        Raises:
            LibError: On exhausted construction work.
        """
        return self._primitive(_StepSorry())


struct _TacticDataCompiler(FoldHandler, Movable):
    comptime Result = Tactic
    comptime Error = LibError
    var session: ArcPointer[_DagState]
    var factory: Tactics

    def __init__(out self, session: ArcPointer[_DagState]):
        self.session = session.copy()
        self.factory = Tactics(session)

    @always_inline
    def enter[C: Value](mut self, ref payload: C) raises LibError -> Optional[Tactic]:
        self.session[].fmt_charge(1)
        return None

    def fold[C: Value](mut self, ref payload: C, children: Span[Tactic, _]) raises LibError -> Tactic:
        comptime if C == _TDStep:
            var primitive = rebind[_TDStep](payload).primitive.copy()
            var weight = _data_weight(primitive[])
            return self.factory._primitive(_StepData(primitive^), extra=weight)
        elif C == _TDThen:
            self.session[].fmt_charge(1)
            return children[0].then(children[1])
        elif C == _TDOrElse:
            self.session[].fmt_charge(1)
            return children[0].or_else(children[1])
        elif C == _TDRepeat:
            self.session[].fmt_charge(1)
            return children[0].repeat(rebind[_TDRepeat](payload).bound)
        elif C == _TDAllGoals:
            self.session[].fmt_charge(1)
            return children[0].all_goals()
        else:
            self.session[].fmt_charge(1)
            return children[0].require_closed()


def _dag_compile(session: ArcPointer[_DagState], data: TacticData) raises LibError -> Tactic:
    # Combinators are translated as they stand; each step stays data until it runs.
    var compiler = _TacticDataCompiler(session)
    return bottom_up_fold_mut(data._node.deref(), compiler)


struct TacticReport(ImplicitlyCopyable):
    """The outcome of an atomic tactic attempt, separate from checked evidence, as `TacticReport`."""

    var _status: TacticStatus
    var _changed: Bool
    var _goals: ArcPointer[List[List[String]]]
    var _work: UInt64

    def __init__(out self, status: TacticStatus, changed: Bool, var goals: List[List[String]] = List[List[String]](),
                 work: UInt64 = 0):
        """Internal constructor for an execution report.

        Args:
            status: One of solved, progress, no_change, no_match, or resource_exhausted.
            changed: Whether the public logical state changed.
            goals: Paths of the goals the attempt leaves active.
            work: Authoring work the attempt spent.
        """
        self._status = status
        self._changed = changed
        self._goals = ArcPointer(goals^)
        self._work = work

    def __init__(out self, status: String, changed: Bool, var goals: List[List[String]] = List[List[String]](),
                 work: UInt64 = 0) raises LibError:
        """Validate a legacy string before constructing an execution report.

        Args:
            status: One of solved, progress, no_change, no_match, or resource_exhausted.
            changed: Whether the public logical state changed; trials may succeed without changing it.
            goals: Paths of the goals the attempt leaves active.
            work: Authoring work the attempt spent.

        Raises:
            LibError: SHAPE for an unknown status label.
        """
        self = Self(TacticStatus.from_label(status).raise_on_err(), changed, goals^, work)

    def status_kind(self) -> TacticStatus:
        """Read the closed execution outcome, independently of changed()."""
        return self._status

    def goals(self) -> List[List[String]]:
        """Read the paths of the goals the attempt leaves active, in order.

        Returns:
            Paths from the theorem root, the first being the one the handle selects afterwards; empty when the
            attempt changed nothing or closed every goal it reached.
        """
        return self._goals[].copy()

    def work_spent(self) -> UInt64:
        """Read the authoring work the attempt spent.

        Returns:
            Work units charged by the attempt, including a failed or exhausted one and reading the remaining goals'
            paths.
        """
        return self._work

    def status(self) -> String:
        """Read the explicit execution outcome.

        Returns:
            A status label; solved still requires finish for theorem publication.
        """
        return self._status.label()

    def changed(self) -> Bool:
        """Report whether the draft changed.

        Returns:
            False for no_change, no_match, and resource_exhausted, and for a trial.
        """
        return self._changed


@fieldwise_init
struct _RunInstruction(Movable):
    var node: Indirect[_DagTacticNode]


@fieldwise_init
struct _AfterSequence(Movable):
    var node: Indirect[_DagTacticNode]


@fieldwise_init
struct _MapActive(Movable):
    var node: Indirect[_DagTacticNode]


@fieldwise_init
struct _ContinueMap(Movable):
    var node: Indirect[_DagTacticNode]
    # Original input goals form the prefix; produced goals accumulate after it.
    var goals: List[Int]
    var original_count: Int
    var iteration: Int


@fieldwise_init
struct _TryAlternative(Movable):
    var node: Indirect[_DagTacticNode]
    var saved: ArcPointer[_DagProofState]
    var goals: List[Int]
    var changes: Int


@fieldwise_init
struct _RepeatBody(Movable):
    var node: Indirect[_DagTacticNode]
    var saved: ArcPointer[_DagProofState]
    var goals: List[Int]
    var changes: Int
    var iteration: Int
    var bound: Int


@fieldwise_init
struct _RequireClosed(Movable):
    pass


struct _EventForm(Data):
    comptime Layer[R: Value] = Cases[
        _RunInstruction, _AfterSequence, _MapActive, _ContinueMap,
        _TryAlternative, _RepeatBody, _RequireClosed,
    ]


comptime _DagEvent = Choice[_EventForm]


struct _DagRun(Movable):
    # The interpreter's state: the staged draft, its active goals, the pending events, and the step in progress.
    var staged: ArcPointer[_DagProofState]
    var state: ArcPointer[_DagState]
    var active: List[Int]
    var events: List[_DagEvent]
    var status: _RunStatus
    var changes: Int
    var remaining: List[Int]
    var goal: Int
    var target: Int
    var form: Int
    var label: String

    def __init__(out self, var staged: ArcPointer[_DagProofState], selected: Int, tactic: Tactic):
        self.state = staged[].session.copy()
        self.staged = staged^
        self.active = [selected]
        self.events = [_DagEvent(_RunInstruction(tactic._tree))]
        self.status = _RunStatus(_RunReady())
        self.changes = 0
        self.remaining = List[Int]()
        self.goal = -1
        self.target = -1
        self.form = -1
        self.label = String()

    def _charge(self, amount: UInt64 = 1) raises LibError:
        self.state[].fmt_charge(amount)


comptime _EventExecutor = def(mut _DagRun, var _DagEvent) raises LibError thin -> NoneType


@fieldwise_init
struct _EventDispatch(ImplicitlyCopyable):
    # A nominal carrier keeps the pinned compiler's match-result normalization
    # independent of native function-type trait queries.
    var execute: _EventExecutor


def _run_instruction(mut run: _DagRun, var value: _DagEvent) raises LibError -> NoneType:
    var event = value^.unwrap[_RunInstruction]()
    _instruction(run, event.node)
    return None


def _after_sequence(mut run: _DagRun, var value: _DagEvent) raises LibError -> NoneType:
    var event = value^.unwrap[_AfterSequence]()
    if _can_continue(run.status):
        run.events.append(_DagEvent(_MapActive(event.node)))
    return None


def _map_active(mut run: _DagRun, var value: _DagEvent) raises LibError -> NoneType:
    var event = value^.unwrap[_MapActive]()
    if len(run.active) == 0:
        return None
    run._charge(UInt64(len(run.active)))
    var mapping = _ContinueMap(event.node, run.active.copy(), len(run.active), 0)
    run.active = [run.active[0]]
    run.events.append(_DagEvent(mapping^))
    run.events.append(_DagEvent(_RunInstruction(event.node)))
    return None


def _continue_map(mut run: _DagRun, var value: _DagEvent) raises LibError -> NoneType:
    var event = value^.unwrap[_ContinueMap]()
    if not _can_continue(run.status):
        return None
    for id in run.active:
        run._charge()
        event.goals.append(id)
    event.iteration += 1
    if event.iteration < event.original_count:
        run.active = [event.goals[event.iteration]]
        var body = event.node
        run.events.append(_DagEvent(event^))
        run.events.append(_DagEvent(_RunInstruction(body)))
    else:
        run.active = List[Int]()
        for i in range(event.original_count, len(event.goals)):
            run._charge()
            run.active.append(event.goals[i])
    return None


def _try_alternative(mut run: _DagRun, var value: _DagEvent) raises LibError -> NoneType:
    var event = value^.unwrap[_TryAlternative]()
    if not _can_continue(run.status):
        swap(run.staged, event.saved)
        run.changes = event.changes
        run._charge(UInt64(len(event.goals)))
        # The consumed continuation owns this snapshot. Transfer its buffers;
        # retain the original logical-work charge and restore order (G1/G9).
        swap(run.active, event.goals)
        run.status = _RunStatus(_RunReady())
        run.events.append(_DagEvent(_RunInstruction(event.node)))
    return None


def _repeat_body(mut run: _DagRun, var value: _DagEvent) raises LibError -> NoneType:
    var event = value^.unwrap[_RepeatBody]()
    if not _can_continue(run.status):
        swap(run.staged, event.saved)
        run.changes = event.changes
        run._charge(UInt64(len(event.goals)))
        swap(run.active, event.goals)
        run.status = _RunStatus(_RunReady())
        return None
    if run.changes == event.changes or len(run.active) == 0 or event.iteration >= event.bound:
        return None
    event.iteration += 1
    event.changes = run.changes
    event.saved = _copy_proof(run.staged)
    run._charge(UInt64(len(run.active)))
    event.goals = run.active.copy()
    var body = event.node
    run.events.append(_DagEvent(event^))
    run.events.append(_DagEvent(_MapActive(body)))
    return None


def _require_closed(mut run: _DagRun, var value: _DagEvent) raises LibError -> NoneType:
    _ = value^.unwrap[_RequireClosed]()
    if _can_continue(run.status):
        for goal in run.staged[].goals:
            run._charge()
            if goal.outstanding():
                run.status = _RunStatus(_RunNoMatch())
    return None


def _dispatch_instruction(event: _RunInstruction) -> _EventDispatch:
    return _EventDispatch(_run_instruction)


def _dispatch_sequence(event: _AfterSequence) -> _EventDispatch:
    return _EventDispatch(_after_sequence)


def _dispatch_map(event: _MapActive) -> _EventDispatch:
    return _EventDispatch(_map_active)


def _dispatch_mapping(event: _ContinueMap) -> _EventDispatch:
    return _EventDispatch(_continue_map)


def _dispatch_alternative(event: _TryAlternative) -> _EventDispatch:
    return _EventDispatch(_try_alternative)


def _dispatch_repeat(event: _RepeatBody) -> _EventDispatch:
    return _EventDispatch(_repeat_body)


def _dispatch_closed(event: _RequireClosed) -> _EventDispatch:
    return _EventDispatch(_require_closed)


def _interpret(mut run: _DagRun) raises LibError:
    while len(run.events):
        # Keep the G1/G9 charge and stop check before every event, including
        # no-op continuations, and before removing the event from the stack.
        run._charge()
        if run.state[].stop and run.state[].stop.value().requested():
            raise LibError(LibErrorKind.LIMIT, "the fork was asked to stop")
        var event = run.events.pop()
        # Pinned fp.match borrows; Choice.unwrap consumes. Match selects an
        # executor for this exact alternative, then the SAME unchanged value
        # moves into it. Each executor unwraps only its paired constructor.
        # This preserves exhaustive coverage without copying owned goal lists
        # or snapshots, and without borrowing and consuming an aliased event.
        var dispatch: _EventDispatch = _match(event,
            _dispatch_instruction, _dispatch_sequence, _dispatch_map,
            _dispatch_mapping, _dispatch_alternative, _dispatch_repeat,
            _dispatch_closed,
        )
        dispatch.execute(run, event^)


def _instruction_primitive[o: MutOrigin](p: _TPrimitive, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    _primitive(run[], p.form, p.weight)
    return None


def _instruction_then[o: MutOrigin](t: _TThen, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    run[].events.append(_DagEvent(_AfterSequence(t.second)))
    run[].events.append(_DagEvent(_RunInstruction(t.first)))
    return None


def _instruction_alternative[o: MutOrigin](t: _TOrElse, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    var saved = _copy_proof(run[].staged)
    run[]._charge(UInt64(len(run[].active)))
    run[].events.append(_DagEvent(_TryAlternative(t.alternative, saved, run[].active.copy(), run[].changes)))
    run[].events.append(_DagEvent(_RunInstruction(t.first)))
    return None


def _instruction_repeat[o: MutOrigin](t: _TRepeat, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    if t.bound == 0 or len(run[].active) == 0:
        return None
    var saved = _copy_proof(run[].staged)
    run[]._charge(UInt64(len(run[].active)))
    run[].events.append(_DagEvent(_RepeatBody(t.body, saved, run[].active.copy(), run[].changes, 1, t.bound)))
    run[].events.append(_DagEvent(_MapActive(t.body)))
    return None


def _instruction_all_goals[o: MutOrigin](t: _TAllGoals, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    run[].active = List[Int]()
    for i in range(len(run[].staged[].goals)):
        run[]._charge()
        if run[].staged[].goals[i].is_open():
            run[].active.append(i)
    run[].events.append(_DagEvent(_MapActive(t.body)))
    return None


def _instruction_closed[o: MutOrigin](t: _TRequireClosed, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    run[].events.append(_DagEvent(_RequireClosed()))
    run[].events.append(_DagEvent(_RunInstruction(t.body)))
    return None


def _instruction(mut run: _DagRun, node: Indirect[_DagTacticNode]) raises LibError:
    # Borrow one instruction; each explicit case preserves its LIFO event order.
    _ = _match(node.deref(),
        _instruction_primitive[origin_of(run)],
        _instruction_then[origin_of(run)],
        _instruction_alternative[origin_of(run)],
        _instruction_repeat[origin_of(run)],
        _instruction_all_goals[origin_of(run)],
        _instruction_closed[origin_of(run)],
        context=Pointer(to=run),
    )


def _record_applied[o: MutOrigin](outcome: _StepApplied, run: Pointer[_DagRun, o]) -> Bool:
    run[].changes += 1
    return True


def _record_no_match[o: MutOrigin](outcome: _StepNoMatch, run: Pointer[_DagRun, o]) -> Bool:
    run[].status = _RunStatus(_RunNoMatch())
    return False


def _record_skipped[o: MutOrigin](outcome: _StepSkipped, run: Pointer[_DagRun, o]) -> Bool:
    return True


def _primitive(mut run: _DagRun, form: _DagForm, weight: UInt64) raises LibError:
    # A step is charged the bytes of the names it gives, as its construction was, then runs in each active goal.
    run._charge(weight - 1)
    run.remaining = List[Int]()
    var goals = run.active.copy()
    for id in goals:
        run._charge()
        run.goal = id
        var target = run.staged[].goals[id].current.value()._row
        run.target = target
        run.form = run.state[].syntax[target].form
        run._charge(UInt64(run.state[].syntax[target].label.byte_length()))
        run.label = run.state[].syntax[target].label.copy()
        var outcome = _step(run, form)
        # The step's outcome decides whether to continue this goal loop;
        # pending interpreter events still run to perform any rollback (G9).
        if not _match(outcome,
            _record_applied[origin_of(run)],
            _record_no_match[origin_of(run)],
            _record_skipped[origin_of(run)],
            context=Pointer(to=run),
        ):
            break
    swap(run.active, run.remaining)
    run.remaining = List[Int]()


def _unsupported(step: String) -> LibError:
    return LibError(LibErrorKind.UNSUPPORTED, String("the ", step, " step is not supported over the bank session yet"))


def _source_step[o: ImmOrigin](source: _GivenStep, run: Pointer[_DagRun, o]) raises LibError -> Optional[_ResolvedEvidence]:
    return _ResolvedEvidence(source.copy())


def _source_fact[o: ImmOrigin](source: _GivenFact, run: Pointer[_DagRun, o]) raises LibError -> Optional[_ResolvedEvidence]:
    return _ResolvedEvidence(source.copy())


def _source_named[o: ImmOrigin](source: _NamedEvidence, run: Pointer[_DagRun, o]) raises LibError -> Optional[_ResolvedEvidence]:
    var sel = run[].goal
    try:
        return _ResolvedEvidence(_GivenStep(_p_fact(run[].staged, sel, False, source.name)))
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
        return None


def _source(run: _DagRun, source: _DagSource) raises LibError -> Optional[_ResolvedEvidence]:
    return _match(source, _source_step[origin_of(run)], _source_fact[origin_of(run)],
                  _source_named[origin_of(run)], context=Pointer(to=run))


def _step_theorem(source: _GivenStep) raises LibError -> _Theorem:
    return _Theorem(source.step)


def _fact_theorem(source: _GivenFact) raises LibError -> _Theorem:
    return _Theorem(source.fact)


def _theorem(source: _ResolvedEvidence) raises LibError -> _Theorem:
    return _match(source, _step_theorem, _fact_theorem)


def _promote_step(source: _GivenStep) -> _DagSource:
    return _DagSource(source.copy())


def _promote_fact(source: _GivenFact) -> _DagSource:
    return _DagSource(source.copy())


def _as_source(source: _ResolvedEvidence) -> _DagSource:
    return _match(source, _promote_step, _promote_fact)


def _exact_step[o: MutOrigin](source: _GivenStep, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    var sel = run[].goal
    _p_exact(run[].staged, sel, False, source.step)
    return _APPLIED


def _check_step[o: MutOrigin](source: _GivenStep, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    var sel = run[].goal
    _ = run[].staged[]._evidence(sel, source.step)
    return None


def _rewrite_step[o: MutOrigin](source: _GivenStep, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    var sel = run[].goal
    _ = _p_lhs(run[].staged, sel, False).rw(source.step)
    return None


def _exact_fact[o: MutOrigin](source: _GivenFact, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    var sel = run[].goal
    _p_exact(run[].staged, sel, False, source.fact)
    return _APPLIED


def _check_fact[o: MutOrigin](source: _GivenFact, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    var sel = run[].goal
    _ = run[].staged[]._evidence(sel, source.fact)
    return None


def _rewrite_fact[o: MutOrigin](source: _GivenFact, run: Pointer[_DagRun, o]) raises LibError -> NoneType:
    var sel = run[].goal
    _ = _p_lhs(run[].staged, sel, False).rw(source.fact)
    return None


def _dispatch_intro[o: MutOrigin](form: _StepIntro, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_introvar[o: MutOrigin](form: _StepIntroVar, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_split[o: MutOrigin](form: _StepSplit, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_left[o: MutOrigin](form: _StepLeft, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_right[o: MutOrigin](form: _StepRight, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_witness[o: MutOrigin](form: _StepWitness, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_namedwitness[o: MutOrigin](form: _StepNamedWitness, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_cases[o: MutOrigin](form: _StepCases, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_obtain[o: MutOrigin](form: _StepObtain, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_have[o: MutOrigin](form: _StepHave, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_define[o: MutOrigin](form: _StepDefine, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_exact[o: MutOrigin](form: _StepExact, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_apply[o: MutOrigin](form: _StepApply, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_rfl[o: MutOrigin](form: _StepRfl, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_assumption[o: MutOrigin](form: _StepAssumption, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_rw[o: MutOrigin](form: _StepRw, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_change[o: MutOrigin](form: _StepChange, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_unfolddefinition[o: MutOrigin](form: _StepUnfoldDefinition, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_unfoldlocal[o: MutOrigin](form: _StepUnfoldLocal, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_sorry[o: MutOrigin](form: _StepSorry, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_skip[o: MutOrigin](form: _StepSkip, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_data[o: MutOrigin](form: _StepData, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_refine[o: MutOrigin](form: _StepRefine, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _execute(run[], form)


def _dispatch_simple[o: MutOrigin](form: _StepSimple, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _match(form.value,
        _dispatch_split[o],
        _dispatch_left[o],
        _dispatch_right[o],
        _dispatch_rfl[o],
        _dispatch_assumption[o],
        _dispatch_sorry[o],
        _dispatch_skip[o],
        context=run,
    )


def _dispatch_unfold[o: MutOrigin](form: _StepUnfold, run: Pointer[_DagRun, o]) raises LibError -> _StepOutcome:
    return _match(form.value,
        _dispatch_unfolddefinition[o],
        _dispatch_unfoldlocal[o],
        context=run,
    )


def _step(mut run: _DagRun, form: _DagForm) raises LibError -> _StepOutcome:
    return _match(form,
        _dispatch_intro[origin_of(run)],
        _dispatch_introvar[origin_of(run)],
        _dispatch_witness[origin_of(run)],
        _dispatch_namedwitness[origin_of(run)],
        _dispatch_cases[origin_of(run)],
        _dispatch_obtain[origin_of(run)],
        _dispatch_have[origin_of(run)],
        _dispatch_define[origin_of(run)],
        _dispatch_exact[origin_of(run)],
        _dispatch_apply[origin_of(run)],
        _dispatch_rw[origin_of(run)],
        _dispatch_change[origin_of(run)],
        _dispatch_data[origin_of(run)],
        _dispatch_refine[origin_of(run)],
        _dispatch_simple[origin_of(run)],
        _dispatch_unfold[origin_of(run)],
        context=Pointer(to=run),
    )

def _execute(mut run: _DagRun, form: _StepIntro) raises LibError -> _StepOutcome:
    var sel = run.goal
    if not ((run.form == 2 and run.label == "→") or _negative(run.state[], run.target)):
        return _NO_MATCH
    _ = _p_intro(run.staged, sel, False, form.name.copy(), form.fresh)
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepIntroVar) raises LibError -> _StepOutcome:
    var sel = run.goal
    if run.form != 3:
        return _NO_MATCH
    _ = _p_intro_var(run.staged, sel, False, form.name.copy(), form.fresh)
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepSplit) raises LibError -> _StepOutcome:
    var sel = run.goal
    if run.form != 2 or (run.label != "∧" and run.label != "↔"):
        return _NO_MATCH
    var children = _p_split(run.staged, sel, False)
    run.remaining.append(children[0])
    run.remaining.append(children[1])
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepLeft) raises LibError -> _StepOutcome:
    var sel = run.goal
    if run.form != 2 or run.label != "∨":
        return _NO_MATCH
    _p_choose(run.staged, sel, False, 0)
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepRight) raises LibError -> _StepOutcome:
    var sel = run.goal
    if run.form != 2 or run.label != "∨":
        return _NO_MATCH
    _p_choose(run.staged, sel, False, 1)
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepWitness) raises LibError -> _StepOutcome:
    var sel = run.goal
    if run.form != 7:
        return _NO_MATCH
    if not _p_witness_checked(run.staged, sel, False, form.value, True):
        return _NO_MATCH
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepNamedWitness) raises LibError -> _StepOutcome:
    var sel = run.goal
    if run.form != 7:
        return _NO_MATCH
    var value: Expr
    try:
        value = _p_variable(run.staged, sel, False, form.name)
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
        return _NO_MATCH
    if not _p_witness_checked(run.staged, sel, False, value, True):
        return _NO_MATCH
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepCases) raises LibError -> _StepOutcome:
    var sel = run.goal
    var found = _source(run, form.source)
    if not found:
        return _NO_MATCH
    var branches = _p_cases(run.staged, sel, False, _theorem(found.value()), form.left_name, form.right_name)
    var goals = branches[0].copy()
    run.remaining.append(goals[0])
    run.remaining.append(goals[1])
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepObtain) raises LibError -> _StepOutcome:
    var sel = run.goal
    var found = _source(run, form.source)
    if not found:
        return _NO_MATCH
    _ = _p_obtain(run.staged, sel, False, _theorem(found.value()), form.name.copy(), form.property.copy(),
                  form.fresh)
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepHave) raises LibError -> _StepOutcome:
    var sel = run.goal
    var claim = _p_have(run.staged, sel, False, form.name, form.value)
    run.remaining.append(claim[0])
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepDefine) raises LibError -> _StepOutcome:
    var sel = run.goal
    _ = _p_define(run.staged, sel, False, form.name, form.value)
    run.remaining.append(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepExact) raises LibError -> _StepOutcome:
    var found = _source(run, form.source)
    if not found:
        return _NO_MATCH
    return _match(found.value(), _exact_step[origin_of(run)], _exact_fact[origin_of(run)], context=Pointer(to=run))


def _execute(mut run: _DagRun, form: _StepApply) raises LibError -> _StepOutcome:
    return _step_apply(run, form)


def _execute(mut run: _DagRun, form: _StepRfl) raises LibError -> _StepOutcome:
    var sel = run.goal
    if run.form != 2 or run.label != "=":
        return _NO_MATCH
    # Convertibility first: sides that do not convert are no match; any failure of the step raises.
    var lhs = _p_lhs(run.staged, sel, False).expression()
    var rhs = _p_rhs(run.staged, sel, False).expression()
    if not _dag_convertible(run.staged[]._session(), lhs, rhs):
        return _NO_MATCH
    _p_rfl(run.staged, sel, False)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepAssumption) raises LibError -> _StepOutcome:
    var sel = run.goal
    try:
        _p_assumption(run.staged, sel, False)
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
        return _NO_MATCH
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepRw) raises LibError -> _StepOutcome:
    return _step_rw(run, form)


def _execute(mut run: _DagRun, form: _StepChange) raises LibError -> _StepOutcome:
    return _step_change(run, form)


def _execute(mut run: _DagRun, form: _StepUnfoldDefinition) raises LibError -> _StepOutcome:
    return _step_unfold(run, form)


def _execute(mut run: _DagRun, form: _StepUnfoldLocal) raises LibError -> _StepOutcome:
    return _step_unfold(run, form)


def _execute(mut run: _DagRun, form: _StepSorry) raises LibError -> _StepOutcome:
    var sel = run.goal
    # Deferred goals remain outstanding, but later steps in this attempt must not select them.
    run.staged[]._defer(sel)
    return _APPLIED


def _execute(mut run: _DagRun, form: _StepSkip) raises LibError -> _StepOutcome:
    run.remaining.append(run.goal)
    return _SKIPPED


def _execute(mut run: _DagRun, form: _StepData) raises LibError -> _StepOutcome:
    var resolved = _data_step(run.staged, run.goal, form.primitive)
    if not resolved:
        return _NO_MATCH
    return _step(run, resolved.value())


def _execute(mut run: _DagRun, form: _StepRefine) raises LibError -> _StepOutcome:
    var sel = run.goal
    var mismatch = False
    var holes = _p_refine_checked(run.staged, sel, False, form.plan, True, mismatch)
    if mismatch:
        return _NO_MATCH
    for goal in holes.goals:
        run._charge()
        run.remaining.append(goal)
    return _APPLIED


def _step_rw(mut run: _DagRun, form: _StepRw) raises LibError -> _StepOutcome:
    var sel = run.goal
    # The evidence is checked in the goal first, so invalid evidence stays an error; a goal that
    # is no equality, or whose left side is not the equation's, is no match.
    var found = _source(run, form.source)
    if not found:
        return _NO_MATCH
    var theorem = _theorem(found.value())
    _match(found.value(), _check_step[origin_of(run)], _check_fact[origin_of(run)], context=Pointer(to=run))
    ref st = run.state[]
    var equation = theorem.row
    if not (st.syntax[equation].form == 2 and st.syntax[equation].label == "="):
        raise LibError(LibErrorKind.SHAPE, "rewrite tactic requires equality evidence")
    if run.form != 2 or run.label != "=":
        return _NO_MATCH
    if st.syntax[st.syntax[run.target].args[0]].node != st.syntax[st.syntax[equation].args[0]].node:
        return _NO_MATCH
    _match(found.value(), _rewrite_step[origin_of(run)], _rewrite_fact[origin_of(run)], context=Pointer(to=run))
    run.remaining.append(sel)
    return _APPLIED


def _step_change(mut run: _DagRun, form: _StepChange) raises LibError -> _StepOutcome:
    # A target that already is the replacement is no logical change, so a repeat stops; one
    # that does not convert is no match. The stored target is checked first: a stale one is KERNEL (G6), never a
    # comparison of a truncated row.
    var target = form.target
    target._check()
    var sel = run.goal
    if run.state[].syntax[target._row].node == run.state[].syntax[run.target].node:
        run.remaining.append(sel)
        return _SKIPPED
    if not _p_change(run.staged, sel, False, target, form.definitions, True):
        return _NO_MATCH
    run.remaining.append(sel)
    return _APPLIED


def _step_unfold(mut run: _DagRun, form: _StepUnfoldLocal) raises LibError -> _StepOutcome:
    # Preserve stale-handle validation before comparing a local definition's head (G6).
    var sel = run.goal
    form.symbol._check()
    ref st = run.state[]
    var head = run.target
    while st.syntax[head].form == 1:
        st.fmt_charge(1)
        head = st.syntax[head].function
    if st.syntax[head].node != st.syntax[form.symbol._row].node:
        return _NO_MATCH
    try:
        _p_unfold(run.staged, sel, False, form.symbol)
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
        return _NO_MATCH
    run.remaining.append(sel)
    return _APPLIED


def _step_unfold(mut run: _DagRun, form: _StepUnfoldDefinition) raises LibError -> _StepOutcome:
    var sel = run.goal
    try:
        _p_unfold(run.staged, sel, False, form.definition)
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
        return _NO_MATCH
    run.remaining.append(sel)
    return _APPLIED


def _step_apply(mut run: _DagRun, form: _StepApply) raises LibError -> _StepOutcome:
    # The application is validated first, so invalid inputs stay errors; a no-match is
    # recoverable only when the checked elimination (or its replay) certifies a target mismatch.
    var found = _source(run, form.source)
    if not found:
        return _NO_MATCH
    if form.source.isa[_NamedEvidence]():
        run._charge(UInt64(len(form.type_args)) + UInt64(len(form.terms)) + UInt64(len(form.using)))
    var theorem = _theorem(found.value())
    _validate_application(run.staged, run.goal, theorem, form)
    var sel = run.goal
    var mismatch = False
    try:
        var children = _p_apply_checked(run.staged, sel, False, mismatch, theorem, form.type_args, form.terms,
                                        form.using)
        for index in range(len(children)):
            run._charge()
            run.remaining.append(children[index])
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
        if not mismatch and not _application_mismatch(run.staged, run.goal, theorem, form):
            raise error^
        return _NO_MATCH
    return _APPLIED


def _validate_application(proof: ArcPointer[_DagProofState], goal: Int, theorem: _Theorem,
                          form: _StepApply) raises LibError:
    # The theorem's visibility (a generic one's scheme without an instance),
    # the arguments' liveness and scope, and the supplied evidence, before any target comparison.
    var state = proof[].session.copy()
    var frame = proof[].goals[goal].frame
    theorem.validate_evidence(proof, goal, frame)
    for type_arg in form.type_args:
        proof[]._charge()
        _own(state, type_arg)
        proof[]._rigid_scope(state[].types[type_arg._row].node)
    for term in form.terms:
        proof[]._charge()
        _own(state, term)
        proof[]._rigid_scope(state[].syntax[term._row].node)
        _in_scope(state, frame, term)
        proof[]._visible(frame, term)
    for fact in form.using:
        proof[]._charge()
        _ = proof[]._evidence(goal, fact)


def _application_mismatch(proof: ArcPointer[_DagProofState], goal: Int, theorem: _Theorem,
                          form: _StepApply) raises LibError -> Bool:
    # When inference failed, only a fully determined instance independent of
    # the supplied premises can establish a pure target mismatch; replay the same checked elimination on a staged
    # copy, never classifying by diagnostic strings or NO_MATCH alone.
    var mismatch = False
    try:
        var inference = _DagInference(proof, goal, theorem)
        inference.explicit_types(form.type_args)
        inference.arguments(form.terms, List[Step]())
        var types = inference.types()
        var terms = inference.terms()
        var staged = _copy_proof(proof)
        var sel = goal
        _ = _p_apply_checked(staged, sel, False, mismatch, theorem, types, terms, form.using)
    except error:
        if _exhausted(error):
            raise error^
        return mismatch
    return False


# Each operand carries exactly one resolution state. A numeral acquires its
# type only from its expression partner; rational data remains unsupported.
# Preserve the resolver's established native LibError boundary (LG6), with
# ordinary no-match carried by _OperandMissing. A second Result channel would
# require adapters around the raising session operations and fold. The
# resolution-order tests pin diagnostics, pruning work and atomic rollback.
@fieldwise_init
struct _OperandExpr(Movable):
    var value: Expr


@fieldwise_init
struct _OperandInteger(Movable):
    var value: Int


@fieldwise_init
struct _OperandMissing(Movable):
    pass


struct _DataValueForm(Data):
    comptime Layer[R: Value] = Cases[_OperandExpr, _OperandInteger, _OperandMissing]


comptime _DataValue = Choice[_DataValueForm]


@fieldwise_init
struct _Resolving(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _ResolutionStopped(ImplicitlyCopyable):
    pass


struct _ResolutionPhaseForm(Data):
    comptime Layer[R: Value] = Cases[_Resolving, _ResolutionStopped]


comptime _ResolutionPhase = Choice[_ResolutionPhaseForm]


def _resolving(value: _Resolving) -> Bool:
    return True


def _resolution_stopped(value: _ResolutionStopped) -> Bool:
    return False


def _is_resolving(phase: _ResolutionPhase) -> Bool:
    return _match(phase, _resolving, _resolution_stopped)


def _require_expression[o: ImmOrigin](value: _OperandExpr, message: StringSlice[o]) raises LibError -> Optional[Expr]:
    return value.value


def _require_integer[o: ImmOrigin](value: _OperandInteger, message: StringSlice[o]) raises LibError -> Optional[Expr]:
    raise LibError(LibErrorKind.SHAPE, String(message))


def _require_missing[o: ImmOrigin](value: _OperandMissing, message: StringSlice[o]) raises LibError -> Optional[Expr]:
    return None


def _data_require_expr(value: _DataValue, message: StringSlice) raises LibError -> Optional[Expr]:
    # Borrow the diagnostic's bytes; only a rejected numeral materializes it.
    return _match(value, _require_expression[message.origin], _require_integer[message.origin],
                  _require_missing[message.origin], context=message)


def _numeric_expression(value: _OperandExpr, partner: Expr) raises LibError -> Optional[Expr]:
    return value.value


def _numeric_integer(value: _OperandInteger, partner: Expr) raises LibError -> Optional[Expr]:
    return partner._number(value.value)


def _numeric_missing(value: _OperandMissing, partner: Expr) raises LibError -> Optional[Expr]:
    return None


def _data_numeric(value: _DataValue, partner: Expr) raises LibError -> Optional[Expr]:
    return _match(value, _numeric_expression, _numeric_integer, _numeric_missing, context=partner)


def _infix_operands(symbol: String, a: Expr, b: Expr) raises LibError -> Expr:
    if symbol == "=":
        return a == b
    if symbol == "∧":
        return a & b
    if symbol == "∨":
        return a | b
    if symbol == "→":
        return implies(a, b)
    if symbol == "↔":
        return dag_iff(a, b)
    if symbol == "+":
        return a + b
    if symbol == "*":
        return a * b
    if symbol == "-":
        return a - b
    raise LibError(LibErrorKind.SHAPE, "a data program uses an unknown infix symbol")


def _infix_expression(value: _OperandExpr, other: _DataValue) raises LibError -> Optional[Expr]:
    # This operand supplies the partner's type without materializing it yet.
    return value.value


def _infix_integer(value: _OperandInteger, other: _DataValue) raises LibError -> Optional[Expr]:
    return _data_require_expr(other, "a numeral in a data program needs an operand of known type")


def _infix_missing(value: _OperandMissing, other: _DataValue) raises LibError -> Optional[Expr]:
    return None


def _data_infix(symbol: String, left: _DataValue, right: _DataValue) raises LibError -> _DataValue:
    var partner = _match(left, _infix_expression, _infix_integer, _infix_missing, context=right)
    if not partner:
        return _DataValue(_OperandMissing())
    var a = _data_numeric(left, partner.value())
    if not a:
        return _DataValue(_OperandMissing())
    var b = _data_numeric(right, partner.value())
    if not b:
        return _DataValue(_OperandMissing())
    return _DataValue(_OperandExpr(_infix_operands(symbol, a.value(), b.value())))


def _param_named(proof: ArcPointer[_DagProofState], name: String) raises LibError -> Optional[TypeExpr]:
    # The proof's type parameter that displays this name, if any.
    var found = Optional[TypeExpr]()
    for param in proof[].params:
        proof[]._charge()
        if format_type(proof[].session[], param._row) == name:
            found = param
    return found


def _variable_named(proof: ArcPointer[_DagProofState], goal: Int, name: String) raises LibError -> Optional[Expr]:
    var sel = goal
    try:
        return _p_variable(proof, sel, False, name)
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
        return None


struct _DataTypeResolver(FoldHandler, Movable):
    comptime Result = Optional[TypeExpr]
    comptime Error = LibError
    var proof: ArcPointer[_DagProofState]
    var state: ArcPointer[_DagState]
    var d: Session
    var goal: Int
    var phase: _ResolutionPhase

    def __init__(out self, proof: ArcPointer[_DagProofState], goal: Int):
        self.proof = proof.copy()
        self.state = proof[].session.copy()
        self.d = proof[]._session()
        self.goal = goal
        self.phase = _ResolutionPhase(_Resolving())

    @always_inline
    def enter[C: Value](mut self, ref payload: C) raises LibError -> Optional[Optional[TypeExpr]]:
        if not _is_resolving(self.phase):
            return Optional(Optional[TypeExpr](None))
        self.state[].fmt_charge(1)
        return None

    def fold[C: Value](mut self, ref payload: C, children: Span[Optional[TypeExpr], _]) raises LibError -> Optional[TypeExpr]:
        if not _is_resolving(self.phase):
            return None
        comptime if C == _TypeProp:
            return Optional(self.d.prop_type())
        elif C == _TypeArrow:
            self.state[].fmt_charge(1)
            return Optional(dag_arrow(children[0].value(), children[1].value()))
        else:
            ref name = rebind[_TypeName](payload).name
            self.state[].fmt_charge(UInt64(name.byte_length()) + 1)
            var param = _param_named(self.proof, name)
            if param:
                return param
            var variable = False
            var sel = self.goal
            try:
                _ = _p_variable(self.proof, sel, False, name)
                variable = True
            except error:
                if error.kind == LibErrorKind.SHAPE:
                    variable = True
                elif error.kind != LibErrorKind.NO_MATCH:
                    raise error^
            if variable:
                raise LibError(LibErrorKind.SHAPE, "a data program uses a variable's name as a type")
            if not self.proof[]._declared(name):
                self.phase = _ResolutionPhase(_ResolutionStopped())
                return None
            try:
                return Optional(self.d.import_type(name))
            except error:
                if error.kind != LibErrorKind.NO_MATCH:
                    raise error^
            # A name the session declares as something else (a constant) is refused; an absent one does not match.
            var other = True
            try:
                _ = self.d.import_symbol(name)
            except error:
                if error.kind == LibErrorKind.NO_MATCH:
                    other = False
                elif error.kind != LibErrorKind.UNSUPPORTED:
                    raise error^
            if other:
                raise LibError(LibErrorKind.SHAPE, "a type name in a data program names something else")
            self.phase = _ResolutionPhase(_ResolutionStopped())
            return None


def _data_type(proof: ArcPointer[_DagProofState], goal: Int, data: TypeData) raises LibError -> Optional[TypeExpr]:
    # Resolve a type description in the goal's proof; None for an absent name.
    var resolver = _DataTypeResolver(proof, goal)
    return bottom_up_fold_mut(data._node.deref(), resolver)


def _declared(d: Session, name: String) raises LibError -> Bool:
    # Whether the session declares something under the name: a constant, a type or a fact.
    try:
        _ = d.import_symbol(name)
        return True
    except error:
        if error.kind == LibErrorKind.UNSUPPORTED:
            return True
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
    try:
        _ = d.import_type(name)
        return True
    except error:
        if error.kind == LibErrorKind.KERNEL:
            return True
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
    try:
        _ = d.fact(name)
        return True
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
    return False


struct _DataExprResolver(FoldHandler, Movable):
    comptime Result = _DataValue
    comptime Error = LibError
    var proof: ArcPointer[_DagProofState]
    var state: ArcPointer[_DagState]
    var d: Session
    var goal: Int
    var scope: List[Tuple[String, Expr]]
    var binder_frame: Frame
    var phase: _ResolutionPhase

    def __init__(out self, proof: ArcPointer[_DagProofState], goal: Int):
        self.proof = proof.copy()
        self.state = proof[].session.copy()
        self.d = proof[]._session()
        self.goal = goal
        self.scope = List[Tuple[String, Expr]]()
        self.binder_frame = proof[].goals[goal].frame
        self.phase = _ResolutionPhase(_Resolving())

    def _stop(mut self) -> _DataValue:
        # Keep traversal pruning explicit: a missing name suppresses later
        # siblings before their charges or diagnostics (G1, G9, LG6).
        self.phase = _ResolutionPhase(_ResolutionStopped())
        return _DataValue(_OperandMissing())

    def enter[C: Value](mut self, ref payload: C) raises LibError -> Optional[_DataValue]:
        if not _is_resolving(self.phase):
            return Optional(_DataValue(_OperandMissing()))
        self.state[].fmt_charge(1)
        comptime if C == _ExprBinder:
            ref b = rebind[_ExprBinder](payload)
            var kind = _data_type(self.proof, self.goal, TypeData(shared=b.type))
            if not kind:
                return Optional(self._stop())
            self.state[].fmt_charge(UInt64(b.variable.byte_length()) + 1)
            if b.variable.byte_length() == 0:
                raise LibError(LibErrorKind.SHAPE, "a bound variable in a data program has a name")
            self.proof[]._rigid_scope(self.state[].types[kind.value()._row].node)
            var fixed = _fix_variable(
                self.d, self.binder_frame, b.variable, self.state[].types[kind.value()._row].node
            )
            self.binder_frame = fixed[0]
            self.scope.append((b.variable.copy(), fixed[1]))
        return None

    def fold[C: Value](mut self, ref payload: C, children: Span[_DataValue, _]) raises LibError -> _DataValue:
        if not _is_resolving(self.phase):
            comptime if C == _ExprBinder:
                _ = self.scope.pop()
            return _DataValue(_OperandMissing())
        comptime if C == _ExprName:
            ref name = rebind[_ExprName](payload).name
            self.state[].fmt_charge(UInt64(name.byte_length()) + 1)
            var bound = -1
            for i in range(len(self.scope)):
                self.state[].fmt_charge(1)
                if self.scope[i][0] == name:
                    bound = i
            if bound >= 0:
                return _DataValue(_OperandExpr(self.scope[bound][1]))
            if _param_named(self.proof, name):
                raise LibError(LibErrorKind.SHAPE, "a data program uses a type parameter's name as an expression")
            var local = _variable_named(self.proof, self.goal, name)
            if local:
                return _DataValue(_OperandExpr(local.value()))
            if not self.proof[]._declared(name):
                return self._stop()
            try:
                return _DataValue(_OperandExpr(self.d.import_symbol(name)))
            except error:
                if error.kind == LibErrorKind.UNSUPPORTED:
                    raise LibError(LibErrorKind.UNSUPPORTED,
                                   "generic constants in data programs are not supported yet")
                if error.kind != LibErrorKind.NO_MATCH:
                    raise error^
            # A name the session declares as something else (a type) is refused; an absent one does not match.
            var other = True
            try:
                _ = self.d.import_type(name)
            except error:
                if error.kind != LibErrorKind.NO_MATCH and error.kind != LibErrorKind.KERNEL:
                    raise error^
                other = error.kind == LibErrorKind.KERNEL
            if other:
                raise LibError(LibErrorKind.SHAPE, "a name in a data program names something other than a constant")
            return self._stop()
        elif C == _ExprInt:
            return _DataValue(_OperandInteger(rebind[_ExprInt](payload).value))
        elif C == _ExprRational:
            raise LibError(LibErrorKind.UNSUPPORTED, "rational numerals in data programs are not supported yet")
        elif C == _ExprApp:
            self.state[].fmt_charge(1)
            var args = List[Expr](capacity=len(children) - 1)
            for i in range(1, len(children)):
                var value = _data_require_expr(children[i], "a numeral in a data program needs an operand of known type")
                if not value:
                    return self._stop()
                args.append(value.value())
            var function = _data_require_expr(children[0], "a numeral is not a function")
            if not function:
                return self._stop()
            self.state[].fmt_charge(UInt64(len(args)) + 1)
            return _DataValue(_OperandExpr(function.value().apply(args)))
        elif C == _ExprInfix:
            self.state[].fmt_charge(1)
            return _data_infix(rebind[_ExprInfix](payload).symbol, children[0], children[1])
        elif C == _ExprPrefix:
            self.state[].fmt_charge(1)
            var operand = _data_require_expr(children[0], "a numeral in a data program needs an operand of known type")
            if not operand:
                return self._stop()
            ref sym = rebind[_ExprPrefix](payload).symbol
            if sym == "¬":
                return _DataValue(_OperandExpr(~operand.value()))
            if sym == "-":
                return _DataValue(_OperandExpr(-operand.value()))
            raise LibError(LibErrorKind.SHAPE, "a data program uses an unknown prefix symbol")
        elif C == _ExprBinder:
            self.state[].fmt_charge(1)
            ref b = rebind[_ExprBinder](payload)
            var entry = self.scope.pop()
            var body = _data_require_expr(children[0], "a binder's body is not a numeral")
            if not body:
                return self._stop()
            var variable = entry[1]
            self.state[].fmt_charge(UInt64(b.variable.byte_length()))
            if _declared(self.d, b.variable):
                # A bound variable may not reuse a declared name.
                raise LibError(LibErrorKind.SHAPE,
                               "binder name now shadows a global declaration; create a fresh bound_var")
            var bound: Expr
            if b.symbol == "∀":
                bound = forall(variable, body.value())
            elif b.symbol == "∃":
                bound = dag_exists(variable, body.value())
            else:
                bound = dag_lambda(variable, body.value())
            return _DataValue(_OperandExpr(bound))
        else:
            self.state[].fmt_charge(1)
            var base = _data_require_expr(children[0], "a numeral in a data program needs an operand of known type")
            if not base:
                return self._stop()
            var exp = rebind[_ExprPower](payload).exponent
            if exp < 0:
                raise LibError(LibErrorKind.SHAPE, "a power's exponent is not negative")
            return _DataValue(_OperandExpr(base.value() ** exp))


def _data_expr(proof: ArcPointer[_DagProofState], goal: Int, data: ExprData) raises LibError -> Optional[Expr]:
    # Resolve an expression description in the goal's context; None for an absent name. A binder's variable is
    # fixed on the goal's chain, so its name may repeat the session's variables'.
    var resolver = _DataExprResolver(proof, goal)
    var result = bottom_up_fold_mut(data._node.deref(), resolver)
    return _data_require_expr(result, "a numeral in a data program needs an operand of known type")


def _data_source(proof: ArcPointer[_DagProofState], goal: Int, name: String) raises LibError -> Optional[_ResolvedEvidence]:
    # A premise of this name in the goal, else a fact the session has under it; None when neither exists.
    var state = proof[].session.copy()
    if name.byte_length() == 0:
        raise LibError(LibErrorKind.SHAPE, "a data program's evidence name is not empty")
    var sel = goal
    try:
        return _ResolvedEvidence(_GivenStep(_p_fact(proof, sel, False, name)))
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
    state[].fmt_charge(UInt64(name.byte_length()) + 1)
    try:
        return _ResolvedEvidence(_GivenFact(proof[]._session().fact(name)))
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
    return None


@fieldwise_init
struct _DataStepContext[o: ImmOrigin](ImplicitlyCopyable):
    var proof: Pointer[ArcPointer[_DagProofState], Self.o]
    var goal: Int


def _resolve_intro[o: ImmOrigin](payload: _DataIntro, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_introvar[o: ImmOrigin](payload: _DataIntroVar, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_split[o: ImmOrigin](payload: _DataSplit, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_left[o: ImmOrigin](payload: _DataLeft, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_right[o: ImmOrigin](payload: _DataRight, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_witness[o: ImmOrigin](payload: _DataWitness, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_cases[o: ImmOrigin](payload: _DataCases, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_obtain[o: ImmOrigin](payload: _DataObtain, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_have[o: ImmOrigin](payload: _DataHave, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_define[o: ImmOrigin](payload: _DataDefine, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_exact[o: ImmOrigin](payload: _DataExact, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_apply[o: ImmOrigin](payload: _DataApply, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_rfl[o: ImmOrigin](payload: _DataRfl, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_assumption[o: ImmOrigin](payload: _DataAssumption, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_rw[o: ImmOrigin](payload: _DataRw, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_change[o: ImmOrigin](payload: _DataChange, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_unfold[o: ImmOrigin](payload: _DataUnfold, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_sorry[o: ImmOrigin](payload: _DataSorry, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_skip[o: ImmOrigin](payload: _DataSkip, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _resolve_step(context.proof[], context.goal, payload)


def _resolve_simple[o: ImmOrigin](payload: _DataSimple, context: _DataStepContext[o]) raises LibError -> Optional[_DagForm]:
    return _match(payload.value,
        _resolve_split[o],
        _resolve_left[o],
        _resolve_right[o],
        _resolve_rfl[o],
        _resolve_assumption[o],
        _resolve_sorry[o],
        _resolve_skip[o],
        context=context,
    )


def _data_step(proof: ArcPointer[_DagProofState], goal: Int,
               primitive: ArcPointer[_DataPrimitive]) raises LibError -> Optional[_DagForm]:
    # Names are resolved in each goal at execution; invalid evidence stays an error.
    var context = _DataStepContext(Pointer(to=proof), goal)
    return _match(primitive[],
        _resolve_intro[origin_of(proof)],
        _resolve_introvar[origin_of(proof)],
        _resolve_witness[origin_of(proof)],
        _resolve_cases[origin_of(proof)],
        _resolve_obtain[origin_of(proof)],
        _resolve_have[origin_of(proof)],
        _resolve_define[origin_of(proof)],
        _resolve_exact[origin_of(proof)],
        _resolve_apply[origin_of(proof)],
        _resolve_rw[origin_of(proof)],
        _resolve_change[origin_of(proof)],
        _resolve_unfold[origin_of(proof)],
        _resolve_simple[origin_of(proof)],
        context=context,
    )

def _using_step[o: ImmOrigin](source: _GivenStep, context: _DataStepContext[o]) raises LibError -> Step:
    return source.step


def _using_fact[o: ImmOrigin](source: _GivenFact, context: _DataStepContext[o]) raises LibError -> Step:
    return _fact_evidence(context.proof[], context.goal, source.fact)


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataIntro) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepIntro(p.name.copy(), p.fresh))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataIntroVar) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepIntroVar(p.name.copy(), p.fresh))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataSplit) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepSplit())


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataLeft) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepLeft())


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataRight) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepRight())


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataWitness) raises LibError -> Optional[_DagForm]:
    var value = _data_expr(proof, goal, p.value)
    if not value:
        return None
    return _primitive_form(_StepWitness(value.value()))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataCases) raises LibError -> Optional[_DagForm]:
    var source = _data_source(proof, goal, p.premise)
    if not source:
        return None
    return _primitive_form(_StepCases(_as_source(source.value()), p.left_name.copy(), p.right_name.copy()))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataObtain) raises LibError -> Optional[_DagForm]:
    var source = _data_source(proof, goal, p.premise)
    if not source:
        return None
    return _primitive_form(_StepObtain(_as_source(source.value()), p.name.copy(), p.property.copy(), p.fresh))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataHave) raises LibError -> Optional[_DagForm]:
    var value = _data_expr(proof, goal, p.value)
    if not value:
        return None
    return _primitive_form(_StepHave(p.name.copy(), value.value()))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataDefine) raises LibError -> Optional[_DagForm]:
    var value = _data_expr(proof, goal, p.value)
    if not value:
        return None
    return _primitive_form(_StepDefine(p.name.copy(), value.value()))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataExact) raises LibError -> Optional[_DagForm]:
    var source = _data_source(proof, goal, p.premise)
    if not source:
        return None
    return _primitive_form(_StepExact(_as_source(source.value())))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataApply) raises LibError -> Optional[_DagForm]:
    var theorem = _data_source(proof, goal, p.theorem)
    if not theorem:
        return None
    var type_args = List[TypeExpr]()
    for value in p.type_args:
        var resolved = _data_type(proof, goal, value)
        if not resolved:
            return None
        type_args.append(resolved.value())
    var terms = List[Expr]()
    for value in p.terms:
        var resolved = _data_expr(proof, goal, value)
        if not resolved:
            return None
        terms.append(resolved.value())
    var using = List[Step]()
    for name in p.using:
        var premise = _data_source(proof, goal, name)
        if not premise:
            return None
        var context = _DataStepContext(Pointer(to=proof), goal)
        using.append(_match(premise.value(), _using_step[origin_of(proof)], _using_fact[origin_of(proof)], context=context))
    return _primitive_form(_StepApply(_as_source(theorem.value()), type_args^, terms^, using^))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataRfl) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepRfl())


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataAssumption) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepAssumption())


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataRw) raises LibError -> Optional[_DagForm]:
    var source = _data_source(proof, goal, p.premise)
    if not source:
        return None
    return _primitive_form(_StepRw(_as_source(source.value())))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataChange) raises LibError -> Optional[_DagForm]:
    var target = _data_expr(proof, goal, p.target)
    if not target:
        return None
    var definitions = List[Definition]()
    for name in p.unfold:
        var definition = _data_definition(proof, goal, name)
        if not definition:
            return None
        definitions.append(definition.value())
    return _primitive_form(_StepChange(target.value(), definitions^))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataUnfold) raises LibError -> Optional[_DagForm]:
    # A visible local definition, else a global one.
    var sel = goal
    try:
        var symbol = _p_variable(proof, sel, False, p.definition)
        return _primitive_form(_StepUnfoldLocal(symbol))
    except error:
        if error.kind != LibErrorKind.NO_MATCH:
            raise error^
    var definition = _data_definition(proof, goal, p.definition)
    if not definition:
        return None
    return _primitive_form(_StepUnfoldDefinition(definition.value()))


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataSorry) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepSorry())


def _resolve_step(proof: ArcPointer[_DagProofState], goal: Int, p: _DataSkip) raises LibError -> Optional[_DagForm]:
    return _primitive_form(_StepSkip())


def _data_definition(proof: ArcPointer[_DagProofState], goal: Int,
                     name: String) raises LibError -> Optional[Definition]:
    # A monomorphic definition of this name in the proof's theory, read from its
    # declaration; None when the theory declares nothing under the name.
    var state = proof[].session.copy()
    state[].fmt_charge(UInt64(name.byte_length()) + 1)
    if not proof[]._declared(name):
        return None
    var decl = UInt32(NONE)
    var params = UInt32(0)
    try:
        var view = state[].engine.w[].view()
        var budget = Budget(UInt64.MAX)
        var pooled = view.lookup_bytes(name.as_bytes(), budget)
        if pooled:
            var head = state[].engine.constants.get(Int(pooled.value().index))
            if head:
                var d = view.head(HeadId(UInt32(head.value()))).decl
                if d != NONE and view.decl_kind(DeclId(d)) == DECL_DEFINITION:
                    decl = d
                    params = view.decl_operand(DeclId(d), 4)
    except e:
        raise _kernel_error("reading the session's declarations: ", e)
    if decl == NONE:
        raise LibError(LibErrorKind.SHAPE, "the name is not a definition")
    if params != 0:
        raise LibError(LibErrorKind.UNSUPPORTED, "generic definitions in data programs are not supported yet")
    var symbol = proof[]._session().import_symbol(name)
    _ensure_authored(state, decl, 0)
    var row = state[].tables.fact_rows.get(_fact_key(decl, 0))
    if not row:
        raise LibError(LibErrorKind.UNSUPPORTED, "using a fact with no authored statement")
    var equation = row.value()
    return Definition(state, state[].epoch, decl, symbol._row, equation, state[].syntax[equation].node, 0)


def _fact_evidence(proof: ArcPointer[_DagProofState], goal: Int, fact: Fact) raises LibError -> Step:
    # A declared fact as premise evidence in the goal.
    return proof[]._evidence(goal, fact)


def _install_proof(target: ArcPointer[_DagProofState], source: ArcPointer[_DagProofState]) raises LibError:
    # All fallible work and input-sized copying precede this commit.
    target[]._charge(UInt64(len(source[].goals)) + UInt64(len(source[].entries)) + UInt64(len(source[].definitions)))
    for name in source[].names.keys():
        target[]._charge(UInt64(name.byte_length()) + 1)
    for entry in source[].local_names:
        target[]._charge(UInt64(entry[1].byte_length()) + 1)
    for label in source[].goal_labels:
        target[]._charge(UInt64(label.byte_length()) + 1)
    source[]._charge_bound_copy()
    var bound_names = source[].bound_names.copy()
    var bound_contexts = source[].bound_contexts.copy()
    target[].goals = source[].goals.copy()
    target[].entries = source[].entries.copy()
    target[].names = source[].names.copy()
    target[].bound_names = bound_names^
    target[].bound_contexts = bound_contexts^
    target[].bound_metadata_cost = source[].bound_metadata_cost
    target[].local_names = source[].local_names.copy()
    target[].goal_labels = source[].goal_labels.copy()
    target[].definitions = source[].definitions.copy()


def _dag_attempt(proof: ArcPointer[_DagProofState], mut sel: Int, tactic: Tactic, install: Bool,
                 work: Optional[UInt64]) raises LibError -> TacticReport:
    # Run on a staged copy, report, and install only a changing attempt. Anything not installed
    # (a failure, an exhaustion, no match, no change, a trial) also truncates the session to its marks (G9).
    _same(proof[].session, tactic._session)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "tactics require a declared goal")
    var state = proof[].session.copy()
    var d = proof[]._session()
    var marks = d._marks()
    var before = state[].budget.remaining
    var held = UInt64(0)
    if work and work.value() < before:
        held = before - work.value()
        state[].budget.remaining = work.value()
    var status: TacticStatus
    var changed = False
    var goals = List[List[String]]()
    try:
        proof[]._open(sel)
        var staged = _copy_proof(proof)
        var run = _DagRun(staged^, sel, tactic)
        _interpret(run)
        if not _can_continue(run.status):
            status = TacticStatus.NO_MATCH
        elif run.changes == 0:
            status = TacticStatus.NO_CHANGE
        else:
            var incomplete = False
            for goal in run.staged[].goals:
                state[].fmt_charge(1)
                incomplete = incomplete or goal.outstanding()
            # Read the remaining goals' paths before committing, so that exhaustion here still changes nothing (G9).
            if len(run.active):
                var paths = _goal_paths(run.staged)
                for id in run.active:
                    var found = paths.get(id)
                    if found:
                        state[].fmt_charge(UInt64(len(found.value())))
                        goals.append(found.value().copy())
            if install:
                _install_proof(proof, run.staged)
                if len(run.active):
                    sel = run.active[0]
            status = TacticStatus.PROGRESS if incomplete else TacticStatus.SOLVED
            changed = install
    except error:
        state[].budget.remaining += held
        _rollback(state[], marks)
        if _exhausted(error):
            return TacticReport(TacticStatus.RESOURCE_EXHAUSTED, False, List[List[String]](), before - state[].budget.remaining)
        raise error^
    state[].budget.remaining += held
    if not changed:
        _rollback(state[], marks)
    return TacticReport(status, changed, goals^, before - state[].budget.remaining)


# ---------------------------------------------------------------- forks and checkpoints


struct Checkpoint(ImplicitlyCopyable):
    """An owned logical snapshot of one unfinished declared `_DagProof`, as `Checkpoint`.

    Restoring never refunds work or rolls back the session's rows or declarations. A checkpoint taken inside a
    transaction expires when that transaction closes, and one that a later return of the session (a checkout or a
    discard) went below expires too.
    """

    var _owner: ArcPointer[_DagProofState]
    var _saved: ArcPointer[_DagProofState]
    var _goal: Int
    var _generation: UInt32
    var _counts: ArcPointer[Array[UInt32, TABLES]]

    def __init__(out self, var owner: ArcPointer[_DagProofState], var saved: ArcPointer[_DagProofState], goal: Int,
                 generation: UInt32, counts: Array[UInt32, TABLES]):
        """Internal constructor; obtain a checkpoint through `_DagProof.checkpoint`.

        Args:
            owner: The exact originating proof.
            saved: The copied logical state.
            goal: The originating handle's selected goal.
            generation: The session's epoch when it was taken.
            counts: The session's workspace counts when it was taken.
        """
        self._owner = owner^
        self._saved = saved^
        self._goal = goal
        self._generation = generation
        self._counts = ArcPointer(counts.copy())


def _fork_cost_sum(*parts: UInt64) -> Optional[UInt64]:
    # Fixed-size cost components: preserve overflow separately from an exactly representable UInt64.MAX.
    var total = UInt64(0)
    for part in parts:
        if part > UInt64.MAX - total:
            return None
        total += part
    return Optional(total)


def _proof_fork_cost(proof: ArcPointer[_DagProofState]) -> Optional[UInt64]:
    # What copying the draft into a fork charges: one unit per entry of its tables, plus one, and its
    # maintained syntax metadata share. None means the sum exceeds capacity.
    ref p = proof[]
    return _fork_cost_sum(UInt64(len(p.goals)), UInt64(len(p.entries)), UInt64(len(p.header)), UInt64(len(p.names)),
                          UInt64(len(p.local_names)), UInt64(len(p.goal_labels)), UInt64(len(p.params)),
                          UInt64(len(p.param_sorts)), UInt64(len(p.definitions)), 1, p._bound_copy_cost())


def _dag_fork_cost(proof: ArcPointer[_DagProofState], premise: Optional[Step] = None) -> UInt64:
    # The session's tables and the draft's, and one unit per handle the fork's check
    # for stale handles reads (the draft's and the handle's premise).
    var handles = UInt64(0)
    try:
        handles = _draft_handles(proof, premise, False)
    except:
        pass  # counting alone neither charges nor refuses
    var draft = _proof_fork_cost(proof)
    if not draft:
        return UInt64.MAX
    var total = _fork_cost_sum(handles, _fork_copy_cost(proof[].session[]), draft.value())
    return total.value() if total else UInt64.MAX


def _live_handle(e: Expr) -> Bool:
    try:
        e._check()
        return True
    except:
        return False


def _fork_expr(e: Expr, f: ArcPointer[_DagState]) -> Expr:
    # A handle of the parent in its fork: the same row (a fork's workspace keeps its parent's rows and ids), at the
    # fork's generation. A stale handle stays its parent's: stale there and foreign here, never another row (G6).
    if not _live_handle(e):
        return e
    return Expr(f, f[].epoch, e._row)


def _fork_expr(e: Optional[Expr], f: ArcPointer[_DagState]) -> Optional[Expr]:
    if e:
        return Optional(_fork_expr(e.value(), f))
    return None


def _fork_type(t: TypeExpr, f: ArcPointer[_DagState]) -> TypeExpr:
    try:
        t._check()
    except:
        return t
    return TypeExpr(f, f[].epoch, t._row)


def _fork_frame(frame: Frame, f: ArcPointer[_DagState]) -> Frame:
    try:
        frame._check()
    except:
        return frame
    return Frame(f, f[].epoch, frame._context, frame._kind, frame._row, frame._local, frame._parent_local,
                    frame._name)


def _fork_frame(frame: Optional[Frame], f: ArcPointer[_DagState]) -> Optional[Frame]:
    if frame:
        return Optional(_fork_frame(frame.value(), f))
    return None


def _fork_step(step: Step, f: ArcPointer[_DagState]) -> Step:
    try:
        step._check()
    except:
        return step
    return Step(f, f[].epoch, step._proof, step._row, step._hyps[].copy(), step._local, step._name)


def _fork_step(step: Optional[Step], f: ArcPointer[_DagState]) -> Optional[Step]:
    if step:
        return Optional(_fork_step(step.value(), f))
    return None


def _fork_argument[o: ImmOrigin](step: _ApplyArgument, state: Pointer[ArcPointer[_DagState], o]) -> _DagApplyStep:
    return _DagApplyStep(_ApplyArgument(_fork_expr(step.term, state[])))


def _fork_evidence[o: ImmOrigin](step: _ApplyEvidence, state: Pointer[ArcPointer[_DagState], o]) -> _DagApplyStep:
    return _DagApplyStep(_ApplyEvidence(_fork_step(step.evidence, state[])))


def _fork_pending_goal[o: ImmOrigin](step: _ApplyGoal, state: Pointer[ArcPointer[_DagState], o]) -> _DagApplyStep:
    return _DagApplyStep(step)


def _fork_unfold[o: ImmOrigin](step: _ApplyUnfold, state: Pointer[ArcPointer[_DagState], o]) -> _DagApplyStep:
    return _DagApplyStep(_ApplyUnfold(_fork_expr(step.term, state[]), _fork_expr(step.unfold, state[])))


def _fork_application(step: _DagApplyStep, state: ArcPointer[_DagState]) -> _DagApplyStep:
    return _match(step, _fork_argument[origin_of(state)], _fork_evidence[origin_of(state)],
                  _fork_pending_goal[origin_of(state)], _fork_unfold[origin_of(state)], context=Pointer(to=state))


def _fork_goal(goal: _DagGoalState, f: ArcPointer[_DagState]) -> _DagGoalState:
    # Every form of a goal, with its handles translated; indices of goals and records are kept.
    var result = goal.copy()
    result.frame = _fork_frame(goal.frame, f)
    result.original = _fork_expr(goal.original, f)
    result.current = _fork_expr(goal.current, f)
    result.solution = _fork_step(goal.solution, f)
    result.transport = _fork_step(goal.transport, f)
    if goal.rule:
        ref r = goal.rule.value()
        var rule = r.copy()
        rule.frame = _fork_frame(r.frame, f)
        rule.frame2 = _fork_frame(r.frame2, f)
        rule.step = _fork_step(r.step, f)
        rule.variable = _fork_expr(r.variable, f)
        rule.body = _fork_expr(r.body, f)
        rule.witness = _fork_expr(r.witness, f)
        rule.steps = List[_DagApplyStep](capacity=len(r.steps))
        for s in r.steps:
            rule.steps.append(_fork_application(s, f))
        result.rule = rule^
    return result^


def _fork_draft(proof: ArcPointer[_DagProofState], f: ArcPointer[_DagState]) -> ArcPointer[_DagProofState]:
    # The same draft in a fork of its session, every handle translated and every index
    # (goals, records, syntax rows) kept, so that goal paths and revision tokens of the parent name the same goals
    # here. The declaration name index starts empty: the fork's truncation log is its own.
    ref p = proof[]
    var result = ArcPointer(_DagProofState(f, _fork_frame(p.root, f), None, p.name, p.forward, p.identity))
    result[].goals = List[_DagGoalState](capacity=len(p.goals))
    for goal in p.goals:
        result[].goals.append(_fork_goal(goal, f))
    result[].entries = List[_DagEntry](capacity=len(p.entries))
    for e in p.entries:
        result[].entries.append(_DagEntry(e.parent, _fork_frame(e.frame, f), e.fixed, _fork_expr(e.expr, f),
                                          e.name, _fork_step(e.hyp, f), e.text))
    result[].finished = p.finished
    result[].header_open = p.header_open
    result[].header = p.header.copy()
    result[].names = p.names.copy()
    result[].bound_names = p.bound_names.copy()
    for item in p.bound_contexts.items():
        result[].bound_contexts[item.key] = _fork_frame(item.value, f)
    result[].bound_metadata_cost = p.bound_metadata_cost
    result[].local_names = p.local_names.copy()
    result[].goal_labels = p.goal_labels.copy()
    for t in p.params:
        result[].params.append(_fork_type(t, f))
    result[].param_sorts = p.param_sorts.copy()
    for item in p.definitions.items():
        result[].definitions[item.key] = _fork_step(item.value, f)
    result[].scope = p.scope
    return result^


def _scan(mut n: UInt64, cap: UInt64, check: Bool, e: Optional[Expr]) raises LibError:
    # One handle of the draft read: counted, and with `check` refused when stale (G6) or when the reads exceed `cap`
    # (LIMIT). Nothing is charged: the fork charges its whole cost at once only when it proceeds.
    if not e:
        return
    _scan(n, cap, check, e.value())


def _scan(mut n: UInt64, cap: UInt64, check: Bool, e: Expr) raises LibError:
    _read(n, cap, check)
    if check and not _live_handle(e):
        raise _draft_stale_error()


def _scan(mut n: UInt64, cap: UInt64, check: Bool, t: TypeExpr) raises LibError:
    _read(n, cap, check)
    if check:
        try:
            t._check()
        except:
            raise _draft_stale_error()


def _scan(mut n: UInt64, cap: UInt64, check: Bool, frame: Optional[Frame]) raises LibError:
    if not frame:
        return
    _read(n, cap, check)
    if check:
        try:
            frame.value()._check()
        except:
            raise _draft_stale_error()


def _scan(mut n: UInt64, cap: UInt64, check: Bool, step: Optional[Step]) raises LibError:
    if not step:
        return
    _scan(n, cap, check, step.value())


def _scan(mut n: UInt64, cap: UInt64, check: Bool, step: Step) raises LibError:
    _read(n, cap, check)
    if check:
        try:
            step._check()
        except:
            raise _draft_stale_error()


def _read(mut n: UInt64, cap: UInt64, check: Bool) raises LibError:
    # One more handle read; a check that would read more than its cap (the session's allowance) refuses LIMIT.
    n += 1
    if check and n > cap:
        raise LibError(LibErrorKind.LIMIT, String("budget exhausted: needs more than ", cap, ", has ", cap))


def _draft_stale_error() -> LibError:
    return LibError(LibErrorKind.KERNEL,
                    "stale handle (G6): the draft holds a handle whose row was truncated or is not verified")


@fieldwise_init
struct _ApplicationScan(ImplicitlyCopyable):
    var count: UInt64
    var cap: UInt64
    var check: Bool


def _scan_argument(step: _ApplyArgument, context: _ApplicationScan) raises LibError -> UInt64:
    var count = context.count
    _scan(count, context.cap, context.check, step.term)
    return count


def _scan_evidence(step: _ApplyEvidence, context: _ApplicationScan) raises LibError -> UInt64:
    var count = context.count
    _scan(count, context.cap, context.check, step.evidence)
    return count


def _scan_pending_goal(step: _ApplyGoal, context: _ApplicationScan) raises LibError -> UInt64:
    return context.count


def _scan_unfold(step: _ApplyUnfold, context: _ApplicationScan) raises LibError -> UInt64:
    var count = context.count
    # Preserve per-handle budget/staleness precedence: expanded target before negation constant (G6/G9).
    _scan(count, context.cap, context.check, step.term)
    _scan(count, context.cap, context.check, step.unfold)
    return count


def _draft_handles(proof: ArcPointer[_DagProofState], premise: Optional[Step], check: Bool,
                   cap: UInt64 = UInt64.MAX) raises LibError -> UInt64:
    # The handles the draft (and the handle's premise) holds, every one `_fork_draft` translates: a fork would keep a
    # stale one pointing at the parent, and a fork's draft holds no handle of its parent. With `check`, the first
    # stale one refuses KERNEL and reading more than `cap` handles refuses LIMIT; without, they are only counted.
    # Nothing is charged: `fork_cost` counts these reads, and the fork pays them with its copies.
    ref p = proof[]
    var n = UInt64(0)
    _scan(n, cap, check, Optional(p.root))
    _scan(n, cap, check, premise)
    for goal in p.goals:
        _scan(n, cap, check, Optional(goal.frame))
        _scan(n, cap, check, goal.original)
        _scan(n, cap, check, goal.current)
        _scan(n, cap, check, goal.solution)
        _scan(n, cap, check, goal.transport)
        if goal.rule:
            ref r = goal.rule.value()
            _scan(n, cap, check, r.frame)
            _scan(n, cap, check, r.frame2)
            _scan(n, cap, check, r.step)
            _scan(n, cap, check, r.variable)
            _scan(n, cap, check, r.body)
            _scan(n, cap, check, r.witness)
            for step in r.steps:
                n = _match(step, _scan_argument, _scan_evidence, _scan_pending_goal, _scan_unfold,
                           context=_ApplicationScan(n, cap, check))
    for e in p.entries:
        _scan(n, cap, check, Optional(e.frame))
        _scan(n, cap, check, Optional(e.expr))
        _scan(n, cap, check, e.hyp)
    for t in p.params:
        _scan(n, cap, check, t)
    for item in p.definitions.items():
        _scan(n, cap, check, Optional(item.value))
    for frame in p.bound_contexts.values():
        _scan(n, cap, check, Optional(frame))
    return n


def _dag_fork(proof: ArcPointer[_DagProofState], work: UInt64, stop: Optional[StopSignal],
              premise: Optional[Step] = None) raises LibError -> ArcPointer[_DagProofState]:
    # The refusals before any change, then the session's and the draft's copies charged at
    # once, then the session forked and the draft copied into it. The check for stale handles reads at most the
    # remaining allowance's number of handles and charges nothing; the fork's charge, `fork_cost`, includes one unit
    # per handle it read. A refusal charges nothing (as `Session.fork` refuses LIMIT before any change): a session
    # fork refused after its check has charged its tables' copy first (the check makes that charge succeed), which is
    # refunded here with the draft's share and the reads (G9). The rows earlier operations made, which its settling
    # pays for, stay paid: that is their work, not the fork's.
    var st = proof[].session.copy()
    _alive(st[])
    if len(st[].scopes) > 0:
        raise LibError(LibErrorKind.SHAPE, "close or discard the session's transactions before forking")
    var handles = _draft_handles(proof, premise, True, st[].budget.remaining)
    var draft = _proof_fork_cost(proof)
    if not draft:
        raise LibError(LibErrorKind.LIMIT, "fork copy capacity exhausted")
    var counted = _fork_cost_sum(draft.value(), handles)
    if not counted:
        raise LibError(LibErrorKind.LIMIT, "fork copy capacity exhausted")
    var extra = counted.value()
    var total = _fork_cost_sum(_fork_copy_cost(st[]), extra)
    if not total:
        raise LibError(LibErrorKind.LIMIT, "fork copy capacity exhausted")
    var cost = total.value()
    if cost > st[].budget.remaining:
        raise LibError(LibErrorKind.LIMIT, String("budget exhausted: needs ", cost, ", has ", st[].budget.remaining))
    st[].budget.remaining -= extra
    var forked: Session
    try:
        forked = proof[]._session().fork(work)
    except e:
        st[].budget.remaining += cost
        raise e^
    forked._state[].stop = stop
    return _fork_draft(proof, forked._state)


def _dag_checkpoint(proof: ArcPointer[_DagProofState], goal: Int) raises LibError -> Checkpoint:
    # A staged copy of the draft and the session's place, to tell a later restore whether
    # the copy's rows are still there. A refusal (LIMIT) charges nothing.
    ref p = proof[]
    if p.forward or p.header_open or p.finished:
        raise LibError(LibErrorKind.SHAPE, "checkpoints require an unfinished declared proof")
    ref st = p.session[]
    _alive(st)
    var saved = _copy_proof(proof)
    var mark = st.ws[][].mark()
    return Checkpoint(proof.copy(), saved^, goal, st.epoch, mark.counts)


def _checkpoint_live(mut st: _DagState, checkpoint: Checkpoint) raises LibError:
    # Refused once a transaction it was taken in has closed, or once a later return of the session
    # went below it (G6, as a snapshot). One unit charged per record read.
    for i in range(len(st.closed)):
        st.fmt_charge(1)
        if checkpoint._generation >= st.closed[i][0] and checkpoint._generation < st.closed[i][1]:
            raise LibError(LibErrorKind.SHAPE,
                           "expression belongs to a closed transaction; use its retained replacement")
    for i in range(len(st.truncations)):
        st.fmt_charge(1)
        if st.truncations[i][0] > checkpoint._generation:
            for table in range(TABLES):
                if st.truncations[i][1][table] < checkpoint._counts[][table]:
                    raise LibError(LibErrorKind.KERNEL, "stale checkpoint (G6): a later return went below it")


def _dag_restore(proof: ArcPointer[_DagProofState], mut sel: Int, checkpoint: Checkpoint) raises LibError:
    # The checkpoint's draft installed with every goal's revision advanced, the later goals
    # kept as discarded so that their identities are never reused. All fallible work precedes the install, and a
    # refusal charges nothing (G9).
    _same(proof[].session, checkpoint._owner[].session)
    _alive(proof[].session[])
    if proof[].identity != checkpoint._owner[].identity or proof[].finished:
        raise LibError(LibErrorKind.SHAPE, "checkpoint belongs to another or finished proof")
    var before = proof[].session[].budget.remaining
    try:
        _checkpoint_live(proof[].session[], checkpoint)
        var staged = _copy_proof(checkpoint._saved)
        for i in range(len(proof[].goals)):
            proof[]._charge()
            var revision = proof[].goals[i].revision
            if revision == UInt64.MAX:
                raise LibError(LibErrorKind.LIMIT, "goal revision capacity exhausted")
            if i < len(staged[].goals):
                staged[].goals[i].revision = revision + 1
            else:
                ref goal = proof[].goals[i]
                var discarded = _DagGoalState(goal.frame, goal.entry, goal.original)
                discarded.status = _GOAL_DISCARDED
                discarded.revision = revision + 1
                staged[].goals.append(discarded^)
        _install_proof(proof, staged)
    except e:
        proof[].session[].budget.remaining = before
        raise e^
    sel = checkpoint._goal
