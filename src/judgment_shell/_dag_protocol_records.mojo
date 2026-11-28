"""Engine protocol messages and proposed transform results over the bank session.

`Capability`, `EngineDescriptor`, `GoalRequest`, `EvidenceCandidate`, `ConversionCandidate`, `EngineEvent`,
`EngineDelta` and `TransformResult` (exported) are records over a `Session`, its frames, expressions and steps. A
context is a frame, a checked term an expression and a checked judgment a step. Ownership is the handles' session
(`WRONG_KERNEL`); every handle is valid while its row is (G6). `ExternalClaim` is a metadata record (the session keeps
registered claims on assume frames, not as a record), untrusted and never evidence.
"""
from .errors import _charge as _charge_work

from std.memory import ArcPointer
from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_state import _DagState
from ._ws_rows import _same
from ._ws_handles import Expr, Frame, Step
from .ws_session import Session
from .ws_session import Session
from ._dag_guards import Guard
from ._dag_recipes import Recipe


comptime _charge = _charge_work["engine protocol work: ", True]


@fieldwise_init
struct Capability(Equatable, ImplicitlyCopyable):
    """Name an engine capability, as `Capability`."""

    var code: UInt8
    """The stable tag; use named constants when constructing descriptors."""
    comptime PROVE = Capability(1)
    """Produce evidence for a proposition."""
    comptime REWRITE = Capability(2)
    """Propose guarded equality rewrites."""
    comptime NORMALIZE = Capability(3)
    """Propose a normal form with equality evidence."""
    comptime PROPAGATE = Capability(4)
    """Derive consequences of newly available facts."""
    comptime DECIDE = Capability(5)
    """Attempt a decision with explicit evidence or external claims."""

    def __eq__(self, other: Self) -> Bool:
        """Compare capability tags.

        Args:
            other: The tag to compare.

        Returns:
            Whether the tags agree.
        """
        return self.code == other.code


@fieldwise_init
struct EngineDescriptor(Copyable):
    """Identify an engine implementation and its declared capabilities, as `EngineDescriptor`."""

    var name: String
    """The engine's stable dispatch name."""
    var version: String
    """The implementation version used in provenance and caches."""
    var capabilities: List[Capability]
    """The supported operations, with no duplicate entries."""


@fieldwise_init
struct GoalRequest(ImplicitlyCopyable):
    """Request evidence for a scoped proposition with a finite work allowance, as `GoalRequest`."""

    var frame: Frame
    """The frame in which evidence is requested."""
    var proposition: Expr
    """The proposed goal; the harness checks its scope and Prop type."""
    var budget: UInt64
    """Maximum shared work to spend on this goal event."""


@fieldwise_init
struct EvidenceCandidate(Copyable):
    """Propose a recipe whose advertised frame and proposition need checking, as `EvidenceCandidate`."""

    var frame: Frame
    """The advertised result frame."""
    var proposition: Expr
    """The advertised conclusion, verified by recipe execution."""
    var recipe: Recipe
    """The untrusted proof-building recipe."""


@fieldwise_init
struct ConversionCandidate(Movable):
    """Propose a guarded equality recipe for an explicit input and output, as `ConversionCandidate`."""

    var frame: Frame
    """The frame where both terms and the guard must be usable."""
    var input: Expr
    """The original term."""
    var output: Expr
    """The proposed result."""
    var guard: Guard
    """The condition under which the equality must hold."""
    var recipe: Recipe
    """A recipe for guard implying input equals output, or bare TOP equality."""


@fieldwise_init
struct ExternalClaim(Copyable):
    """Describe an uncertified external assertion, never a proof of it, as `ExternalClaim`."""

    var proposition: Expr
    """The proposition's syntax; checking syntax does not prove it."""
    var query: String
    """The query sent to the external procedure."""
    var decider: String
    """The procedure's name."""
    var version: String
    """The procedure's version."""


struct EngineEvent(Movable):
    """Carry one tagged input event for a single engine invocation, as `EngineEvent`.

    Events hold session handles. Factories build messages; the harness
    validates their actual scope, liveness, and ownership.
    """

    comptime NEW_GOAL: UInt8 = 1
    """A new scoped proof goal."""
    comptime NEW_FACT: UInt8 = 2
    """A newly checked session step."""
    comptime TRANSFORM: UInt8 = 3
    """A request to transform a term in a frame."""
    comptime RESUME: UInt8 = 4
    """Resume private engine state without a new input."""
    var _kind: UInt8
    var _goal: Optional[GoalRequest]
    var _fact: Optional[Step]
    var _frame: Optional[Frame]
    var _term: Optional[Expr]

    def __init__(out self, kind: UInt8, goal: Optional[GoalRequest], fact: Optional[Step],
                 frame: Optional[Frame], term: Optional[Expr]):
        """Build a raw event representation for explicit harness validation.

        Args:
            kind: One of the named event tags.
            goal: Present only for NEW_GOAL.
            fact: Present only for NEW_FACT.
            frame: Present only for TRANSFORM.
            term: Present only for TRANSFORM.
        """
        self._kind = kind
        self._goal = goal
        self._fact = fact
        self._frame = frame
        self._term = term

    @staticmethod
    def new_goal(goal: GoalRequest) -> Self:
        """Create a goal event.

        Args:
            goal: The scoped request and allowance.

        Returns:
            The corresponding event message.
        """
        return Self(Self.NEW_GOAL, goal, None, None, None)

    @staticmethod
    def new_fact(fact: Step) -> Self:
        """Create a checked-fact event.

        Args:
            fact: The newly available session step.

        Returns:
            The corresponding event message.
        """
        return Self(Self.NEW_FACT, None, fact, None, None)

    @staticmethod
    def transform(frame: Frame, term: Expr) -> Self:
        """Create a term transformation event.

        Args:
            frame: The target frame.
            term: The term to transform.

        Returns:
            The corresponding event message.
        """
        return Self(Self.TRANSFORM, None, None, frame, term)

    @staticmethod
    def resume() -> Self:
        """Create a resume event.

        Returns:
            An event with no session payload.
        """
        return Self(Self.RESUME, None, None, None, None)

    def kind(self) -> UInt8:
        """Read the event tag.

        Returns:
            A tag to compare with the named constants.
        """
        return self._kind

    def as_goal(self) raises LibError -> GoalRequest:
        """Read a NEW_GOAL payload.

        Returns:
            The goal request.

        Raises:
            LibError: `SHAPE` for another tag or a missing payload.
        """
        if self._kind != Self.NEW_GOAL or not self._goal:
            raise LibError(LibErrorKind.SHAPE, "Event is not a goal")
        return self._goal.value()

    def as_fact(self) raises LibError -> Step:
        """Read a NEW_FACT payload.

        Returns:
            The checked step handle.

        Raises:
            LibError: `SHAPE` for another tag or a missing payload.
        """
        if self._kind != Self.NEW_FACT or not self._fact:
            raise LibError(LibErrorKind.SHAPE, "Event is not a fact")
        return self._fact.value()

    def as_transform(self) raises LibError -> Tuple[Frame, Expr]:
        """Read a TRANSFORM payload.

        Returns:
            The target frame and input term.

        Raises:
            LibError: `SHAPE` for another tag or a missing payload.
        """
        if self._kind != Self.TRANSFORM or not self._frame or not self._term:
            raise LibError(LibErrorKind.SHAPE, "Event is not a transformation")
        return (self._frame.value(), self._term.value())


struct EngineDelta(Movable):
    """Collect one engine step's untrusted proposals for harness validation, as `EngineDelta`.

    The caller retains scheduling, evidence policy, and publication decisions.
    No candidate or external claim becomes an assumption through this record.
    """

    var goals: List[GoalRequest]
    """New scoped obligations, for the caller that schedules engines."""
    var evidence: List[EvidenceCandidate]
    """Proposed proposition proofs, checked by the harness."""
    var conversions: List[ConversionCandidate]
    """Proposed guarded equalities, checked by the harness."""
    var claims: List[ExternalClaim]
    """External claim metadata, requiring explicit tracked assumption later."""
    var _state: ArcPointer[_DagState]

    def __init__(out self, session: Session):
        """Create an empty delta owned by one session.

        Args:
            session: The owner of all subsequently added handles.
        """
        self._state = session._state.copy()
        self.goals = List[GoalRequest]()
        self.evidence = List[EvidenceCandidate]()
        self.conversions = List[ConversionCandidate]()
        self.claims = List[ExternalClaim]()

struct TransformResult(Movable):
    """Represent a proposed transform outcome for a coordinator to publish, as `TransformResult`.

    These tagged records preserve session handles and guard syntax. The caller
    must validate the proof's meaning and apply its request's evidence policy;
    constructing a record does not certify its advertised outcome.
    """

    comptime STRICT: UInt8 = 1
    """An unconditional proposed output with its equality proof."""
    comptime CONDITIONAL: UInt8 = 2
    """A proposed output whose equality has an explicit guard."""
    comptime PIECEWISE: UInt8 = 3
    """A collection of guarded outputs with a supplied combined step."""
    comptime NO_RESULT: UInt8 = 4
    """No result, with a diagnostic reason."""
    comptime INCONSISTENT: UInt8 = 5
    """A supplied contradiction step for policy validation."""
    var _kind: UInt8
    var _output: Optional[Expr]
    var _proof: Optional[Step]
    var _guards: List[Guard]
    var _branches: List[Tuple[Guard, Expr]]
    var _reason: String

    def __init__(out self):
        """Create an empty NO_RESULT record."""
        self._kind = Self.NO_RESULT
        self._output = None
        self._proof = None
        self._guards = List[Guard]()
        self._branches = List[Tuple[Guard, Expr]]()
        self._reason = String()

    @staticmethod
    def strict(output: Expr, judgment: Step) raises LibError -> Self:
        """Wrap an unconditional proposed result, checking handle ownership.

        Args:
            output: The proposed output.
            judgment: The supplied equality proof.

        Returns:
            A STRICT record holding both handles.

        Raises:
            LibError: `WRONG_KERNEL` for mixed owners.
        """
        _same(output._state, judgment._state)
        var result = Self()
        result._kind = Self.STRICT
        result._output = output
        result._proof = judgment
        return result^

    @staticmethod
    def conditional(output: Expr, var guard: Guard, judgment: Step) raises LibError -> Self:
        """Wrap a conditional proposed result, checking handle ownership.

        Args:
            output: The proposed output.
            guard: The condition, consumed by construction.
            judgment: The supplied guarded equality proof.

        Returns:
            A CONDITIONAL record.

        Raises:
            LibError: `WRONG_KERNEL` for mixed owners.
        """
        _same(guard._state, judgment._state)
        var result = Self.strict(output, judgment)
        result._kind = Self.CONDITIONAL
        result._guards.append(guard^)
        return result^

    @staticmethod
    def piecewise(var branches: List[Tuple[Guard, Expr]], judgment: Step,
                  mut budget: Budget) raises LibError -> Self:
        """Wrap proposed branches and their combined step.

        Args:
            branches: Guard/output pairs, consumed by construction.
            judgment: The supplied combined proof, interpreted by the caller.
            budget: Shared allowance for checking every branch owner.

        Returns:
            A PIECEWISE record.

        Raises:
            LibError: `WRONG_KERNEL` for mixed owners, or `LIMIT`.
        """
        for i in range(len(branches)):
            _charge(budget)
            _same(branches[i][0]._state, judgment._state)
            _same(branches[i][1]._state, judgment._state)
        var result = Self()
        result._kind = Self.PIECEWISE
        result._branches = branches^
        result._proof = judgment
        return result^

    @staticmethod
    def no_result(var reason: String) -> Self:
        """Describe an attempt that produced no result.

        Args:
            reason: The diagnostic message, consumed by construction.

        Returns:
            A NO_RESULT record with no session handle.
        """
        var result = Self()
        result._reason = reason^
        return result^

    @staticmethod
    def inconsistent(judgment: Step) -> Self:
        """Wrap a proposed contradiction for the caller's policy checks.

        Args:
            judgment: The supplied proof of False.

        Returns:
            An INCONSISTENT record holding the proof's handle.
        """
        var result = Self()
        result._kind = Self.INCONSISTENT
        result._proof = judgment
        return result^

    def kind(self) -> UInt8:
        """Read the outcome tag.

        Returns:
            A tag to compare with the named constants.
        """
        return self._kind

    def output(self) raises LibError -> Expr:
        """Read the single proposed output.

        Returns:
            The output of STRICT or CONDITIONAL.

        Raises:
            LibError: `SHAPE` for another variant.
        """
        if not self._output:
            raise LibError(LibErrorKind.SHAPE, "This outcome has no single output")
        return self._output.value()

    def judgment(self) raises LibError -> Step:
        """Read the supplied session step.

        Returns:
            The proof handle of any variant except NO_RESULT.

        Raises:
            LibError: `SHAPE` for NO_RESULT.
        """
        if not self._proof:
            raise LibError(LibErrorKind.SHAPE, "This outcome has no judgment")
        return self._proof.value()

    def guard(self, mut budget: Budget) raises LibError -> Guard:
        """Copy the condition of a CONDITIONAL result under a shared budget.

        Args:
            budget: Shared allowance for copying the flat guard arena.

        Returns:
            An independent guard holding the same session handles.

        Raises:
            LibError: `SHAPE` for another variant, or `LIMIT`.
        """
        if self._kind != Self.CONDITIONAL:
            raise LibError(LibErrorKind.SHAPE, "This outcome has no single guard")
        return self._guards[0].clone(budget)

    def branches(self) raises LibError -> ref[self._branches] List[Tuple[Guard, Expr]]:
        """Borrow the branches of a PIECEWISE result.

        Returns:
            The owned guard/output list, without copying.

        Raises:
            LibError: `SHAPE` for another variant.
        """
        if self._kind != Self.PIECEWISE:
            raise LibError(LibErrorKind.SHAPE, "This outcome has no branches")
        return self._branches

    def reason(self) raises LibError -> ref[self._reason] String:
        """Borrow the diagnostic of a NO_RESULT outcome.

        Returns:
            The owned diagnostic string.

        Raises:
            LibError: `SHAPE` for another variant.
        """
        if self._kind != Self.NO_RESULT:
            raise LibError(LibErrorKind.SHAPE, "This outcome has no failure reason")
        return self._reason
