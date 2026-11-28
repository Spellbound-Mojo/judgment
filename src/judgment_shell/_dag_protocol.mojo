"""One-event engine execution with checked candidates and a recipe bridge over the bank session.

`Engine`, `run_one` and `engine_recipe` work over a `Session`. A context is a checked session frame and its exact theory must
match the query's fixed theory, both before dispatch and before results escape. Terms and proof evidence must also be
visible in that captured theory. A candidate's recipe runs through `dag_run` (atomic: a nested transaction, its
root's step retained) and must prove its advertised proposition (by canonical node) at its advertised frame's entry
frame, as `dag_run` checks a SEARCH claim: a rebase of one frame over a later signature is the same assumptions. An
external claim is checked at its proposition's own scope: the frame of its deepest free local, or the base frame.

`engine_recipe` returns a one-step recipe whose root is the matching evidence candidate's checked step
(`RecipeStep.stored`), rather than the engine's own recipe, so a SEARCH that calls it does not execute the
candidate a second time.
"""
from .errors import _charge as _charge_work

from termbank import Budget
from termbank.dag import NONE

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _failed
from ._ws_rows import _same
from ._ws_handles import Expr, Frame, Step, _FRAME_BASE, implies, _own
from .ws_session import Session
from ._dag_builders import Props, _is_prop
from ._dag_conversion_core import _scope_input as _input
from ._dag_derived import _deepest_local_except, _frame_of
from ._dag_guards import Guard, _Atom, _GuardNode, meaning
from ._dag_views import _child_term
from ._dag_protocol_records import (
    Capability, ConversionCandidate, EngineDelta, EngineDescriptor, EngineEvent,
    EvidenceCandidate, GoalRequest, TransformResult,
)
from ._dag_query import QueryView
from ._dag_recipes import Recipe, RecipeStep
from ._dag_run import _frame_entry, _step_entry


comptime _charge = _charge_work["engine protocol work: ", True]


trait Engine(Movable, Deinitable):
    """Describe an engine and propose one bounded step without publication, as `Engine`."""

    def descriptor(self) -> EngineDescriptor:
        """Read the implementation's stable identity and capabilities.

        Returns:
            Fixed engine metadata, independent of workspace-sized input.
        """
        ...

    def step(mut self, d: Session, view: QueryView, event: EngineEvent,
             mut budget: Budget) raises LibError -> EngineDelta:
        """Handle one event using a read-only, caller-selected workspace.

        Args:
            d: The session for constructing syntax and genuine evidence.
            view: Read access to eligible store records, facts, and bundles.
            event: The event to process, borrowed for this call.
            budget: Shared work allowance, including any returned recipes.

        Returns:
            Untrusted requests, candidates, and claims for harness validation.

        Raises:
            LibError: Typed refusals and exhaustion; no publication occurs.
        """
        ...


def _frame(d: Session, view: QueryView, frame: Frame, mut budget: Budget) raises LibError:
    # Ownership, then work, then liveness.
    _same(d._state, frame._state)
    _charge(budget)
    view._theory._frame(d, frame, budget)


def _proposition(d: Session, view: QueryView, frame: Frame, proposition: Expr, mut budget: Budget) raises LibError:
    _frame(d, view, frame, budget)
    _input(d, frame, proposition, budget)
    view._theory._expr(d, proposition, budget)
    var valid: Bool
    try:
        valid = _is_prop(d, proposition)
    except e:
        raise _kernel_error("typing an engine proposition: ", e)
    if not valid:
        raise LibError(LibErrorKind.SHAPE, "An engine goal or claim must have type Prop")


def _scope(d: Session, proposition: Expr) raises LibError -> Frame:
    # A proposition's own scope: the frame of its deepest free local, or the base frame.
    _own(d._state, proposition)
    var deepest = _deepest_local_except(d, proposition._row, NONE)
    if deepest == NONE:
        return d.base()
    return Frame(proposition._state, proposition._generation, deepest, _FRAME_BASE, -1, True, True)


def _event(d: Session, view: QueryView, event: EngineEvent, mut budget: Budget) raises LibError:
    _charge(budget)
    var kind = event.kind()
    if kind == EngineEvent.NEW_GOAL:
        if not event._goal or event._fact or event._frame or event._term:
            raise LibError(LibErrorKind.FORMAT, "Malformed NEW_GOAL payload")
        var goal = event.as_goal()
        _proposition(d, view, goal.frame, goal.proposition, budget)
    elif kind == EngineEvent.NEW_FACT:
        if not event._fact or event._goal or event._frame or event._term:
            raise LibError(LibErrorKind.FORMAT, "Malformed NEW_FACT payload")
        var fact = event.as_fact()
        _same(d._state, fact._state)
        view._theory._step(d, fact, budget)
        var frame = _frame_of(d, fact)
        # _step already checks an ND frame exactly. A sequent has no ND context;
        # _frame_of supplies only a lexical frame, whose current rebase must not replace the capture.
        _input(d, frame, fact.statement(), budget)
    elif kind == EngineEvent.TRANSFORM:
        if not event._frame or not event._term or event._goal or event._fact:
            raise LibError(LibErrorKind.FORMAT, "Malformed TRANSFORM payload")
        var pair = event.as_transform()
        _frame(d, view, pair[0], budget)
        _input(d, pair[0], pair[1], budget)
        view._theory._expr(d, pair[1], budget)
    elif kind == EngineEvent.RESUME:
        if event._goal or event._fact or event._frame or event._term:
            raise LibError(LibErrorKind.FORMAT, "RESUME has no payload")
    else:
        raise LibError(LibErrorKind.FORMAT, "Unknown engine event tag")


def _descriptor(descriptor: EngineDescriptor, mut budget: Budget) raises LibError:
    _charge(budget, UInt64(descriptor.name.byte_length() + descriptor.version.byte_length()) + 1)
    if descriptor.name.byte_length() == 0 or descriptor.version.byte_length() == 0:
        raise LibError(LibErrorKind.FORMAT, "Engine name and version must be nonempty")
    var seen: UInt8 = 0
    for capability in descriptor.capabilities:
        _charge(budget)
        if capability.code < 1 or capability.code > 5:
            raise LibError(LibErrorKind.FORMAT, "Unknown engine capability")
        var bit = UInt8(1) << capability.code
        if seen & bit:
            raise LibError(LibErrorKind.FORMAT, "Duplicate engine capability")
        seen |= bit


def _proof_frame(d: Session, frame: Frame, proof: Step) raises LibError -> Expr:
    # The proof's statement, once it lies at the advertised frame's entry frame.
    if _step_entry(d, proof) != _frame_entry(d, frame):
        raise LibError(LibErrorKind.SHAPE, "Candidate recipe proves its result in a different context")
    return proof.statement()


def _query_term(d: Session, view: QueryView, frame: Frame, original: Expr,
                mut budget: Budget) raises LibError -> Expr:
    # A temporary comparison expression independently certified by the query. The
    # candidate's original construction receipt is neither edited nor replaced.
    _input(d, frame, original, budget)
    view._theory._expr(d, original, budget)
    var node = original.node()
    ref st = d._state[]
    var row: Int
    try:
        row = _child_term(st, st.ws[][].verified_view(), node, budget, view._theory._signature)
    except error:
        raise _failed(st, error, String("reading query-certified comparison term: ", error))
    return Expr(d._state, st.epoch, row)


def _query_guard(d: Session, view: QueryView, frame: Frame, original: Guard,
                 mut budget: Budget) raises LibError -> Expr:
    _same(d._state, original._state)
    _charge(budget, UInt64(len(original._nodes)))
    var guard = Guard(original._state.copy(), original._nodes.copy(), original._root)
    # Validate every original atom before any Boolean normalization can erase it.
    for i in range(len(guard._nodes)):
        ref form = guard._nodes[i].form
        if form.isa[_Atom]():
            var atom = _query_term(d, view, frame, form[_Atom].term, budget)
            guard._nodes[i] = _GuardNode(_Atom(atom))
    return meaning(d, guard, budget, frame)


def _delta(d: Session, view: QueryView, delta: EngineDelta, mut proofs: List[Step],
           mut budget: Budget) raises LibError:
    # Every candidate checked; the evidence candidates' checked steps appended, in order.
    _same(delta._state, d._state)
    for goal in delta.goals:
        _charge(budget)
        _proposition(d, view, goal.frame, goal.proposition, budget)
    for candidate in delta.evidence:
        _charge(budget)
        _proposition(d, view, candidate.frame, candidate.proposition, budget)
        var proof = view._run(d, candidate.recipe, budget)
        var actual = _proof_frame(d, candidate.frame, proof)
        if actual.node() != candidate.proposition.node():
            raise LibError(LibErrorKind.SHAPE, "Evidence candidate recipe proves a different proposition")
        proofs.append(proof)
    for i in range(len(delta.conversions)):
        _charge(budget)
        ref candidate = delta.conversions[i]
        _frame(d, view, candidate.frame, budget)
        var input = _query_term(d, view, candidate.frame, candidate.input, budget)
        var output = _query_term(d, view, candidate.frame, candidate.output, budget)
        var guard = _query_guard(d, view, candidate.frame, candidate.guard, budget)
        view._theory._expr(d, guard, budget)
        var equation = d.equal_at(candidate.frame, input, output)
        var expected = Props(d, candidate.frame).imp(guard, equation)
        var proof = view._run(d, candidate.recipe, budget)
        var actual = _proof_frame(d, candidate.frame, proof).node()
        var top = candidate.guard.kind() == Guard.TOP
        if actual != expected.node() and not (top and actual == equation.node()):
            raise LibError(LibErrorKind.SHAPE, "Conversion candidate recipe proves a different guarded equality")
    for claim in delta.claims:
        _charge(budget, UInt64(claim.query.byte_length() + claim.decider.byte_length()
                               + claim.version.byte_length()) + 1)
        var frame = _scope(d, claim.proposition)
        _input(d, frame, claim.proposition, budget)
        view._theory._expr(d, claim.proposition, budget)
        var valid: Bool
        try:
            valid = _is_prop(d, claim.proposition)
        except e:
            raise _kernel_error("typing an external claim: ", e)
        if not valid:
            raise LibError(LibErrorKind.SHAPE, "An engine claim must have type Prop")


def _one[E: Engine](d: Session, mut engine: E, view: QueryView, event: EngineEvent,
                       mut proofs: List[Step], mut budget: Budget) raises LibError -> EngineDelta:
    view._check(d, budget)
    _event(d, view, event, budget)
    var descriptor = engine.descriptor()
    _descriptor(descriptor, budget)
    var before = budget.remaining
    var result: EngineDelta
    try:
        result = engine.step(d, view, event, budget)
    except error:
        if budget.remaining > before:
            budget.remaining = 0
        raise error^
    if budget.remaining > before:
        budget.remaining = 0
        raise LibError(LibErrorKind.FORMAT, "An engine replenished its shared budget")
    view._check(d, budget)
    _delta(d, view, result, proofs, budget)
    view._check(d, budget)
    return result^


def _capped[E: Engine](d: Session, mut engine: E, view: QueryView, event: EngineEvent,
                          mut proofs: List[Step], mut budget: Budget) raises LibError -> EngineDelta:
    var original = budget.remaining
    var cap = original
    if event.kind() == EngineEvent.NEW_GOAL and event._goal:
        cap = min(cap, event._goal.value().budget)
    budget.remaining = cap
    try:
        var result = _one(d, engine, view, event, proofs, budget)
        budget.remaining += original - cap
        return result^
    except error:
        if budget.remaining > cap:
            budget.remaining = 0
        budget.remaining += original - cap
        raise error^


def run_one[E: Engine](session: Session, mut engine: E, view: QueryView, event: EngineEvent,
                       mut budget: Budget) raises LibError -> EngineDelta:
    """Execute one bounded step of `engine` on `event` and validate its proposed delta.

    This harness checks messages and proofs; it does not schedule goals,
    assume external claims, classify evidence policy, or publish facts.

    Parameters:
        E: Engine type implementing `Engine`.

    Args:
        session: Owning session.
        engine: Engine instance.
        view: Read-only query view.
        event: Input event.
        budget: Work allowance.

    Returns:
        Validated `EngineDelta`.

    Raises:
        LibError: Malformed messages, mismatched candidate proofs, ownership,
            scope, budget, or kernel refusals. No partial delta is returned.
            Engine-private state and session rows the engine built are not
            rolled back; each candidate recipe's run is atomic.
    """
    var proofs = List[Step]()
    return _capped(session, engine, view, event, proofs, budget)


def engine_recipe[E: Engine](session: Session, mut engine: E, view: QueryView, goal: GoalRequest,
                             mut budget: Budget) raises LibError -> Recipe:
    """Ask `engine` for a checked recipe solving `goal`.

    Call this helper from a `RecipeEngine` thin callback registered with
    `EngineRegistry.register`. The callback creates or owns the engine and
    query view; registry callbacks do not secretly retain borrowed state.

    Parameters:
        E: Engine type implementing `Engine`.

    Args:
        session: Owning session.
        engine: Engine instance.
        view: Read-only query view.
        goal: Goal request.
        budget: Work allowance.

    Returns:
        Validated `Recipe`.

    Raises:
        LibError: `NO_MATCH` when the delta has no evidence for the goal's
            proposition at its frame's entry frame; other refusals from
            `run_one`, including recipe failures.
    """
    var event = EngineEvent.new_goal(goal)
    var proofs = List[Step]()
    var delta = _capped(session, engine, view, event, proofs, budget)
    for i in range(len(delta.evidence)):
        _charge(budget)
        ref candidate = delta.evidence[i]
        var same_frame = _frame_entry(session, candidate.frame) == _frame_entry(session, goal.frame)
        if same_frame and candidate.proposition.node() == goal.proposition.node():
            var result = Recipe(session)
            result.root = result.add(RecipeStep.stored(proofs[i]))
            return result^
    raise LibError(LibErrorKind.NO_MATCH, "Engine returned no evidence for the requested goal")
