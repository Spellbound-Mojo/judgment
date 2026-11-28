"""Concurrent first-success search over forks of a proof-DAG session's draft.

`first`, `prepare_first`, `first_io` and `commit_first` run over `_DagProof` and the session's allowance
(`work_remaining`, `spend`, `fork_cost`). Every candidate runs from the same snapshot of one goal,
in its own fork of the draft (`_DagProof.fork`), under its own allowance fixed before the search starts, which pays
for selecting the goal, compiling the program and the attempt (`by(candidate)` on the fork). The selected candidate
is the one of lowest input index whose outcome is a success, never the earliest in time, so the result does not
depend on the number of workers, the runtime profile or the schedule. Only the selected candidate is committed to
the parent draft, by running its program again there (`REPLAY`, the only evidence over the session); its report must
equal the fork's, or the draft is restored and nothing is committed.

The IO coordinator is `_search_common`'s (`_DagCoordinate`, `_DagFrontier`, `_DagSelection`, `_DagSummary` and the
supervisor scope): only the unit a worker owns, the worker's step and the commit are the session's.

Threads (judgment_shell.ws_fork's fork rule): every fork is made on the parent's thread, in input order, before any
moves (`prepare_first`); the parent draft and its session are untouched until the search program has joined every
worker (`run` returns after the supervisor's scope, which waits for every running worker, a deadline included: the
join rests on fp); each fork is driven by one worker and dropped there, unmerged, or, for a unit no worker has
started when the decision lands, dropped by the scope's finalizer before the scope ends (`_DagSlot`, so before `run`
returns, whatever fp does with cancelled fibers; dropping a fork is atomic with respect to its siblings,
`ws_fork.DagForkUnit`); only plain data comes back (`_DagSummary`). Programs, candidates and goal data are immutable
after construction (`tactic_data` has no mutating method). The workers are at most 32: each may hold two of
the bank's 128 reader slots, which the parent and any other search on the bank share. `prepare_first`,
`first_io` and `commit_first` keep the rule only when the caller leaves the draft and its session alone
between them.
"""

from std.atomic import Atomic
from std.memory import ArcPointer
from fp.callables import OnceThunk, OnceUnary
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import Duration, IO, IORuntimeConfig, Semaphore, Supervisor, run
from fp.algebra import tail_rec_m
from fp.effects.async_runtime import Async, Queue
from judgment_shell import Candidate, LibError, LibErrorKind, StopSignal, TacticData
from judgment_shell import Proof as _DagProof
from ._search_common import (
    MAX_CANDIDATES, MAX_WORKERS, SearchEvidence, SearchLimits, SearchOutcome, SearchResult, _DagAfterSpawn,
    _DagCoordinate, _DagFinish, _DagFrontier, _DagReport, _DagSelection, _DagSpawn, _DagSummary, _exhaustion,
    _prefixed, _success,
)


struct _DagUnit(Movable, ThreadTransferable):
    # The thread-transfer adapter for one candidate. A unit owns one fork made by `_DagProof.fork`: the fork's draft is
    # a fresh copy whose every handle names the fork's own session (`_fork_draft`), and that session is a
    # `_DagSession.fork`, whose sharing with its parent and siblings is the basis of `ws_fork.ForkUnit`
    # (read-only while the parent is idle, or atomic). So the unit is moved to a worker, never shared, and destroyed
    # there. Besides the fork it holds plain data (the candidate's path, revision and immutable program) and the stop
    # flag, whose copies share one atomic (`StopSignal`). Stale handles in the copied draft (ones `_fork_draft` cannot
    # translate) still name the parent's state: a worker only refuses them (`_same`) or reads them, while the parent is
    # idle, and copying or dropping them changes only an atomic count. This claim rests on ws_fork's fork
    # rule.
    var proof: _DagProof
    var candidate: Candidate
    var stop: StopSignal
    var index: Int
    var start: UInt64
    """The fork's whole allowance: its spent work counts its opening (the engine's adoption of the session's
    declarations), as `_DagSession.merge` counts it."""

    def __init__(out self, var proof: _DagProof, candidate: Candidate, stop: StopSignal, index: Int, start: UInt64):
        self.proof = proof^
        self.candidate = candidate
        self.stop = stop
        self.index = index
        self.start = start


struct _DagSlot(Movable):
    # A unit waiting for its worker. Exactly one party takes it: the worker that claims it when it starts, or the
    # search's finalizer, which claims every unit no worker took as the scope ends, before it releases. So every fork
    # is dropped before the scope completes, and before `run` returns, whatever fp does with cancelled fibers that
    # never started (`termbank.dag` counts an undropped fork as an open child, TD1.12(8)).
    var claimed: Atomic[Int]
    var unit: Optional[_DagUnit]

    def __init__(out self, var unit: _DagUnit):
        self.claimed = Atomic[Int](0)
        self.unit = Optional(unit^)


struct _DagSlotHandle(ImplicitlyCopyable, Movable, ThreadTransferable):
    # A shared reference to a slot: the claim is one atomic increment, and only its winner touches the unit.
    var slot: ArcPointer[_DagSlot]
    var index: Int

    def __init__(out self, var unit: _DagUnit, index: Int):
        self.slot = ArcPointer(_DagSlot(unit^))
        self.index = index

    def claim(self) -> Optional[_DagUnit]:
        if self.slot[].claimed.fetch_add(1) != 0:
            return None
        return self.slot[].unit.take()


struct _DagDrain(OnceThunk):
    # The scope's finalizer: ask every fork to stop, then drop every unit no worker has claimed.
    var stops: List[StopSignal]
    var slots: List[_DagSlotHandle]
    comptime Out = NoneType
    comptime Error = Never

    def __init__(out self, var stops: List[StopSignal], var slots: List[_DagSlotHandle]):
        self.stops = stops^
        self.slots = slots^

    def call_once(deinit self) -> NoneType:
        for stop in self.stops:
            stop.request()
        for slot in self.slots:
            _ = slot.claim()
        return None


struct _RunDagCandidate(OnceThunk):
    # A worker's one step: claim the unit, run the candidate in its fork, then drop the fork.
    var slot: _DagSlotHandle
    comptime Out = _DagSummary
    comptime Error = Never

    def __init__(out self, slot: _DagSlotHandle):
        self.slot = slot

    def call_once(deinit self) -> _DagSummary:
        var claimed = self.slot.claim()
        if not claimed:
            # The finalizer dropped it: the decision was made without it.
            return _DagSummary(self.slot.index, "resource_exhausted", List[List[String]](), 0, None)
        var unit = claimed.take()
        if unit.stop.requested():
            return _DagSummary(unit.index, "resource_exhausted", List[List[String]](), 0, None)
        try:
            var report = unit.proof.by(unit.candidate)
            var spent = unit.start - unit.proof.work_remaining()
            return _DagSummary(unit.index, report.status(), report.goals(), spent, None)
        except error:
            var spent = unit.start - unit.proof.work_remaining()
            if _exhaustion(error):
                return _DagSummary(unit.index, "resource_exhausted", List[List[String]](), spent, None)
            return _DagSummary(unit.index, String(), List[List[String]](), spent, error^)


struct _DagBody(OnceUnary):
    # The supervisor scope's body, over `_DagUnit`: start every worker, then coordinate.
    var units: List[_DagUnit]
    var stops: List[StopSignal]
    var workers: Int
    var deadline_ns: Optional[Int]
    comptime Arg = Supervisor[Never]
    comptime Out = IO[_DagSelection, Never]

    def __init__(out self, var units: List[_DagUnit], var stops: List[StopSignal], workers: Int,
                 deadline_ns: Optional[Int]):
        self.units = units^
        self.stops = stops^
        self.workers = workers
        self.deadline_ns = deadline_ns

    def call_once(deinit self, var supervisor: Supervisor[Never]) -> IO[_DagSelection, Never]:
        var count = len(self.units)
        var queue: Queue[_DagSummary]
        var permits: Semaphore
        try:
            queue = Queue[_DagSummary](max(count, 1))
            permits = Semaphore(self.workers)
        except:
            return IO[_DagSelection, Never].pure(_DagSelection(2, -1, List[_DagSummary]()))
        var program = IO[NoneType, Never].pure(None)
        var units = self.units^
        var slots = List[_DagSlotHandle]()
        units.reverse()
        while len(units):
            var unit = units.pop()
            var index = unit.index
            slots.append(_DagSlotHandle(unit^, index))
        for slot in slots:
            var worker = permits.with_permit(IO[_DagSummary, Never].blocking(_RunDagCandidate(slot))).flat_map(
                _DagReport(queue.copy()))
            program = program^.flat_map(_DagSpawn(supervisor.copy(), worker^))
        var loop = tail_rec_m[Async[Never]](_DagFrontier(count), _DagCoordinate(queue.copy(), self.stops.copy()))
        var decided = program^.flat_map(_DagAfterSpawn(loop^))
        if self.deadline_ns:
            var deadline: Duration
            try:
                deadline = Duration.nanoseconds(self.deadline_ns.value())
            except:
                deadline = Duration()
            var expired = IO[_DagSelection, Never].pure(_DagSelection(3, -1, List[_DagSummary]()))
            decided = decided^.timeout_to(deadline, expired^)
        return decided^.guarantee(IO[NoneType, Never].delay(_DagDrain(self.stops.copy(), slots.copy())))


struct SearchPlan(Movable):
    """A prepared search over the session: one fork per candidate, made in input order, and what commit needs."""

    var _units: List[_DagUnit]
    var _stops: List[StopSignal]
    var _programs: List[TacticData]
    var _path: List[String]
    var _revision: UInt64
    var _allowance: UInt64
    var _limits: SearchLimits
    var _expired: Bool

    def __init__(out self, var units: List[_DagUnit], var stops: List[StopSignal], var programs: List[TacticData],
                 var path: List[String], revision: UInt64, allowance: UInt64, limits: SearchLimits, expired: Bool):
        """Internal constructor; use `prepare_first`.

        Args:
            units: The forks, in input order.
            stops: Their stop signals.
            programs: The candidate programs.
            path: The goal's path.
            revision: The goal's revision token.
            allowance: Each candidate's allowance.
            limits: The search's limits.
            expired: Whether the deadline had passed before any fork.
        """
        self._units = units^
        self._stops = stops^
        self._programs = programs^
        self._path = path^
        self._revision = revision
        self._allowance = allowance
        self._limits = limits
        self._expired = expired

    def count(self) -> Int:
        """The number of candidates."""
        return len(self._programs)

    def _program(deinit self) -> IO[SearchOutcome, Never]:
        var workers = self._limits.workers
        var deadline_ns = self._limits.deadline_ns
        var expired_before = self._expired
        var finish = _DagFinish(self._programs^, self._path^, self._revision, self._allowance)
        var scoped = Supervisor[Never].scoped(_DagBody(self._units^, self._stops^, workers, deadline_ns))
        if expired_before:
            return IO[SearchOutcome, Never].pure(finish^.call_once(_DagSelection(3, -1, List[_DagSummary]())))
        return scoped^.map(finish^)


def prepare_first(proof: _DagProof, candidates: List[TacticData], work_each: UInt64,
                      limits: SearchLimits = SearchLimits()) raises LibError -> SearchPlan:
    """Check a search's ceilings and fork the draft once per candidate, in input order, as `prepare_first`.

    Each fork gets `work_each` as its own allowance, which pays for opening it (its engine adopts the session's
    declarations, one unit each), selecting the goal, compiling the program and the attempt: on a large session it
    must cover the opening, or the fork is refused (`LIMIT`). The sum of the allowances plus one more for the replay
    must not exceed `limits.work`, and with the cost of copying the draft into every fork (`fork_cost`, charged by
    `fork`) it
    must not exceed the draft's remaining allowance; both are checked before the first fork. A deadline of zero or
    less passes before any fork.

    Args:
        proof: The draft; its selected goal is searched.
        candidates: The programs, in priority order.
        work_each: Each candidate's allowance.
        limits: Workers, capacities, ceiling and deadline.

    Returns:
        The plan.

    Raises:
        LibError: `SHAPE` for a worker count outside 1 to 32, or a goal that is not outstanding; `LIMIT` for too many
            candidates, a deadline above 10¹⁸ nanoseconds, or a ceiling the allowances exceed; as `_DagProof.fork`.
            The draft is then unchanged, apart from the forks already made and their copies' charge.
    """
    if limits.workers < 1 or limits.workers > MAX_WORKERS:
        raise LibError(LibErrorKind.SHAPE, "a search over the session runs 1 to 32 candidates at once")
    if limits.candidates < 0 or limits.candidates > MAX_CANDIDATES or len(candidates) > limits.candidates:
        raise LibError(LibErrorKind.LIMIT, "search candidate capacity exhausted")
    var count = UInt64(len(candidates))
    if work_each != 0 and count + 1 > UInt64.MAX / work_each:
        raise LibError(LibErrorKind.LIMIT, "the candidates' allowances exceed the search's ceiling")
    var total = work_each * (count + 1)
    if total > limits.work:
        raise LibError(LibErrorKind.LIMIT, "the candidates' allowances exceed the search's ceiling")
    var copying = proof.fork_cost()
    if count > 0 and copying > (UInt64.MAX - total) / count:
        raise LibError(LibErrorKind.LIMIT, "the candidates' allowances exceed the search's ceiling")
    if total + copying * count > proof.work_remaining():
        raise LibError(LibErrorKind.LIMIT, "the candidates' allowances and copies exceed the draft's allowance")
    var goal = proof.current_goal().data()
    # Reading the goal is charged; check again so the forks' work and the replay stay affordable.
    if total + copying * count > proof.work_remaining():
        raise LibError(LibErrorKind.LIMIT, "the candidates' allowances and copies exceed the draft's allowance")
    var expired = False
    if limits.deadline_ns:
        if limits.deadline_ns.value() > 1000000000000000000:
            raise LibError(LibErrorKind.LIMIT, "a search deadline is at most 10^18 nanoseconds")
        expired = limits.deadline_ns.value() <= 0
    var units = List[_DagUnit]()
    var stops = List[StopSignal]()
    if not expired:
        for i in range(len(candidates)):
            var stop = StopSignal()
            var fork = proof.fork(work_each, Optional(stop))
            units.append(_DagUnit(fork^, Candidate(goal.path(), goal.revision(), candidates[i]), stop, i, work_each))
            stops.append(stop)
    return SearchPlan(units^, stops^, candidates.copy(), goal.path(), goal.revision(), work_each, limits, expired)


def first_io(var plan: SearchPlan) -> IO[SearchOutcome, Never]:
    """Build the program that runs a prepared search and selects, committing nothing, as `first_io`.

    Args:
        plan: The prepared search, consumed.

    Returns:
        The program; it never fails, and it produces the decision.
    """
    return plan^._program()


def commit_first(mut proof: _DagProof, var outcome: SearchOutcome) raises LibError -> SearchResult:
    """Charge the draft for the decided search and commit the selected candidate by replaying it, as `commit_first`.

    The draft's session is charged the work every fork up to the decided index spent, or every allowance in full
    after the deadline. The selected candidate is replayed in the draft through `by(candidate)` on the same goal
    revision; its report must equal the fork's, or the draft is restored and nothing is committed. A search without
    a selection commits nothing.

    Args:
        proof: The draft the plan was made from, unchanged since.
        outcome: The decision, consumed.

    Returns:
        The selected candidate, its status, and its evidence (`REPLAY`, or `NONE`).

    Raises:
        LibError: The error of the lowest candidate that raised one, prefixed with its index; `LIMIT` when the
            allowance cannot pay; `SHAPE` when the goal changed since the plan or the replay's report differs from the
            fork's. The draft is then unchanged.
    """
    ref selection = outcome._selection
    var statuses = outcome.statuses()
    if selection.kind == 3:
        var all = outcome._allowance * UInt64(len(outcome._programs))
        proof.spend(all)
        return SearchResult(-1, "resource_exhausted", List[List[String]](), all, None, SearchEvidence.NONE,
                            statuses^)
    var spent = UInt64(0)
    for i in range(len(selection.summaries)):
        spent += selection.summaries[i].work
    proof.spend(spent)
    if selection.kind == 2:
        var exhausted = len(selection.summaries) > 0
        for i in range(len(selection.summaries)):
            exhausted = exhausted and selection.summaries[i].status == "resource_exhausted"
        return SearchResult(-1, "resource_exhausted" if exhausted else "no_match", List[List[String]](), spent, None,
                            SearchEvidence.NONE, statuses^)
    ref chosen = selection.summaries[selection.index]
    if selection.kind == 1:
        raise _prefixed(chosen.error.value(), selection.index)
    var program = outcome._programs[selection.index]
    var before = proof.work_remaining()
    var saved = proof.checkpoint()
    var report = proof.by(Candidate(outcome._path, outcome._revision, program))
    if report.status() != chosen.status or report.goals() != chosen.goals:
        proof.restore(saved)
        raise LibError(LibErrorKind.SHAPE, "the replay of the selected candidate differs from its fork's run")
    return SearchResult(selection.index, report.status(), report.goals(), spent + (before - proof.work_remaining()),
                        program, SearchEvidence.REPLAY, statuses^)


def first(mut proof: _DagProof, candidates: List[TacticData], work_each: UInt64,
              limits: SearchLimits = SearchLimits(),
              config: IORuntimeConfig = IORuntimeConfig()) raises LibError -> SearchResult:
    """Run candidate programs on the selected goal, each in its own fork, and commit the lowest-index success.

    `prepare_first`, then the program of `first_io` on a runtime with `config`, then `commit_first`. A
    candidate succeeds with solved, progress or no_change, and fails with no_match or by exhausting its allowance; an
    error stops the search with that error, in index order. Every worker count and profile gives the same result;
    `_dag_first.dag_first_sequential` is the sequential reference without forks.

    Args:
        proof: The draft; its selected goal is searched.
        candidates: The programs, in priority order.
        work_each: Each candidate's allowance.
        limits: Workers, capacities, ceiling and deadline.
        config: The runtime's configuration, including its profile.

    Returns:
        The committed result.

    Raises:
        LibError: As `prepare_first` and `commit_first`; `LIMIT`, committing nothing, if the host cancels the
            search program.
    """
    var plan = prepare_first(proof, candidates, work_each, limits)
    var outcome = run(first_io(plan^), config)
    if not outcome:
        raise LibError(LibErrorKind.LIMIT, "the search program was cancelled")
    var result = outcome.take()
    return commit_first(proof, result^._take_ok())
