"""The search's shared types, capacities and coordinator.

`SearchLimits`, `SearchEvidence` and `SearchResult`, the capacities, and the coordinator that `_dag_first_io` runs
(`_DagCoordinate`, `_DagFrontier`, `_DagSelection`, `_DagSummary`).
"""

from fp.adt import Cases, Choice, Data, Value
from fp.callables import OnceUnary, Unary
from fp.data import Break, Continue, ControlFlow, Err, Ok, Result
from fp.effects.async_runtime import Fiber, IO, Queue, Supervisor
from fp.matching import `match` as _match
from judgment_core import ErrorKind
from judgment_shell import LibError, LibErrorKind, StopSignal, TacticData, TacticStatus

comptime MAX_CANDIDATES = 4096
"""The most candidates one search accepts."""
comptime MAX_WORKERS = 32
"""The most candidates or jobs the session's search runs at once: each worker may hold two of the bank's 128 reader
slots, so 32 leaves room for the parent and another search."""


def _exhaustion(error: LibError) -> Bool:
    # Running out outside a candidate's capped attempt (selecting its goal, compiling its program, or the session's own
    # allowance) is exhaustion, not an error.
    return error.kind == LibErrorKind.LIMIT or (
        error.kind == LibErrorKind.KERNEL and Bool(error.kernel_kind) and error.kernel_kind.value() == ErrorKind.LIMIT)


@fieldwise_init
struct _SuccessSolved(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _SuccessProgress(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _SuccessNoChange(ImplicitlyCopyable):
    pass


struct _SuccessForm(Data):
    comptime Layer[R: Value] = Cases[_SuccessSolved, _SuccessProgress, _SuccessNoChange]


comptime _SuccessfulStatus = Choice[_SuccessForm]


def _success(status: TacticStatus) -> Optional[_SuccessfulStatus]:
    # Only these three constructors can enter a successful summary.
    if status == TacticStatus.SOLVED:
        return _SuccessfulStatus(_SuccessSolved())
    if status == TacticStatus.PROGRESS:
        return _SuccessfulStatus(_SuccessProgress())
    if status == TacticStatus.NO_CHANGE:
        return _SuccessfulStatus(_SuccessNoChange())
    return None


def _status_solved(status: _SuccessSolved) -> TacticStatus:
    return TacticStatus.SOLVED


def _status_progress(status: _SuccessProgress) -> TacticStatus:
    return TacticStatus.PROGRESS


def _status_nochange(status: _SuccessNoChange) -> TacticStatus:
    return TacticStatus.NO_CHANGE


def _success_status(status: _SuccessfulStatus) -> TacticStatus:
    return _match(status,
        _status_solved,
        _status_progress,
        _status_nochange,
    )


struct SearchLimits(ImplicitlyCopyable, Movable):
    """The worker count, capacities, aggregate ceiling, and deadline of one search."""

    var workers: Int
    """Candidates run at once, 1 to `MAX_WORKERS` (32); 1 is the sequential reference."""
    var candidates: Int
    """The most candidates accepted, at most 4,096."""
    var work: UInt64
    """The aggregate ceiling on the candidates' allowances and the replay."""
    var deadline_ns: Optional[Int]
    """Cancellation timeout for candidate execution, in nanoseconds; it never decides the winner.

    Preparation and commit/replay are outside this timeout. Completion may take
    longer while admitted native work cooperates and the supervisor drains it.
    """

    def __init__(out self, workers: Int = 1, candidates: Int = 1024, work: UInt64 = UInt64.MAX,
                 deadline_ns: Optional[Int] = None):
        """Set the limits.

        Args:
            workers: Candidates run at once, 1 to `MAX_WORKERS` (32).
            candidates: The candidate capacity, at most 4,096.
            work: The aggregate ceiling, below the draft's own allowance.
            deadline_ns: An optional cancellation timeout for candidate execution,
                at most 10¹⁸ nanoseconds. It starts when the prepared IO executes;
                preparation, commit/replay, and additional draining time are excluded.
        """
        self.workers = workers
        self.candidates = candidates
        self.work = work
        self.deadline_ns = deadline_ns


@fieldwise_init
struct _NoEvidence(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _ReplayEvidence(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _AdoptedEvidence(ImplicitlyCopyable):
    pass


struct _EvidenceForm(Data):
    comptime Layer[R: Value] = Cases[_NoEvidence, _ReplayEvidence, _AdoptedEvidence]


def _no_evidence_name(value: _NoEvidence) -> String:
    return "none"


def _replay_evidence_name(value: _ReplayEvidence) -> String:
    return "replay"


def _adopted_evidence_name(value: _AdoptedEvidence) -> String:
    return "adoption"


struct SearchEvidence(ImplicitlyCopyable, Movable, Equatable, Writable):
    """How a checked result reaches the parent, represented by one closed alternative.

    REPLAY checks the selected program again in the parent. ADOPTION transfers
    the worker's checked theorem. NONE records that nothing was committed.
    Decode external numeric codes with from_code.
    """

    var _form: Choice[_EvidenceForm]

    comptime NONE = SearchEvidence(Choice[_EvidenceForm](_NoEvidence()))
    """Nothing was committed."""
    comptime REPLAY = SearchEvidence(Choice[_EvidenceForm](_ReplayEvidence()))
    """The selected program was replayed in the parent."""
    comptime ADOPTION = SearchEvidence(Choice[_EvidenceForm](_AdoptedEvidence()))
    """The parent adopted the theorem the fork checked."""

    def __init__(out self, form: Choice[_EvidenceForm]):
        """Construct from a closed alternative.

        Args:
            form: One of the three evidence alternatives.
        """
        self._form = form

    def __init__(out self, code: UInt8) raises LibError:
        """Validate a numeric code before constructing evidence.

        Args:
            code: Zero for NONE, one for REPLAY, or two for ADOPTION.

        Raises:
            LibError: FORMAT when the code has no evidence alternative.
        """
        self = Self.from_code(code).raise_on_err()

    @staticmethod
    def from_code(code: UInt8) -> Result[Self, LibError]:
        """Decode the stable external evidence number.

        Args:
            code: Zero for NONE, one for REPLAY, or two for ADOPTION.

        Returns:
            The evidence, or a FORMAT error for every other number.
        """
        if code == 0:
            return Ok(Self.NONE)
        if code == 1:
            return Ok(Self.REPLAY)
        if code == 2:
            return Ok(Self.ADOPTION)
        return Err(LibError(LibErrorKind.FORMAT, "unknown search evidence code"))

    def code(self) -> UInt8:
        """Return the stable number, zero, one or two, of this evidence."""
        return UInt8(self._form.tag())

    def __eq__(self, other: Self) -> Bool:
        """Compare evidence alternatives.

        Args:
            other: Evidence to compare.

        Returns:
            Whether both values hold the same alternative.
        """
        return self._form.tag() == other._form.tag()

    def write_to(self, mut writer: Some[Writer]):
        """Write the name of this evidence.

        Args:
            writer: Destination for the name.
        """
        writer.write(_match(self._form, _no_evidence_name, _replay_evidence_name, _adopted_evidence_name))


@fieldwise_init
struct _CandidateReported(ImplicitlyCopyable):
    var status: TacticStatus


@fieldwise_init
struct _CandidateErrored(ImplicitlyCopyable):
    pass


struct _CandidateForm(Data):
    comptime Layer[R: Value] = Cases[_CandidateReported, _CandidateErrored]


comptime _CandidateStatus = Choice[_CandidateForm]


def _candidate_status(label: String) raises LibError -> _CandidateStatus:
    if label == "error":
        return _CandidateStatus(_CandidateErrored())
    return _CandidateStatus(_CandidateReported(TacticStatus.from_label(label).raise_on_err()))


def _reported_label(status: _CandidateReported) -> String:
    return status.status.label()


def _errored_label(status: _CandidateErrored) -> String:
    return "error"


def _candidate_label(status: _CandidateStatus) -> String:
    return _match(status,
        _reported_label,
        _errored_label,
    )


struct SearchResult(Movable):
    """The committed outcome of a search: the selected candidate and its evidence."""

    var _index: Int
    var _status: TacticStatus
    var _goals: List[List[String]]
    var _work: UInt64
    var _program: Optional[TacticData]
    var _evidence: SearchEvidence
    var _statuses: List[_CandidateStatus]

    def __init__(out self, index: Int, status: TacticStatus, var goals: List[List[String]], work: UInt64,
                 var program: Optional[TacticData], evidence: SearchEvidence, var statuses: List[String]) raises LibError:
        """Internal constructor; produced by commit_first.

        Args:
            index: The selected index, or -1.
            status: The selected candidate's status, or the search's failure.
            goals: The goals the committed program leaves active.
            work: The work charged to the draft's session.
            program: The selected program.
            evidence: How the result was committed.
            statuses: The outcomes up to the selected index, including error.

        Raises:
            LibError: SHAPE for an unknown candidate outcome label.
        """
        self._index = index
        self._status = status
        self._goals = goals^
        self._work = work
        self._program = program^
        self._evidence = evidence
        self._statuses = List[_CandidateStatus]()
        for label in statuses:
            self._statuses.append(_candidate_status(label))

    def __init__(out self, index: Int, status: String, var goals: List[List[String]], work: UInt64,
                 var program: Optional[TacticData], evidence: SearchEvidence, var statuses: List[String]) raises LibError:
        """Validate the legacy status label before constructing a result.

        Args:
            index: The selected index, or -1.
            status: A tactic status label.
            goals: The goals left active.
            work: Work charged to the draft.
            program: The selected program.
            evidence: How the result was committed.
            statuses: Candidate outcome labels, including error.

        Raises:
            LibError: SHAPE for an unknown result or candidate outcome label.
        """
        self = Self(index, TacticStatus.from_label(status).raise_on_err(), goals^, work, program^, evidence, statuses^)

    def status_kind(self) -> TacticStatus:
        """Read the closed execution outcome."""
        return self._status

    def index(self) -> Int:
        """Read the selected candidate's input index.

        Returns:
            The lowest index whose outcome is a success, or -1 when none is.
        """
        return self._index

    def status(self) -> String:
        """Read the outcome.

        Returns:
            The selected candidate's status (solved, progress, or no_change);
            otherwise no_match, or resource_exhausted when every candidate
            exhausted its allowance or the deadline passed.
        """
        return self._status.label()

    def goals(self) -> List[List[String]]:
        """Read the paths of the goals the committed program leaves active.

        Returns:
            As TacticReport.goals of the replay; empty when nothing was committed.
        """
        return self._goals.copy()

    def work(self) -> UInt64:
        """Read the work charged to the draft's session after the forks were made.

        Returns:
            The forks' spent work for every index up to the decided one (each
            allowance in full after the deadline), plus the replay.
        """
        return self._work

    def program(self) -> Optional[TacticData]:
        """Read the selected program.

        Returns:
            The candidate's program as given, or None. Choice points are not
            resolved: an or_else under then may take different branches on
            different subgoals, which these data forms cannot fix.
        """
        return self._program

    def evidence(self) -> SearchEvidence:
        """Read how the result reached the draft.

        Returns:
            ADOPTION when a solved draft was completed with the fork's
            theorem, REPLAY when the program ran again in the draft, otherwise
            NONE.
        """
        return self._evidence

    def statuses(self) -> List[String]:
        """Read the outcomes of the candidates up to the selected index, in order.

        Returns:
            As SearchOutcome.statuses; the same for every worker count.
        """
        var labels = List[String]()
        for status in self._statuses:
            labels.append(_candidate_label(status))
        return labels^


def _prefixed(error: LibError, index: Int) -> LibError:
    var result = error.copy()
    result.message = String("candidate ", index, ": ", error.message)
    return result^


@fieldwise_init
struct _SummarySucceeded(Copyable):
    var status: _SuccessfulStatus
    var goals: List[List[String]]


@fieldwise_init
struct _SummaryNoMatch(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _SummaryExhausted(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _SummaryErrored(Copyable):
    var error: LibError


struct _SummaryForm(Data):
    comptime Layer[R: Value] = Cases[_SummarySucceeded, _SummaryNoMatch, _SummaryExhausted, _SummaryErrored]


comptime _SummaryOutcome = Choice[_SummaryForm]


@fieldwise_init
struct _DagSummary(Copyable):
    # One candidate's outcome, as plain data: its index, the work its fork spent, and its closed outcome form.
    var index: Int
    var work: UInt64
    var outcome: _SummaryOutcome

    def status_label(self) -> String:
        return _match(
            self.outcome,
            lambda (s: _SummarySucceeded) -> String: _success_status(s.status).label(),
            lambda (x: _SummaryNoMatch) -> String: String("no_match"),
            lambda (x: _SummaryExhausted) -> String: String("resource_exhausted"),
            lambda (x: _SummaryErrored) -> String: String("error"),
        )


@fieldwise_init
struct _DagReport(OnceUnary):
    # Send a finished candidate's summary to the coordinator.
    var queue: Queue[_DagSummary]
    comptime Arg = _DagSummary
    comptime Out = IO[NoneType, Never]

    def call_once(deinit self, var summary: _DagSummary) -> IO[NoneType, Never]:
        return self.queue.offer[Never](summary^)


@fieldwise_init
struct _DagDrop(OnceUnary):
    # A supervised worker is never joined: its result arrives on the queue.
    comptime Arg = Fiber[NoneType, Never]
    comptime Out = NoneType

    def call_once(deinit self, var fiber: Fiber[NoneType, Never]) -> NoneType:
        return None


@fieldwise_init
struct _DagSpawn(OnceUnary):
    # Start one worker under the supervisor.
    var supervisor: Supervisor[Never]
    var worker: IO[NoneType, Never]
    comptime Arg = NoneType
    comptime Out = IO[NoneType, Never]

    def call_once(deinit self, var unit: NoneType) -> IO[NoneType, Never]:
        return self.supervisor.supervise(self.worker^).map(_DagDrop())


@fieldwise_init
struct _SelectedSuccess(Copyable):
    var index: Int
    var summaries: List[_DagSummary]


@fieldwise_init
struct _SelectedError(Copyable):
    var index: Int
    var summaries: List[_DagSummary]


@fieldwise_init
struct _AllFailed(Copyable):
    var summaries: List[_DagSummary]


@fieldwise_init
struct _DeadlineExpired(ImplicitlyCopyable):
    pass


struct _SelectionForm(Data):
    comptime Layer[R: Value] = Cases[_SelectedSuccess, _SelectedError, _AllFailed, _DeadlineExpired]


comptime _DagSelection = Choice[_SelectionForm]


struct _DagFrontier(Movable):
    # The coordinator's state: the lowest index without a decided failure,
    # and the outcomes received so far, by index.
    var next: Int
    var outcomes: List[Optional[_DagSummary]]

    def __init__(out self, count: Int):
        self.next = 0
        self.outcomes = List[Optional[_DagSummary]](capacity=count)
        for _ in range(count):
            self.outcomes.append(None)

    def _take_prefix(deinit self, last: Int) -> List[_DagSummary]:
        var summaries = List[_DagSummary]()
        for i in range(last + 1):
            summaries.append(self.outcomes[i].take())
        return summaries^

    def decided_success(deinit self, index: Int) -> _DagSelection:
        return _DagSelection(_SelectedSuccess(index, self^._take_prefix(index)))

    def decided_error(deinit self, index: Int) -> _DagSelection:
        return _DagSelection(_SelectedError(index, self^._take_prefix(index)))

    def decided_all_failed(deinit self, last: Int) -> _DagSelection:
        return _DagSelection(_AllFailed(self^._take_prefix(last)))


@fieldwise_init
struct _DagRecord(OnceUnary):
    # File a summary under its index and continue the loop.
    var state: _DagFrontier
    comptime Arg = _DagSummary
    comptime Out = ControlFlow[_DagSelection, _DagFrontier]

    def call_once(deinit self, var summary: _DagSummary) -> ControlFlow[_DagSelection, _DagFrontier]:
        var state = self.state^
        var index = summary.index
        state.outcomes[index] = summary^
        return ControlFlow[_DagSelection, _DagFrontier](Continue(state^))


@fieldwise_init
struct _DagCoordinate(Unary, Movable):
    # One step of the coordinator loop (tail_rec_m, no recursion): decide at
    # the frontier when its outcome is known, otherwise wait for one summary.
    var queue: Queue[_DagSummary]
    var stops: List[StopSignal]
    comptime Arg = _DagFrontier
    comptime Out = IO[ControlFlow[_DagSelection, _DagFrontier], Never]
    comptime Error = Never

    def call(self, var state: _DagFrontier) -> IO[ControlFlow[_DagSelection, _DagFrontier], Never]:
        comptime Step = ControlFlow[_DagSelection, _DagFrontier]
        var count = len(state.outcomes)
        if state.next == count:
            var last = count - 1
            return IO[Step, Never].pure(Step(Break(state^.decided_all_failed(last))))
        if not state.outcomes[state.next]:
            return self.queue.take[Never]().map(_DagRecord(state^))
        ref summary = state.outcomes[state.next].value()
        var index = state.next
        if summary.outcome.isa[_SummaryErrored]() or summary.outcome.isa[_SummarySucceeded]():
            # Every higher index stops at its next tactic step; release then
            # cancels them. No lower index is running: each reported.
            for j in range(index + 1, len(self.stops)):
                self.stops[j].request()
            var is_err = summary.outcome.isa[_SummaryErrored]()
            var decided = state^.decided_error(index) if is_err else state^.decided_success(index)
            return IO[Step, Never].pure(Step(Break(decided^)))
        state.next += 1
        return IO[Step, Never].pure(Step(Continue(state^)))


@fieldwise_init
struct _DagAfterSpawn(OnceUnary):
    var loop: IO[_DagSelection, Never]
    comptime Arg = NoneType
    comptime Out = IO[_DagSelection, Never]

    def call_once(deinit self, var unit: NoneType) -> IO[_DagSelection, Never]:
        return self.loop^


struct SearchOutcome(Movable):
    """What the search program decided, as plain data, before anything is committed."""

    var _selection: _DagSelection
    var _programs: List[TacticData]
    var _path: List[String]
    var _revision: UInt64
    var _allowance: UInt64

    def __init__(out self, var selection: _DagSelection, var programs: List[TacticData], var path: List[String],
                 revision: UInt64, allowance: UInt64):
        """Internal constructor; produced by the program of first_io.

        Args:
            selection: The coordinator's decision.
            programs: The candidate programs.
            path: The goal's path.
            revision: The goal's revision token.
            allowance: Each candidate's allowance.
        """
        self._selection = selection^
        self._programs = programs^
        self._path = path^
        self._revision = revision
        self._allowance = allowance

    def index(self) -> Int:
        """Read the decided index.

        Returns:
            The selected or failing candidate's index; -1 when every
            candidate failed or the deadline passed.
        """
        return _match(
            self._selection,
            lambda (s: _SelectedSuccess) -> Int: s.index,
            lambda (e: _SelectedError) -> Int: e.index,
            lambda (f: _AllFailed) -> Int: -1,
            lambda (d: _DeadlineExpired) -> Int: -1,
        )

    def statuses(self) -> List[String]:
        """Read the outcomes of the candidates up to the decided index, in order.

        Returns:
            Each candidate's status, or "error" for one that raised; every
            candidate when all failed; empty after the deadline.
        """
        def _collect(summaries: List[_DagSummary]) -> List[String]:
            var out = List[String](capacity=len(summaries))
            for i in range(len(summaries)):
                out.append(summaries[i].status_label())
            return out^

        return _match(
            self._selection,
            lambda (s: _SelectedSuccess) -> List[String]: _collect(s.summaries),
            lambda (e: _SelectedError) -> List[String]: _collect(e.summaries),
            lambda (f: _AllFailed) -> List[String]: _collect(f.summaries),
            lambda (d: _DeadlineExpired) -> List[String]: List[String](),
        )


@fieldwise_init
struct _DagFinish(OnceUnary):
    var programs: List[TacticData]
    var path: List[String]
    var revision: UInt64
    var allowance: UInt64
    comptime Arg = _DagSelection
    comptime Out = SearchOutcome

    def call_once(deinit self, var selection: _DagSelection) -> SearchOutcome:
        return SearchOutcome(selection^, self.programs^, self.path^, self.revision, self.allowance)
