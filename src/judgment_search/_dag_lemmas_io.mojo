"""Check each lemma once and integrate its proof DAG in dependency order.

One staging fork owns the batch, so failure changes no parent declarations.
Independent jobs run through fp_mojo on private forks. Each returns closed
checked proof work; the coordinator transfers its rows and registers its
name in source order. Later jobs reuse those checked dependencies. The parent
receives the staging fork only after every job has joined and succeeded.
"""
from std.collections import Dict
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile, run
from judgment_shell import Fact, ForkProof, ForkUnit, LibError, LibErrorKind, Session
from ._search_common import MAX_WORKERS, SearchEvidence
from ._dag_lemmas import LemmaJob, LemmaReport, _prefixed, _taken, _validate


@fieldwise_init
struct _DagJobOutcome(Movable, ThreadTransferable):
    var unit: ForkUnit
    var proof: Optional[ForkProof]
    var error: Optional[LibError]
    var work: UInt64


@fieldwise_init
struct _RunJob(OnceThunk, Movable, ThreadTransferable):
    var unit: ForkUnit
    var job: LemmaJob
    comptime Out = _DagJobOutcome
    comptime Error = Never

    @no_inline
    def call_once(deinit self) -> _DagJobOutcome:
        var unit = self.unit^
        var result: Optional[ForkProof] = None
        var error: Optional[LibError] = None
        try:
            result = unit.check_lemma(self.job.name, self.job.statement, self.job.prove, self.job.uses)
        except e:
            error = e^
        var spent = self.job.work - unit.work_remaining()
        return _DagJobOutcome(unit^, result^, error^, spent)


@fieldwise_init
struct _SpawnJob(Unary, Movable):
    comptime Arg = _RunJob
    comptime Out = IO[_DagJobOutcome, Never]
    comptime Error = Never

    def call(self, var job: _RunJob) -> Self.Out:
        return Self.Out.blocking(job^)


struct LemmaOutcomes(Movable, ThreadTransferable):
    """Joined batch result before the staging fork is merged into the parent."""
    var _staging: Optional[ForkUnit]
    var _names: List[String]
    var _error: Optional[LibError]
    var _failed: Int
    var _spent: UInt64

    def __init__(out self, var staging: ForkUnit, var names: List[String], var error: Optional[LibError],
                 failed: Int, spent: UInt64):
        """Internal; produced by `lemmas_io`.

        Args:
            staging: Joined staging fork.
            names: Original ordered job names.
            error: First refusal, if any.
            failed: Refused job's index, or -1.
            spent: Work consumed, including worker and fork costs.
        """
        self._staging = staging^
        self._names = names^
        self._error = error^
        self._failed = failed
        self._spent = spent

    def failed(self) -> Int:
        """Identify the first failing job.

        Returns:
            Its index, or -1 after success.
        """
        return self._failed


struct LemmaPlan(Movable, ThreadTransferable):
    """An isolated staging fork and validated jobs ready for bounded execution."""
    var _staging: Optional[ForkUnit]
    var _jobs: List[LemmaJob]
    var _workers: Int
    var _allowance: UInt64

    def __init__(out self, var staging: ForkUnit, var jobs: List[LemmaJob], workers: Int, allowance: UInt64):
        """Internal; use `prepare_lemmas`.

        Args:
            staging: Batch's isolated fork.
            jobs: Jobs in declaration order.
            workers: Concurrent jobs.
            allowance: Staging fork's original allowance.
        """
        self._staging = staging^
        self._jobs = jobs^
        self._workers = workers
        self._allowance = allowance

    def count(self) -> Int:
        """Count the prepared jobs.

        Returns:
            The number of jobs.
        """
        return len(self._jobs)


@fieldwise_init
struct _RunLemmas(OnceThunk, Movable, ThreadTransferable):
    var plan: Optional[LemmaPlan]
    comptime Out = LemmaOutcomes
    comptime Error = Never

    @no_inline
    def call_once(deinit self) -> LemmaOutcomes:
        var plan = self.plan.take()
        var staging = plan._staging.take().take()
        var names = List[String]()
        var position = Dict[String, Int]()
        for i in range(len(plan._jobs)):
            names.append(plan._jobs[i].name)
            position[plan._jobs[i].name] = i
        var error: Optional[LibError] = None
        var failed = -1
        var first = 0
        try:
            var config = IORuntimeConfig()
            config.profile = Profile.current_thread()
            config.max_blocking_threads = plan._workers
            config.report_unhandled_fiber_errors = False
            # This pool is distinct from the leaf running this coordinator.
            config.blocking_pool = BlockingPool(max_workers=plan._workers,
                                               idle_timeout=config.blocking_idle_timeout)
            while first < len(plan._jobs):
                var end = first + 1
                # Fixed cuts independent of worker count. Dependencies inside a
                # batch end it; their consumers start after ordered integration.
                while end < len(plan._jobs) and end - first < MAX_WORKERS:
                    var ready = True
                    for dependency in plan._jobs[end].uses:
                        if position.get(dependency).value() >= first:
                            ready = False
                            break
                    if not ready:
                        break
                    end += 1
                var allowance: UInt64 = 0
                var copying = staging.fork_cost()
                for i in range(first, end):
                    var amount = plan._jobs[i].work
                    if amount > UInt64.MAX - copying or amount + copying > UInt64.MAX - allowance:
                        raise Error("lemma batch allowance overflow")
                    allowance += amount + copying
                if allowance > staging.work_remaining():
                    raise Error("lemma batch exceeds the remaining allowance")
                var units = List[_RunJob]()
                for i in range(first, end):
                    var needed = List[Bool](length=i, fill=False)
                    for dependency in plan._jobs[i].uses:
                        needed[position.get(dependency).value()] = True
                    for k in range(i - 1, -1, -1):
                        if needed[k]:
                            for dependency in plan._jobs[k].uses:
                                needed[position.get(dependency).value()] = True
                    var hidden = List[String]()
                    for k in range(first):
                        if not needed[k]:
                            hidden.append(names[k])
                    var unit = ForkUnit.prepare(staging, plan._jobs[i].work, hidden)
                    units.append(_RunJob(unit^, plan._jobs[i].copy()))
                var outcome = run(par_traverse_n(plan._workers, units^, _SpawnJob()), config)
                if not outcome:
                    # A cancelled root has drained all leaves. Charge their
                    # admitted allowances when it cannot return exact work.
                    for i in range(first, end):
                        staging.spend(plan._jobs[i].work)
                    raise Error("lemma workers ended without outcomes")
                var settled = outcome.take()
                var results = settled^._take_ok()
                var spent: UInt64 = 0
                for k in range(len(results)):
                    spent += results[k].work
                staging.spend(spent)
                results.reverse()
                for i in range(first, end):
                    var result = results.pop()
                    if result.error:
                        error = _prefixed(result.error.value(), i, names[i])
                        failed = i
                        break
                    try:
                        _ = result.unit.integrate(staging, names[i], result.proof.take())
                    except e:
                        error = _prefixed(e, i, names[i])
                        failed = i
                        break
                if error:
                    break
                first = end
        except e:
            error = LibError(LibErrorKind.LIMIT, String("lemma batch: ", e))
            failed = first
        var spent = plan._allowance - staging.work_remaining()
        return LemmaOutcomes(ForkUnit(staging^), names^, error^, failed, spent)


def prepare_lemmas(d: Session, jobs: List[LemmaJob], workers: Int = 1) raises LibError -> LemmaPlan:
    """Validate jobs and create the isolated staging fork; callbacks have not run.

    Statements use vocabulary already declared on the parent. Callbacks may
    construct terms and proof steps, but must not add theory declarations or
    leave transactions open. Each dependency is an earlier job. The caller
    leaves the parent idle until execution has joined and commit has finished.

    Args:
        d: The parent session.
        jobs: Ordered names, statements, proofs, allowances and dependencies.
        workers: Concurrent proof workers, 1 to 32.

    Returns:
        An owned plan.

    Raises:
        LibError: Invalid jobs or workers, taken names, or insufficient work.
    """
    _validate(jobs, workers)
    _taken(d, jobs)
    var available = d.work_remaining()
    var copying = d.fork_cost()
    if copying >= available:
        raise LibError(LibErrorKind.LIMIT, "the staging fork exceeds the session's allowance")
    var allowance = available - copying
    var total: UInt64 = 0
    for job in jobs:
        if job.work > allowance - total:
            raise LibError(LibErrorKind.LIMIT, "the jobs' allowances exceed the session's allowance")
        total += job.work
    var staging = d.fork(allowance)
    return LemmaPlan(ForkUnit(staging^), jobs.copy(), workers, allowance)


def lemmas_io(var plan: LemmaPlan) -> IO[LemmaOutcomes, Never]:
    """Build a deferred, joined batch execution without changing the parent.

    Args:
        plan: Prepared jobs, consumed.

    Returns:
        The IO; failures are values in its ordered batch result.
    """
    return IO[LemmaOutcomes, Never].blocking(_RunLemmas(Optional(plan^)))


def commit_lemmas(d: Session, jobs: List[LemmaJob], var outcomes: LemmaOutcomes) raises LibError -> LemmaReport:
    """Merge the successful staging fork once; never rerun author callbacks.

    Args:
        d: Original parent, idle since preparation.
        jobs: Same ordered jobs.
        outcomes: Joined execution result, consumed.

    Returns:
        Facts in job order, with `ADOPTION` evidence.

    Raises:
        LibError: The first failed job, mismatched names or a refused merge.
            Worker work is charged on failure as well as success.
    """
    if len(jobs) != len(outcomes._names):
        raise LibError(LibErrorKind.SHAPE, "the jobs do not match the outcomes")
    for i in range(len(jobs)):
        if jobs[i].name != outcomes._names[i]:
            raise LibError(LibErrorKind.SHAPE, "the jobs do not match the outcomes")
    if outcomes._error:
        d.spend(outcomes._spent)
        raise outcomes._error.take()
    var staging = outcomes._staging.take().take()
    var snapshot = d.snapshot()
    try:
        d.merge(staging)
        var facts = List[Fact]()
        var evidence = List[SearchEvidence]()
        for job in jobs:
            facts.append(d.fact(job.name))
            evidence.append(SearchEvidence.ADOPTION)
        return LemmaReport(facts^, evidence^)
    except e:
        d.rollback(snapshot)
        raise e^


def check_lemmas(d: Session, jobs: List[LemmaJob], workers: Int = 1,
                 config: IORuntimeConfig = IORuntimeConfig()) raises LibError -> LemmaReport:
    """Check a dependency-ordered batch once, then adopt its checked proof DAG.

    Args:
        d: Parent session; callbacks see isolated forks.
        jobs: Ordered lemma jobs over existing vocabulary.
        workers: Concurrent proof workers, 1 to 32.
        config: Runtime used to execute the owned batch coordinator.

    Returns:
        The registered facts and adoption evidence.

    Raises:
        LibError: As preparation and commit; cancellation registers nothing.
    """
    var plan = prepare_lemmas(d, jobs, workers)
    var outcome = run(lemmas_io(plan^), config)
    if not outcome:
        raise LibError(LibErrorKind.LIMIT, "the lemma program was cancelled")
    var result = outcome.take()
    return commit_lemmas(d, jobs, result^._take_ok())
