"""Check each lemma once and integrate its proof DAG in dependency order.

One staging fork owns the batch, so failure changes no parent declarations.
Independent jobs run through fp_mojo on private forks. Each returns closed
checked proof work; the coordinator transfers its rows and registers its
name in source order. Later jobs reuse those checked dependencies. The parent
receives the staging fork only after every job has joined and succeeded.
"""
from std.collections import Dict
from std.memory import Pointer
from fp.adt import GraphScratch, GraphView, GraphVisitor, dag_visit_memoized
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.data import Err, Ok, Result
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile, run
from fp.matching import `match` as _match
from judgment_shell import Fact, ForkProof, ForkUnit, LibError, LibErrorKind, Session
from ._search_common import MAX_WORKERS, SearchEvidence
from ._dag_lemmas import LemmaJob, LemmaReport, _prefixed, _taken, _validate


@fieldwise_init
struct _DagJobOutcome(Movable, ThreadTransferable):
    var unit: ForkUnit
    var outcome: Result[ForkProof, LibError]
    var work: UInt64

    def integrate_into(deinit self, mut staging: Session, name: String) raises LibError:
        var unit = self.unit^
        var proof = self.outcome^.raise_on_err()
        _ = unit.integrate(staging, name, proof^)


@fieldwise_init
struct _RunJob(OnceThunk, Movable, ThreadTransferable):
    var unit: ForkUnit
    var job: LemmaJob
    comptime Out = _DagJobOutcome
    comptime Error = Never

    @no_inline
    def call_once(deinit self) -> _DagJobOutcome:
        var unit = self.unit^
        var outcome: Result[ForkProof, LibError]
        try:
            var proof = unit.check_lemma(self.job.name, self.job.statement, self.job.prove, self.job.uses)
            outcome = Ok(proof^)
        except e:
            outcome = Err(e^)
        var spent = self.job.work - unit.work_remaining()
        return _DagJobOutcome(unit^, outcome^, spent)


@fieldwise_init
struct _SpawnJob(Unary, Movable):
    comptime Arg = _RunJob
    comptime Out = IO[_DagJobOutcome, Never]
    comptime Error = Never

    def call(self, var job: _RunJob) -> Self.Out:
        return Self.Out.blocking(job^)


@fieldwise_init
struct _LemmaFailure(Movable):
    var error: LibError
    var failed: Int
    var spent: UInt64

    def spend_and_raise(deinit self, d: Session) raises LibError:
        var spent = self.spent
        var error = self.error^
        d.spend(spent)
        raise error^


struct _LemmaDepsGraph[o: ImmOrigin](GraphView):
    comptime Node = Int
    comptime Error = Never

    var deps: Pointer[List[List[Int]], Self.o]

    @always_inline
    def __init__(out self, ref [Self.o] deps: List[List[Int]]):
        self.deps = Pointer(to=deps)

    @always_inline
    def node_key(self, node: Int) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: Int) -> Int:
        return len(self.deps[][node])

    @always_inline
    def child(self, node: Int, index: Int) -> Int:
        return self.deps[][node][index]


struct _LemmaNeededVisitor[o: MutOrigin](GraphVisitor):
    comptime Node = Int
    comptime Error = Never

    var root: Int
    var needed: Pointer[List[Bool], Self.o]

    @always_inline
    def __init__(out self, root: Int, ref [Self.o] needed: List[Bool]):
        self.root = root
        self.needed = Pointer(to=needed)

    @always_inline
    def visit(mut self, node: Int) -> Bool:
        if node < self.root:
            self.needed[][node] = True
        return True


struct LemmaOutcomes(Movable, ThreadTransferable):
    """Joined batch result before the staging fork is merged into the parent."""
    var _names: List[String]
    var _outcome: Result[ForkUnit, _LemmaFailure]

    def __init__(out self, var names: List[String], var outcome: Result[ForkUnit, _LemmaFailure]):
        """Internal; produced by `lemmas_io`.

        Args:
            names: Original ordered job names.
            outcome: Joined staging fork on success, or the first refusal and total work spent.
        """
        self._names = names^
        self._outcome = outcome^

    def failed(self) -> Int:
        """Identify the first failing job.

        Returns:
            Its index, or -1 after success.
        """
        return _match(
            self._outcome,
            lambda (ok: Ok[ForkUnit]) -> Int: -1,
            lambda (e: Err[_LemmaFailure]) -> Int: e.value.failed,
        )

    def _take_outcome(deinit self) -> Result[ForkUnit, _LemmaFailure]:
        return self._outcome^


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
        var names = List[String](capacity=len(plan._jobs))
        var position = Dict[String, Int]()
        for i in range(len(plan._jobs)):
            names.append(plan._jobs[i].name)
            position[plan._jobs[i].name] = i
        var deps = List[List[Int]](capacity=len(plan._jobs))
        for i in range(len(plan._jobs)):
            var row = List[Int](capacity=len(plan._jobs[i].uses))
            for dependency in plan._jobs[i].uses:
                row.append(position.get(dependency).value())
            deps.append(row^)
        var dep_graph = _LemmaDepsGraph(deps)
        var dep_scratch = GraphScratch[UInt8]()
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
                    for dep_idx in deps[end]:
                        if dep_idx >= first:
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
                    var visitor = _LemmaNeededVisitor(i, needed)
                    dag_visit_memoized(dep_graph, i, visitor, dep_scratch)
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
                var results: List[_DagJobOutcome]
                try:
                    results = settled^.raise_on_err()
                except:
                    for i in range(first, end):
                        staging.spend(plan._jobs[i].work)
                    raise Error("lemma workers ended with a runtime failure")
                var spent: UInt64 = 0
                for k in range(len(results)):
                    spent += results[k].work
                staging.spend(spent)
                results.reverse()
                for i in range(first, end):
                    var result = results.pop()
                    try:
                        result^.integrate_into(staging, names[i])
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
        if error:
            return LemmaOutcomes(names^, Err(_LemmaFailure(error.take(), failed, spent)))
        return LemmaOutcomes(names^, Ok(ForkUnit(staging^)))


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
    var staging_unit: ForkUnit
    try:
        staging_unit = outcomes^._take_outcome().raise_on_err()
    except failure:
        failure^.spend_and_raise(d)
        return LemmaReport(List[Fact](), List[SearchEvidence]())
    var staging = staging_unit^.take()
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
    var lemma_outcomes: LemmaOutcomes
    try:
        lemma_outcomes = result^.raise_on_err()
    except:
        raise LibError(LibErrorKind.LIMIT, "the lemma program failed")
    return commit_lemmas(d, jobs, lemma_outcomes^)
