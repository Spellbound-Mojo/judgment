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
from fp.callables import OnceThunk, OnceUnary, Unary
from fp.data import Err, Ok, Result
from fp.effects import EffectFailure, ThreadTransferable, fold_outcome
from fp.effects.async_runtime import IO, IORuntimeConfig, run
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
struct _LemmaBatch(Movable):
    # One continuation owns staging. Workers own only its child forks, and the
    # continuation resumes after par_traverse_n has joined every child.
    var plan: LemmaPlan
    var names: List[String]
    var deps: List[List[Int]]
    var first: Int

    def finish(deinit self, var error: Optional[LibError] = None) -> LemmaOutcomes:
        var staging = self.plan._staging.take()
        var spent = self.plan._allowance - staging.work_remaining()
        if error:
            return LemmaOutcomes(self.names^, Err(_LemmaFailure(error.take(), self.first, spent)))
        return LemmaOutcomes(self.names^, Ok(staging^))


@fieldwise_init
struct _IntegrateWave(OnceThunk):
    var batch: _LemmaBatch
    var end: Int
    var results: List[_DagJobOutcome]
    comptime Out = IO[LemmaOutcomes, Never]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var end = self.end
        var batch = self.batch^
        var results = self.results^
        var staging = batch.plan._staging.take().take()
        var error: Optional[LibError] = None
        try:
            var spent: UInt64 = 0
            for i in range(len(results)):
                spent += results[i].work
            staging.spend(spent)
            results.reverse()
            for i in range(batch.first, end):
                var result = results.pop()
                try:
                    result^.integrate_into(staging, batch.names[i])
                except e:
                    error = _prefixed(e, i, batch.names[i])
                    batch.first = i
                    break
        except e:
            error = e^
        results.clear()
        batch.plan._staging = ForkUnit(staging^)
        if error:
            return Self.Out.pure(batch^.finish(error^))
        batch.first = end
        return IO[Self.Out, Never].blocking(_NextWave(batch^)).flat_map(_continue_lemmas)


def _continue_lemmas(var program: IO[LemmaOutcomes, Never]) -> IO[LemmaOutcomes, Never]:
    return program^


@fieldwise_init
struct _JoinWave(OnceUnary):
    var batch: _LemmaBatch
    var end: Int
    comptime Arg = List[_DagJobOutcome]
    comptime Out = IO[LemmaOutcomes, Never]
    comptime Error = Never

    def call_once(deinit self, var results: List[_DagJobOutcome]) -> Self.Out:
        var end = self.end
        return IO[Self.Out, Never].blocking(_IntegrateWave(self.batch^, end, results^)).flat_map(_continue_lemmas)


@fieldwise_init
struct _NextWave(OnceThunk):
    var batch: _LemmaBatch
    comptime Out = IO[LemmaOutcomes, Never]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var batch = self.batch^
        if batch.first == len(batch.plan._jobs):
            return Self.Out.pure(batch^.finish())
        var first = batch.first
        var end = first + 1
        # Fixed wave cuts retain the result and work contract for every worker count.
        while end < len(batch.plan._jobs) and end - first < MAX_WORKERS:
            var ready = True
            for dep_idx in batch.deps[end]:
                if dep_idx >= first:
                    ready = False
                    break
            if not ready:
                break
            end += 1
        var staging = batch.plan._staging.take().take()
        var units = List[_RunJob](capacity=end - first)
        var error: Optional[LibError] = None
        try:
            var allowance: UInt64 = 0
            var copying = staging.fork_cost()
            for i in range(first, end):
                var amount = batch.plan._jobs[i].work
                if amount > UInt64.MAX - copying or amount + copying > UInt64.MAX - allowance:
                    raise LibError(LibErrorKind.LIMIT, "lemma batch allowance overflow")
                allowance += amount + copying
            if allowance > staging.work_remaining():
                raise LibError(LibErrorKind.LIMIT, "lemma batch exceeds the remaining allowance")
            var dep_graph = _LemmaDepsGraph(batch.deps)
            # Memo storage stays on this blocking worker; its raw allocation
            # never crosses the runtime's erased continuation boundary.
            var scratch = GraphScratch[UInt8]()
            for i in range(first, end):
                var needed = List[Bool](length=i, fill=False)
                var visitor = _LemmaNeededVisitor(i, needed)
                dag_visit_memoized(dep_graph, i, visitor, scratch)
                var hidden = List[String]()
                for k in range(first):
                    if not needed[k]:
                        hidden.append(batch.names[k])
                var unit = ForkUnit.prepare(staging, batch.plan._jobs[i].work, hidden)
                units.append(_RunJob(unit^, batch.plan._jobs[i].copy()))
        except e:
            error = e^
        batch.plan._staging = ForkUnit(staging^)
        if error:
            units.clear()
            return Self.Out.pure(batch^.finish(error^))
        var workers = batch.plan._workers
        return par_traverse_n(workers, units^, _SpawnJob()).flat_map(_JoinWave(batch^, end))


@fieldwise_init
struct _StartLemmas(OnceThunk):
    var plan: Optional[LemmaPlan]
    comptime Out = IO[LemmaOutcomes, Never]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var plan = self.plan.take()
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
        var batch = _LemmaBatch(plan^, names^, deps^, 0)
        return IO[Self.Out, Never].blocking(_NextWave(batch^)).flat_map(_continue_lemmas)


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
        The IO; domain failures retain their LibError in the ordered batch
        result. Cancellation propagates through the caller's runtime, which
        drains started workers before the staging fork is released. Native
        proof callbacks must return before draining can complete; they must
        terminate and respect their work bounds. Only preparation is charged
        if cancellation returns no batch outcome to commit.
    """
    return IO[IO[LemmaOutcomes, Never], Never].blocking(_StartLemmas(Optional(plan^))).flat_map(_continue_lemmas)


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


def _joined_lemmas(var outcomes: LemmaOutcomes) -> LemmaOutcomes:
    return outcomes^


def _impossible_lemma_failure(var failure: EffectFailure[Never]) -> LemmaOutcomes:
    # A nonempty collection of Never cannot contain a native execution error.
    var errors = failure^.into_errors().into_list()
    errors.pop()


def _canceled_lemmas() raises LibError -> LemmaOutcomes:
    # Compatibility mapping at the synchronous API boundary. lemmas_io retains
    # cancellation as cancellation in its caller's Outcome.
    raise LibError(LibErrorKind.LIMIT, "the lemma program was cancelled")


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
    var lemma_outcomes = fold_outcome(outcome^, _joined_lemmas, _impossible_lemma_failure, _canceled_lemmas)
    return commit_lemmas(d, jobs, lemma_outcomes^)
