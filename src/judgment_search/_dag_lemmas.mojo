"""Lemma job descriptions and direct sequential authoring as a reference.

The concurrent API computes each callback once in a private fork, transfers
checked proof work, and adopts the completed staging result. This module's
reference authors directly in the parent under one rollback snapshot.
"""

from std.collections import Dict
from judgment_shell import Expr, Fact, LibError, LibErrorKind, Proof, Session
from ._search_common import MAX_WORKERS, SearchEvidence

comptime MAX_JOBS = 4096
"""The most jobs one check accepts."""

comptime LemmaStatement = def(Session) thin raises LibError -> Expr
"""A job's closed statement, built in the session."""

comptime LemmaProof = def(mut Proof, List[Fact]) thin raises LibError -> None
"""A job's proof: given the draft, its goal stated, and the facts of the declared dependencies, in order."""


struct LemmaJob(Copyable, Movable):
    """One lemma to check: its name, statement, proof, allowance and dependencies."""

    var name: String
    """The name it is registered under; new to the session and unique among the jobs."""
    var statement: LemmaStatement
    """Its closed statement."""
    var prove: LemmaProof
    """Its proof."""
    var work: UInt64
    """Its private fork allowance, opening included; checked dependencies are reused.
    The sequential reference checks it for overflow only."""
    var uses: List[String]
    """The names of earlier jobs whose lemmas the proof uses, in the order of its facts."""

    def __init__(out self, name: String, statement: LemmaStatement, prove: LemmaProof, work: UInt64,
                 uses: List[String] = List[String]()):
        """Describe a job.

        Args:
            name: The lemma's name.
            statement: Its statement.
            prove: Its proof.
            work: Its allowance.
            uses: Earlier jobs it depends on.
        """
        self.name = name
        self.statement = statement
        self.prove = prove
        self.work = work
        self.uses = uses.copy()


struct LemmaReport(Movable):
    """The registered lemmas, in job order, with how each was accepted."""

    var _facts: List[Fact]
    var _evidence: List[SearchEvidence]

    def __init__(out self, var facts: List[Fact], var evidence: List[SearchEvidence]):
        """Internal constructor; produced by `dag_check_lemmas`.

        Args:
            facts: The registered lemmas.
            evidence: How each was accepted.
        """
        self._facts = facts^
        self._evidence = evidence^

    def facts(self) -> List[Fact]:
        """One fact per job, in job order, each also registered under its name."""
        return self._facts.copy()

    def evidence(self) -> List[SearchEvidence]:
        """How each lemma was accepted: concurrent `ADOPTION` or direct `REPLAY`."""
        return self._evidence.copy()


def _prefixed(error: LibError, index: Int, name: String) -> LibError:
    var result = error.copy()
    result.message = String("lemma ", index, " (", name, "): ", error.message)
    return result^


def _validate(jobs: List[LemmaJob], workers: Int) raises LibError:
    # Before any lookup: the worker count, the capacity, unique nonempty names,
    # dependencies on earlier jobs at most once each, and allowances that do not overflow. Charges nothing.
    if workers < 1 or workers > MAX_WORKERS:
        raise LibError(LibErrorKind.SHAPE, "a check runs 1 to 32 jobs at once")
    if len(jobs) > MAX_JOBS:
        raise LibError(LibErrorKind.LIMIT, "lemma job capacity exhausted")
    var position = Dict[String, Int]()
    var total = UInt64(0)
    for i in range(len(jobs)):
        ref job = jobs[i]
        if job.name.byte_length() == 0 or job.name in position:
            raise LibError(LibErrorKind.SHAPE, "lemma names must be nonempty and unique")
        var seen = Dict[String, Bool]()
        for dependency in job.uses:
            if dependency not in position or dependency in seen:
                raise LibError(LibErrorKind.SHAPE, String("lemma ", job.name, " depends on ", dependency,
                                                          ", which is not an earlier job or is repeated"))
            seen[dependency] = True
        position[job.name] = i
        if job.work > UInt64.MAX - total:
            raise LibError(LibErrorKind.LIMIT, "the jobs' allowances exceed the session's allowance")
        total += job.work


def _taken(d: Session, jobs: List[LemmaJob]) raises LibError:
    # Each name new to the session: a lookup, charged.
    for job in jobs:
        var taken = True
        try:
            _ = d.fact(job.name)
        except error:
            if error.kind != LibErrorKind.NO_MATCH:
                raise error^
            taken = False
        if taken:
            raise LibError(LibErrorKind.SHAPE, String("the session already has a theorem named ", job.name))


def _check(d: Session, jobs: List[LemmaJob], workers: Int) raises LibError:
    _validate(jobs, workers)
    _taken(d, jobs)


def _author(d: Session, job: LemmaJob) raises LibError -> Fact:
    # One job authored as sequential authoring does: its dependencies looked up by name, stated, proved, registered.
    var uses = List[Fact]()
    for dependency in job.uses:
        uses.append(d.fact(dependency))
    var draft = d.theorem(job.name, job.statement(d))
    job.prove(draft, uses)
    return draft.finish()


def _register(d: Session, jobs: List[LemmaJob]) raises LibError -> LemmaReport:
    # Every job authored in job order under one snapshot, rolled back on any failure.
    var snapshot = d.snapshot()
    var facts = List[Fact]()
    var evidence = List[SearchEvidence]()
    for i in range(len(jobs)):
        try:
            facts.append(_author(d, jobs[i]))
            evidence.append(SearchEvidence.REPLAY)
        except error:
            var failed = _prefixed(error, i, jobs[i].name)
            try:
                d.rollback(snapshot)
            except undone:
                # A statement or proof that forked the session or left a transaction open keeps the snapshot from
                # being restored: the earlier lemmas then stay registered, and the error says so.
                var combined = failed.copy()
                combined.message = String(failed.message, "; and the session could not be returned to its state",
                                          " before the check: ", undone.message)
                raise combined^
            raise failed^
    return LemmaReport(facts^, evidence^)


def dag_check_lemmas_sequential(d: Session, jobs: List[LemmaJob],
                                workers: Int = 1) raises LibError -> LemmaReport:
    """Prove and register lemma jobs in job order without forks; on any failure register nothing.

    Args:
        d: The session.
        jobs: The jobs, in order.
        workers: Must be 1: the forked check is `dag_check_lemmas`.

    Returns:
        The registered lemmas.

    Raises:
        LibError: `UNSUPPORTED` for more than one worker; `SHAPE` for a worker count outside 1 to `MAX_WORKERS` (32), a bad or taken
            name, or a dependency that is not an earlier job; `LIMIT` for more than 4,096 jobs or allowances that
            overflow; the first failing job's error, prefixed with its index and name. The session is then as before
            the call (a refusal before the names are looked up charges nothing).
    """
    if workers != 1 and workers >= 1 and workers <= MAX_WORKERS:
        raise LibError(LibErrorKind.UNSUPPORTED,
                       "the sequential reference runs one job at a time: use dag_check_lemmas")
    _check(d, jobs, workers)
    return _register(d, jobs)
