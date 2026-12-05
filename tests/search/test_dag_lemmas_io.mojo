"""Concurrent lemma jobs over forks of a session (`check_lemmas`).

The jobs run through `check_lemmas` and its sequential reference, and all must
register the same statements, in job order, each by `ADOPTION`, for 1, 2, 4 and 32
workers on the current-thread and work-stealing profiles (XG1); 0 and 33 workers
are refused with `SHAPE`. A job that
looks an earlier job up by name without declaring it fails in its fork
(`NO_MATCH`), prefixed with its index and name, and nothing is registered; a
job whose allowance its proof exceeds fails with `LIMIT`; the session's rows
are then as before the check (G9).
"""
from std.testing import assert_equal, assert_true

from fp.effects.async_runtime import IORuntimeConfig, Profile
from judgment_core import ErrorKind
from judgment_shell import Expr, Fact, LibError, LibErrorKind, Proof, Session, TacticData, forall, implies
from judgment_search import LemmaJob, SearchEvidence, check_lemmas
from judgment_search._dag_lemmas import dag_check_lemmas_sequential
from search.support.lemma_jobs import absent, identity_program, jobs, prove_by_name, prove_identity, st_identity, st_weakened


def stealing(workers: Int) raises -> IORuntimeConfig:
    var config = IORuntimeConfig()
    config.profile = Profile.work_stealing(workers)
    return config^


def current() -> IORuntimeConfig:
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    return config^


def st_generic(s: Session) raises LibError -> Expr:
    var alpha = s.type_var("LemmaAlpha")
    var x = s.bound_var("lemma.x", alpha)
    return forall(x, x == x)


def prove_generic(mut proof: Proof, uses: List[Fact]) raises LibError:
    _ = proof.intro_var("x")
    proof.rfl()


def prove_heavy(mut proof: Proof, uses: List[Fact]) raises LibError:
    var program = TacticData.skip()
    for _ in range(30000):
        program = program.then(TacticData.skip())
    var report = proof.by(proof.compile(program.then(identity_program())))
    if report.status() == "resource_exhausted":
        raise LibError(LibErrorKind.LIMIT, "the proof ran out of its allowance")


def refuse_typed(mut proof: Proof, uses: List[Fact]) raises LibError:
    raise LibError.from_kind(ErrorKind.SIDE_CONDITION, "retained kernel diagnostic")


def _texts(facts: List[Fact]) raises -> List[String]:
    var out = List[String]()
    for f in facts:
        out.append(f.format())
    return out^


def _session() raises -> Session:
    var s = Session(work=UInt64(1) << 40)
    var P = s.prop("P")
    _ = s.prop("Q")
    _ = s.axiom("ax", P)
    return s^


def run() raises:
    # The sequential reference.
    var s0 = _session()
    var expected = _texts(dag_check_lemmas_sequential(s0, jobs()).facts())
    assert_equal(len(expected), 5)

    # Every worker count and profile.
    var settings: List[Tuple[Int, Int]] = [(1, 0), (2, 0), (4, 0), (32, 0), (2, 2), (4, 4), (32, 4)]
    for setting in settings:
        var s = _session()
        var config = current() if setting[1] == 0 else stealing(setting[1])
        var report = check_lemmas(s, jobs(), setting[0], config)
        assert_true(_texts(report.facts()) == expected, String("workers ", setting[0], " profile ", setting[1]))
        for e in report.evidence():
            assert_true(e == SearchEvidence.ADOPTION)
        _ = s.fact("named")
    print("dag lemmas io: every worker count and profile registers the reference lemmas, in job order")

    # Inferred type parameters survive transfer: this is a generic theorem,
    # never a captured monomorphic judgment at the worker's signature.
    for workers in [1, 4]:
        var generic = _session()
        var batch: List[LemmaJob] = [LemmaJob("generic.identity", st_generic, prove_generic, 10000)]
        var report = check_lemmas(generic, batch, workers, current())
        var fact = report.facts()[0]
        assert_true(not fact._captured)
        var cited = generic.cite(fact, [generic.prop_type()])
        assert_true("x" in cited.statement().format())

    # A worker count outside 1 to 32 is a shape error, before anything runs.
    for workers in [0, 33]:
        var s = _session()
        var refused = String()
        var config = current()
        try:
            _ = check_lemmas(s, jobs(), workers, config)
        except e:
            refused = String(e.kind, ": ", e.message)
        assert_true(refused.startswith("SHAPE: ") and "1 to 32" in refused, String("workers ", workers, ": ", refused))
        assert_true(absent(s, "identity"), "nothing registered")
    print("dag lemmas io: 0 and 33 workers refused with SHAPE")

    # An undeclared dependency is not in the job's fork; a failure registers nothing.
    var s = _session()
    var rows = s._state[].ws[][].view().top()
    var undeclared: List[LemmaJob] = [
        LemmaJob("identity", st_identity, prove_identity, 2000),
        LemmaJob("named", st_weakened, prove_by_name, 2000),
    ]
    var message = String()
    var hoisted_250 = stealing(2)
    try:
        _ = check_lemmas(s, undeclared, 2, hoisted_250)
    except e:
        message = String(e.kind, ": ", e.message)
    assert_true(message.startswith("NO_MATCH: lemma 1 (named): "), String("not visible in its fork: ", message))
    assert_true(absent(s, "identity") and absent(s, "named"), "nothing registered")
    assert_equal(s._state[].ws[][].view().top(), rows, "the session's rows are as before")

    # A job's allowance is its own: enough to open its fork, not for its proof.
    var heavy: List[LemmaJob] = [LemmaJob("heavy", st_identity, prove_heavy, 20000)]
    message = String()
    var hoisted_limit = stealing(2)
    try:
        _ = check_lemmas(s, heavy, 1, hoisted_limit)
    except e:
        message = String(e.kind, ": ", e.message)
    assert_true(message.startswith("LIMIT: lemma 0 (heavy): "), String("its own allowance, in its fork: ", message))
    assert_true(absent(s, "heavy"), "nothing registered")
    print("dag lemmas io: undeclared dependencies and allowances are each job's own; a failure registers nothing")
    var refused: List[LemmaJob] = [
        LemmaJob("first_ok", st_identity, prove_identity, 20000),
        LemmaJob("typed_refusal", st_identity, refuse_typed, 20000, [String("first_ok")]),
    ]
    var failed = False
    var before_work = s.work_remaining()
    try:
        _ = check_lemmas(s, refused, 2, current())
    except error:
        failed = True
        assert_true(error.kind == LibErrorKind.KERNEL)
        assert_true(error.kernel_kind.value() == ErrorKind.SIDE_CONDITION)
        assert_equal(error.message, "lemma 1 (typed_refusal): retained kernel diagnostic")
    assert_true(failed, "the later wave reached the rejecting proof callback")
    assert_true(absent(s, "first_ok") and absent(s, "typed_refusal"))
    assert_true(s.work_remaining() < before_work, "failed work is charged")
    print("test_dag_lemmas_io: ok")


def main() raises:
    run()
