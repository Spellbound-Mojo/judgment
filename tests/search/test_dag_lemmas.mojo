"""Lemma jobs over a session (`dag_check_lemmas_sequential`).

Covered: registering identity, constant, weakened (via dependency fact), named
(by name lookup), and axiomatic lemmas in job order, each by `REPLAY`; a
failing job rolls back everything including earlier jobs' names and rows (G9),
with errors prefixed by index and name; refusals before anything runs
(`UNSUPPORTED` for 2 to 32 workers, `SHAPE` "1 to 32" for 0 or 33, duplicate names, later dependencies, taken names).
"""
from std.testing import assert_equal, assert_true

from judgment_shell import Expr, Fact, LibError, LibErrorKind, Proof, Session, TacticData, implies
from judgment_search import LemmaJob, SearchEvidence
from judgment_search._dag_lemmas import dag_check_lemmas_sequential
from search.support.lemma_jobs import absent, jobs, prove_identity, prove_weakened, st_axiomatic, st_identity, st_weakened


def st_unknown(s: Session) raises LibError -> Expr:
    return implies(s.import_symbol("R"), s.import_symbol("P"))


def _rows(s: Session) raises -> UInt64:
    return s._state[].ws[][].view().top()


def _err(e: LibError) -> String:
    return String(e.kind, ": ", e.message)


def prove_wrongly(mut proof: Proof, uses: List[Fact]) raises LibError:
    proof.exact(uses[0])


def run() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    _ = s.axiom("ax", P)

    # 1. Statements registered in job order, each by replay.
    var report = dag_check_lemmas_sequential(s, jobs())
    var facts = report.facts()
    assert_equal(len(facts), 5, "one lemma per job")
    var expected_stmts: List[Expr] = [
        implies(P, P),
        implies(P, implies(Q, P)),
        implies(Q, implies(P, P)),
        implies(Q, implies(P, P)),
        implies(Q, P),
    ]
    for i in range(len(facts)):
        assert_true(facts[i].statement().same_as(expected_stmts[i]), String("lemma ", i))
        assert_true(report.evidence()[i] == SearchEvidence.REPLAY, "registered by running its proof")
    _ = s.fact("weakened")
    print("dag lemmas: lemmas registered in job order, by replay")

    # 2. A failing job registers nothing, earlier jobs included.
    var failing: List[LemmaJob] = [
        LemmaJob("first_ok", st_identity, prove_identity, 2000),
        LemmaJob("second_bad", st_axiomatic, prove_wrongly, 2000, ["first_ok"]),
    ]
    var rows = _rows(s)
    var message = String()
    try:
        _ = dag_check_lemmas_sequential(s, failing)
    except e:
        message = String(e.message)
    assert_true(message.startswith("lemma 1 (second_bad): "), String("prefixed: ", message))
    assert_true(absent(s, "first_ok"), "the earlier job's lemma is rolled back")
    assert_true(absent(s, "second_bad"), "the failing job registers nothing")
    assert_equal(_rows(s), rows, "the session's rows are as before")
    # A statement that cannot be built, at job 0.
    var unbuilt: List[LemmaJob] = [LemmaJob("unbuilt", st_unknown, prove_identity, 2000)]
    message = String()
    try:
        _ = dag_check_lemmas_sequential(s, unbuilt)
    except e:
        message = _err(e)
    assert_true(message.startswith("NO_MATCH: lemma 0 (unbuilt): "), String("prefixed: ", message))
    assert_true(absent(s, "unbuilt"), "nothing registered")
    assert_equal(_rows(s), rows, "the session's rows are as before")
    print("dag lemmas: a failing job registers nothing")

    # 3. Refusals before anything runs.
    var kinds = List[String]()
    var duplicate: List[LemmaJob] = [
        LemmaJob("x", st_identity, prove_identity, 1),
        LemmaJob("x", st_identity, prove_identity, 1),
    ]
    var later: List[LemmaJob] = [
        LemmaJob("y", st_weakened, prove_weakened, 1, ["z"]),
        LemmaJob("z", st_identity, prove_identity, 1),
    ]
    var taken: List[LemmaJob] = [LemmaJob("identity", st_identity, prove_identity, 1)]
    for which in range(7):
        try:
            if which == 0:
                _ = dag_check_lemmas_sequential(s, jobs(), 2)
            elif which == 4:
                _ = dag_check_lemmas_sequential(s, jobs(), 32)
            elif which == 5:
                _ = dag_check_lemmas_sequential(s, jobs(), 33)
            elif which == 6:
                _ = dag_check_lemmas_sequential(s, jobs(), 0)
            elif which == 1:
                _ = dag_check_lemmas_sequential(s, duplicate)
            elif which == 2:
                _ = dag_check_lemmas_sequential(s, later)
            else:
                _ = dag_check_lemmas_sequential(s, taken)
            kinds.append("none")
        except e:
            kinds.append(String(e.kind))
            if which >= 5:
                assert_true("1 to 32" in e.message, String("worker range named: ", e.message))
    var expected: List[String] = ["UNSUPPORTED", "SHAPE", "SHAPE", "SHAPE", "UNSUPPORTED", "SHAPE", "SHAPE"]
    for i in range(len(expected)):
        assert_equal(kinds[i], expected[i], String("refusal ", i))
    assert_true(absent(s, "x") and absent(s, "y") and absent(s, "z"), "refusals register nothing")
    print("dag lemmas: workers 0/2/32/33, duplicate names, later dependencies and taken names refused")
    print("test_dag_lemmas: ok")


def main() raises:
    run()
