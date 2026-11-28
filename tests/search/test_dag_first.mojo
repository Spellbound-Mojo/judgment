"""The sequential first-success search over a session (`dag_first_sequential`).

Covered: a success after a failure; no success (`no_match`, index -1); every
candidate exhausting its allowance (`resource_exhausted`), which changes
neither the draft nor the session's rows (G9); a candidate that raises, after
one that failed (its error, prefixed with its index, and the draft unchanged);
an error at index 0 before a success; `progress` and `no_change` as successes;
a finished draft refused up front; allowance covering preparation; and refusals
before any attempt (`UNSUPPORTED`, `SHAPE`, `LIMIT`).
"""
from std.testing import assert_equal, assert_true

from judgment_shell import LibError, LibErrorKind, Session, TacticData, implies
from judgment_search import SearchEvidence, SearchLimits, SearchResult
from judgment_search._dag_first import dag_first_sequential


def _rows(s: Session) raises -> UInt64:
    return s._state[].ws[][].view().top()


def _err(e: LibError) -> String:
    return String(e.kind, ": ", e.message)


def run() raises:
    var s = Session()
    var P = s.prop("P")
    var one = SearchLimits(1)

    # 1. A success after a failure: split fails on an implication, then intro; split; assumption solves.
    var programs: List[TacticData] = [
        TacticData.split(),
        TacticData.intro("h").then(TacticData.split()).then(TacticData.assumption()),
    ]
    var p1 = s.theorem("both", implies(P, P & P))
    var r1 = dag_first_sequential(p1, programs, 100000, one)
    assert_equal(r1.index(), 1)
    assert_equal(r1.status(), "solved")
    assert_equal(len(r1.goals()), 0)
    assert_true(r1.statuses() == List[String](["no_match", "solved"]))
    assert_true(r1.evidence() == SearchEvidence.REPLAY, "the attempt in the draft is the replay")
    assert_true(p1.finish().statement().same_as(implies(P, P & P)))
    print("dag first: the lowest-index success is committed")

    # 2. No success: both candidates fail with no_match; nothing changes.
    var none: List[TacticData] = [TacticData.split(), TacticData.choose_left()]
    var p2 = s.theorem("identity", implies(P, P))
    var rows = _rows(s)
    var r2 = dag_first_sequential(p2, none, 100000, one)
    assert_equal(r2.index(), -1)
    assert_equal(r2.status(), "no_match")
    assert_true(r2.statuses() == List[String](["no_match", "no_match"]))
    assert_equal(_rows(s), rows, "failed attempts leave the session's rows")

    # 3. Every candidate exhausts its allowance.
    var looping: List[TacticData] = [TacticData.intro("h").then(TacticData.split()).then(TacticData.assumption())]
    var r3 = dag_first_sequential(p2, looping, 1, one)
    assert_equal(r3.index(), -1)
    assert_equal(r3.status(), "resource_exhausted")
    assert_equal(_rows(s), rows, "an exhausted attempt leaves the session's rows")

    # 4. An error after a failure: compiler rejects a negative repeat bound.
    var erring: List[TacticData] = [TacticData.split(), TacticData.skip().repeat(-1)]
    var message = String()
    try:
        _ = dag_first_sequential(p2, erring, 100000, one)
    except e:
        message = _err(e)
    assert_true(message.startswith("SHAPE: candidate 1: "), String("the erring candidate, prefixed: ", message))
    assert_equal(_rows(s), rows, "the draft is unchanged after an error")

    # 5. The identity, then solved by its second program; the draft is still open and solvable.
    var solve: List[TacticData] = [TacticData.choose_left(), TacticData.intro("h").then(TacticData.exact("h"))]
    var r_solve = dag_first_sequential(p2, solve, 100000, one)
    assert_equal(r_solve.index(), 1)
    assert_equal(r_solve.status(), "solved")
    assert_true(p2.finish().statement().same_as(implies(P, P)))
    print("dag first: no success, exhaustion and errors change nothing")

    # 6. An error at index 0 before a success: refused (SHAPE), prefixed, draft unchanged.
    var p4 = s.theorem("erring", implies(P, P))
    var bad: List[TacticData] = [TacticData.skip().repeat(-1), TacticData.intro("h").then(TacticData.exact("h"))]
    var before = p4.format()
    var new_error = String()
    try:
        _ = dag_first_sequential(p4, bad, 100000, one)
    except e:
        new_error = _err(e)
    assert_true(new_error.startswith("SHAPE: candidate 0: "), String("the new error: ", new_error))
    assert_equal(p4.format(), before, "the draft is unchanged after an error at index 0")

    # 7. progress and no_change are successes: progress selects the goal it leaves.
    var p5 = s.theorem("progress", implies(P, P & P))
    var stepping: List[TacticData] = [TacticData.split(), TacticData.intro("h")]
    var r5 = dag_first_sequential(p5, stepping, 100000, one)
    assert_equal(r5.index(), 1)
    assert_equal(r5.status(), "progress")
    assert_equal(len(r5.goals()), 1)
    var idle: List[TacticData] = [TacticData.skip()]
    var r6 = dag_first_sequential(p5, idle, 100000, one)
    assert_equal(r6.index(), 0)
    assert_equal(r6.status(), "no_change")

    # 8. The ceiling counts the replay: two allowances of 10 fit 25, but not with the replay's (LIMIT).
    var ceiling = String()
    try:
        _ = dag_first_sequential(p5, stepping, 10, SearchLimits(1, 1024, 25))
    except e:
        ceiling = String(e.kind)
    assert_equal(ceiling, "LIMIT", "the replay's allowance is in the ceiling")
    # A goal that is not outstanding is refused before any attempt, unprefixed, also with no candidates.
    var finished = String()
    try:
        _ = dag_first_sequential(p2, List[TacticData](), 100000, one)
    except e:
        finished = _err(e)
    assert_true(finished.startswith("SHAPE: ") and not finished.startswith("SHAPE: candidate"),
                String("a finished draft is refused up front: ", finished))
    # No candidates on an open goal: no_match.
    var p7 = s.theorem("empty", implies(P, P))
    var r7 = dag_first_sequential(p7, List[TacticData](), 100000, one)
    assert_equal(r7.index(), -1)
    assert_equal(r7.status(), "no_match")
    # The allowance pays for preparing the candidate (selecting its goal, compiling) as well as its attempt.
    var padded = TacticData.skip().then(TacticData.skip()).then(TacticData.skip()).then(TacticData.intro("h")).then(
        TacticData.exact("h"))
    var one_program: List[TacticData] = [padded]
    var measured = s.theorem("measured", implies(P, P))
    var full = dag_first_sequential(measured, one_program, 100000, one)
    assert_equal(full.status(), "solved")
    var needed = full.work()
    var exact = s.theorem("exact_allowance", implies(P, P))
    assert_equal(dag_first_sequential(exact, one_program, needed, one).status(), "solved",
                 "the work it reports suffices")
    var short = s.theorem("short_allowance", implies(P, P))
    var r_short = dag_first_sequential(short, one_program, needed - 1, one)
    assert_equal(r_short.status(), "resource_exhausted", "one unit less, preparation included, is too little")
    print("dag first: errors at index 0, progress, no_change, replay ceiling, finished goal and preparation allowance ok")

    # 9. Refusals before any attempt.
    var p3 = s.theorem("refused", implies(P, P))
    var kinds = List[String]()
    for limits in [SearchLimits(2), SearchLimits(1, deadline_ns=Optional(1000)), SearchLimits(0), SearchLimits(33),
                   SearchLimits(1, 1), SearchLimits(1, 1024, 10)]:
        try:
            _ = dag_first_sequential(p3, solve, 100000, limits)
            kinds.append("none")
        except e:
            kinds.append(String(e.kind))
    var expected: List[String] = ["UNSUPPORTED", "UNSUPPORTED", "SHAPE", "SHAPE", "LIMIT", "LIMIT"]
    for i in range(len(expected)):
        assert_equal(kinds[i], expected[i], String("refusal ", i))
    print("dag first: sequential worker, deadline, capacity and allowance checks passed")
    print("test_dag_first: ok")


def main() raises:
    run()
