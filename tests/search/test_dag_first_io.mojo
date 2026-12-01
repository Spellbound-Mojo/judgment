"""Concurrent first-success search over forks of a session's draft (`first`).

Covered: `first` agrees with `dag_first_sequential`; the worker count and
runtime profile do not change the result or the work charged (1, 2 and 4
workers, current-thread and work-stealing); the lowest index wins, not the
fastest; progress is replayed with its goals; an error stops the search in
index order, prefixed; a deadline that has passed decides nothing and charges
every allowance; the ceiling is checked before any fork; a commit after the
draft changed is refused (`SHAPE`) and leaves the draft as it is.
"""
from std.testing import assert_equal, assert_true

from fp.effects.async_runtime import IORuntimeConfig, Profile, run as run_io
from judgment_shell import LibError, Session, TacticData, implies
from judgment_search import (
    SearchEvidence, SearchLimits, SearchOutcome, SearchResult, commit_first, first, first_io, prepare_first,
)
from judgment_search._dag_first import dag_first_sequential


def current() -> IORuntimeConfig:
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    return config^


def stealing(workers: Int) raises -> IORuntimeConfig:
    var config = IORuntimeConfig()
    config.profile = Profile.work_stealing(workers)
    return config^


def _same(a: SearchResult, b: SearchResult, what: String) raises:
    assert_equal(a.index(), b.index(), String(what, ": index"))
    assert_equal(a.status(), b.status(), String(what, ": status"))
    assert_true(a.goals() == b.goals(), String(what, ": goals"))
    assert_true(a.statuses() == b.statuses(), String(what, ": statuses"))
    assert_true(a.evidence() == b.evidence(), String(what, ": evidence"))


def _fresh() raises -> Session:
    var s = Session(work=UInt64(1) << 40)
    _ = s.prop("P")
    return s^


def mixed() -> List[TacticData]:
    return [
        TacticData.split(),
        TacticData.choose_left(),
        TacticData.intro("h").then(TacticData.split()).then(TacticData.assumption()),
    ]


def run() raises:
    var s = Session(work=UInt64(1) << 40)
    var P = s.prop("P")

    # 1. The sequential reference.
    var seq = s.theorem("both_sequential", implies(P, P & P))
    var reference = dag_first_sequential(seq, mixed(), 100000, SearchLimits(1))
    assert_equal(reference.index(), 2)
    assert_equal(reference.status(), "solved")
    var finished = seq.finish().format()

    # 2. Every worker count and profile: the same selection, statuses, goals, work and theorem.
    var settings: List[Tuple[Int, Int]] = [(1, 0), (2, 0), (4, 0), (1, 2), (2, 2), (4, 4)]
    var work = UInt64(0)
    for i in range(len(settings)):
        var workers = settings[i][0]
        var config = current() if settings[i][1] == 0 else stealing(settings[i][1])
        var fs = _fresh()
        var fP = fs.import_symbol("P")
        var draft = fs.theorem("both", implies(fP, fP & fP))
        var result = first(draft, mixed(), 100000, SearchLimits(workers), config)
        _same(reference, result, String("workers ", workers, " profile ", settings[i][1]))
        if i == 0:
            work = result.work()
        assert_equal(result.work(), work, "the same work for every worker count")
        assert_equal(draft.finish().format(), finished)
    print("dag first io: every worker count and profile selects the reference candidate, with the same work")

    # 2b. Index order, not time: a slow success at 0 beats a fast one at 1; a success at 0 beats an error at 1;
    # a progress at 1 is replayed with its goals.
    var slow = TacticData.skip()
    for _ in range(60):
        slow = slow.then(TacticData.skip())
    slow = slow.then(TacticData.intro("h")).then(TacticData.split()).then(TacticData.assumption())
    var fast = TacticData.intro("h").then(TacticData.split()).then(TacticData.assumption())
    var ordered: List[TacticData] = [slow, fast]
    var guarded: List[TacticData] = [fast, TacticData.skip().repeat(-1)]
    var stepping: List[TacticData] = [TacticData.split(), TacticData.intro("h")]
    var t_ordered = s.theorem("ordered_ref", implies(P, P & P))
    var t_guarded = s.theorem("guarded_ref", implies(P, P & P))
    var t_stepping = s.theorem("stepping_ref", implies(P, P & P))
    var ref_ordered = dag_first_sequential(t_ordered, ordered, 100000, SearchLimits(1))
    var ref_guarded = dag_first_sequential(t_guarded, guarded, 100000, SearchLimits(1))
    var ref_stepping = dag_first_sequential(t_stepping, stepping, 100000, SearchLimits(1))
    assert_equal(ref_ordered.index(), 0)
    assert_equal(ref_stepping.status(), "progress")
    for workers in [1, 2, 4]:
        var config = stealing(workers)
        var o = s.theorem(String("ordered_", workers), implies(P, P & P))
        _same(ref_ordered, first(o, ordered, 100000, SearchLimits(workers), config), "a slow lower success")
        var g = s.theorem(String("guarded_", workers), implies(P, P & P))
        _same(ref_guarded, first(g, guarded, 100000, SearchLimits(workers), config), "a higher error loses")
        var p = s.theorem(String("stepping_", workers), implies(P, P & P))
        _same(ref_stepping, first(p, stepping, 100000, SearchLimits(workers), config), "progress replayed")
    print("dag first io: the lowest index wins, not the fastest; progress is replayed with its goals")

    # 3. An error stops the search in index order: a negative repeat bound at 1, a success at 2.
    var bad: List[TacticData] = [
        TacticData.split(),
        TacticData.skip().repeat(-1),
        TacticData.intro("h").then(TacticData.split()).then(TacticData.assumption()),
    ]
    var erring = s.theorem("erring", implies(P, P & P))
    var before = erring.format()
    var message = String()
    var hoisted_113 = stealing(4)
    try:
        _ = first(erring, bad, 100000, SearchLimits(4), hoisted_113)
    except e:
        message = String(e.kind, ": ", e.message)
    assert_true(message.startswith("SHAPE: candidate 1: "), String("the erring candidate, prefixed: ", message))
    assert_equal(erring.format(), before, "an error commits nothing")

    # 4. A deadline that has passed before the search: nothing runs or commits, and every allowance is charged.
    var late = s.theorem("late", implies(P, P & P))
    var spent = late.work_remaining()
    var expired = first(late, mixed(), 500, SearchLimits(deadline_ns=0), current())
    assert_equal(expired.status(), "resource_exhausted")
    assert_equal(expired.index(), -1)
    assert_equal(expired.work(), 1500)
    assert_true(spent - late.work_remaining() >= 1500, "every allowance is charged")

    # 5. The ceiling is checked before any fork: nothing changes.
    var remaining = late.work_remaining()
    var ceiling = String()
    try:
        _ = first(late, mixed(), 10, SearchLimits(1, 1024, 35), current())
    except e:
        ceiling = String(e.kind)
    assert_equal(ceiling, "LIMIT")
    assert_equal(late.work_remaining(), remaining, "no fork was made: nothing was charged")

    # 6. A commit after the draft changed is refused and leaves the draft as it is.
    var stale = s.theorem("stale", implies(P, P & P))
    var plan = prepare_first(stale, mixed(), 100000, SearchLimits(2))
    var decided = run_io(first_io(plan^), stealing(2))
    var outcome: SearchOutcome
    try:
        outcome = decided.take().raise_on_err()
    except:
        raise Error("expected SearchOutcome from first_io")
    assert_equal(outcome.index(), 2)
    _ = stale.by(stale.compile(TacticData.intro("h")))
    var changed = stale.format()
    var refused = String()
    try:
        _ = commit_first(stale, outcome^)
    except e:
        refused = String(e.kind)
    assert_equal(refused, "SHAPE", "the candidate was made for an earlier revision")
    assert_equal(stale.format(), changed, "the draft is as it was")
    print("dag first io: errors in index order, deadlines, ceilings and stale revisions ok")
    print("test_dag_first_io: ok")


def main() raises:
    run()
