"""Pin interpreter work, goal order and atomic refusal across event continuations (G1, G9, LG3).

These ten costs were captured from the prior interpreter on Mojo 1.2.0 and the
pinned FP revision. They cover sequence, fallback, repeat, mapping and closure,
including no progress, zero bounds, a deferred goal and exhaustion.
"""
from std.testing import assert_equal

from judgment_shell import Session, TacticData, TacticReport, implies


def test_repeat_rolls_back_only_the_failed_wave() raises:
    var session = Session(work=UInt64(1) << 40)
    var P = session.prop("P")
    var Q = session.prop("Q")
    var proof = session.theorem("repeat", ((P == P) & (Q == Q)) & (P == P))
    # Wave one splits the root. Wave two splits its left child, then fails on
    # the right equality: the whole second wave must be discarded.
    var result = proof.by(proof.compile(TacticData.split().repeat(4)))
    assert_equal(result.status(), "progress")
    assert_equal(result.changed(), True)
    assert_equal(String(result.goals()), "[[left], [right]]")
    assert_equal(len(proof.obligations()), 2)
    # The left child is still the conjunction, so this split must succeed.
    var left = proof.select([String("left")])
    _ = left.split()
    var leaf = proof.select([String("left"), String("left")])
    var solved = leaf.by(proof.compile(TacticData.rfl().all_goals().require_closed()))
    assert_equal(solved.status(), "solved")
    _ = proof.finish()


def main() raises:
    var statuses: List[String] = ["solved", "solved", "progress", "no_change", "no_change",
                                  "solved", "no_match", "no_match", "progress", "resource_exhausted"]
    var costs: List[UInt64] = [420, 394, 227, 20, 6, 195, 12, 109, 61, 40]
    var changed: List[Bool] = [True, True, True, False, False, True, False, False, True, False]
    var goals: List[String] = ["[]", "[]", "[[left, left], [left, right], [right]]", "[]", "[]",
                               "[]", "[]", "[]", "[[left], [right]]", "[]"]
    for i in range(10):
        var session = Session(work=UInt64(1) << 40)
        var P = session.prop("P")
        var Q = session.prop("Q")
        var target = implies(P, P & P)
        if i == 1:
            target = (P == P) | Q
        elif i == 2 or i == 8:
            target = ((P == P) & (Q == Q)) & (P == P)
        elif i == 3 or i == 4 or i == 6 or i == 9:
            target = P == P
        elif i == 5:
            target = (P == P) & (Q == Q)
        elif i == 7:
            target = (P == P) & Q
        var proof = session.theorem("events", target)
        var programs: List[TacticData] = [
            TacticData.intro("h").then(TacticData.split()).then(TacticData.assumption()).require_closed(),
            TacticData.choose_right().then(TacticData.rfl()).or_else(TacticData.choose_left().then(TacticData.rfl())),
            TacticData.split().or_else(TacticData.skip()).repeat(4),
            TacticData.skip().repeat(1000),
            TacticData.rfl().repeat(0),
            TacticData.rfl().all_goals().require_closed(),
            TacticData.sorry().require_closed(),
            TacticData.split().then(TacticData.rfl()),
            TacticData.split().or_else(TacticData.skip()).repeat(1),
            TacticData.rfl().require_closed(),
        ]
        if i == 5:
            _ = proof.split()
        var program = proof.compile(programs[i])
        var draft = proof.format()
        var rows = session._state[].ws[][].view().top()
        var before = proof.work_remaining()
        var result: TacticReport
        if i == 5:
            var goal = proof.select([String("left")])
            before = proof.work_remaining()
            result = goal.by(program)
        else:
            result = proof.by(program, UInt64(40) if i == 9 else UInt64(1) << 35)
        var delta = before - proof.work_remaining()
        var context = String("event case ", i)
        assert_equal(result.status(), statuses[i], context)
        assert_equal(result.changed(), changed[i], context)
        assert_equal(result.work_spent(), costs[i], context)
        assert_equal(delta, costs[i], "the report accounts for the complete session charge")
        assert_equal(String(result.goals()), goals[i], "the continuation preserves goal order")
        if not changed[i]:
            assert_equal(proof.format(), draft, "an unchanged report preserves the draft")
            assert_equal(session._state[].ws[][].view().top(), rows, "refusal leaves no rows (G9)")
    test_repeat_rolls_back_only_the_failed_wave()
