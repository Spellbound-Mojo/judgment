"""External claims through export over the bank session (P5.2: `claims`).

A claimed assumption under a fixed variable exports to a guard below the
universal; guards carry beneath a later prefix; two claimed guards are
consumed one at a time by discharge; unused and unclaimed frames add no
guard; a snapshot restores onto the same step and a conflicting one is
refused; a row reused after a checkout inherits no guard; a transaction's
commit drops guards exported inside it.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_claims import ClaimTable, assume_claim, discharge, export_claims
from judgment_shell._ws_handles import dag_arrow, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_claims() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var q = d.symbol("Q", dag_arrow(t, d.prop_type()))
    var a = d.symbol("a", t)
    var r = d.symbol("R", dag_arrow(t, d.prop_type()))
    var budget = Budget(1_000_000)
    var table = ClaimTable(d)
    # Q(x) claimed under a fixed x, with an unused assumption between: ∀x. Q(x) → Q(x), the guard at depth 1.
    var x = d.fix(d.base(), "x", t)
    var hq = d.assume(x[0], q(x[1]))
    var too_short = Budget(6)
    var denied = -1
    try:
        table.register(d, hq, q(x[1]), "x?", "smt", "1", too_short)
    except e:
        denied = Int(e.kind.code)
    assert_equal(denied, Int(LibErrorKind.LIMIT.code))
    table.register(d, hq, q(x[1]), "q?", "smt", "1", budget)
    table.register(d, hq, q(x[1]), "q?", "smt", "1", budget)
    var unused = d.assume(hq, r(x[1]))
    var step = d.hypothesis(hq, unused)
    var exported = export_claims(d, table, step, [unused, hq, x[0]], budget)
    assert_equal(exported.statement().format(), "∀x:T. Q(x) → Q(x)", "exported")
    var snap = table.inspect(d, exported, budget)
    assert_equal(len(snap.context), 0, "no open claim")
    assert_equal(len(snap.guards), 1, "one guard")
    assert_equal(snap.guards[0].position, 1, "below the universal")
    assert_equal(snap.guards[0].query, "q?", "its metadata")
    assert_equal(snap.guards[0].proposition.node(), q(x[1]).node(), "its proposition")
    # Carried: claimed A and B under y, exported out of the assumptions, then out of y.
    var y = d.fix(d.base(), "y", t)
    var ha = assume_claim(d, table, y[0], q(y[1]), "a?", "smt", "1", budget)
    var hb = d.assume(ha, r(y[1]))
    d.register_claim(hb, r(y[1]), "b?", "smt", "1")
    var both = d.and_intro(d.hypothesis(ha, hb), d.hypothesis(hb))
    var open = table.inspect(d, both, budget)
    assert_equal(len(open.context), 2, "two open claims")
    var forged = open.copy()
    forged.context[0].version = "changed"
    var refused = -1
    try:
        table.restore(d, both, forged, budget)
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.FORMAT.code), "open claim metadata must match the registration")
    forged = open.copy()
    forged.context[0].proposition = r(y[1])
    refused = -1
    try:
        table.restore(d, both, forged, budget)
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.FORMAT.code), "open claim proposition must match")
    table.restore(d, both, open, budget)
    var short_read = Budget(1)
    refused = -1
    try:
        _ = table.inspect(d, both, short_read)
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.LIMIT.code), "caller pays for open claims")
    var inner = export_claims(d, table, both, [hb, ha], budget)
    var first = table.inspect(d, inner, budget)
    assert_equal(len(first.guards), 2, "two guards")
    assert_true(first.guards[0].position == 0 and first.guards[1].position == 1, "in prefix order")
    var outer = export_claims(d, table, inner, [y[0]], budget)
    var carried = table.inspect(d, outer, budget)
    assert_equal(len(carried.guards), 2, "carried")
    assert_true(carried.guards[0].position == 1 and carried.guards[1].position == 2, "beneath the universal")
    # Discharged one at a time under y: the A guard first, then B's.
    var ga = d.assume(y[0], q(y[1]))
    var gb = d.assume(ga, r(y[1]))
    var once = discharge(d, table, inner, d.hypothesis(ga, gb), budget)
    var left = table.inspect(d, once, budget)
    assert_equal(len(left.guards), 1, "one left")
    assert_equal(left.guards[0].position, 0, "now outermost")
    assert_equal(left.guards[0].query, "b?", "B's")
    var twice = discharge(d, table, once, d.hypothesis(gb), budget)
    assert_equal(len(table.inspect(d, twice, budget).guards), 0, "none left")
    # Restore: the same snapshot again is harmless; another depth is refused.
    table.restore(d, inner, first, budget)
    var wrong = first.copy()
    wrong.guards[0].position = 1
    wrong.guards[1].position = 2
    var got = -1
    try:
        table.restore(d, inner, wrong, budget)
    except e:
        got = Int(e.kind.code)
    assert_true(got >= 0, "a conflicting restoration")
    # G6: a step made at a row a checkout dropped does not inherit the dropped step's guards.
    var older = d.cite(d.axiom("before_claim", implies(q(a), q(a))))
    var mark = d.snapshot()
    var hr = d.assume(d.base(), q(a))
    d.register_claim(hr, q(a), "r?", "smt", "1")
    var claimed = export_claims(d, table, d.hypothesis(hr), [hr], budget)
    assert_equal(len(table.inspect(d, claimed, budget).guards), 1, "a guard before the checkout")
    var before_checkout = table.inspect(d, claimed, budget)
    table.restore(d, older, before_checkout, budget)
    assert_equal(len(table.inspect(d, older, budget).guards), 1)
    var row = claimed.proof()
    d.checkout(mark)
    var hs = d.assume(d.base(), q(a))
    var plain = d.discharge(d.hypothesis(hs), [hs])
    assert_equal(plain.proof(), row, "the same row, reused")
    assert_equal(len(table.inspect(d, plain, budget).guards), 0, "no inherited guard")
    table.register(d, hs, q(a), "r?", "smt", "1", budget)
    assert_equal(len(table.inspect(d, older, budget).guards), 0, "surviving proof cannot inherit a reused frame")
    var old_guard = table.inspect(d, plain, budget)
    old_guard.guards = before_checkout.guards.copy()
    got = -1
    try:
        table.restore(d, plain, old_guard, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "a reused frame and equal registration cannot revive a guard")
    assert_equal(len(table.inspect(d, plain, budget).guards), 0)
    # A transaction's commit drops guards exported inside it (documented); exported after the commit, they stay.
    var tx = d.transaction()
    var ht = d.assume(d.base(), r(a))
    d.register_claim(ht, r(a), "t?", "smt", "1")
    var inside = export_claims(d, table, d.hypothesis(ht), [ht], budget)
    assert_equal(len(table.inspect(d, inside, budget).guards), 1, "a guard inside the transaction")
    var kept = tx.commit(steps=[inside])
    assert_equal(len(table.inspect(d, kept.steps()[0], budget).guards), 0, "dropped by the commit")
    var short = Budget(0)
    got = -1
    try:
        _ = export_claims(d, table, both, [hb, ha], short)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "bounded")
    _ = bank.committed()


def test_matching_rows_in_two_sessions() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var other = Session._over(bank, view, 0, view.top())
    var table = ClaimTable(d)
    var budget = Budget(100_000)
    var parent = d.base()
    var truth = d.true_()
    var before = d._state[].ws[][].view().top()
    var short = Budget(0)
    var denied = -1
    try:
        _ = assume_claim(d, table, parent, truth, "query", "solver", "1", short)
    except e:
        denied = Int(e.kind.code)
    assert_equal(denied, Int(LibErrorKind.LIMIT.code))
    assert_equal(d._state[].ws[][].view().top(), before, "caller exhaustion leaves no assumption")
    var allowance = d._state[].budget
    d._state[].budget = Budget(2048)
    denied = -1
    try:
        _ = assume_claim(d, table, parent, truth, String("q") * 4096, "solver", "1", budget)
    except e:
        denied = Int(e.kind.code)
    assert_equal(denied, Int(LibErrorKind.LIMIT.code))
    assert_equal(d._state[].ws[][].view().top(), before, "session exhaustion rolls back the new frame")
    d._state[].budget = allowance
    var frame = d.assume(parent, truth)
    var foreign_frame = other.assume(other.base(), other.true_())
    table.register(d, frame, d.true_(), "query", "solver", "1", budget)
    var step = d.hypothesis(frame)
    var foreign = other.hypothesis(foreign_frame)
    assert_equal(step.proof(), foreign.proof())
    assert_equal(step.statement().node(), foreign.statement().node())
    var snap = table.inspect(d, step, budget)
    var exported = export_claims(d, table, step, [frame], budget)
    var guards = table.inspect(d, exported, budget)
    for which in range(6):
        var refused = -1
        try:
            if which == 0:
                _ = table.inspect(d, foreign, budget)
            elif which == 1:
                table.restore(d, foreign, snap, budget)
            elif which == 2:
                var bad = snap.copy()
                bad.statement = foreign.statement()
                table.restore(d, step, bad, budget)
            elif which == 3:
                var bad = snap.copy()
                bad.context[0].proposition = foreign.statement()
                table.restore(d, step, bad, budget)
            elif which == 4:
                var bad = guards.copy()
                bad.guards[0].proposition = foreign.statement()
                table.restore(d, exported, bad, budget)
            else:
                table.register(d, foreign_frame, foreign.statement(), "query", "solver", "1", budget)
        except e:
            refused = Int(e.kind.code)
        assert_equal(refused, Int(LibErrorKind.WRONG_KERNEL.code), String("foreign claim handle ", which))
    table.restore(d, step, snap, budget)
    table.restore(d, exported, guards, budget)
    _ = bank.committed()


def test_merge_keeps_parent_claims() raises:
    # An assumption and a claim this session makes after a fork are its own; merging the fork keeps them: the
    # hypothesis still rests on the claim (an assume frame leaves the frame chain's top where it was, so the merge
    # allows it).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("P", d.prop_type())
    var f = d.fork(work=1_000_000)
    var hp = d.assume(d.base(), p)
    d.register_claim(hp, p, "p?", "smt", "1")
    assert_equal(len(d.hypothesis(hp).claims()), 1, "the claim before the merge")
    _ = f.symbol("Q", f.prop_type())
    d.merge(f)
    var claims = d.hypothesis(hp).claims()
    assert_equal(len(claims), 1, "the merge keeps this session's claim")
    _ = bank.committed()


def test_merge_refuses_conflicting_claims() raises:
    # A frame from before the fork is both sessions'. The parent and the fork each register a claim on it, differently:
    # the merge refuses, as a second registration in one session would, and changes neither session.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("P", d.prop_type())
    var hp = d.assume(d.base(), p)
    var f = d.fork(work=1_000_000)
    # The fork's handles of the shared frame and proposition: the same rows, in the fork's state.
    var fhp = hp
    fhp._state = f._state
    fhp._generation = f._state[].epoch
    var fp = p
    fp._state = f._state
    fp._generation = f._state[].epoch
    d.register_claim(hp, p, "p?", "smt", "1")
    f.register_claim(fhp, fp, "p?", "smt", "2")
    var top = d._state[].ws[][].view().top()
    var work = d.work_remaining()
    var fork_work = f.work_remaining()
    var refused = False
    try:
        d.merge(f)
    except e:
        refused = e.kind == LibErrorKind.FORMAT and e.message == "conflicting external claim registration"
    assert_true(refused, "a claim registered differently in the two sessions refuses the merge")
    assert_equal(d._state[].ws[][].view().top(), top, "the refused merge adds no row")
    assert_equal(d.work_remaining(), work, "the refused merge charges nothing")
    assert_equal(f.work_remaining(), fork_work, "the fork is unchanged")
    assert_equal(len(d.hypothesis(hp).claims()), 1, "this session keeps its claim")
    assert_equal(len(f.hypothesis(fhp).claims()), 1, "the fork keeps its claim")
    assert_true(not f._state[].merged, "the fork stays open")
    var same = d.fork(work=1_000_000)
    _ = same.symbol("Q", same.prop_type())
    d.merge(same)
    assert_equal(len(d.hypothesis(hp).claims()), 1, "a fork that registered nothing new merges")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_claims()
    test_matching_rows_in_two_sessions()
    test_merge_keeps_parent_claims()
    test_merge_refuses_conflicting_claims()
    print("test_dag_claims: ok")


def main() raises:
    run()
