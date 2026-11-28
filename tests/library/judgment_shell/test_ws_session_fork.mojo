"""Forks of a session over a bank snapshot (TD1.12; G6).

A fork is a session over a child of the original's workspace: it starts
with the original's names and facts, and the two then evolve apart.
Each side sees its expected facts with their expected text and refuses
the other's names with the expected kind and message; each side rolls
back its own failed operations, and the handles of one are foreign to
the other.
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
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _new_kind(d: Session, name: String) -> Int:
    try:
        _ = d.fact(name)
    except e:
        return Int(e.kind.code)
    return -1


def _lookup(d: Session, name: String) -> String:
    """`found` when `d` has a fact `name`, else the refusal's kind and message."""
    try:
        _ = d.fact(name)
    except e:
        return String(e.kind, ": ", e.message)
    return String("found")


def test_fork_sees_its_side() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    _ = d.axiom("ax", dp)
    var df = d.fork()
    # The fork starts with the original's facts.
    assert_equal(df.fact("ax").format(), "[axiom] ⊢ p\n  axioms: ax", "the fork sees the original's axiom")
    # Each side's later declarations stay on its side.
    _ = df.axiom("only_fork", df.symbol("q", df.prop_type()))
    _ = d.axiom("only_orig", d.symbol("r", d.prop_type()))
    assert_equal(_lookup(d, "only_fork"), "NO_MATCH: the snapshot's fact: NO_MATCH: no axiom, theorem or definition named only_fork in the snapshot", "the original does not see the fork's axiom")
    assert_equal(_lookup(df, "only_fork"), "found", "the fork sees its own axiom")
    assert_equal(_lookup(d, "only_orig"), "found", "the original sees its own axiom")
    assert_equal(_lookup(df, "only_orig"), "NO_MATCH: the snapshot's fact: NO_MATCH: no axiom, theorem or definition named only_orig in the snapshot", "the fork does not see the original's axiom")
    assert_equal(df.fact("only_fork").format(), "[axiom] ⊢ q\n  axioms: only_fork", "the fork's own axiom")
    assert_equal(d.fact("only_orig").format(), "[axiom] ⊢ r\n  axioms: only_orig", "the original's own axiom")
    _ = bank.committed()


def test_independent_rollback() raises:
    # Each side rolls back its own refused operation while the other is open, and goes on; the handles of one are
    # foreign to the other.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var x = d.bound_var("x", t)
    var f = d.fork()
    var refused = False
    try:
        _ = d.axiom("open", x == x)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "the original refuses an axiom that is not closed, with the fork open")
    _ = d.axiom("after", d.true_())
    var ft = f.declare_type("u")
    refused = False
    try:
        _ = f.symbol("c", ft) == f.true_()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the fork refuses an ill-typed equation and rolls back")
    _ = f.axiom("fork_after", f.true_())
    var foreign = False
    try:
        _ = f.refl(x)
    except e:
        foreign = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(foreign, "the original's expression is foreign to the fork")
    # A fork of a session with a transaction open is refused.
    var tx = d.transaction()
    refused = False
    try:
        _ = d.fork()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "fork with a transaction open")
    tx.discard()
    _ = bank.committed()


def test_allowance() raises:
    # The allowance calls the search port uses: fork_cost is what fork charges; spend and add_work move the
    # allowance, refusing atomically; a fork's grant is its own, and merging charges the parent only what it spent.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top(), work=100000)
    _ = d.axiom("ax", d.symbol("p", d.prop_type()))
    var cost = d.fork_cost()
    assert_true(cost > 1, "the tables cost one unit per entry, plus one")
    var before = d.work_remaining()
    var f = d.fork(work=5000)
    assert_equal(before - d.work_remaining(), cost, "fork charges exactly fork_cost")
    # The fork's own allowance, less what its engine paid to adopt the declarations (as opening a session does).
    var opened = f.work_remaining()
    assert_true(opened <= 5000 and opened > 4000, String("the fork has its own allowance: ", opened))
    # spend: charged, or LIMIT charging nothing.
    var r = d.work_remaining()
    d.spend(7)
    assert_equal(d.work_remaining(), r - 7, "spend charges")
    var refused = False
    try:
        d.spend(r)
    except e:
        # termbank's message.
        refused = e.kind == LibErrorKind.LIMIT and "budget exhausted" in String(e)
    assert_true(refused and d.work_remaining() == r - 7, "spend past the allowance is LIMIT and charges nothing")
    # add_work: granted, or LIMIT granting nothing on overflow.
    d.add_work(7)
    assert_equal(d.work_remaining(), r, "add_work grants")
    refused = False
    try:
        d.add_work(UInt64.MAX)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused and d.work_remaining() == r, "an overflowing grant is LIMIT and grants nothing")
    # A grant to the fork is not charged to the parent on merge: the parent pays what the fork spent.
    f.add_work(1000000)
    var spent_before = f.work_remaining()
    _ = f.axiom("in_fork", f.symbol("q", f.prop_type()))
    var fork_spent = spent_before - f.work_remaining()
    var granted = opened + 1000000 - f.work_remaining()
    assert_equal(granted, fork_spent, "the fork's spent work excludes its grants")
    var parent = d.work_remaining()
    d.merge(f)
    var merge_charge = parent - d.work_remaining()
    assert_true(merge_charge >= fork_spent and merge_charge < fork_spent + 1000000,
                String("merge charges the fork's spent work, not its grant: ", merge_charge, " for ", fork_spent))
    assert_true("q" in d.fact("in_fork").format(), "the merged fact")
    # A closed session refuses spend and add_work.
    refused = False
    try:
        f.spend(1)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a merged fork refuses spend")
    _ = bank.committed()


def test_rollback_and_merge_after_exhaustion() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var parent = Session._over(bank, view, 0, view.top())
    var original = parent.axiom("original", parent.true_())
    var child = parent.fork()
    var mark = parent.snapshot()
    var temporary = parent.axiom("temporary", parent.true_())
    var retained = child.axiom("retained", child.true_())
    var before = parent._state[].ws[][].view().top()
    parent.spend(parent.work_remaining())
    var refused = False
    try:
        parent.checkout(mark)
    except error:
        refused = error.kind == LibErrorKind.LIMIT
    assert_true(refused)
    assert_equal(parent._state[].ws[][].view().top(), before)
    assert_equal(parent.fact("temporary").declaration(), temporary.declaration())
    parent.rollback(mark)
    assert_equal(parent.work_remaining(), UInt64(0))
    assert_equal(parent.fact("original").declaration(), original.declaration())
    refused = False
    try:
        _ = temporary.declaration()
    except error:
        refused = error.kind == LibErrorKind.KERNEL
    assert_true(refused, "rolled-back declaration handle is stale")

    var expected = retained.format()
    before = parent._state[].ws[][].view().top()
    var child_before = child._state[].ws[][].view().top()
    refused = False
    try:
        parent.merge(child)
    except error:
        refused = error.kind == LibErrorKind.LIMIT
    assert_true(refused)
    assert_equal(parent._state[].ws[][].view().top(), before)
    assert_equal(child._state[].ws[][].view().top(), child_before)
    assert_equal(child.fact("retained").declaration(), retained.declaration())
    assert_equal(parent.work_remaining(), UInt64(0))
    parent.add_work(100000)
    assert_equal(_new_kind(parent, "retained"), Int(LibErrorKind.NO_MATCH.code))
    parent.merge(child)
    assert_equal(parent.fact("retained").format(), expected)
    assert_equal(_new_kind(parent, "temporary"), Int(LibErrorKind.NO_MATCH.code))
    refused = False
    try:
        _ = retained.declaration()
    except error:
        refused = error.kind == LibErrorKind.KERNEL
    assert_true(refused, "successful adoption closes the child handle")
    _ = bank.committed()


def main() raises:
    test_fork_sees_its_side()
    test_independent_rollback()
    test_allowance()
    test_rollback_and_merge_after_exhaustion()
    print("test_ws_session_fork: ok")
