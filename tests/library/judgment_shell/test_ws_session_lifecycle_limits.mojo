"""Session ownership precharges and rollback before merge preserve live state (G6, G9, TD1.12).

Refused ownership changes preserve maps, old authored prefixes and handles. Rollback works with no allowance;
arena tombstones and spent work are not reclaimed. A direct session fork whose child cannot adopt its base spends
the parent's copying charge, as its documented contract permits.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_core import ErrorKind
from judgment_shell import LibError, LibErrorKind
from judgment_shell._ws_rows import TypeExpr, _pool, _published_type
from judgment_shell._ws_state import _DagState, _DagTypeSyntax, _operation, _operation_after
from judgment_shell._ws_handles import Fact
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank
from library.support.dag_session_state import _LiveState, _stale


def _seed(d: Session) raises -> Fact:
    var a = d.type_var("A")
    var b = d.type_var("B")
    var header: List[TypeExpr] = [b, a]
    return d.axiom("kept", d.true_(), header_params=Optional(header^))


def _header(fact: Fact) raises:
    var params = fact.type_params()
    assert_equal(len(params), 2, "both unused header parameters survive")
    assert_equal(params[0].format(), "B")
    assert_equal(params[1].format(), "A")


def test_snapshot_transaction_and_fork_precharges() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var kept = _seed(d)
    var before = _LiveState(d)
    var allowance = d.work_remaining()
    d.spend(allowance)
    for operation in range(3):
        var limited = False
        try:
            if operation == 0:
                _ = d.snapshot()
            elif operation == 1:
                _ = d.transaction()
            else:
                _ = d.fork()
        except e:
            limited = e.kind == LibErrorKind.LIMIT
        assert_true(limited, "ownership copying refuses the empty allowance")
        assert_equal(d.work_remaining(), UInt64(0), "a refused precharge spends nothing")
        before.unchanged(d)
    d.add_work(allowance)
    _header(kept)
    var snap = d.snapshot()
    var tx = d.transaction()
    tx.discard()
    var fork = d.fork()
    _header(fork.fact("kept"))
    d.merge(fork)
    _header(d.fact("kept"))
    _ = snap
    _ = bank.committed()


def test_checkout_limit_and_zero_work_rollback() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var kept = _seed(d)
    var snap = d.snapshot()
    var at_snapshot = _LiveState(d)
    var later = d.axiom("later", d.true_())
    _ = d.bound_var("later_local", d.prop_type())
    var before = _LiveState(d)
    var allowance = d.work_remaining()
    d.spend(allowance)
    var limited = False
    try:
        d.checkout(snap)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "checkout pays before truncating rows or restoring metadata")
    before.unchanged(d)
    assert_equal(d.work_remaining(), UInt64(0))
    d.add_work(allowance)
    assert_equal(later.statement_node(), view.core().true_, "refused checkout keeps the later handle live")
    d.checkout(snap)
    at_snapshot.unchanged(d)
    assert_true(_stale(later), "the successful same-snapshot retry expires later evidence")
    _header(kept)
    later = d.axiom("later", d.true_())
    _ = d.bound_var("later_local", d.prop_type())
    allowance = d.work_remaining()
    d.spend(allowance)
    d.rollback(snap)
    assert_equal(d.work_remaining(), UInt64(0), "rollback needs no allowance and refunds no spent work")
    at_snapshot.unchanged(d)
    assert_true(_stale(later))
    d.add_work(allowance)
    _header(kept)
    _ = d.axiom("later", d.true_())
    _ = d.bound_var("later_local", d.prop_type())
    _ = bank.committed()


def test_rollback_before_merge_and_merge_limit() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var kept = _seed(d)
    var fork = d.fork()
    var snap = d.snapshot()  # Only a snapshot taken after the fork may be returned to while it is open.
    var parent = _LiveState(d)
    var branch = fork.axiom("branch", fork.true_())
    _ = fork.bound_var("branch_local", fork.prop_type())
    var child = _LiveState(fork)
    var temporary = d.axiom("temporary", d.true_())
    _ = d.bound_var("temporary_local", d.prop_type())
    var allowance = d.work_remaining()
    d.spend(allowance)
    d.rollback(snap)
    parent.unchanged(d)
    child.unchanged(fork)
    assert_equal(d.work_remaining(), UInt64(0))
    assert_true(_stale(temporary))
    var limited = False
    try:
        d.merge(fork)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "merge refuses before taking the fork workspace")
    parent.unchanged(d)
    child.unchanged(fork)
    assert_equal(branch.statement_node(), view.core().true_, "the refused merge leaves child evidence live")
    d.add_work(allowance)
    d.merge(fork)
    assert_equal(d.fact("branch").statement_node(), view.core().true_, "rollback before merge does not block adoption")
    _header(kept)
    assert_true(_stale(branch), "a successful merge closes the fork's original handles")
    assert_true(_stale(temporary), "reused parent declaration ids do not revive rolled-back evidence")
    var closed = False
    try:
        _ = fork.true_()
    except e:
        closed = e.kind == LibErrorKind.SHAPE
    assert_true(closed)
    _ = bank.committed()


def test_fork_child_adoption_limit() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var kept = _seed(d)
    var before = _LiveState(d)
    var children = d._state[].ws[][].open_children()
    var cost = d.fork_cost()
    var allowance = d.work_remaining()
    var limited = False
    try:
        _ = d.fork(work=0)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "the child must pay for adopting non-core declarations")
    assert_equal(allowance - d.work_remaining(), cost, "the direct session fork spends its copying charge")
    before.unchanged(d)
    assert_equal(d._state[].ws[][].open_children(), children, "failed adoption leaves no open child")
    _header(kept)
    var retry = d.fork()
    _header(retry.fact("kept"))
    d.merge(retry)
    _header(kept)
    _ = bank.committed()


def test_add_work_refuses_a_merged_fork() raises:
    # add_work's closed-session SHAPE applies even to a zero grant, before capacity checks.
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var kept = _seed(d)
    var fork = d.fork()
    var branch = fork.axiom("branch_grant", fork.true_())
    d.merge(fork)
    var adopted = d.fact("branch_grant")
    var parent = _LiveState(d)
    var remaining = d.work_remaining()
    var closed_remaining = fork._state[].budget.remaining
    for amount in [UInt64(0), UInt64(1)]:
        var refused = False
        try:
            fork.add_work(amount)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "a merged fork cannot receive even a zero grant")
        assert_equal(fork._state[].budget.remaining, closed_remaining, "no grant reaches the closed child")
        assert_equal(d.work_remaining(), remaining, "the failed child grant spends no parent allowance")
        parent.unchanged(d)
    assert_true(_stale(branch), "grant refusal does not revive the child's original evidence")
    _header(kept)
    assert_equal(adopted.statement_node(), view.core().true_, "the parent's adopted evidence stays live")
    remaining = d.work_remaining()
    d.add_work(1)
    assert_equal(d.work_remaining(), remaining + 1, "the live parent can still receive its own grant")
    assert_equal(fork._state[].budget.remaining, closed_remaining)
    _ = bank.committed()


def test_operation_failure_phases() raises:
    # Faults before verification, during row charging, and after verification have one atomic boundary.
    for phase in range(3):
        var session = Session()
        var kept = session.type_var("kept")
        var kept_node = kept.node()
        if phase == 1:
            session.spend(session.work_remaining() - 1)
        var before = _LiveState(session)
        var epoch = session._state[].epoch
        var allowance = session.work_remaining()
        var leaked = ArcPointer(List[TypeExpr]())

        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> UInt32:
            ref st = state[]
            st.budget.charge(1)
            var node = UInt32(st.engine.type_variable(_pool(st, "dropped"), st.work))
            if phase == 0:
                raise LibError.from_kind(ErrorKind.INTERNAL, "injected construction failure")
            return node

        def finish(state: ArcPointer[_DagState], var node: UInt32) raises LibError {imm} -> TypeExpr:
            leaked[].append(_published_type(state, _DagTypeSyntax(node, "dropped", -1, -1, List[Int]())))
            raise LibError.from_kind(ErrorKind.STORAGE, "injected publication failure")

        var failed = False
        try:
            _ = _operation_after[UInt32, TypeExpr](session._state, "operation fixture: ", build, finish)
        except error:
            failed = error.kind == (LibErrorKind.LIMIT if phase == 1 else LibErrorKind.KERNEL)
            if phase != 1:
                failed = failed and error.kernel_kind.value() == (ErrorKind.INTERNAL if phase == 0 else ErrorKind.STORAGE)
        assert_true(failed, "each failure keeps its classification")
        assert_equal(session._state[].epoch, epoch + 1, "a failed operation invalidates its rows exactly once")
        assert_true(session.work_remaining() < allowance, "rollback does not refund work")
        before.unchanged(session)
        if session.work_remaining() == 0:
            session.add_work(1000)
        assert_equal(kept.node(), kept_node, "pre-existing handles remain live")
        assert_equal(len(leaked[]), 1 if phase == 2 else 0, "publication follows successful verification only")
        if phase == 2:
            var stale = False
            try:
                _ = leaked[][0].node()
            except error:
                stale = error.kind == LibErrorKind.KERNEL
            assert_true(stale, "a handle retained by a failed publisher is stale")


def test_operation_rejects_closed_session_before_marking() raises:
    var parent = Session()
    var child = parent.fork()
    parent.merge(child)
    var epoch = child._state[].epoch
    var calls = ArcPointer(List[Bool]())

    def build(state: ArcPointer[_DagState]) raises LibError {imm} -> UInt32:
        calls[].append(True)
        return 0

    var closed = False
    try:
        _ = _operation[UInt32](child._state, "closed operation: ", build)
    except error:
        closed = error.kind == LibErrorKind.SHAPE
    assert_true(closed and len(calls[]) == 0, "a closed session never enters construction")
    assert_equal(child._state[].epoch, epoch, "preflight refusal does not roll back an unopened operation")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
