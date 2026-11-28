"""Erased-argument history scans are admitted before inspection and workspace retention (G2, G6, G9)."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind
from judgment_shell._ws_transactions import _remap_cost
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.judgment_shell.erased_definition_fixture import _definition, _stale, _unfold


def test_history_allowance() raises:
    var session = Session.open(_core(), work=10000000)
    var definition = _definition(session)
    var occurrence = definition.symbol([session.prop_type()])
    var snapshot = session.snapshot()
    var initial_cost = _remap_cost(session._state[])
    var initial_fork = session.fork_cost()
    var before = session.work_remaining()
    _ = occurrence.node()
    var first_read = before - session.work_remaining()
    for _ in range(64):
        session.checkout(snapshot)
    before = session.work_remaining()
    _ = occurrence.node()
    var history_read = before - session.work_remaining()
    assert_true(history_read >= first_read + 64, "each truncation visit is charged")
    assert_true(_remap_cost(session._state[]) >= initial_cost + 64, "retention prepays receipt histories")
    assert_true(session.fork_cost() >= initial_fork + 64, "fork preparation prepays histories")
    session.spend(session.work_remaining())
    session.add_work(history_read - 1)
    var code = -1
    try:
        _ = occurrence.node()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code), "one unit short is a typed authoring LIMIT")
    session.add_work(10000000)
    _ = occurrence.node()
    var tx = session.transaction()
    var count = session._state[].ws[][].verified_view().watermark()
    session.spend(session.work_remaining())
    code = -1
    try:
        _ = tx.commit(exprs=[occurrence])
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code))
    tx._innermost()
    assert_equal(session._state[].ws[][].verified_view().watermark(), count)
    session.add_work(50000000)
    var kept = tx.commit(exprs=[occurrence]).expressions()[0]
    _unfold(session, definition, kept, "history_retained")

    # No retained-handle checks: isolate the transition's history admission.
    session.spend(session.work_remaining())
    session.add_work(session._state[].tables.snapshot_cost() + _remap_cost(session._state[]) - 1)
    var empty = session.transaction()
    count = session._state[].ws[][].verified_view().watermark()
    code = -1
    try:
        _ = empty.commit()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code), "transition refuses before staging receipt histories")
    empty._innermost()
    assert_equal(session._state[].ws[][].verified_view().watermark(), count)
    session.add_work(50000000)
    _ = empty.commit()
    _ = kept.node()

    # The child work fits, but its receipt remap does not. Refusal spends neither prepayment.
    var small = session.fork(work=100000)
    small.spend(13)
    var spent = UInt64(100000) - small.work_remaining()
    session.spend(session.work_remaining() - spent)
    code = -1
    try:
        session.merge(small)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code))
    assert_equal(session.work_remaining(), spent)
    session.add_work(50000000)
    session.merge(small)
    # A near-maximum child spend cannot wrap the merge's admission cost.
    var forked = session.fork(work=UInt64.MAX)
    forked.spend(forked.work_remaining())
    code = -1
    try:
        session.merge(forked)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code))
    session.add_work(50000000)

    snapshot = session.snapshot()
    var dropped = session.declare_type("DroppedAfterHistory")
    var node = dropped.node()
    var stale = definition.symbol([dropped])
    session.checkout(snapshot)
    var replacement = session.declare_type("ReplacementAfterHistory")
    assert_equal(replacement.node(), node)
    _stale(stale)
    _unfold(session, definition, kept, "history_survivor")


def run() raises:
    test_history_allowance()
    print("PASS erased-argument history admission, typed exhaustion and atomic retention retry")


def main() raises:
    run()
