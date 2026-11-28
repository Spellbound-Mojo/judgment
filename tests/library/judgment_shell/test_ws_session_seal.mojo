"""Snapshots and seals (P5.2, the approved table: `Snapshot`, `Session.open`; G6, G9).

A snapshot over a checked core bank opens sessions; a session's work,
sealed, is committed into the bank and checked there, and the longer
snapshot opens sessions that see it, while the earlier snapshot keeps its
prefix and the sealed session is closed. A seal is refused before any
change for a session over a bank, a fork, an open transaction or fork, a bank
that has advanced, a profile marker that does not match, or an allowance
that cannot pay for it, and the session goes on. A snapshot is refused
for a writer of another bank and for rows not all checked.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_AXIOM, DagBank, NodeId, ProofId, TheoryId
from judgment_core.checker import core_prefix
from judgment_core.checker_base import DETAIL_NOT_PROP, RefusalKind
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_snapshots import ProfileMarker, _snapshot
from judgment_shell._ws_export import _check_base
from judgment_shell._ws_handles import forall
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core, _decls_above_core
from library.support.dag_identity import checked_bank


def _kind_of_type(d: Session, name: String) -> Int:
    try:
        _ = d.import_type(name)
        return -1
    except e:
        return Int(e.kind.code)


def test_seal_and_open() raises:
    var core = _core()
    var d = Session.open(core)
    var t = d.declare_type("T")
    var z = d.symbol("z", t)
    var x = d.bound_var("x", t)
    var ax = d.axiom("all_z", forall(x, x == z))
    var later = d.seal()
    # The sealed session is closed: its operations are refused and its handles stale.
    var closed = -1
    try:
        _ = d.true_()
    except e:
        closed = Int(e.kind.code)
    assert_equal(closed, Int(LibErrorKind.SHAPE.code), "a sealed session's operations")
    var stale = False
    try:
        _ = ax.statement()
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "a sealed session's handles are stale")
    # The longer snapshot's sessions see the sealed work; the earlier one's do not.
    var after = Session.open(later)
    assert_equal(after.import_symbol("z").format(), "z", "the sealed constant")
    _ = after.import_type("T")
    var before = Session.open(core)
    assert_true(_kind_of_type(before, "T") >= 0, "the earlier snapshot keeps its prefix")
    # Two sessions over one snapshot; a seal of the one that has not advanced, then the other is refused.
    var first = Session.open(later)
    var second = Session.open(later)
    _ = first.declare_type("U")
    _ = second.declare_type("V")
    var third = first.seal()
    var kind = -1
    try:
        _ = second.seal()
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "the bank has advanced since the snapshot")
    # The refused session goes on.
    _ = second.declare_type("W")
    var last = Session.open(third)
    _ = last.import_type("U")
    _ = last.import_symbol("z")
    _ = last.declare_type("V")


def _abandoned_fork(d: Session) raises:
    var gone = d.fork()
    _ = gone.declare_type("Gone")


def test_refusals_before_change() raises:
    var core = _core()
    var shape = Int(LibErrorKind.SHAPE.code)
    # A session over a bank, not a snapshot.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var plain = Session._over(bank, view, 0, view.top())
    var kinds = List[Int]()
    try:
        _ = plain.seal()
    except e:
        kinds.append(Int(e.kind.code))
    # A transaction open.
    var d = Session.open(core)
    var tx = d.transaction()
    _ = d.declare_type("T")
    try:
        _ = d.seal()
    except e:
        kinds.append(Int(e.kind.code))
    _ = tx.commit()
    # A fork.
    var f = d.fork()
    try:
        _ = f.seal()
    except e:
        kinds.append(Int(e.kind.code))
    # The session with its fork open.
    try:
        _ = d.seal()
    except e:
        kinds.append(Int(e.kind.code))
    assert_equal(len(kinds), 4, "every refusal raised")
    for k in kinds:
        assert_equal(k, shape, "refused before any change")
    # The session goes on: the fork merged, then sealed.
    _ = f.declare_type("U")
    d.merge(f)
    # A fork dropped without a merge is discarded: it does not block the seal.
    _abandoned_fork(d)
    var sealed = Session.open(d.seal())
    _ = sealed.import_type("U")


def test_marker_and_limit() raises:
    var core = _core()
    assert_equal(Session.open(core, work=0).work_remaining(), UInt64(0))
    var source = Session.open(core)
    _ = source.declare_type("T")
    var single = source.seal()
    for work in range(2):
        var limited = False
        try:
            _ = Session.open(single, work=UInt64(work))
        except e:
            limited = e.kind == LibErrorKind.LIMIT
        assert_true(limited, "opening charges the declaration and its segment")
    var exact = Session.open(single, work=2)
    assert_equal(exact.work_remaining(), UInt64(0))
    exact.add_work(100)
    assert_equal(exact.import_type("T").format(), "T")
    var d = Session.open(_core())
    _ = d.declare_type("P")
    var p = d.symbol("p", d.prop_type())
    _ = d.axiom("p_holds", p)
    var n = _decls_above_core(d)
    var marked = d.seal(Optional(ProfileMarker(0, n)))
    assert_equal(marked.profile(), 0, "the snapshot's profile")
    var marker_limited = False
    try:
        _ = Session.open(marked, work=0)
    except e:
        marker_limited = e.kind == LibErrorKind.LIMIT
    assert_true(marker_limited, "the caller's allowance also covers checking the profile marker")
    _ = Session.open(marked).import_symbol("p")
    # A marker counting more declarations than the prefix holds: refused before any change, the session open.
    var e2 = Session.open(marked)
    _ = e2.declare_type("Q")
    var kernel = Int(LibErrorKind.KERNEL.code)
    var kind = -1
    try:
        _ = e2.seal(Optional(ProfileMarker(0, n + 100)))
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, kernel, "a marker that does not match")
    _ = e2.declare_type("Q2")
    # An allowance that cannot pay for the seal: LIMIT before any change; the session goes on and seals once paid.
    var saved = e2._state[].budget.remaining
    e2._state[].budget.remaining = 1
    kind = -1
    try:
        _ = e2.seal()
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.LIMIT.code), "an allowance that cannot pay")
    e2._state[].budget.remaining = saved
    _ = e2.declare_type("Q3")
    var resealed = Session.open(e2.seal())
    _ = resealed.import_type("Q3")
    _ = resealed.import_symbol("p")
    # Earlier snapshots still open.
    _ = Session.open(marked).import_symbol("p")


def test_snapshot_refusals() raises:
    var kernel = Int(LibErrorKind.KERNEL.code)
    # A writer of another bank.
    var a = DagBank()
    var wa = ArcPointer(a.writer())
    checked_bank(a, wa)
    var b = DagBank()
    var wb = ArcPointer(b.writer())
    checked_bank(b, wb)
    var end = UInt64(a.committed())
    var kind = -1
    try:
        _ = _snapshot(a^, wb, 0, end)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, kernel, "a writer of another bank")
    # Rows not all checked: the core prefix written, never checked.
    var c = DagBank()
    var wc = ArcPointer(c.writer())
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(wc[], budget)
    _ = wc[].publish()
    var c_end = UInt64(c.committed())
    kind = -1
    try:
        _ = _snapshot(c^, wc, 0, c_end)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, kernel, "rows not all checked")


def test_committed_refusal_diagnostics() raises:
    for declaration in range(2):
        var session = Session.open(_core())
        var truth = session.truth(session.base()).proof()
        var sealed = session.seal()
        ref writer = sealed._store[].writer[]
        var budget = Budget(UInt64.MAX)
        var core = writer.view().core()
        if declaration:
            var segment = writer.new_segment(TheoryId(core.root))
            var name = writer.intern_bytes(String("bad_axiom").as_bytes(), budget)
            var ops: List[UInt32] = [name.index, core.prop, 0]
            _ = writer.declare(DECL_AXIOM, segment, TheoryId(core.root), Span(ops))
        else:
            var row = writer.view().proof(ProofId(truth))
            var operands: List[UInt32] = [row.context.index]
            _ = writer.intern_proof(row.rule, Span(operands), NodeId(core.false_), row.hyps, row.deps,
                                    row.context, row.signature, row.home, budget)
        _ = writer.publish()
        var bad_row = writer.view().top() - 1
        var rejected = False
        try:
            _ = _check_base(sealed._store)
        except error:
            assert_equal(error.kind.code, LibErrorKind.KERNEL.code)
            assert_true(Bool(error.refusal))
            var detail = error.refusal.value()
            assert_equal(detail.row, bad_row)
            if declaration:
                assert_equal(detail.kind.code, RefusalKind.ILL_TYPED.code)
                assert_equal(detail.detail, DETAIL_NOT_PROP)
            else:
                assert_equal(detail.kind.code, RefusalKind.MISMATCH.code)
            rejected = True
        assert_true(rejected, "the checked bank refuses the malformed row")


def run() raises:
    """Run the test's checks."""
    test_seal_and_open()
    test_refusals_before_change()
    test_marker_and_limit()
    test_snapshot_refusals()
    test_committed_refusal_diagnostics()
    print("test_ws_session_seal: ok")


def main() raises:
    run()
