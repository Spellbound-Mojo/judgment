"""Tests for `judgment.raw_handles`: cross-shared-library borrowing and ownership transfer."""

from std.ffi import OwnedDLHandle, RTLD, external_call
from std.os import getenv
from std.sys import argv
from std.testing import assert_equal, assert_false, assert_true

from judgment import (
    Budget,
    ClaimAttachment,
    ClaimTable,
    Declaration,
    Expr,
    Fact,
    Frame,
    LibErrorKind,
    Session,
    Snapshot,
    Step,
    StopSignal,
    TypeExpr,
    assume_claim,
)
from judgment.exact import inspect_expr
from judgment.raw_handles import (
    claim_attachment_borrow_raw,
    claim_attachment_from_owned_raw,
    claim_attachment_into_owned_raw,
    claim_attachment_raw_handle,
    claim_table_borrow_raw,
    claim_table_from_owned_raw,
    claim_table_into_owned_raw,
    claim_table_raw_handle,
    declaration_borrow_raw,
    declaration_from_owned_raw,
    declaration_into_owned_raw,
    declaration_raw_handle,
    expr_borrow_raw,
    expr_from_owned_raw,
    expr_into_owned_raw,
    expr_raw_handle,
    fact_borrow_raw,
    fact_from_owned_raw,
    fact_into_owned_raw,
    fact_raw_handle,
    frame_borrow_raw,
    frame_from_owned_raw,
    frame_into_owned_raw,
    frame_raw_handle,
    session_borrow_raw,
    session_is_owned,
    session_raw_id,
    snapshot_borrow_raw,
    snapshot_from_owned_raw,
    snapshot_into_owned_raw,
    snapshot_raw_handle,
    step_borrow_raw,
    step_from_owned_raw,
    step_into_owned_raw,
    step_raw_handle,
    stop_signal_borrow_raw,
    stop_signal_from_owned_raw,
    stop_signal_into_owned_raw,
    stop_signal_raw_handle,
    type_expr_borrow_raw,
    type_expr_from_owned_raw,
    type_expr_into_owned_raw,
    type_expr_raw_handle,
)

comptime _OK: Int32 = 0


def _live_handles(s: UInt64) raises -> Int:
    var n = 0
    if external_call["jd_debug_live_handles", Int32](s, Int(Pointer(to=n))) != _OK:
        raise Error("jd_debug_live_handles failed")
    return n


def _live_sessions() -> Int:
    var n = 0
    _ = external_call["jd_debug_live_sessions", Int32](Int(Pointer(to=n)))
    return n


def _exercise_borrowed_handles(
    sid: UInt64,
    p: Expr,
    prop_ty: TypeExpr,
    base_frame: Frame,
    step: Step,
    fact: Fact,
    decl: Declaration,
    att: ClaimAttachment,
    cstep: Step,
    claims: ClaimTable,
    stop: StopSignal,
) raises:
    var bs = session_borrow_raw(sid)
    assert_false(session_is_owned(bs))
    assert_equal(session_raw_id(bs), sid)
    var bp = expr_borrow_raw(bs, expr_raw_handle(p))
    var bty = type_expr_borrow_raw(bs, type_expr_raw_handle(prop_ty))
    var bf = frame_borrow_raw(bs, frame_raw_handle(base_frame))
    var bst = step_borrow_raw(bs, step_raw_handle(step))
    var bfa = fact_borrow_raw(bs, fact_raw_handle(fact))
    var bde = declaration_borrow_raw(bs, declaration_raw_handle(decl))
    var bat = claim_attachment_borrow_raw(bs, claim_attachment_raw_handle(att))
    var bct = claim_table_borrow_raw(bs, claim_table_raw_handle(claims))
    var bcst = step_borrow_raw(bs, step_raw_handle(cstep))
    var bstop = stop_signal_borrow_raw(stop_signal_raw_handle(stop))

    # Use borrowed handles and create temporary handles that must be freed on scope exit.
    assert_equal(bp.format(), p.format())
    assert_equal(bty.format(), prop_ty.format())
    assert_equal(bst.statement().format(), step.statement().format())
    assert_equal(bfa.statement().format(), fact.statement().format())
    assert_equal(bde.name(), "P")
    assert_equal(bat.decider_name(), "test")
    var b_budget = Budget(UInt64(10000))
    assert_equal(len(bct.inspect(bs, bcst, b_budget).context), 1)
    var tmp = bp & bp
    _ = bs.eq_refl(bf, tmp)
    assert_false(bstop.requested())

    # Refusal: transferring ownership of any borrowed handle must fail with BAD_HANDLE
    # and leave the borrowed handle intact.
    var refused = False
    try:
        _ = expr_into_owned_raw(bp)
    except e:
        refused = e.kind == LibErrorKind.BAD_HANDLE
    assert_true(refused)
    assert_equal(bp.format(), p.format())

    refused = False
    try:
        _ = claim_table_into_owned_raw(bct^)
    except e:
        refused = e.kind == LibErrorKind.BAD_HANDLE
    assert_true(refused)

    refused = False
    try:
        _ = stop_signal_into_owned_raw(bstop)
    except e:
        refused = e.kind == LibErrorKind.BAD_HANDLE
    assert_true(refused)


def _exercise_borrowed_snapshot(snap: Snapshot) raises:
    var bsnap = snapshot_borrow_raw(snapshot_raw_handle(snap))
    var refused = False
    try:
        _ = snapshot_into_owned_raw(bsnap)
    except e:
        refused = e.kind == LibErrorKind.BAD_HANDLE
    assert_true(refused)


def _adopt_and_verify_plugin_results(
    s: Session,
    claims: ClaimTable,
    p: Expr,
    base_frame: Frame,
    out_step_h: UInt64,
    out_claim_frame_h: UInt64,
) raises:
    var step = step_from_owned_raw(s, out_step_h)
    var claim_frame = frame_from_owned_raw(s, out_claim_frame_h)
    assert_equal(step.statement().format(), (p == p).format())
    assert_true(claim_frame.context() != base_frame.context())
    var claim_step = s.hypothesis(claim_frame)
    var b = Budget(UInt64(10000))
    var snap = claims.inspect(s, claim_step, b)
    assert_equal(len(snap.context), 1)
    assert_equal(snap.context[0].decider_name(), "test-plugin")
    assert_equal(snap.context[0].query_text(), "plugin-query")
    var thm = s.prove_step("plugin_refl", step)
    assert_equal(thm.statement().format(), (p == p).format())


def test_in_process_borrows_and_transfers() raises:
    var sessions_before = _live_sessions()
    var s = Session()
    var sid = session_raw_id(s)
    assert_true(sid != 0)
    assert_true(session_is_owned(s))
    assert_equal(_live_sessions(), sessions_before + 1)

    var p = s.prop("P")
    var base_frame = s.base()
    var prop_ty = s.prop_type()
    var step = s.eq_refl(base_frame, p)
    var fact = s.prove_step("p_eq_p", step)
    var budget = Budget(UInt64(10000))
    var view_p = inspect_expr(s, p, budget)
    assert_true(Bool(view_p.declaration))
    var decl = view_p.declaration.value()
    var claims = ClaimTable(s)
    var cframe = assume_claim(s, claims, base_frame, p, "q0", "test", "0.1", budget)
    var cstep = s.hypothesis(cframe)
    var csnap = claims.inspect(s, cstep, budget)
    assert_equal(len(csnap.context), 1)
    var att = csnap.context[0]
    var stop = StopSignal()

    var handles_before = _live_handles(sid)
    _exercise_borrowed_handles(sid, p, prop_ty, base_frame, step, fact, decl, att, cstep, claims, stop)

    assert_equal(_live_sessions(), sessions_before + 1)
    assert_equal(_live_handles(sid), handles_before)
    # Keep all host handles live across the check above and prove none was freed by the borrows.
    assert_equal(p.format(), "P")
    assert_equal(prop_ty.format(), "Prop")
    assert_true(cframe.context() != base_frame.context())
    assert_equal(step.statement().format(), fact.statement().format())
    assert_equal(decl.name(), "P")
    assert_equal(att.decider_name(), "test")
    assert_equal(len(claims.inspect(s, cstep, budget).context), 1)
    assert_false(stop.requested())

    # Owned round-trip transfer for copyable, movable, and data handles.
    var raw_e = expr_into_owned_raw(s.prop("Q"))
    var adopted_e = expr_from_owned_raw(s, raw_e)
    assert_equal(adopted_e.format(), "Q")

    var raw_ty = type_expr_into_owned_raw(s.prop_type())
    var adopted_ty = type_expr_from_owned_raw(s, raw_ty)
    assert_equal(adopted_ty.format(), prop_ty.format())

    var raw_fr = frame_into_owned_raw(s.base())
    var adopted_fr = frame_from_owned_raw(s, raw_fr)
    var raw_st = step_into_owned_raw(s.eq_refl(adopted_fr, adopted_e))
    var adopted_st = step_from_owned_raw(s, raw_st)
    assert_equal(adopted_st.statement().format(), (adopted_e == adopted_e).format())

    var raw_fa = fact_into_owned_raw(s.prove_step("q_eq_q", adopted_st))
    var adopted_fa = fact_from_owned_raw(s, raw_fa)
    assert_equal(adopted_fa.statement().format(), adopted_st.statement().format())

    var view_q = inspect_expr(s, adopted_e, budget)
    var raw_de = declaration_into_owned_raw(view_q.declaration.value())
    var adopted_de = declaration_from_owned_raw(s, raw_de)
    assert_equal(adopted_de.name(), "Q")

    var ct2 = ClaimTable(s)
    var raw_ct = claim_table_into_owned_raw(ct2^)
    var adopted_ct = claim_table_from_owned_raw(s, raw_ct)
    var b2 = Budget(UInt64(10000))
    var cframe2 = assume_claim(s, adopted_ct, adopted_fr, adopted_e, "q1", "test", "0.1", b2)
    var cstep2 = s.hypothesis(cframe2)
    var att2 = adopted_ct.inspect(s, cstep2, b2).context[0]
    var raw_at = claim_attachment_into_owned_raw(att2^)
    var adopted_at = claim_attachment_from_owned_raw(s, raw_at)
    assert_equal(adopted_at.query_text(), "q1")

    var stop2 = StopSignal()
    var raw_stop = stop_signal_into_owned_raw(stop2^)
    var adopted_stop = stop_signal_from_owned_raw(raw_stop)
    assert_false(adopted_stop.requested())
    adopted_stop.request()
    assert_true(adopted_stop.requested())

    # Double transfer on a shared copy must fail cleanly and never double-free.
    var orig = p & adopted_e
    var alias_copy = orig
    var transferred_h = expr_into_owned_raw(orig^)
    assert_equal(expr_raw_handle(alias_copy), UInt64(0))
    var double_refused = False
    try:
        _ = expr_into_owned_raw(alias_copy^)
    except e:
        double_refused = e.kind == LibErrorKind.BAD_HANDLE
    assert_true(double_refused)
    var re_adopted = expr_from_owned_raw(s, transferred_h)
    assert_equal(re_adopted.format(), (p & adopted_e).format())

    # Snapshot borrow + owned transfer round-trip.
    var s_snap = Session()
    _ = s_snap.prop("SnapP")
    var snap = s_snap.seal()
    _exercise_borrowed_snapshot(snap)
    var raw_snap = snapshot_into_owned_raw(snap^)
    var adopted_snap = snapshot_from_owned_raw(raw_snap)
    var opened = Session.open(adopted_snap)
    assert_equal(opened.import_symbol("SnapP").format(), "SnapP")

    # Null handle / session id validation.
    var null_checks = 0
    try:
        _ = session_borrow_raw(0)
    except e:
        if e.kind == LibErrorKind.BAD_HANDLE:
            null_checks += 1
    try:
        _ = expr_borrow_raw(s, 0)
    except e:
        if e.kind == LibErrorKind.BAD_HANDLE:
            null_checks += 1
    try:
        _ = expr_from_owned_raw(s, 0)
    except e:
        if e.kind == LibErrorKind.BAD_HANDLE:
            null_checks += 1
    try:
        _ = claim_table_borrow_raw(s, 0)
    except e:
        if e.kind == LibErrorKind.BAD_HANDLE:
            null_checks += 1
    try:
        _ = stop_signal_borrow_raw(0)
    except e:
        if e.kind == LibErrorKind.BAD_HANDLE:
            null_checks += 1
    try:
        _ = snapshot_from_owned_raw(0)
    except e:
        if e.kind == LibErrorKind.BAD_HANDLE:
            null_checks += 1
    assert_equal(null_checks, 6)
    print("ok in-process raw handle borrows, transfers, and refusals")


def test_cross_shlib_plugin(plugin_path: String) raises:
    var sessions_before = _live_sessions()
    var s = Session()
    var sid = session_raw_id(s)
    var p = s.prop("PluginP")
    var frame = s.base()
    var claims = ClaimTable(s)
    var stop = StopSignal()

    var lib = OwnedDLHandle(plugin_path, RTLD.NOW | RTLD.LOCAL)
    var fn_entry = lib.get_function[Int32]("plugin_prove_and_claim")

    var handles_before = _live_handles(sid)
    var out_step_h: UInt64 = 0
    var out_claim_frame_h: UInt64 = 0
    var rc = fn_entry(
        sid,
        frame_raw_handle(frame),
        expr_raw_handle(p),
        claim_table_raw_handle(claims),
        stop_signal_raw_handle(stop),
        Int(Pointer(to=out_step_h)),
        Int(Pointer(to=out_claim_frame_h)),
    )
    assert_equal(rc, Int32(0))
    assert_true(out_step_h != 0)
    assert_true(out_claim_frame_h != 0)

    # Host session, handles, stop signal, and claim table are intact and updated.
    assert_equal(_live_sessions(), sessions_before + 1)
    assert_true(stop.requested())

    # Adopt the two owned handles returned by the plugin, verify them, and confirm zero leaks.
    var handles_with_adopted = _live_handles(sid)
    _adopt_and_verify_plugin_results(s, claims, p, frame, out_step_h, out_claim_frame_h)

    # Dropping the adopted Step and claim Frame must release every handle created during the call.
    assert_equal(_live_handles(sid), handles_before)
    assert_equal(handles_with_adopted, handles_before + 2)
    # Keep host handles alive across the live-handle check and verify none was freed by the plugin.
    assert_equal(p.format(), "PluginP")
    assert_equal(s.eq_refl(frame, p).statement().format(), (p == p).format())
    _ = claims^
    _ = s^
    _ = lib^
    print("ok cross-shlib OwnedDLHandle borrow, mutation, transfer, and zero-leak check")


def main() raises:
    test_in_process_borrows_and_transfers()
    var args = argv()
    var plugin_path = String(args[1]) if len(args) > 1 else getenv("JUDGMENT_RAW_HANDLES_PLUGIN")
    if plugin_path.byte_length() > 0:
        test_cross_shlib_plugin(plugin_path)
    print("all raw handle tests passed")
