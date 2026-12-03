"""Generated shims from `claims` on; part 2 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

from std.atomic import Atomic
from std.ffi import _Global
from std.memory import alloc
from std.os import abort
from std.sys import get_defined_string

from apn_mojo import Integer, Rational
from judgment import Arithmetic, ArithmeticLaws, AxiomBuilder, BinderFocus, Calculation, Candidate, Checkpoint, ClaimAttachment, ClaimSnapshot, ClaimTable, Class, ClassBuilder, ClassCase, Constant, ConstantBuilder, DagNode, Declaration, Definition, DefinitionBuilder, Dependency, DependencyClass, EvidenceLabel, EvidenceLevel, ExactPoint, ExactValue, Expr, ExprData, ExprView, Fact, FilterConfig, FilterVerdict, Focus, Frame, Goal, GoalData, GuardDecision, InfiniteClass, InstanceDefinitionBuilder, ModelTheory, NativeNames, NumericValue, PolyTheory, ProfileLevel, Proof, ProofRecipe, Refinement, Reified, Retained, ScalarAtom, ScalarLibrary, ScalarProfile, ScalarRelation, Session, Snapshot, Specification, Step, Subset, SubsetBuilder, Suggestion, Tactic, TacticData, TacticReport, Tactics, TheorySnapshot, Transaction, TransferResult, Transformation, TypeConstructor, TypeData, TypeExpr, TypeExprView, acu_operators, arrow, assume_claim, build_analysis, build_bridges, build_classes, build_classical, build_library, build_model, build_scalar, build_scalar_poly, class_split, compare, decide, default_context, discharge, eq, evaluate, exists, export_claims, expr_type, forall, hole, identity, iff, implies, inspect_dag, inspect_expr, inspect_type, is_generic, label, lambda_, let_value, literal_facts, not_, open_binder, open_binder_at, recipe, refute, reify, session, to_guard, transfer
from judgment_shell import ProfileMarker, StopSignal, TheoremExport, TheoremIdentity
from apn_mojo.complex_ball import ComplexBall
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp, LiteralValue, PolyTerm, PolyValue
from termbank import Budget
from jd_runtime import *
from jd_values import *
from jd_core_types import *


@export
def jd_claim_attachment_frame_context(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def frame_context(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_attachment.ptr(self_h)
        var r = recv[].frame_context()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_claim_attachment_hypothesis_position(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def hypothesis_position(self) -> Int`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_attachment.ptr(self_h)
        var r = recv[].hypothesis_position()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_claim_attachment_claimed_proposition(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def claimed_proposition(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_attachment.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].claimed_proposition()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_claim_attachment_query_text(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def query_text(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_attachment.ptr(self_h)
        var r = recv[].query_text()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_claim_attachment_decider_name(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def decider_name(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_attachment.ptr(self_h)
        var r = recv[].decider_name()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_claim_attachment_decider_version(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def decider_version(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_attachment.ptr(self_h)
        var r = recv[].decider_version()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_claim_table_new(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __init__(out self, session: Session)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_claim_table = p[].t_claim_table.reserved
    var status = OK
    try:
        fail_context()
        p[].t_claim_table.reserve(1)
        var r = ClaimTable(p[].session)
        store(out_r0, p[].put_claim_table(r^))
    except f:
        status = report(f, err, s)
    p[].t_claim_table.reserved = res_claim_table
    leave(s)
    return status


@export
def jd_claim_table_register(s: UInt64, self_h: UInt64, a_session: UInt64, a_frame: UInt64, a_proposition: UInt64, a_query_p: Int, a_query_n: Int, a_decider_p: Int, a_decider_n: Int, a_version_p: Int, a_version_n: Int, a_budget: Int, err: Int) abi("C") -> Int32:
    """`def register(self, session: Session, frame: Frame, proposition: Expr, query: String, decider: String, version: String, mut budget: Budget)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_table.ptr(self_h)
        if a_session != s:
            var chk_session = open_session(a_session)
            if chk_session <= 0:
                raise Fail(Int32(-chk_session), "the argument session")
            leave(a_session)
            raise Fail.lib(LIB_WRONG_KERNEL, "another session's handle")
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        var v_query = text(a_query_p, a_query_n)
        var v_decider = text(a_decider_p, a_decider_n)
        var v_version = text(a_version_p, a_version_n)
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        recv[].register(p[].session, v_frame, v_proposition, v_query, v_decider, v_version, v_budget)
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    leave(s)
    return status


@export
def jd_claim_table_inspect(s: UInt64, self_h: UInt64, a_session: UInt64, a_step: UInt64, a_budget: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def inspect(self, session: Session, step: Step, mut budget: Budget) -> ClaimSnapshot`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_claim_attachment = p[].t_claim_attachment.reserved
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_table.ptr(self_h)
        if a_session != s:
            var chk_session = open_session(a_session)
            if chk_session <= 0:
                raise Fail(Int32(-chk_session), "the argument session")
            leave(a_session)
            raise Fail.lib(LIB_WRONG_KERNEL, "another session's handle")
        var v_step = p[].t_step.ptr(a_step)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_claim_attachment.reserve(LIST_RESERVE)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].inspect(p[].session, v_step, v_budget)
        var w0 = Writer()
        try:
            enc_ClaimSnapshot(w0, r, pa)
        except f:
            rollback_writer(w0, pa)
            raise f^
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_claim_attachment.reserved = res_claim_attachment
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_claim_table_restore(s: UInt64, self_h: UInt64, a_session: UInt64, a_step: UInt64, a_snapshot_p: Int, a_snapshot_n: Int, a_budget: Int, err: Int) abi("C") -> Int32:
    """`def restore(mut self, session: Session, step: Step, snapshot: ClaimSnapshot, mut budget: Budget)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var recv = p[].t_claim_table.ptr(self_h)
        if a_session != s:
            var chk_session = open_session(a_session)
            if chk_session <= 0:
                raise Fail(Int32(-chk_session), "the argument session")
            leave(a_session)
            raise Fail.lib(LIB_WRONG_KERNEL, "another session's handle")
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var r_snapshot = Reader(a_snapshot_p, a_snapshot_n)
        var v_snapshot = dec_ClaimSnapshot(r_snapshot, pa)
        r_snapshot.done()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        recv[].restore(p[].session, v_step, v_snapshot, v_budget)
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    leave(s)
    return status


@export
def jd_dependency_declaration_id(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def declaration_id(self) -> UInt32`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_dependency(self_h)
        var r = recv.declaration_id()
        store(out_r0, r)
    except f:
        status = report(f, err)
    return status


@export
def jd_dependency_dependency_class(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def dependency_class(self) -> DependencyClass`."""
    var pa = 0  # no session: the values hold no handles
    var status = OK
    try:
        fail_context()
        var recv = arena_get_dependency(self_h)
        var r = recv.dependency_class()
        var w0 = Writer()
        enc_DependencyClass(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_dependency_source_text(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def source_text(self) -> String`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_dependency(self_h)
        var r = recv.source_text()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_assume_claim(s: UInt64, a_table: UInt64, a_parent: UInt64, a_proposition: UInt64, a_query_p: Int, a_query_n: Int, a_decider_p: Int, a_decider_n: Int, a_version_p: Int, a_version_n: Int, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def assume_claim(session: Session, table: ClaimTable, parent: Frame, proposition: Expr, query: String, decider: String, version: String, mut budget: Budget) -> Frame`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        var v_table = p[].t_claim_table.ptr(a_table)
        var v_parent = p[].t_frame.ptr(a_parent)[].copy()
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        var v_query = text(a_query_p, a_query_n)
        var v_decider = text(a_decider_p, a_decider_n)
        var v_version = text(a_version_p, a_version_n)
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_frame.reserve(1)
        var r = assume_claim(p[].session, v_table[], v_parent, v_proposition, v_query, v_decider, v_version, v_budget)
        store(out_r0, p[].put_frame(r^))
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_frame.reserved = res_frame
    leave(s)
    return status


@export
def jd_discharge(s: UInt64, a_table: UInt64, a_guarded: UInt64, a_proof: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def discharge(session: Session, mut table: ClaimTable, guarded: Step, proof: Step, mut budget: Budget) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_table = p[].t_claim_table.ptr(a_table)
        var v_guarded = p[].t_step.ptr(a_guarded)[].copy()
        var v_proof = p[].t_step.ptr(a_proof)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_step.reserve(1)
        var r = discharge(p[].session, v_table[], v_guarded, v_proof, v_budget)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_export_claims(s: UInt64, a_table: UInt64, a_step: UInt64, a_frames_p: Int, a_frames_n: Int, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def export_claims(session: Session, mut table: ClaimTable, step: Step, frames: List[Frame], mut budget: Budget) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_table = p[].t_claim_table.ptr(a_table)
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var l_frames = List[Frame]()
        for h in words(a_frames_p, max(a_frames_n, 0)):
            l_frames.append(p[].t_frame.ptr(h)[].copy())
        var v_frames = l_frames^
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_step.reserve(1)
        var r = export_claims(p[].session, v_table[], v_step, v_frames, v_budget)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_label(s: UInt64, a_claims: UInt64, a_step: UInt64, a_budget: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def label(session: Session, claims: ClaimTable, step: Step, mut budget: Budget) -> EvidenceLabel`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_claim_attachment = p[].t_claim_attachment.reserved
    var a_res_dependency = 0
    var status = OK
    try:
        fail_context()
        var v_claims = p[].t_claim_table.ptr(a_claims)
        var v_step = p[].t_step.ptr(a_step)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_claim_attachment.reserve(LIST_RESERVE)
        arena_reserve_dependency(LIST_RESERVE)
        a_res_dependency += LIST_RESERVE
        var r = label(p[].session, v_claims[], v_step, v_budget)
        var w0 = Writer()
        w0.set_data_reserve(K_DEPENDENCY, a_res_dependency)
        try:
            enc_EvidenceLabel(w0, r, pa)
        except f:
            a_res_dependency = w0.remaining_data_reserve(K_DEPENDENCY)
            rollback_writer(w0, pa)
            raise f^
        a_res_dependency = w0.remaining_data_reserve(K_DEPENDENCY)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_claim_attachment.reserved = res_claim_attachment
    arena_unreserve_dependency(a_res_dependency)
    leave(s)
    return status
