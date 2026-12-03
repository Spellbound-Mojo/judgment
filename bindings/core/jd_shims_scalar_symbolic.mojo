"""Generated shims from `scalar_symbolic` on; part 23 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_class_split(s: UInt64, a_profile: UInt64, a_frame: UInt64, a_x: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def class_split(session: Session, profile: ScalarProfile, frame: Frame, x: Expr) -> List[ClassCase]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var c_profile = False
    var res_expr = p[].t_expr.reserved
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_x = p[].t_expr.ptr(a_x)[].copy()
        p[].t_expr.reserve(LIST_RESERVE)
        p[].t_frame.reserve(LIST_RESERVE)
        var r = class_split(p[].session, o_profile[], v_frame, v_x)
        var w0 = Writer()
        try:
            enc_List_ClassCase(w0, r, pa)
        except f:
            rollback_writer(w0, pa)
            raise f^
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    p[].t_expr.reserved = res_expr
    p[].t_frame.reserved = res_frame
    leave(s)
    return status


@export
def jd_identity(s: UInt64, a_poly: UInt64, a_frame: UInt64, a_lhs: UInt64, a_rhs: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def identity(session: Session, poly: PolyTheory, frame: Frame, lhs: Expr, rhs: Expr, mut budget: Budget) -> Optional[Step]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_poly = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var o_poly = obj_claim_shared_poly_theory(a_poly)
        c_poly = True
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_lhs = p[].t_expr.ptr(a_lhs)[].copy()
        var v_rhs = p[].t_expr.ptr(a_rhs)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_step.reserve(1)
        var r = identity(p[].session, o_poly[], v_frame, v_lhs, v_rhs, v_budget)
        if r:
            store(out_r0, p[].put_step(r.take()))
        else:
            store(out_r0, UInt64(0))
    except f:
        status = report(f, err, s)
    if c_poly:
        obj_release_shared_poly_theory(a_poly)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_is_generic(s: UInt64, a_atom_p: Int, a_atom_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def is_generic(atom: ScalarAtom) -> Bool`."""
    var pa = 0
    if s != 0:
        var b = open_session(s)
        if b <= 0:
            return Int32(-b)
        pa = b
    var status = OK
    try:
        fail_context()
        var r_atom = Reader(a_atom_p, a_atom_n)
        var v_atom = dec_ScalarAtom(r_atom, pa)
        r_atom.done()
        var r = is_generic(v_atom)
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err, s)
    if s != 0:
        leave(s)
    return status


@export
def jd_literal_facts(s: UInt64, a_profile: UInt64, a_q_p: Int, a_q_n: Int, a_budget: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def literal_facts(session: Session, profile: ScalarProfile, q: Rational, mut budget: Budget) -> List[Step]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var c_profile = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        var r_q = Reader(a_q_p, a_q_n)
        var v_q = dec_Rational(r_q, pa)
        r_q.done()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_step.reserve(LIST_RESERVE)
        var r = literal_facts(p[].session, o_profile[], v_q, v_budget)
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_step(x.copy()))
        except f:
            for h in w0:
                try:
                    p[].release(h)
                except:
                    pass
            raise f^
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_reify(s: UInt64, a_poly: UInt64, a_frame: UInt64, a_expression: UInt64, a_budget: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def reify(session: Session, poly: PolyTheory, frame: Frame, expression: Expr, mut budget: Budget) -> Reified`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var c_poly = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p[].t_expr.reserved
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var o_poly = obj_claim_shared_poly_theory(a_poly)
        c_poly = True
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_expression = p[].t_expr.ptr(a_expression)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_expr.reserve(LIST_RESERVE)
        p[].t_step.reserve(LIST_RESERVE)
        var r = reify(p[].session, o_poly[], v_frame, v_expression, v_budget)
        var w0 = Writer()
        try:
            enc_Reified(w0, r, pa)
        except f:
            rollback_writer(w0, pa)
            raise f^
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if c_poly:
        obj_release_shared_poly_theory(a_poly)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_expr.reserved = res_expr
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_to_guard(s: UInt64, a_profile: UInt64, a_atom_p: Int, a_atom_n: Int, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def to_guard(session: Session, profile: ScalarProfile, atom: ScalarAtom, mut budget: Budget) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var c_profile = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        var r_atom = Reader(a_atom_p, a_atom_n)
        var v_atom = dec_ScalarAtom(r_atom, pa)
        r_atom.done()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_expr.reserve(1)
        var r = to_guard(p[].session, o_profile[], v_atom, v_budget)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_transfer(s: UInt64, a_profile: UInt64, a_frame: UInt64, a_lhs: UInt64, a_rhs: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def transfer(session: Session, profile: ScalarProfile, frame: Frame, lhs: Expr, rhs: Expr, mut budget: Budget) -> TransferResult`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_profile = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_transfer_result = p[].t_transfer_result.reserved
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_lhs = p[].t_expr.ptr(a_lhs)[].copy()
        var v_rhs = p[].t_expr.ptr(a_rhs)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_transfer_result.reserve(1)
        var r = transfer(p[].session, o_profile[], v_frame, v_lhs, v_rhs, v_budget)
        store(out_r0, p[].put_transfer_result(r^))
    except f:
        status = report(f, err, s)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_transfer_result.reserved = res_transfer_result
    leave(s)
    return status
