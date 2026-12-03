"""Generated shims from `inspect` on; part 4 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_declaration_same_as(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def same_as(self, other: Self) -> Bool`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_declaration.ptr(self_h)
        var v_other = p[].t_declaration.ptr(a_other)[].copy()
        var r = recv[].same_as(v_other)
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_declaration_declaration(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def declaration(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_declaration.ptr(self_h)
        var r = recv[].declaration()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_declaration_name(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def name(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_declaration.ptr(self_h)
        var r = recv[].name()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_acu_operators(s: UInt64, a_budget: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def acu_operators(session: Session, mut budget: Budget) -> List[UInt32]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var r = acu_operators(p[].session, v_budget)
        var w0 = List[UInt64]()
        for x in r:
            w0.append(UInt64(x))
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    leave(s)
    return status


@export
def jd_compare(s: UInt64, a_a: UInt64, a_b: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def compare(session: Session, a: Expr, b: Expr) -> Int`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_a = p[].t_expr.ptr(a_a)[].copy()
        var v_b = p[].t_expr.ptr(a_b)[].copy()
        var r = compare(p[].session, v_a, v_b)
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_expr_type(s: UInt64, a_expression: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def expr_type(session: Session, expression: Expr, mut budget: Budget) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_expression = p[].t_expr.ptr(a_expression)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_type_expr.reserve(1)
        var r = expr_type(p[].session, v_expression, v_budget)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_inspect_dag(s: UInt64, a_e: UInt64, a_budget: Int, a_max_nodes: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def inspect_dag(session: Session, e: Expr, mut budget: Budget, max_nodes: Int = Int(0)) -> List[DagNode]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_declaration = p[].t_declaration.reserved
    var res_expr = p[].t_expr.reserved
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_e = p[].t_expr.ptr(a_e)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var v_max_nodes = a_max_nodes
        p[].t_declaration.reserve(LIST_RESERVE)
        p[].t_expr.reserve(LIST_RESERVE)
        p[].t_type_expr.reserve(LIST_RESERVE)
        var r = inspect_dag(p[].session, v_e, v_budget, v_max_nodes)
        var w0 = Writer()
        try:
            enc_List_DagNode(w0, r, pa)
        except f:
            rollback_writer(w0, pa)
            raise f^
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_declaration.reserved = res_declaration
    p[].t_expr.reserved = res_expr
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_inspect_expr(s: UInt64, a_e: UInt64, a_budget: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def inspect_expr(session: Session, e: Expr, mut budget: Budget) -> ExprView`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_declaration = p[].t_declaration.reserved
    var res_expr = p[].t_expr.reserved
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_e = p[].t_expr.ptr(a_e)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_declaration.reserve(LIST_RESERVE)
        p[].t_expr.reserve(LIST_RESERVE)
        p[].t_type_expr.reserve(LIST_RESERVE)
        var r = inspect_expr(p[].session, v_e, v_budget)
        var w0 = Writer()
        try:
            enc_ExprView(w0, r, pa)
        except f:
            rollback_writer(w0, pa)
            raise f^
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_declaration.reserved = res_declaration
    p[].t_expr.reserved = res_expr
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_inspect_type(s: UInt64, a_t: UInt64, a_budget: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def inspect_type(session: Session, t: TypeExpr, mut budget: Budget) -> TypeExprView`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_declaration = p[].t_declaration.reserved
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_t = p[].t_type_expr.ptr(a_t)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_declaration.reserve(LIST_RESERVE)
        p[].t_type_expr.reserve(LIST_RESERVE)
        var r = inspect_type(p[].session, v_t, v_budget)
        var w0 = Writer()
        try:
            enc_TypeExprView(w0, r, pa)
        except f:
            rollback_writer(w0, pa)
            raise f^
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_declaration.reserved = res_declaration
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_let_value(s: UInt64, a_e: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def let_value(session: Session, e: Expr, mut budget: Budget) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_e = p[].t_expr.ptr(a_e)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p[].t_expr.reserve(1)
        var r = let_value(p[].session, v_e, v_budget)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_open_binder(s: UInt64, a_frame: UInt64, a_e: UInt64, a_name_p: Int, a_name_n: Int, a_budget: Int, a_internal: UInt8, out_r0: Int, out_r1: Int, out_r2: Int, err: Int) abi("C") -> Int32:
    """`def open_binder(session: Session, frame: Frame, e: Expr, name: String, mut budget: Budget, internal: Bool = False) -> Tuple[Frame, Expr, Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p[].t_expr.reserved
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_e = p[].t_expr.ptr(a_e)[].copy()
        var v_name = text(a_name_p, a_name_n)
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var v_internal = a_internal != 0
        p[].t_frame.reserve(1)
        p[].t_expr.reserve(1)
        p[].t_expr.reserve(1)
        var r = open_binder(p[].session, v_frame, v_e, v_name, v_budget, v_internal)
        var _th = List[UInt64]()
        try:
            var r_0 = r[0].copy()
            _th.append(p[].put_frame(r_0^))
            var r_1 = r[1].copy()
            _th.append(p[].put_expr(r_1^))
            var r_2 = r[2].copy()
            _th.append(p[].put_expr(r_2^))
        except f:
            for h in _th:
                try:
                    p[].release(h)
                except:
                    pass
            raise f^
        store(out_r0, _th[0])
        store(out_r1, _th[1])
        store(out_r2, _th[2])
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_expr.reserved = res_expr
    p[].t_frame.reserved = res_frame
    leave(s)
    return status


@export
def jd_open_binder_at(s: UInt64, a_frame: UInt64, a_e: UInt64, a_name_p: Int, a_name_n: Int, a_budget: Int, a_internal: UInt8, out_r0: Int, out_r1: Int, out_r2: Int, err: Int) abi("C") -> Int32:
    """`def open_binder_at(session: Session, frame: Frame, e: Expr, name: String, mut budget: Budget, internal: Bool = False) -> Tuple[Frame, Expr, Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p[].t_expr.reserved
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_e = p[].t_expr.ptr(a_e)[].copy()
        var v_name = text(a_name_p, a_name_n)
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var v_internal = a_internal != 0
        p[].t_frame.reserve(1)
        p[].t_expr.reserve(1)
        p[].t_expr.reserve(1)
        var r = open_binder_at(p[].session, v_frame, v_e, v_name, v_budget, v_internal)
        var _th = List[UInt64]()
        try:
            var r_0 = r[0].copy()
            _th.append(p[].put_frame(r_0^))
            var r_1 = r[1].copy()
            _th.append(p[].put_expr(r_1^))
            var r_2 = r[2].copy()
            _th.append(p[].put_expr(r_2^))
        except f:
            for h in _th:
                try:
                    p[].release(h)
                except:
                    pass
            raise f^
        store(out_r0, _th[0])
        store(out_r1, _th[1])
        store(out_r2, _th[2])
    except f:
        status = report(f, err, s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p[].t_expr.reserved = res_expr
    p[].t_frame.reserved = res_frame
    leave(s)
    return status
