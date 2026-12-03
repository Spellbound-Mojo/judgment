"""Generated shims from `goal` on; part 7 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_goal_id(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def id(self) -> Int`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        var r = recv[].id()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_goal_name(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def name(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        var r = recv[].name()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_goal_path(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def path(self) -> List[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        var r = recv[].path()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_goal_status(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def status(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        var r = recv[].status()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_goal_target(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def target(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].target()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_goal_type_params(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def type_params(self) -> List[TypeExpr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        p[].t_type_expr.reserve(LIST_RESERVE)
        var r = recv[].type_params()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_type_expr(x.copy()))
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
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_goal_variables(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def variables(self) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].variables()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_expr(x.copy()))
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
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_goal_assumptions(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def assumptions(self) -> List[Step]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        p[].t_step.reserve(LIST_RESERVE)
        var r = recv[].assumptions()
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
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_goal_data(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def data(self) -> GoalData`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_goal_data = 0
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        arena_reserve_goal_data(1)
        a_res_goal_data += 1
        var r = recv[].data()
        var h0 = arena_put_goal_data(r^, True)
        a_res_goal_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err, s)
    arena_unreserve_goal_data(a_res_goal_data)
    leave(s)
    return status


@export
def jd_goal_format(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_goal.ptr(self_h)
        var r = recv[].format()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_goal_write(s: UInt64, self_h: UInt64, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(Goal)`, its `write_to` text."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        give_bytes(String(p[].t_goal.ptr(self_h)[]), out_p, out_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_goal_data_path(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def path(self) -> List[String]`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        var r = recv.path()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_goal_data_status(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def status(self) -> String`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        var r = recv.status()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_goal_data_revision(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def revision(self) -> UInt64`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        var r = recv.revision()
        store(out_r0, r)
    except f:
        status = report(f, err)
    return status


@export
def jd_goal_data_target(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def target(self) -> ExprData`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = recv.target()
        var h0 = arena_put_expr_data(r^, True)
        a_res_expr_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_goal_data_type_params(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def type_params(self) -> List[String]`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        var r = recv.type_params()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_goal_data_variables(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def variables(self) -> List[String]`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        var r = recv.variables()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_goal_data_variable_types(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def variable_types(self) -> List[TypeData]`."""
    var a_res_type_data = 0
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        arena_reserve_type_data(LIST_RESERVE)
        a_res_type_data += LIST_RESERVE
        var r = recv.variable_types()
        var w0 = List[UInt64]()
        try:
            for x in r:
                var fr = a_res_type_data > 0
                var h = arena_put_type_data(x.copy(), fr)
                if fr:
                    a_res_type_data -= 1
                w0.append(h)
        except f:
            for h in w0:
                arena_release_handle(h)
            raise f^
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    arena_unreserve_type_data(a_res_type_data)
    return status


@export
def jd_goal_data_premises(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def premises(self) -> List[String]`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        var r = recv.premises()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_goal_data_statements(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def statements(self) -> List[ExprData]`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var recv = arena_get_goal_data(self_h)
        arena_reserve_expr_data(LIST_RESERVE)
        a_res_expr_data += LIST_RESERVE
        var r = recv.statements()
        var w0 = List[UInt64]()
        try:
            for x in r:
                var fr = a_res_expr_data > 0
                var h = arena_put_expr_data(x.copy(), fr)
                if fr:
                    a_res_expr_data -= 1
                w0.append(h)
        except f:
            for h in w0:
                arena_release_handle(h)
            raise f^
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_instance_definition_builder_type_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_sort_p: Int, a_sort_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_var(mut self, name: String, sort: List[Class] = List()) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_instance_definition_builder.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var l_sort = List[Class]()
        for h in words(a_sort_p, max(a_sort_n, 0)):
            l_sort.append(p[].t_class.ptr(h)[].copy())
        var v_sort = l_sort^
        p[].t_type_expr.reserve(1)
        var r = recv[].type_var(v_name, v_sort)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_instance_definition_builder_finish(s: UInt64, self_h: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self, type_args: List[TypeExpr], body: Expr) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_instance_definition_builder.ptr(self_h)
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_fact.reserve(1)
        var r = recv[].finish(v_type_args, v_body)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status
