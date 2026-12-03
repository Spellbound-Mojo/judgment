"""Generated shims from `transformation` on; part 19 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_transformation_input(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def input(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].input()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_transformation_output(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def output(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].output()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_transformation_focus(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def focus(self) -> Focus`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].focus()
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_transformation_at(s: UInt64, self_h: UInt64, a_expression: UInt64, a_occurrence: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def at(self, expression: Expr, occurrence: Int = Int(0)) -> Focus`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        var v_expression = p[].t_expr.ptr(a_expression)[].copy()
        var v_occurrence = a_occurrence
        p[].t_focus.reserve(1)
        var r = recv[].at(v_expression, v_occurrence)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_transformation_use_step_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_theorem: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def use(self, theorem: Step, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        var v_theorem = p[].t_step.ptr(a_theorem)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var l_terms = List[Expr]()
        for h in words(a_terms_p, max(a_terms_n, 0)):
            l_terms.append(p[].t_expr.ptr(h)[].copy())
        var v_terms = l_terms^
        var l_using = List[Step]()
        for h in words(a_using_p, max(a_using_n, 0)):
            l_using.append(p[].t_step.ptr(h)[].copy())
        var v_using = l_using^
        p[].t_step.reserve(1)
        var r = recv[].use(v_theorem, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_transformation_use_fact_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_theorem: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def use(self, theorem: Fact, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        var v_theorem = p[].t_fact.ptr(a_theorem)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var l_terms = List[Expr]()
        for h in words(a_terms_p, max(a_terms_n, 0)):
            l_terms.append(p[].t_expr.ptr(h)[].copy())
        var v_terms = l_terms^
        var l_using = List[Step]()
        for h in words(a_using_p, max(a_using_n, 0)):
            l_using.append(p[].t_step.ptr(h)[].copy())
        var v_using = l_using^
        p[].t_step.reserve(1)
        var r = recv[].use(v_theorem, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_transformation_evidence(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def evidence(self) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].evidence()
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_transformation_apply_step(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(self, fact: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        var v_fact = p[].t_step.ptr(a_fact)[].copy()
        p[].t_step.reserve(1)
        var r = recv[].apply(v_fact)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_transformation_apply_fact(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(self, fact: Fact) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        var v_fact = p[].t_fact.ptr(a_fact)[].copy()
        p[].t_step.reserve(1)
        var r = recv[].apply(v_fact)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_transformation_context(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def context(self) -> Goal`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_goal = p[].t_goal.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transformation.ptr(self_h)
        p[].t_goal.reserve(1)
        var r = recv[].context()
        store(out_r0, p[].put_goal(r^))
    except f:
        status = report(f, err, s)
    p[].t_goal.reserved = res_goal
    leave(s)
    return status


@export
def jd_type_constructor_name(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def name(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_type_constructor.ptr(self_h)
        var r = recv[].name()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_type_constructor_arity(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def arity(self) -> Int`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_type_constructor.ptr(self_h)
        var r = recv[].arity()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_type_constructor_call(s: UInt64, self_h: UInt64, a_args_p: Int, a_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __call__(self, *args: TypeExpr) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_type_constructor.ptr(self_h)
        var v_args = List[TypeExpr]()
        for h in words(a_args_p, a_args_n):
            v_args.append(p[].t_type_expr.ptr(h)[].copy())
        p[].t_type_expr.reserve(1)
        var r: TypeExpr
        if len(v_args) == 0:
            r = recv[].__call__()
        elif len(v_args) == 1:
            r = recv[].__call__(v_args[0])
        elif len(v_args) == 2:
            r = recv[].__call__(v_args[0], v_args[1])
        elif len(v_args) == 3:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2])
        elif len(v_args) == 4:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3])
        elif len(v_args) == 5:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4])
        elif len(v_args) == 6:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5])
        elif len(v_args) == 7:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6])
        elif len(v_args) == 8:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7])
        elif len(v_args) == 9:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7], v_args[8])
        elif len(v_args) == 10:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7], v_args[8], v_args[9])
        elif len(v_args) == 11:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7], v_args[8], v_args[9], v_args[10])
        elif len(v_args) == 12:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7], v_args[8], v_args[9], v_args[10], v_args[11])
        elif len(v_args) == 13:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7], v_args[8], v_args[9], v_args[10], v_args[11], v_args[12])
        elif len(v_args) == 14:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7], v_args[8], v_args[9], v_args[10], v_args[11], v_args[12], v_args[13])
        elif len(v_args) == 15:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7], v_args[8], v_args[9], v_args[10], v_args[11], v_args[12], v_args[13], v_args[14])
        elif len(v_args) == 16:
            r = recv[].__call__(v_args[0], v_args[1], v_args[2], v_args[3], v_args[4], v_args[5], v_args[6], v_args[7], v_args[8], v_args[9], v_args[10], v_args[11], v_args[12], v_args[13], v_args[14], v_args[15])
        else:
            raise Fail.lib(LIB_SHAPE, "more than 16 variadic arguments through the core")
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_type_constructor_apply(s: UInt64, self_h: UInt64, a_args_p: Int, a_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(self, args: List[TypeExpr]) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_type_constructor.ptr(self_h)
        var l_args = List[TypeExpr]()
        for h in words(a_args_p, max(a_args_n, 0)):
            l_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_args = l_args^
        p[].t_type_expr.reserve(1)
        var r = recv[].apply(v_args)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_type_data_name(a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def name(name: String) -> Self`."""
    var a_res_type_data = 0
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        arena_reserve_type_data(1)
        a_res_type_data += 1
        var r = TypeData.name(v_name)
        var h0 = arena_put_type_data(r^, True)
        a_res_type_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_type_data(a_res_type_data)
    return status


@export
def jd_type_data_arrow(a_domain: UInt64, a_codomain: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def arrow(domain, codomain: Self) -> Self`."""
    var a_res_type_data = 0
    var status = OK
    try:
        fail_context()
        var v_domain = arena_get_type_data(a_domain)
        var v_codomain = arena_get_type_data(a_codomain)
        arena_reserve_type_data(1)
        a_res_type_data += 1
        var r = TypeData.arrow(v_domain, v_codomain)
        var h0 = arena_put_type_data(r^, True)
        a_res_type_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_type_data(a_res_type_data)
    return status


@export
def jd_type_data_prop(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prop() -> Self`."""
    var a_res_type_data = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_type_data(1)
        a_res_type_data += 1
        var r = TypeData.prop()
        var h0 = arena_put_type_data(r^, True)
        a_res_type_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_type_data(a_res_type_data)
    return status


@export
def jd_type_data_format(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self) -> String`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_type_data(self_h)
        var r = recv.format()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_type_expr_node(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def node(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_type_expr.ptr(self_h)
        var r = recv[].node()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_type_expr_same_as(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def same_as(self, other: Self) -> Bool`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_type_expr.ptr(self_h)
        var v_other = p[].t_type_expr.ptr(a_other)[].copy()
        var r = recv[].same_as(v_other)
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_type_expr_format(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_type_expr.ptr(self_h)
        var r = recv[].format()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_arrow(s: UInt64, a_domain: UInt64, a_codomain: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def arrow(domain: TypeExpr, codomain: TypeExpr) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_domain = p[].t_type_expr.ptr(a_domain)[].copy()
        var v_codomain = p[].t_type_expr.ptr(a_codomain)[].copy()
        p[].t_type_expr.reserve(1)
        var r = arrow(v_domain, v_codomain)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_eq(s: UInt64, a_left: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def eq(left: Expr, right: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_left = p[].t_expr.ptr(a_left)[].copy()
        var v_right = p[].t_expr.ptr(a_right)[].copy()
        p[].t_expr.reserve(1)
        var r = eq(v_left, v_right)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_exists(s: UInt64, a_variable: UInt64, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def exists(variable: Expr, body: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_variable = p[].t_expr.ptr(a_variable)[].copy()
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_expr.reserve(1)
        var r = exists(v_variable, v_body)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_forall(s: UInt64, a_variable: UInt64, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def forall(variable: Expr, body: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_variable = p[].t_expr.ptr(a_variable)[].copy()
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_expr.reserve(1)
        var r = forall(v_variable, v_body)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_hole(s: UInt64, a_name_p: Int, a_name_n: Int, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def hole(name: String, proposition: Expr) -> ProofRecipe`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_proof_recipe.reserve(1)
        var r = hole(v_name, v_proposition)
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_iff(s: UInt64, a_left: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def iff(left: Expr, right: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_left = p[].t_expr.ptr(a_left)[].copy()
        var v_right = p[].t_expr.ptr(a_right)[].copy()
        p[].t_expr.reserve(1)
        var r = iff(v_left, v_right)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_implies(s: UInt64, a_left: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def implies(left: Expr, right: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_left = p[].t_expr.ptr(a_left)[].copy()
        var v_right = p[].t_expr.ptr(a_right)[].copy()
        p[].t_expr.reserve(1)
        var r = implies(v_left, v_right)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_lambda(s: UInt64, a_variable: UInt64, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def lambda_(variable: Expr, body: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_variable = p[].t_expr.ptr(a_variable)[].copy()
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_expr.reserve(1)
        var r = lambda_(v_variable, v_body)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_not(s: UInt64, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def not_(proposition: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_expr.reserve(1)
        var r = not_(v_proposition)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_recipe_step(s: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def recipe(fact: Step) -> ProofRecipe`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var v_fact = p[].t_step.ptr(a_fact)[].copy()
        p[].t_proof_recipe.reserve(1)
        var r = recipe(v_fact)
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_recipe_fact(s: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def recipe(fact: Fact) -> ProofRecipe`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var v_fact = p[].t_fact.ptr(a_fact)[].copy()
        p[].t_proof_recipe.reserve(1)
        var r = recipe(v_fact)
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_default_context(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def default_context(session: Session) -> Frame`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        p[].t_frame.reserve(1)
        var r = default_context(p[].session)
        store(out_r0, p[].put_frame(r^))
    except f:
        status = report(f, err, s)
    p[].t_frame.reserved = res_frame
    leave(s)
    return status


@export
def jd_model_theory_constant(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def constant(self, session: Session, name: String) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_self = False
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_model_theory(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_expr.reserve(1)
        var r = recv[].constant(p[].session, v_name)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_model_theory(self_h)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_model_theory_fact(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fact(self, session: Session, name: String) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_self = False
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_model_theory(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = recv[].fact(p[].session, v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_model_theory(self_h)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_model_theory_operations(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def operations(self) -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_model_theory(self_h)
        c_self = True
        var r = recv[].operations()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_model_theory(self_h)
    return status


@export
def jd_model_theory_sealed_snapshot(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def sealed_snapshot(self) -> Snapshot`."""
    var c_self = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_model_theory(self_h)
        c_self = True
        arena_reserve_snapshot(1)
        a_res_snapshot += 1
        var r = recv[].sealed_snapshot()
        var h0 = arena_put_snapshot(r^, True)
        a_res_snapshot -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_model_theory(self_h)
    arena_unreserve_snapshot(a_res_snapshot)
    return status
