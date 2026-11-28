"""Generated shims from `class` on; part 2 of 23 of the default variant; see `libjudgment.mojo`. Do not edit."""

from std.atomic import Atomic
from std.ffi import _Global
from std.memory import alloc
from std.os import abort
from std.sys import get_defined_string

from apn_mojo import Integer, Rational
from judgment import Arithmetic, ArithmeticLaws, AxiomBuilder, BinderFocus, Calculation, Candidate, Checkpoint, Class, ClassBuilder, ClassCase, Constant, ConstantBuilder, Definition, DefinitionBuilder, ExactPoint, ExactValue, Expr, ExprData, Fact, FilterConfig, FilterVerdict, Focus, Frame, Goal, GoalData, GuardDecision, InfiniteClass, InstanceDefinitionBuilder, ModelTheory, NativeNames, NumericValue, PolyTheory, ProfileLevel, Proof, ProofRecipe, Refinement, Reified, Retained, ScalarAtom, ScalarLibrary, ScalarProfile, ScalarRelation, Session, Snapshot, Specification, Step, Subset, SubsetBuilder, Suggestion, Tactic, TacticData, TacticReport, Tactics, TheorySnapshot, Transaction, TransferResult, Transformation, TypeConstructor, TypeData, TypeExpr, arrow, build_analysis, build_bridges, build_classes, build_classical, build_library, build_model, build_scalar, build_scalar_poly, class_split, decide, default_context, eq, evaluate, exists, forall, hole, identity, iff, implies, is_generic, lambda_, literal_facts, not_, recipe, refute, reify, session, to_guard, transfer
from judgment_shell import ClaimAttachment, Declaration, Dependency, ProfileMarker, StopSignal, TheoremExport, TheoremIdentity
from apn_mojo.complex_ball import ComplexBall
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp, LiteralValue, PolyTerm, PolyValue
from termbank import Budget
from jd_runtime import *
from jd_values import *
from jd_core_types import *


@export
def jd_class_name(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def name(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_class.ptr(self_h)
        var r = recv[].name()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_class_membership(s: UInt64, self_h: UInt64, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def membership(self, kind: TypeExpr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var recv = p[].t_class.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].membership(v_kind)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_class_token(s: UInt64, self_h: UInt64, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def token(self, kind: TypeExpr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var recv = p[].t_class.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].token(v_kind)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_class_predicate(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def predicate(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_class.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].predicate()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_class_definition(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def definition(self) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_class.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].definition()
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_class_definition_at(s: UInt64, self_h: UInt64, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def definition_at(self, kind: TypeExpr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var recv = p[].t_class.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].definition_at(v_kind)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_class_intro(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def intro(self) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_class.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].intro()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_class_elim(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def elim(self) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_class.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].elim()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_class_builder_type_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_var(mut self, name: String) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var recv = p[].t_class_builder.ptr(self_h)
        p[].t_type_expr.reserve(1)
        var r = recv[].type_var(v_name)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_class_builder_bound_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def bound_var(self, name: String, kind: TypeExpr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var recv = p[].t_class_builder.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].bound_var(v_name, v_kind)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_class_builder_superclass(s: UInt64, self_h: UInt64, a_class_: UInt64, err: Int) abi("C") -> Int32:
    """`def superclass(mut self, class_: Class)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_class_ = p[].t_class.ptr(a_class_)[].copy()
        var recv = p[].t_class_builder.ptr(self_h)
        recv[].superclass(v_class_)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_class_builder_parameter(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def parameter(mut self, name: String, kind: TypeExpr) -> Constant`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_constant = p[].t_constant.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var recv = p[].t_class_builder.ptr(self_h)
        p[].t_constant.reserve(1)
        var r = recv[].parameter(v_name, v_kind)
        store(out_r0, p[].put_constant(r^))
    except f:
        status = report(f, err, s)
    p[].t_constant.reserved = res_constant
    leave(s)
    return status


@export
def jd_class_builder_finish(s: UInt64, self_h: UInt64, a_axiom: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self, axiom: Expr) -> Class`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_class = p[].t_class.reserved
    var status = OK
    try:
        fail_context()
        var v_axiom = p[].t_expr.ptr(a_axiom)[].copy()
        var recv = p[].t_class_builder.ptr(self_h)
        p[].t_class.reserve(1)
        var r = recv[].finish(v_axiom)
        store(out_r0, p[].put_class(r^))
    except f:
        status = report(f, err, s)
    p[].t_class.reserved = res_class
    leave(s)
    return status


@export
def jd_constant_symbol(s: UInt64, self_h: UInt64, a_type_args_p: Int, a_type_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def symbol(self, type_args: List[TypeExpr] = List()) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var recv = p[].t_constant.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].symbol(v_type_args)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_constant_is_overloaded(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def is_overloaded(self) -> Bool`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_constant.ptr(self_h)
        var r = recv[].is_overloaded()
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_constant_builder_type_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_sort_p: Int, a_sort_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_var(mut self, name: String, sort: List[Class] = List()) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var l_sort = List[Class]()
        for h in words(a_sort_p, max(a_sort_n, 0)):
            l_sort.append(p[].t_class.ptr(h)[].copy())
        var v_sort = l_sort^
        var recv = p[].t_constant_builder.ptr(self_h)
        p[].t_type_expr.reserve(1)
        var r = recv[].type_var(v_name, v_sort)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_constant_builder_finish(s: UInt64, self_h: UInt64, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self, kind: TypeExpr) -> Constant`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_constant = p[].t_constant.reserved
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var recv = p[].t_constant_builder.ptr(self_h)
        p[].t_constant.reserve(1)
        var r = recv[].finish(v_kind)
        store(out_r0, p[].put_constant(r^))
    except f:
        status = report(f, err, s)
    p[].t_constant.reserved = res_constant
    leave(s)
    return status


@export
def jd_definition_symbol(s: UInt64, self_h: UInt64, a_type_args_p: Int, a_type_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def symbol(self, type_args: List[TypeExpr] = List()) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var recv = p[].t_definition.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].symbol(v_type_args)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_definition_call(s: UInt64, self_h: UInt64, a_args_p: Int, a_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __call__(self, *args: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_args = List[Expr]()
        for h in words(a_args_p, a_args_n):
            v_args.append(p[].t_expr.ptr(h)[].copy())
        var recv = p[].t_definition.ptr(self_h)
        p[].t_expr.reserve(1)
        var r: Expr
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
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_definition_equation(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def equation(self) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_definition.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].equation()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_definition_builder_type_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_sort_p: Int, a_sort_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_var(mut self, name: String, sort: List[Class] = List()) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var l_sort = List[Class]()
        for h in words(a_sort_p, max(a_sort_n, 0)):
            l_sort.append(p[].t_class.ptr(h)[].copy())
        var v_sort = l_sort^
        var recv = p[].t_definition_builder.ptr(self_h)
        p[].t_type_expr.reserve(1)
        var r = recv[].type_var(v_name, v_sort)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_definition_builder_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def var(mut self, name: String, kind: TypeExpr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var recv = p[].t_definition_builder.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].var(v_name, v_kind)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_definition_builder_vars(s: UInt64, self_h: UInt64, a_names_p: Int, a_names_n: Int, a_kind: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def vars(mut self, names: String, kind: TypeExpr) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_names = text(a_names_p, a_names_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var recv = p[].t_definition_builder.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].vars(v_names, v_kind)
        var w0 = List[UInt64]()
        for x in r:
            w0.append(p[].put_expr(x.copy()))
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_definition_builder_prop(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prop(mut self, name: String) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var recv = p[].t_definition_builder.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].prop(v_name)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_definition_builder_props(s: UInt64, self_h: UInt64, a_names_p: Int, a_names_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def props(mut self, names: String) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_names = text(a_names_p, a_names_n)
        var recv = p[].t_definition_builder.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].props(v_names)
        var w0 = List[UInt64]()
        for x in r:
            w0.append(p[].put_expr(x.copy()))
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_definition_builder_finish(s: UInt64, self_h: UInt64, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self, body: Expr) -> Definition`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_definition = p[].t_definition.reserved
    var status = OK
    try:
        fail_context()
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        var recv = p[].t_definition_builder.ptr(self_h)
        p[].t_definition.reserve(1)
        var r = recv[].finish(v_body)
        store(out_r0, p[].put_definition(r^))
    except f:
        status = report(f, err, s)
    p[].t_definition.reserved = res_definition
    leave(s)
    return status
