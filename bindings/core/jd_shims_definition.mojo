"""Generated shims from `definition` on; part 5 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
        var recv = p[].t_definition.ptr(self_h)
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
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
        var recv = p[].t_definition.ptr(self_h)
        var v_args = List[Expr]()
        for h in words(a_args_p, a_args_n):
            v_args.append(p[].t_expr.ptr(h)[].copy())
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
        var recv = p[].t_definition_builder.ptr(self_h)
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
        var recv = p[].t_definition_builder.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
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
        var recv = p[].t_definition_builder.ptr(self_h)
        var v_names = text(a_names_p, a_names_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].vars(v_names, v_kind)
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
        var recv = p[].t_definition_builder.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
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
        var recv = p[].t_definition_builder.ptr(self_h)
        var v_names = text(a_names_p, a_names_n)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].props(v_names)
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
        var recv = p[].t_definition_builder.ptr(self_h)
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_definition.reserve(1)
        var r = recv[].finish(v_body)
        store(out_r0, p[].put_definition(r^))
    except f:
        status = report(f, err, s)
    p[].t_definition.reserved = res_definition
    leave(s)
    return status


@export
def jd_dependency_class_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(DependencyClass)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_DependencyClass(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_evidence_level_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(EvidenceLevel)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_EvidenceLevel(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_expr_neg(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __neg__(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].__neg__()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_not(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __invert__(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].__invert__()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_eq_int(s: UInt64, self_h: UInt64, a_other: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __eq__(self, other: Int) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = a_other
        p[].t_expr.reserve(1)
        var r = recv[].__eq__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_eq_expr(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __eq__(self, other: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__eq__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_add_expr(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __add__(self, other: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__add__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_add_int(s: UInt64, self_h: UInt64, a_other: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __add__(self, other: Int) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = a_other
        p[].t_expr.reserve(1)
        var r = recv[].__add__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_sub_expr(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __sub__(self, other: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__sub__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_sub_int(s: UInt64, self_h: UInt64, a_other: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __sub__(self, other: Int) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = a_other
        p[].t_expr.reserve(1)
        var r = recv[].__sub__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_mul_expr(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __mul__(self, other: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__mul__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_mul_int(s: UInt64, self_h: UInt64, a_other: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __mul__(self, other: Int) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = a_other
        p[].t_expr.reserve(1)
        var r = recv[].__mul__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_pow(s: UInt64, self_h: UInt64, a_exponent: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __pow__(self, exponent: Int) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_exponent = a_exponent
        p[].t_expr.reserve(1)
        var r = recv[].__pow__(v_exponent)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_and(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __and__(self, other: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__and__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_or(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __or__(self, other: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__or__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_radd(s: UInt64, self_h: UInt64, a_other: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __radd__(self, other: Int) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = a_other
        p[].t_expr.reserve(1)
        var r = recv[].__radd__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_rsub(s: UInt64, self_h: UInt64, a_other: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __rsub__(self, other: Int) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = a_other
        p[].t_expr.reserve(1)
        var r = recv[].__rsub__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_rmul(s: UInt64, self_h: UInt64, a_other: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __rmul__(self, other: Int) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = a_other
        p[].t_expr.reserve(1)
        var r = recv[].__rmul__(v_other)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_node(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def node(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var r = recv[].node()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_expr_same_as(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def same_as(self, other: Self) -> Bool`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        var r = recv[].same_as(v_other)
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_expr_format(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var r = recv[].format()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_expr_call_none(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __call__(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].__call__()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_call_expr(s: UInt64, self_h: UInt64, a_a0: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __call__(self, a0: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__call__(v_a0)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_call_expr_expr(s: UInt64, self_h: UInt64, a_a0: UInt64, a_a1: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __call__(self, a0: Self, a1: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var v_a1 = p[].t_expr.ptr(a_a1)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__call__(v_a0, v_a1)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_call_expr_expr_expr(s: UInt64, self_h: UInt64, a_a0: UInt64, a_a1: UInt64, a_a2: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __call__(self, a0: Self, a1: Self, a2: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var v_a1 = p[].t_expr.ptr(a_a1)[].copy()
        var v_a2 = p[].t_expr.ptr(a_a2)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__call__(v_a0, v_a1, v_a2)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_call_expr_expr_expr_expr(s: UInt64, self_h: UInt64, a_a0: UInt64, a_a1: UInt64, a_a2: UInt64, a_a3: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __call__(self, a0: Self, a1: Self, a2: Self, a3: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var v_a1 = p[].t_expr.ptr(a_a1)[].copy()
        var v_a2 = p[].t_expr.ptr(a_a2)[].copy()
        var v_a3 = p[].t_expr.ptr(a_a3)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].__call__(v_a0, v_a1, v_a2, v_a3)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_call_expr_expr_expr_expr_expr_expr(s: UInt64, self_h: UInt64, a_a0: UInt64, a_a1: UInt64, a_a2: UInt64, a_a3: UInt64, a_a4: UInt64, a_rest_p: Int, a_rest_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __call__(self, a0: Self, a1: Self, a2: Self, a3: Self, a4: Self, *rest: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var v_a1 = p[].t_expr.ptr(a_a1)[].copy()
        var v_a2 = p[].t_expr.ptr(a_a2)[].copy()
        var v_a3 = p[].t_expr.ptr(a_a3)[].copy()
        var v_a4 = p[].t_expr.ptr(a_a4)[].copy()
        var v_rest = List[Expr]()
        for h in words(a_rest_p, a_rest_n):
            v_rest.append(p[].t_expr.ptr(h)[].copy())
        p[].t_expr.reserve(1)
        var r: Expr
        if len(v_rest) == 0:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4)
        elif len(v_rest) == 1:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0])
        elif len(v_rest) == 2:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1])
        elif len(v_rest) == 3:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2])
        elif len(v_rest) == 4:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3])
        elif len(v_rest) == 5:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4])
        elif len(v_rest) == 6:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5])
        elif len(v_rest) == 7:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6])
        elif len(v_rest) == 8:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7])
        elif len(v_rest) == 9:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7], v_rest[8])
        elif len(v_rest) == 10:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7], v_rest[8], v_rest[9])
        elif len(v_rest) == 11:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7], v_rest[8], v_rest[9], v_rest[10])
        elif len(v_rest) == 12:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7], v_rest[8], v_rest[9], v_rest[10], v_rest[11])
        elif len(v_rest) == 13:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7], v_rest[8], v_rest[9], v_rest[10], v_rest[11], v_rest[12])
        elif len(v_rest) == 14:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7], v_rest[8], v_rest[9], v_rest[10], v_rest[11], v_rest[12], v_rest[13])
        elif len(v_rest) == 15:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7], v_rest[8], v_rest[9], v_rest[10], v_rest[11], v_rest[12], v_rest[13], v_rest[14])
        elif len(v_rest) == 16:
            r = recv[].__call__(v_a0, v_a1, v_a2, v_a3, v_a4, v_rest[0], v_rest[1], v_rest[2], v_rest[3], v_rest[4], v_rest[5], v_rest[6], v_rest[7], v_rest[8], v_rest[9], v_rest[10], v_rest[11], v_rest[12], v_rest[13], v_rest[14], v_rest[15])
        else:
            raise Fail.lib(LIB_SHAPE, "more than 16 variadic arguments through the core")
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_apply(s: UInt64, self_h: UInt64, a_arguments_p: Int, a_arguments_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(self, arguments: List[Self]) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_expr.ptr(self_h)
        var l_arguments = List[Expr]()
        for h in words(a_arguments_p, max(a_arguments_n, 0)):
            l_arguments.append(p[].t_expr.ptr(h)[].copy())
        var v_arguments = l_arguments^
        p[].t_expr.reserve(1)
        var r = recv[].apply(v_arguments)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status
