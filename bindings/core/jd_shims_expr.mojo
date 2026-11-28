"""Generated shims from `expr` on; part 3 of 23 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
        var v_other = a_other
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = a_other
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = a_other
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = a_other
        var recv = p[].t_expr.ptr(self_h)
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
        var v_exponent = a_exponent
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = a_other
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = a_other
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = a_other
        var recv = p[].t_expr.ptr(self_h)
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
        var v_other = p[].t_expr.ptr(a_other)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var v_a1 = p[].t_expr.ptr(a_a1)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var v_a1 = p[].t_expr.ptr(a_a1)[].copy()
        var v_a2 = p[].t_expr.ptr(a_a2)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var v_a1 = p[].t_expr.ptr(a_a1)[].copy()
        var v_a2 = p[].t_expr.ptr(a_a2)[].copy()
        var v_a3 = p[].t_expr.ptr(a_a3)[].copy()
        var recv = p[].t_expr.ptr(self_h)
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
        var v_a0 = p[].t_expr.ptr(a_a0)[].copy()
        var v_a1 = p[].t_expr.ptr(a_a1)[].copy()
        var v_a2 = p[].t_expr.ptr(a_a2)[].copy()
        var v_a3 = p[].t_expr.ptr(a_a3)[].copy()
        var v_a4 = p[].t_expr.ptr(a_a4)[].copy()
        var v_rest = List[Expr]()
        for h in words(a_rest_p, a_rest_n):
            v_rest.append(p[].t_expr.ptr(h)[].copy())
        var recv = p[].t_expr.ptr(self_h)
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
        var l_arguments = List[Expr]()
        for h in words(a_arguments_p, max(a_arguments_n, 0)):
            l_arguments.append(p[].t_expr.ptr(h)[].copy())
        var v_arguments = l_arguments^
        var recv = p[].t_expr.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].apply(v_arguments)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_expr_data_name(a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def name(name: String) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.name(v_name)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_app(a_function: UInt64, a_args_p: Int, a_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def app(function, args: List[Self]) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_function = arena_get_expr_data(a_function)
        var l_args = List[ExprData]()
        for h in words(a_args_p, max(a_args_n, 0)):
            l_args.append(arena_get_expr_data(h))
        var v_args = l_args^
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.app(v_function, v_args)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_forall(a_variable_p: Int, a_variable_n: Int, a_type: UInt64, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def forall(variable: String, type: TypeData, body: Self) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_variable = text(a_variable_p, a_variable_n)
        var v_type = arena_get_type_data(a_type)
        var v_body = arena_get_expr_data(a_body)
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.forall(v_variable, v_type, v_body)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_exists(a_variable_p: Int, a_variable_n: Int, a_type: UInt64, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def exists(variable: String, type: TypeData, body: Self) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_variable = text(a_variable_p, a_variable_n)
        var v_type = arena_get_type_data(a_type)
        var v_body = arena_get_expr_data(a_body)
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.exists(v_variable, v_type, v_body)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_lambda(a_variable_p: Int, a_variable_n: Int, a_type: UInt64, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def lambda_(variable: String, type: TypeData, body: Self) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_variable = text(a_variable_p, a_variable_n)
        var v_type = arena_get_type_data(a_type)
        var v_body = arena_get_expr_data(a_body)
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.lambda_(v_variable, v_type, v_body)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_infix(a_symbol_p: Int, a_symbol_n: Int, a_left: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def infix(symbol: String, left: Self, right: Self) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_symbol = text(a_symbol_p, a_symbol_n)
        var v_left = arena_get_expr_data(a_left)
        var v_right = arena_get_expr_data(a_right)
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.infix(v_symbol, v_left, v_right)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_prefix(a_symbol_p: Int, a_symbol_n: Int, a_operand: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prefix(symbol: String, operand: Self) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_symbol = text(a_symbol_p, a_symbol_n)
        var v_operand = arena_get_expr_data(a_operand)
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.prefix(v_symbol, v_operand)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_integer(a_value: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def integer(value: Int) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_value = a_value
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.integer(v_value)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_rational(a_numerator: Int, a_denominator: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rational(numerator: Int, denominator: Int) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_numerator = a_numerator
        var v_denominator = a_denominator
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.rational(v_numerator, v_denominator)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_power(a_base: UInt64, a_exponent: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def power(base, exponent: Int) -> Self`."""
    var a_res_expr_data = 0
    var status = OK
    try:
        fail_context()
        var v_base = arena_get_expr_data(a_base)
        var v_exponent = a_exponent
        arena_reserve_expr_data(1)
        a_res_expr_data += 1
        var r = ExprData.power(v_base, v_exponent)
        store(out_r0, arena_put_expr_data(r^))
    except f:
        status = report(f, err)
    arena_unreserve_expr_data(a_res_expr_data)
    return status


@export
def jd_expr_data_format(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self) -> String`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_expr_data(self_h)
        var r = recv.format()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status
