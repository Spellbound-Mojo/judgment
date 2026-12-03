"""Generated shims from `native_names` on; part 20 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_native_names_new(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __init__(out self)`."""
    var o_res_native_names = 0
    var status = OK
    try:
        fail_context()
        obj_reserve_native_names(1)
        o_res_native_names += 1
        var r = NativeNames()
        store(out_r0, obj_put_native_names(r^, True))
    except f:
        status = report(f, err)
    obj_unreserve_native_names(o_res_native_names)
    return status


@export
def jd_native_names_add(self_h: UInt64, a_kind_p: Int, a_kind_n: Int, a_name_p: Int, a_name_n: Int, a_full_p: Int, a_full_n: Int, err: Int) abi("C") -> Int32:
    """`def add(mut self, kind: String, name: String, full: String)`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_native_names(self_h)
        c_self = True
        var v_kind = text(a_kind_p, a_kind_n)
        var v_name = text(a_name_p, a_name_n)
        var v_full = text(a_full_p, a_full_n)
        recv[].add(v_kind, v_name, v_full)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_native_names(self_h)
    return status


@export
def jd_native_names_len(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __len__(self) -> Int`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_native_names(self_h)
        c_self = True
        var r = recv[].__len__()
        store(out_r0, r)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_native_names(self_h)
    return status


@export
def jd_native_names_full(self_h: UInt64, a_kind_p: Int, a_kind_n: Int, a_name_p: Int, a_name_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def full(self, kind: String, name: String) -> String`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_native_names(self_h)
        c_self = True
        var v_kind = text(a_kind_p, a_kind_n)
        var v_name = text(a_name_p, a_name_n)
        var r = recv[].full(v_kind, v_name)
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_native_names(self_h)
    return status


@export
def jd_native_names_type(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_args_p: Int, a_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type(self, d: Session, name: String, args: List[TypeExpr] = List()) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_self = False
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_native_names(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        var l_args = List[TypeExpr]()
        for h in words(a_args_p, max(a_args_n, 0)):
            l_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_args = l_args^
        p[].t_type_expr.reserve(1)
        var r = recv[].type(p[].session, v_name, v_args)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_native_names(self_h)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_native_names_constant(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_type_args_p: Int, a_type_args_n: Int, a_args_p: Int, a_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def constant(self, d: Session, name: String, type_args: List[TypeExpr] = List(), args: List[Expr] = List()) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_self = False
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_native_names(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var l_args = List[Expr]()
        for h in words(a_args_p, max(a_args_n, 0)):
            l_args.append(p[].t_expr.ptr(h)[].copy())
        var v_args = l_args^
        p[].t_expr.reserve(1)
        var r = recv[].constant(p[].session, v_name, v_type_args, v_args)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_native_names(self_h)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_native_names_class(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def class_(self, d: Session, name: String) -> Class`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_self = False
    var res_class = p[].t_class.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_native_names(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_class.reserve(1)
        var r = recv[].class_(p[].session, v_name)
        store(out_r0, p[].put_class(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_native_names(self_h)
    p[].t_class.reserved = res_class
    leave(s)
    return status


@export
def jd_poly_theory_constant(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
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
        var recv = obj_claim_shared_poly_theory(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_expr.reserve(1)
        var r = recv[].constant(p[].session, v_name)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_poly_theory(self_h)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_poly_theory_fact(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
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
        var recv = obj_claim_shared_poly_theory(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = recv[].fact(p[].session, v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_poly_theory(self_h)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_poly_theory_sealed_snapshot(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def sealed_snapshot(self) -> Snapshot`."""
    var c_self = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_poly_theory(self_h)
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
        obj_release_shared_poly_theory(self_h)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_poly_theory_literal_kind(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def literal_kind(self, session: Session) -> Declaration`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_self = False
    var res_declaration = p[].t_declaration.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_poly_theory(self_h)
        c_self = True
        p[].t_declaration.reserve(1)
        var r = recv[].literal_kind(p[].session)
        store(out_r0, p[].put_declaration(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_poly_theory(self_h)
    p[].t_declaration.reserved = res_declaration
    leave(s)
    return status


@export
def jd_poly_theory_theorems(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def theorems(self) -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_poly_theory(self_h)
        c_self = True
        var r = recv[].theorems()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_poly_theory(self_h)
    return status


@export
def jd_poly_theory_polynomial_laws(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def polynomial_laws(self) -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_poly_theory(self_h)
        c_self = True
        var r = recv[].polynomial_laws()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_poly_theory(self_h)
    return status


@export
def jd_scalar_library_constant(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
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
        var recv = obj_claim_shared_scalar_library(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_expr.reserve(1)
        var r = recv[].constant(p[].session, v_name)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_scalar_library(self_h)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_scalar_library_fact(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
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
        var recv = obj_claim_shared_scalar_library(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = recv[].fact(p[].session, v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_scalar_library(self_h)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_scalar_library_sealed_snapshot(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def sealed_snapshot(self) -> Snapshot`."""
    var c_self = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_library(self_h)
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
        obj_release_shared_scalar_library(self_h)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_scalar_library_has_polynomials(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def has_polynomials(self) -> Bool`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_library(self_h)
        c_self = True
        var r = recv[].has_polynomials()
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_scalar_library(self_h)
    return status


@export
def jd_scalar_library_theorems(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def theorems(self) -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_library(self_h)
        c_self = True
        var r = recv[].theorems()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_scalar_library(self_h)
    return status


@export
def jd_scalar_library_groups(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def groups(self) -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_library(self_h)
        c_self = True
        var r = recv[].groups()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_scalar_library(self_h)
    return status


@export
def jd_scalar_library_group_theorems(self_h: UInt64, a_group_p: Int, a_group_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def group_theorems(self, group: String) -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_library(self_h)
        c_self = True
        var v_group = text(a_group_p, a_group_n)
        var r = recv[].group_theorems(v_group)
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_scalar_library(self_h)
    return status


@export
def jd_scalar_profile_constant(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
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
        var recv = obj_claim_shared_scalar_profile(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_expr.reserve(1)
        var r = recv[].constant(p[].session, v_name)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_scalar_profile(self_h)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_scalar_profile_fact(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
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
        var recv = obj_claim_shared_scalar_profile(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = recv[].fact(p[].session, v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_scalar_profile(self_h)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_scalar_profile_scalar_type(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def scalar_type(self, session: Session) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_self = False
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_profile(self_h)
        c_self = True
        p[].t_type_expr.reserve(1)
        var r = recv[].scalar_type(p[].session)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_scalar_profile(self_h)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_scalar_profile_literal_kind(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def literal_kind(self, session: Session) -> Declaration`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_self = False
    var res_declaration = p[].t_declaration.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_profile(self_h)
        c_self = True
        p[].t_declaration.reserve(1)
        var r = recv[].literal_kind(p[].session)
        store(out_r0, p[].put_declaration(r^))
    except f:
        status = report(f, err, s)
    if c_self:
        obj_release_shared_scalar_profile(self_h)
    p[].t_declaration.reserved = res_declaration
    leave(s)
    return status


@export
def jd_scalar_profile_definitions(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def definitions(self) -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_profile(self_h)
        c_self = True
        var r = recv[].definitions()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_scalar_profile(self_h)
    return status


@export
def jd_scalar_profile_theorems(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def theorems(self) -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_profile(self_h)
        c_self = True
        var r = recv[].theorems()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_scalar_profile(self_h)
    return status


@export
def jd_scalar_profile_has_literal_kind(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def has_literal_kind(self) -> Bool`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_profile(self_h)
        c_self = True
        var r = recv[].has_literal_kind()
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err)
    if c_self:
        obj_release_shared_scalar_profile(self_h)
    return status


@export
def jd_scalar_profile_sealed_snapshot(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def sealed_snapshot(self) -> Snapshot`."""
    var c_self = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_shared_scalar_profile(self_h)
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
        obj_release_shared_scalar_profile(self_h)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_transfer_result_kind(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def kind(self) -> UInt8`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transfer_result.ptr(self_h)
        var r = recv[].kind()
        var w0 = Writer()
        enc_UInt8(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_transfer_result_guard(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def guard(self) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transfer_result.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].guard()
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
def jd_transfer_result_step(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def step(self) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transfer_result.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].step()
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status
