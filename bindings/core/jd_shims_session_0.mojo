"""Generated shims from `session_0` on; part 12 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_session_new(a_work: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __init__(out self, work: UInt64 = UInt64(1000000))`."""
    var status = OK
    try:
        fail_context()
        var v_work = a_work
        var r = Session(v_work)
        store(out_r0, new_session(r^))
    except f:
        status = report(f, err)
    return status


@export
def jd_session_open(a_snapshot: UInt64, a_work: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def open(snapshot: Snapshot, work: UInt64 = UInt64(1000000)) -> Self`."""
    var status = OK
    try:
        fail_context()
        var v_snapshot = arena_get_snapshot(a_snapshot)
        var v_work = a_work
        var r = Session.open(v_snapshot, v_work)
        store(out_r0, new_session(r^))
    except f:
        status = report(f, err)
    return status


@export
def jd_session_seal(s: UInt64, a_marker: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def seal(self, marker: Optional[ProfileMarker] = None) -> Snapshot`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var v_marker = Optional[ProfileMarker](None)
        if a_marker != 0:
            v_marker = Optional(arena_get_profile_marker(a_marker))
        arena_reserve_snapshot(1)
        a_res_snapshot += 1
        var r = p[].session.seal(v_marker)
        var h0 = arena_put_snapshot(r^, True)
        a_res_snapshot -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err, s)
    arena_unreserve_snapshot(a_res_snapshot)
    leave(s)
    return status


@export
def jd_session_fork(s: UInt64, a_work: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fork(self, work: UInt64 = UInt64(1000000)) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_work = a_work
        var r = p[].session.fork(v_work)
        store(out_r0, new_session(r^))
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_fork_cost(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fork_cost(self) -> UInt64`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var r = p[].session.fork_cost()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_work_remaining(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def work_remaining(self) -> UInt64`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var r = p[].session.work_remaining()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_memory_limit(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def memory_limit(self) -> UInt64`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var r = p[].session.memory_limit()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_memory_used(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def memory_used(self) -> UInt64`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var r = p[].session.memory_used()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_set_memory_limit(s: UInt64, a_bytes: UInt64, err: Int) abi("C") -> Int32:
    """`def set_memory_limit(self, bytes: UInt64)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_bytes = a_bytes
        p[].session.set_memory_limit(v_bytes)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_set_spill_directory(s: UInt64, a_directory_p: Int, a_directory_n: Int, err: Int) abi("C") -> Int32:
    """`def set_spill_directory(self, directory: String)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_directory = text(a_directory_p, a_directory_n)
        p[].session.set_spill_directory(v_directory)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_spill(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def spill(self) -> UInt64`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var r = p[].session.spill()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_spend(s: UInt64, a_amount: UInt64, err: Int) abi("C") -> Int32:
    """`def spend(self, amount: UInt64)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_amount = a_amount
        p[].session.spend(v_amount)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_add_work(s: UInt64, a_amount: UInt64, err: Int) abi("C") -> Int32:
    """`def add_work(self, amount: UInt64)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_amount = a_amount
        p[].session.add_work(v_amount)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_prove(s: UInt64, a_name_p: Int, a_name_n: Int, a_proof: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prove(self, name: String, var proof: UInt64) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_proof = a_proof
        p[].t_fact.reserve(1)
        var r = p[].session.prove(v_name, v_proof^)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_export(s: UInt64, a_thm: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def export(self, thm: Fact, name: String) -> TheoremExport`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_theorem_export = 0
    var status = OK
    try:
        fail_context()
        var v_thm = p[].t_fact.ptr(a_thm)[].copy()
        var v_name = text(a_name_p, a_name_n)
        arena_reserve_theorem_export(1)
        a_res_theorem_export += 1
        var r = p[].session.export(v_thm, v_name)
        var h0 = arena_put_theorem_export(r^, True)
        a_res_theorem_export -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err, s)
    arena_unreserve_theorem_export(a_res_theorem_export)
    leave(s)
    return status


@export
def jd_session_prop_type(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prop_type(self) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        p[].t_type_expr.reserve(1)
        var r = p[].session.prop_type()
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_session_true(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def true_(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        p[].t_expr.reserve(1)
        var r = p[].session.true_()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_false(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def false_(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        p[].t_expr.reserve(1)
        var r = p[].session.false_()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_declare_type(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def declare_type(self, name: String) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_type_expr.reserve(1)
        var r = p[].session.declare_type(v_name)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_session_import_type(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def import_type(self, name: String) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_type_expr.reserve(1)
        var r = p[].session.import_type(v_name)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_session_symbol_string_type_expr_bool(s: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, a_overloaded: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def symbol(self, name: String, kind: TypeExpr, *, overloaded: Bool = False) -> Expr`."""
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
        var v_overloaded = a_overloaded != 0
        p[].t_expr.reserve(1)
        var r = p[].session.symbol(v_name, v_kind, overloaded=v_overloaded)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_symbol_string(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def symbol(self, name: String) -> ConstantBuilder`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_constant_builder = p[].t_constant_builder.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_constant_builder.reserve(1)
        var r = p[].session.symbol(v_name)
        store(out_r0, p[].put_constant_builder(r^))
    except f:
        status = report(f, err, s)
    p[].t_constant_builder.reserved = res_constant_builder
    leave(s)
    return status


@export
def jd_session_prop(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prop(self, name: String) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_expr.reserve(1)
        var r = p[].session.prop(v_name)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_find(s: UInt64, a_prefix_p: Int, a_prefix_n: Int, a_limit: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def find(self, prefix: String = "", limit: Int = Int(20)) -> List[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_prefix = text(a_prefix_p, a_prefix_n)
        var v_limit = a_limit
        var r = p[].session.find(v_prefix, v_limit)
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_import_symbol(s: UInt64, a_name_p: Int, a_name_n: Int, a_type_args_p: Int, a_type_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def import_symbol(self, name: String, type_args: List[TypeExpr] = List()) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        p[].t_expr.reserve(1)
        var r = p[].session.import_symbol(v_name, v_type_args)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_validate_type_arguments(s: UInt64, a_types_p: Int, a_types_n: Int, err: Int) abi("C") -> Int32:
    """`def validate_type_arguments(self, types: List[TypeExpr])`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var l_types = List[TypeExpr]()
        for h in words(a_types_p, max(a_types_n, 0)):
            l_types.append(p[].t_type_expr.ptr(h)[].copy())
        var v_types = l_types^
        p[].session.validate_type_arguments(v_types)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_parameter_formal(s: UInt64, a_parameter: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def parameter_formal(self, parameter: Declaration) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_parameter = p[].t_declaration.ptr(a_parameter)[].copy()
        p[].t_expr.reserve(1)
        var r = p[].session.parameter_formal(v_parameter)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_bound_var(s: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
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
        p[].t_expr.reserve(1)
        var r = p[].session.bound_var(v_name, v_kind)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_import_fact(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def import_fact(self, name: String) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = p[].session.import_fact(v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_snapshot_fact(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def snapshot_fact(self, name: String) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = p[].session.snapshot_fact(v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_snapshot_declares(s: UInt64, a_declaration: UInt32, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def snapshot_declares(self, declaration: UInt32) -> Bool`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_declaration = a_declaration
        var r = p[].session.snapshot_declares(v_declaration)
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_fact(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fact(self, name: String) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = p[].session.fact(v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status
