"""Generated shims from `session_3` on; part 15 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_session_instance_definition_expr_list_type_expr_expr(s: UInt64, a_constant: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def instance_definition(self, constant: Expr, type_args: List[TypeExpr], body: Expr) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_constant = p[].t_expr.ptr(a_constant)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_fact.reserve(1)
        var r = p[].session.instance_definition(v_constant, v_type_args, v_body)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_instance_definition_expr(s: UInt64, a_constant: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def instance_definition(self, constant: Expr) -> InstanceDefinitionBuilder`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_instance_definition_builder = p[].t_instance_definition_builder.reserved
    var status = OK
    try:
        fail_context()
        var v_constant = p[].t_expr.ptr(a_constant)[].copy()
        p[].t_instance_definition_builder.reserve(1)
        var r = p[].session.instance_definition(v_constant)
        store(out_r0, p[].put_instance_definition_builder(r^))
    except f:
        status = report(f, err, s)
    p[].t_instance_definition_builder.reserved = res_instance_definition_builder
    leave(s)
    return status


@export
def jd_session_instance_definition_constant(s: UInt64, a_constant: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def instance_definition(self, constant: Constant) -> InstanceDefinitionBuilder`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_instance_definition_builder = p[].t_instance_definition_builder.reserved
    var status = OK
    try:
        fail_context()
        var v_constant = p[].t_constant.ptr(a_constant)[].copy()
        p[].t_instance_definition_builder.reserve(1)
        var r = p[].session.instance_definition(v_constant)
        store(out_r0, p[].put_instance_definition_builder(r^))
    except f:
        status = report(f, err, s)
    p[].t_instance_definition_builder.reserved = res_instance_definition_builder
    leave(s)
    return status


@export
def jd_session_instance_definition_constant_list_type_expr_expr(s: UInt64, a_constant: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def instance_definition(self, constant: Constant, type_args: List[TypeExpr], body: Expr) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_constant = p[].t_constant.ptr(a_constant)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_fact.reserve(1)
        var r = p[].session.instance_definition(v_constant, v_type_args, v_body)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_specification(s: UInt64, a_names_p: Int, a_names_n: Int, a_witness: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def specification(self, names: List[String], witness: Fact) -> Specification`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_specification = p[].t_specification.reserved
    var status = OK
    try:
        fail_context()
        var v_names = strings(a_names_p, a_names_n)
        var v_witness = p[].t_fact.ptr(a_witness)[].copy()
        p[].t_specification.reserve(1)
        var r = p[].session.specification(v_names, v_witness)
        store(out_r0, p[].put_specification(r^))
    except f:
        status = report(f, err, s)
    p[].t_specification.reserved = res_specification
    leave(s)
    return status


@export
def jd_session_subset_string_expr_fact_optional_string_optional_string(s: UInt64, a_name_p: Int, a_name_n: Int, a_predicate: UInt64, a_inhabited: UInt64, a_abs_name_p: Int, a_abs_name_n: Int, a_rep_name_p: Int, a_rep_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def subset(self, name: String, predicate: Expr, inhabited: Fact, abs_name: Optional[String] = None, rep_name: Optional[String] = None) -> Subset`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_subset = p[].t_subset.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_predicate = p[].t_expr.ptr(a_predicate)[].copy()
        var v_inhabited = p[].t_fact.ptr(a_inhabited)[].copy()
        var v_abs_name = opt_text(a_abs_name_p, a_abs_name_n)
        var v_rep_name = opt_text(a_rep_name_p, a_rep_name_n)
        p[].t_subset.reserve(1)
        var r = p[].session.subset(v_name, v_predicate, v_inhabited, v_abs_name, v_rep_name)
        store(out_r0, p[].put_subset(r^))
    except f:
        status = report(f, err, s)
    p[].t_subset.reserved = res_subset
    leave(s)
    return status


@export
def jd_session_subset_string_expr_fact_list_type_expr_optional_string_optional_string(s: UInt64, a_name_p: Int, a_name_n: Int, a_predicate: UInt64, a_inhabited: UInt64, a_type_params_p: Int, a_type_params_n: Int, a_abs_name_p: Int, a_abs_name_n: Int, a_rep_name_p: Int, a_rep_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def subset(self, name: String, predicate: Expr, inhabited: Fact, type_params: List[TypeExpr], abs_name: Optional[String] = None, rep_name: Optional[String] = None) -> Subset`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_subset = p[].t_subset.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_predicate = p[].t_expr.ptr(a_predicate)[].copy()
        var v_inhabited = p[].t_fact.ptr(a_inhabited)[].copy()
        var l_type_params = List[TypeExpr]()
        for h in words(a_type_params_p, max(a_type_params_n, 0)):
            l_type_params.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_params = l_type_params^
        var v_abs_name = opt_text(a_abs_name_p, a_abs_name_n)
        var v_rep_name = opt_text(a_rep_name_p, a_rep_name_n)
        p[].t_subset.reserve(1)
        var r = p[].session.subset(v_name, v_predicate, v_inhabited, v_type_params, v_abs_name, v_rep_name)
        store(out_r0, p[].put_subset(r^))
    except f:
        status = report(f, err, s)
    p[].t_subset.reserved = res_subset
    leave(s)
    return status


@export
def jd_session_subset_string(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def subset(self, name: String) -> SubsetBuilder`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_subset_builder = p[].t_subset_builder.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_subset_builder.reserve(1)
        var r = p[].session.subset(v_name)
        store(out_r0, p[].put_subset_builder(r^))
    except f:
        status = report(f, err, s)
    p[].t_subset_builder.reserved = res_subset_builder
    leave(s)
    return status


@export
def jd_session_define(s: UInt64, a_name_p: Int, a_name_n: Int, a_body: UInt64, a_transparent: UInt8, a_header_params_p: Int, a_header_params_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def define(self, name: String, body: Expr, transparent: Bool = True, *, header_params: Optional[List[TypeExpr]] = None) -> Definition`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_definition = p[].t_definition.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        var v_transparent = a_transparent != 0
        var v_header_params = Optional[List[TypeExpr]](None)
        if a_header_params_n != -1:
            var l_header_params = List[TypeExpr]()
            for h in words(a_header_params_p, max(a_header_params_n, 0)):
                l_header_params.append(p[].t_type_expr.ptr(h)[].copy())
            v_header_params = Optional(l_header_params^)
        p[].t_definition.reserve(1)
        var r = p[].session.define(v_name, v_body, v_transparent, header_params=v_header_params)
        store(out_r0, p[].put_definition(r^))
    except f:
        status = report(f, err, s)
    p[].t_definition.reserved = res_definition
    leave(s)
    return status


@export
def jd_session_acu_operator(s: UInt64, a_operator: UInt64, a_unit: UInt64, a_associativity: UInt64, a_commutativity: UInt64, a_identity: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def acu_operator(self, operator: Expr, unit: Optional[Expr], associativity: Fact, commutativity: Fact, identity: Optional[Fact] = None) -> Declaration`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_declaration = p[].t_declaration.reserved
    var status = OK
    try:
        fail_context()
        var v_operator = p[].t_expr.ptr(a_operator)[].copy()
        var v_unit = Optional[Expr](None)
        if a_unit != 0:
            v_unit = Optional(p[].t_expr.ptr(a_unit)[].copy())
        var v_associativity = p[].t_fact.ptr(a_associativity)[].copy()
        var v_commutativity = p[].t_fact.ptr(a_commutativity)[].copy()
        var v_identity = Optional[Fact](None)
        if a_identity != 0:
            v_identity = Optional(p[].t_fact.ptr(a_identity)[].copy())
        p[].t_declaration.reserve(1)
        var r = p[].session.acu_operator(v_operator, v_unit, v_associativity, v_commutativity, v_identity)
        store(out_r0, p[].put_declaration(r^))
    except f:
        status = report(f, err, s)
    p[].t_declaration.reserved = res_declaration
    leave(s)
    return status


@export
def jd_session_literal_kind(s: UInt64, a_name_p: Int, a_name_n: Int, a_implementation_p: Int, a_implementation_n: Int, a_carrier: UInt64, a_domain: UInt64, a_bindings_p: Int, a_bindings_n: Int, a_laws_p: Int, a_laws_n: Int, a_base: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def literal_kind(self, name: String, implementation: LiteralImpl, carrier: TypeExpr, domain: Optional[Expr], bindings: List[Tuple[LiteralOp, Expr]], laws: List[Tuple[LiteralLaw, Fact]], base: Optional[Declaration] = None) -> Declaration`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var res_declaration = p[].t_declaration.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var r_implementation = Reader(a_implementation_p, a_implementation_n)
        var v_implementation = dec_LiteralImpl(r_implementation, pa)
        r_implementation.done()
        var v_carrier = p[].t_type_expr.ptr(a_carrier)[].copy()
        var v_domain = Optional[Expr](None)
        if a_domain != 0:
            v_domain = Optional(p[].t_expr.ptr(a_domain)[].copy())
        var r_bindings = Reader(a_bindings_p, a_bindings_n)
        var v_bindings = dec_List_Tuple_LiteralOp_Expr(r_bindings, pa)
        r_bindings.done()
        var r_laws = Reader(a_laws_p, a_laws_n)
        var v_laws = dec_List_Tuple_LiteralLaw_Fact(r_laws, pa)
        r_laws.done()
        var v_base = Optional[Declaration](None)
        if a_base != 0:
            v_base = Optional(p[].t_declaration.ptr(a_base)[].copy())
        p[].t_declaration.reserve(1)
        var r = p[].session.literal_kind(v_name, v_implementation, v_carrier, v_domain, v_bindings, v_laws, v_base)
        store(out_r0, p[].put_declaration(r^))
    except f:
        status = report(f, err, s)
    p[].t_declaration.reserved = res_declaration
    leave(s)
    return status


@export
def jd_session_literal_kind_named(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def literal_kind_named(self, name: String) -> Declaration`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_declaration = p[].t_declaration.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_declaration.reserve(1)
        var r = p[].session.literal_kind_named(v_name)
        store(out_r0, p[].put_declaration(r^))
    except f:
        status = report(f, err, s)
    p[].t_declaration.reserved = res_declaration
    leave(s)
    return status


@export
def jd_session_literal(s: UInt64, a_kind: UInt64, a_value_p: Int, a_value_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def literal(self, kind: Declaration, value: LiteralValue) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_declaration.ptr(a_kind)[].copy()
        var r_value = Reader(a_value_p, a_value_n)
        var v_value = dec_LiteralValue(r_value, pa)
        r_value.done()
        p[].t_expr.reserve(1)
        var r = p[].session.literal(v_kind, v_value)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_transaction(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def transaction(self) -> Transaction`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_transaction = p[].t_transaction.reserved
    var status = OK
    try:
        fail_context()
        p[].t_transaction.reserve(1)
        var r = p[].session.transaction()
        store(out_r0, p[].put_transaction(r^))
    except f:
        status = report(f, err, s)
    p[].t_transaction.reserved = res_transaction
    leave(s)
    return status


@export
def jd_session_snapshot(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def snapshot(self) -> TheorySnapshot`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_theory_snapshot = p[].t_theory_snapshot.reserved
    var status = OK
    try:
        fail_context()
        p[].t_theory_snapshot.reserve(1)
        var r = p[].session.snapshot()
        store(out_r0, p[].put_theory_snapshot(r^))
    except f:
        status = report(f, err, s)
    p[].t_theory_snapshot.reserved = res_theory_snapshot
    leave(s)
    return status


@export
def jd_session_checkout(s: UInt64, a_snapshot: UInt64, err: Int) abi("C") -> Int32:
    """`def checkout(self, snapshot: TheorySnapshot)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_snapshot = p[].t_theory_snapshot.ptr(a_snapshot)[].copy()
        p[].session.checkout(v_snapshot)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_rollback(s: UInt64, a_snapshot: UInt64, err: Int) abi("C") -> Int32:
    """`def rollback(self, snapshot: TheorySnapshot)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_snapshot = p[].t_theory_snapshot.ptr(a_snapshot)[].copy()
        p[].session.rollback(v_snapshot)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_merge(s: UInt64, a_fork: UInt64, err: Int) abi("C") -> Int32:
    """`def merge(self, fork: Self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_fork = 0
    var status = OK
    try:
        if a_fork == s:
            raise Fail.lib(LIB_SHAPE, "the same session is both the receiver and an argument")
        c_fork = open_session(a_fork)
        if c_fork <= 0:
            raise Fail(Int32(-c_fork), "the argument session")
        var v_fork = Pointer[Box, MutAnyOrigin](unsafe_from_address=c_fork)
        fail_context()
        p[].session.merge(v_fork[].session)
    except f:
        status = report(f, err, s)
    if c_fork > 0:
        leave(a_fork)
    leave(s)
    return status


@export
def jd_session_overloaded(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def overloaded(self, name: String) -> ConstantBuilder`."""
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
        var r = p[].session.overloaded(v_name)
        store(out_r0, p[].put_constant_builder(r^))
    except f:
        status = report(f, err, s)
    p[].t_constant_builder.reserved = res_constant_builder
    leave(s)
    return status


@export
def jd_session_definition(s: UInt64, a_name_p: Int, a_name_n: Int, a_transparent: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def definition(self, name: String, transparent: Bool = True) -> DefinitionBuilder`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_definition_builder = p[].t_definition_builder.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_transparent = a_transparent != 0
        p[].t_definition_builder.reserve(1)
        var r = p[].session.definition(v_name, v_transparent)
        store(out_r0, p[].put_definition_builder(r^))
    except f:
        status = report(f, err, s)
    p[].t_definition_builder.reserved = res_definition_builder
    leave(s)
    return status


@export
def jd_session_theorem_string(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def theorem(self, name: String) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_proof.reserve(1)
        var r = p[].session.theorem(v_name)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_session_theorem_string_expr(s: UInt64, a_name_p: Int, a_name_n: Int, a_target: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def theorem(self, name: String, target: Expr) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_target = p[].t_expr.ptr(a_target)[].copy()
        p[].t_proof.reserve(1)
        var r = p[].session.theorem(v_name, v_target)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_session_lemma_string(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def lemma(self, name: String) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_proof.reserve(1)
        var r = p[].session.lemma(v_name)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_session_lemma_string_expr(s: UInt64, a_name_p: Int, a_name_n: Int, a_target: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def lemma(self, name: String, target: Expr) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_target = p[].t_expr.ptr(a_target)[].copy()
        p[].t_proof.reserve(1)
        var r = p[].session.lemma(v_name, v_target)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_session_proof(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def proof(self) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        p[].t_proof.reserve(1)
        var r = p[].session.proof()
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_session_transform(s: UInt64, a_expression: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def transform(self, expression: Expr) -> Transformation`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_transformation = p[].t_transformation.reserved
    var status = OK
    try:
        fail_context()
        var v_expression = p[].t_expr.ptr(a_expression)[].copy()
        p[].t_transformation.reserve(1)
        var r = p[].session.transform(v_expression)
        store(out_r0, p[].put_transformation(r^))
    except f:
        status = report(f, err, s)
    p[].t_transformation.reserved = res_transformation
    leave(s)
    return status


@export
def jd_session_arithmetic_type_expr(s: UInt64, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def arithmetic(self, kind: TypeExpr) -> Arithmetic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_arithmetic = p[].t_arithmetic.reserved
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        p[].t_arithmetic.reserve(1)
        var r = p[].session.arithmetic(v_kind)
        store(out_r0, p[].put_arithmetic(r^))
    except f:
        status = report(f, err, s)
    p[].t_arithmetic.reserved = res_arithmetic
    leave(s)
    return status


@export
def jd_session_arithmetic_type_expr_expr_expr_expr_expr_optional_expr(s: UInt64, a_kind: UInt64, a_zero: UInt64, a_one: UInt64, a_add: UInt64, a_mul: UInt64, a_neg: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def arithmetic(self, kind: TypeExpr, zero: Expr, one: Expr, add: Expr, mul: Expr, neg: Optional[Expr] = None) -> Arithmetic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_arithmetic = p[].t_arithmetic.reserved
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var v_zero = p[].t_expr.ptr(a_zero)[].copy()
        var v_one = p[].t_expr.ptr(a_one)[].copy()
        var v_add = p[].t_expr.ptr(a_add)[].copy()
        var v_mul = p[].t_expr.ptr(a_mul)[].copy()
        var v_neg = Optional[Expr](None)
        if a_neg != 0:
            v_neg = Optional(p[].t_expr.ptr(a_neg)[].copy())
        p[].t_arithmetic.reserve(1)
        var r = p[].session.arithmetic(v_kind, v_zero, v_one, v_add, v_mul, v_neg)
        store(out_r0, p[].put_arithmetic(r^))
    except f:
        status = report(f, err, s)
    p[].t_arithmetic.reserved = res_arithmetic
    leave(s)
    return status


@export
def jd_session_class_parameters(s: UInt64, a_class_: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def class_parameters(self, class_: Class) -> List[Constant]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_constant = p[].t_constant.reserved
    var status = OK
    try:
        fail_context()
        var v_class_ = p[].t_class.ptr(a_class_)[].copy()
        p[].t_constant.reserve(LIST_RESERVE)
        var r = p[].session.class_parameters(v_class_)
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_constant(x.copy()))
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
    p[].t_constant.reserved = res_constant
    leave(s)
    return status


@export
def jd_session_specification_symbols(s: UInt64, a_specification: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def specification_symbols(self, specification: Specification) -> List[Constant]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_constant = p[].t_constant.reserved
    var status = OK
    try:
        fail_context()
        var v_specification = p[].t_specification.ptr(a_specification)[].copy()
        p[].t_constant.reserve(LIST_RESERVE)
        var r = p[].session.specification_symbols(v_specification)
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_constant(x.copy()))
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
    p[].t_constant.reserved = res_constant
    leave(s)
    return status
