"""Generated shims from `snapshot` on; part 16 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_snapshot_profile(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def profile(self) -> Int`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_snapshot(self_h)
        var r = recv.profile()
        store(out_r0, r)
    except f:
        status = report(f, err)
    return status


@export
def jd_specification_constants(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def constants(self) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_specification.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].constants()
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
def jd_specification_symbol_type_params(s: UInt64, self_h: UInt64, a_index: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def symbol_type_params(self, index: Int) -> List[TypeExpr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_specification.ptr(self_h)
        var v_index = a_index
        p[].t_type_expr.reserve(LIST_RESERVE)
        var r = recv[].symbol_type_params(v_index)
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
def jd_specification_law(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def law(self) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_specification.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].law()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_step_proof(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def proof(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        var r = recv[].proof()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_step_context(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def context(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        var r = recv[].context()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_step_hypotheses(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def hypotheses(self) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].hypotheses()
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
def jd_step_claims(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def claims(self) -> List[ClaimAttachment]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_claim_attachment = p[].t_claim_attachment.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        p[].t_claim_attachment.reserve(LIST_RESERVE)
        var r = recv[].claims()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_claim_attachment(x.copy()))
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
    p[].t_claim_attachment.reserved = res_claim_attachment
    leave(s)
    return status


@export
def jd_step_dependencies(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def dependencies(self) -> List[Dependency]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_dependency = 0
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        arena_reserve_dependency(LIST_RESERVE)
        a_res_dependency += LIST_RESERVE
        var r = recv[].dependencies()
        var w0 = List[UInt64]()
        try:
            for x in r:
                var fr = a_res_dependency > 0
                var h = arena_put_dependency(x.copy(), fr)
                if fr:
                    a_res_dependency -= 1
                w0.append(h)
        except f:
            for h in w0:
                arena_release_handle(h)
            raise f^
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    arena_unreserve_dependency(a_res_dependency)
    leave(s)
    return status


@export
def jd_step_axioms(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def axioms(self) -> List[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        var r = recv[].axioms()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_step_admissions(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def admissions(self) -> List[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        var r = recv[].admissions()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_step_depends_on_instance_of(s: UInt64, self_h: UInt64, a_constructor: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def depends_on_instance_of(self, constructor: TypeConstructor) -> Bool`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        var v_constructor = p[].t_type_constructor.ptr(a_constructor)[].copy()
        var r = recv[].depends_on_instance_of(v_constructor)
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_step_statement(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def statement(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].statement()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_step_format(s: UInt64, self_h: UInt64, a_details: UInt8, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self, details: Bool = False) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_step.ptr(self_h)
        var v_details = a_details != 0
        var r = recv[].format(v_details)
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_step_write(s: UInt64, self_h: UInt64, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(Step)`, its `write_to` text."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        give_bytes(String(p[].t_step.ptr(self_h)[]), out_p, out_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_subset_has_symbol_adapters(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def has_symbol_adapters(self) -> Bool`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        var r = recv[].has_symbol_adapters()
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_subset_constructor(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def constructor(self) -> TypeConstructor`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_constructor = p[].t_type_constructor.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        p[].t_type_constructor.reserve(1)
        var r = recv[].constructor()
        store(out_r0, p[].put_type_constructor(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_constructor.reserved = res_type_constructor
    leave(s)
    return status


@export
def jd_subset_kind(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def kind(self) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        p[].t_type_expr.reserve(1)
        var r = recv[].kind()
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_subset_abstraction(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def abstraction(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].abstraction()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_subset_representation(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def representation(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].representation()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_subset_abs_rep(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def abs_rep(self) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].abs_rep()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_subset_rep_abs(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rep_abs(self) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].rep_abs()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_subset_abstract(s: UInt64, self_h: UInt64, a_value: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def abstract(self, value: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        var v_value = p[].t_expr.ptr(a_value)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].abstract(v_value)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_subset_represent(s: UInt64, self_h: UInt64, a_value: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def represent(self, value: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset.ptr(self_h)
        var v_value = p[].t_expr.ptr(a_value)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].represent(v_value)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_subset_builder_type_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_sort_p: Int, a_sort_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_var(mut self, name: String, sort: List[Class] = List()) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset_builder.ptr(self_h)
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
def jd_subset_builder_bound_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def bound_var(self, name: String, kind: TypeExpr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset_builder.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].bound_var(v_name, v_kind)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_subset_builder_finish(s: UInt64, self_h: UInt64, a_predicate: UInt64, a_inhabited: UInt64, a_abs_name_p: Int, a_abs_name_n: Int, a_rep_name_p: Int, a_rep_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self, predicate: Expr, inhabited: Fact, abs_name: Optional[String] = None, rep_name: Optional[String] = None) -> Subset`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_subset = p[].t_subset.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_subset_builder.ptr(self_h)
        var v_predicate = p[].t_expr.ptr(a_predicate)[].copy()
        var v_inhabited = p[].t_fact.ptr(a_inhabited)[].copy()
        var v_abs_name = opt_text(a_abs_name_p, a_abs_name_n)
        var v_rep_name = opt_text(a_rep_name_p, a_rep_name_n)
        p[].t_subset.reserve(1)
        var r = recv[].finish(v_predicate, v_inhabited, v_abs_name, v_rep_name)
        store(out_r0, p[].put_subset(r^))
    except f:
        status = report(f, err, s)
    p[].t_subset.reserved = res_subset
    leave(s)
    return status


@export
def jd_suggestion_name(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def name(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_suggestion.ptr(self_h)
        var r = recv[].name()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_suggestion_theorem(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def theorem(self) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_suggestion.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].theorem()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_suggestion_type_args(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def type_args(self) -> List[TypeExpr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_suggestion.ptr(self_h)
        p[].t_type_expr.reserve(LIST_RESERVE)
        var r = recv[].type_args()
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
def jd_suggestion_terms(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def terms(self) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_suggestion.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].terms()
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
def jd_suggestion_premises(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def premises(self) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_suggestion.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].premises()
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
def jd_tactic_then(s: UInt64, self_h: UInt64, a_next: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def then(self, next: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactic.ptr(self_h)
        var v_next = p[].t_tactic.ptr(a_next)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].then(v_next)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactic_or_else(s: UInt64, self_h: UInt64, a_alternative: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def or_else(self, alternative: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactic.ptr(self_h)
        var v_alternative = p[].t_tactic.ptr(a_alternative)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].or_else(v_alternative)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactic_repeat(s: UInt64, self_h: UInt64, a_max_steps: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def repeat(self, max_steps: Int = Int(64)) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactic.ptr(self_h)
        var v_max_steps = a_max_steps
        p[].t_tactic.reserve(1)
        var r = recv[].repeat(v_max_steps)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactic_all_goals(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def all_goals(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactic.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].all_goals()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactic_require_closed(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def require_closed(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactic.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].require_closed()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status
