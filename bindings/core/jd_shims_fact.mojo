"""Generated shims from `fact` on; part 4 of 23 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_fact_as_declared(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def as_declared(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].as_declared()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_fact_declaration(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def declaration(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        var r = recv[].declaration()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_fact_statement_node(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def statement_node(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        var r = recv[].statement_node()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_fact_statement(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def statement(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].statement()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_fact_type_params(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def type_params(self) -> List[TypeExpr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        p[].t_type_expr.reserve(LIST_RESERVE)
        var r = recv[].type_params()
        var w0 = List[UInt64]()
        for x in r:
            w0.append(p[].put_type_expr(x.copy()))
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_fact_dependencies(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def dependencies(self) -> List[Dependency]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_dependency = 0
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        arena_reserve_dependency(LIST_RESERVE)
        a_res_dependency += LIST_RESERVE
        var r = recv[].dependencies()
        var w0 = List[UInt64]()
        for x in r:
            w0.append(arena_put_dependency(x.copy()))
        give_words(w0, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    arena_unreserve_dependency(a_res_dependency)
    leave(s)
    return status


@export
def jd_fact_axioms(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def axioms(self) -> List[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        var r = recv[].axioms()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_fact_imported(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def imported(self) -> Optional[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        var r = recv[].imported()
        give_opt_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_fact_trusted_class_layer(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def trusted_class_layer(self) -> Optional[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        var r = recv[].trusted_class_layer()
        give_opt_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_fact_statement_expr(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def statement_expr(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].statement_expr()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_fact_step(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def step(self) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].step()
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_fact_admissions(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def admissions(self) -> List[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_fact.ptr(self_h)
        var r = recv[].admissions()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_fact_format(s: UInt64, self_h: UInt64, a_details: UInt8, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self, details: Bool = False) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_details = a_details != 0
        var recv = p[].t_fact.ptr(self_h)
        var r = recv[].format(v_details)
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_fact_write(s: UInt64, self_h: UInt64, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(Fact)`, its `write_to` text."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        give_bytes(String(p[].t_fact.ptr(self_h)[]), out_p, out_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_focus_expression(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def expression(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_focus.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].expression()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_focus_under(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def under(self, name: String = "x") -> BinderFocus`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_binder_focus = p[].t_binder_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var recv = p[].t_focus.ptr(self_h)
        p[].t_binder_focus.reserve(1)
        var r = recv[].under(v_name)
        store(out_r0, p[].put_binder_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_binder_focus.reserved = res_binder_focus
    leave(s)
    return status


@export
def jd_focus_at(s: UInt64, self_h: UInt64, a_expression: UInt64, a_occurrence: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def at(self, expression: Expr, occurrence: Int = Int(0)) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_expression = p[].t_expr.ptr(a_expression)[].copy()
        var v_occurrence = a_occurrence
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].at(v_expression, v_occurrence)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_focus_to_expr_step_list_step(s: UInt64, self_h: UInt64, a_replacement: UInt64, a_using: UInt64, a_premises_p: Int, a_premises_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def to(self, replacement: Expr, using: Step, premises: List[Step] = List()) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_replacement = p[].t_expr.ptr(a_replacement)[].copy()
        var v_using = p[].t_step.ptr(a_using)[].copy()
        var l_premises = List[Step]()
        for h in words(a_premises_p, max(a_premises_n, 0)):
            l_premises.append(p[].t_step.ptr(h)[].copy())
        var v_premises = l_premises^
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].to(v_replacement, v_using, v_premises)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_focus_to_expr_fact_list_step(s: UInt64, self_h: UInt64, a_replacement: UInt64, a_using: UInt64, a_premises_p: Int, a_premises_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def to(self, replacement: Expr, using: Fact, premises: List[Step] = List()) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_replacement = p[].t_expr.ptr(a_replacement)[].copy()
        var v_using = p[].t_fact.ptr(a_using)[].copy()
        var l_premises = List[Step]()
        for h in words(a_premises_p, max(a_premises_n, 0)):
            l_premises.append(p[].t_step.ptr(h)[].copy())
        var v_premises = l_premises^
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].to(v_replacement, v_using, v_premises)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_focus_rw_step_bool_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_rule: UInt64, a_reverse: UInt8, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rw(self, rule: Step, reverse: Bool = False, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_rule = p[].t_step.ptr(a_rule)[].copy()
        var v_reverse = a_reverse != 0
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
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].rw(v_rule, v_reverse, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_focus_rw_fact_bool_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_rule: UInt64, a_reverse: UInt8, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rw(self, rule: Fact, reverse: Bool = False, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_rule = p[].t_fact.ptr(a_rule)[].copy()
        var v_reverse = a_reverse != 0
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
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].rw(v_rule, v_reverse, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_focus_change(s: UInt64, self_h: UInt64, a_replacement: UInt64, a_unfold_p: Int, a_unfold_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def change(self, replacement: Expr, unfold: List[Definition] = List()) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_replacement = p[].t_expr.ptr(a_replacement)[].copy()
        var l_unfold = List[Definition]()
        for h in words(a_unfold_p, max(a_unfold_n, 0)):
            l_unfold.append(p[].t_definition.ptr(h)[].copy())
        var v_unfold = l_unfold^
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].change(v_replacement, v_unfold)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_focus_fold(s: UInt64, self_h: UInt64, a_symbol: UInt64, a_all: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fold(self, symbol: Expr, all: Bool = False) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_symbol = p[].t_expr.ptr(a_symbol)[].copy()
        var v_all = a_all != 0
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].fold(v_symbol, v_all)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_focus_unfold_expr(s: UInt64, self_h: UInt64, a_symbol: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def unfold(self, symbol: Expr) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_symbol = p[].t_expr.ptr(a_symbol)[].copy()
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].unfold(v_symbol)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_focus_unfold_definition(s: UInt64, self_h: UInt64, a_definition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def unfold(self, definition: Definition) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var v_definition = p[].t_definition.ptr(a_definition)[].copy()
        var recv = p[].t_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].unfold(v_definition)
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_frame_context(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def context(self) -> UInt32`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_frame.ptr(self_h)
        var r = recv[].context()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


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
        for x in r:
            w0.append(p[].put_type_expr(x.copy()))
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
        for x in r:
            w0.append(p[].put_expr(x.copy()))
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
        for x in r:
            w0.append(p[].put_step(x.copy()))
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
        store(out_r0, arena_put_goal_data(r^))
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
