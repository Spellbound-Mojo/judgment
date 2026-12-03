"""Generated shims from `arithmetic` on; part 1 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_arithmetic_integers(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_lt: UInt64, a_le: UInt64, a_laws: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def integers(self, name: String, lt: Expr, le: Expr, laws: ArithmeticLaws) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_arithmetic = p[].t_arithmetic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_lt = p[].t_expr.ptr(a_lt)[].copy()
        var v_le = p[].t_expr.ptr(a_le)[].copy()
        var v_laws = p[].t_arithmetic_laws.ptr(a_laws)[].copy()
        p[].t_arithmetic.reserve(1)
        var r = recv[].integers(v_name, v_lt, v_le, v_laws)
        store(out_r0, p[].put_arithmetic(r^))
    except f:
        status = report(f, err, s)
    p[].t_arithmetic.reserved = res_arithmetic
    leave(s)
    return status


@export
def jd_arithmetic_rationals(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_lt: UInt64, a_le: UInt64, a_inv: UInt64, a_laws: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rationals(self, name: String, lt: Expr, le: Expr, inv: Expr, laws: ArithmeticLaws) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_arithmetic = p[].t_arithmetic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_lt = p[].t_expr.ptr(a_lt)[].copy()
        var v_le = p[].t_expr.ptr(a_le)[].copy()
        var v_inv = p[].t_expr.ptr(a_inv)[].copy()
        var v_laws = p[].t_arithmetic_laws.ptr(a_laws)[].copy()
        p[].t_arithmetic.reserve(1)
        var r = recv[].rationals(v_name, v_lt, v_le, v_inv, v_laws)
        store(out_r0, p[].put_arithmetic(r^))
    except f:
        status = report(f, err, s)
    p[].t_arithmetic.reserved = res_arithmetic
    leave(s)
    return status


@export
def jd_arithmetic_polynomials(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_base: UInt64, a_coeff: UInt64, a_indet: UInt64, a_laws: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def polynomials(self, name: String, base: Self, coeff: Expr, indet: Expr, laws: ArithmeticLaws) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_arithmetic = p[].t_arithmetic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_base = p[].t_arithmetic.ptr(a_base)[].copy()
        var v_coeff = p[].t_expr.ptr(a_coeff)[].copy()
        var v_indet = p[].t_expr.ptr(a_indet)[].copy()
        var v_laws = p[].t_arithmetic_laws.ptr(a_laws)[].copy()
        p[].t_arithmetic.reserve(1)
        var r = recv[].polynomials(v_name, v_base, v_coeff, v_indet, v_laws)
        store(out_r0, p[].put_arithmetic(r^))
    except f:
        status = report(f, err, s)
    p[].t_arithmetic.reserved = res_arithmetic
    leave(s)
    return status


@export
def jd_arithmetic_indeterminate(s: UInt64, self_h: UInt64, a_index: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def indeterminate(self, index: Int = Int(0)) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var v_index = a_index
        p[].t_expr.reserve(1)
        var r = recv[].indeterminate(v_index)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_arithmetic_polynomial(s: UInt64, self_h: UInt64, a_coefficients_p: Int, a_coefficients_n: Int, a_variable: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def polynomial(self, coefficients: List[Rational], variable: Int = Int(0)) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var r_coefficients = Reader(a_coefficients_p, a_coefficients_n)
        var v_coefficients = dec_List_Rational(r_coefficients, pa)
        r_coefficients.done()
        var v_variable = a_variable
        p[].t_expr.reserve(1)
        var r = recv[].polynomial(v_coefficients, v_variable)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_arithmetic_number_integer(s: UInt64, self_h: UInt64, a_value_p: Int, a_value_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def number(self, value: Integer) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var r_value = Reader(a_value_p, a_value_n)
        var v_value = dec_Integer(r_value, pa)
        r_value.done()
        p[].t_expr.reserve(1)
        var r = recv[].number(v_value)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_arithmetic_number_string(s: UInt64, self_h: UInt64, a_text_p: Int, a_text_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def number(self, text: String) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var v_text = text(a_text_p, a_text_n)
        p[].t_expr.reserve(1)
        var r = recv[].number(v_text)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_arithmetic_number_int(s: UInt64, self_h: UInt64, a_value: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def number(self, value: Int) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var v_value = a_value
        p[].t_expr.reserve(1)
        var r = recv[].number(v_value)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_arithmetic_rational_integer_integer(s: UInt64, self_h: UInt64, a_numerator_p: Int, a_numerator_n: Int, a_denominator_p: Int, a_denominator_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rational(self, numerator: Integer, denominator: Integer) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var r_numerator = Reader(a_numerator_p, a_numerator_n)
        var v_numerator = dec_Integer(r_numerator, pa)
        r_numerator.done()
        var r_denominator = Reader(a_denominator_p, a_denominator_n)
        var v_denominator = dec_Integer(r_denominator, pa)
        r_denominator.done()
        p[].t_expr.reserve(1)
        var r = recv[].rational(v_numerator, v_denominator)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_arithmetic_rational_int_int(s: UInt64, self_h: UInt64, a_numerator: Int, a_denominator: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rational(self, numerator: Int, denominator: Int) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var v_numerator = a_numerator
        var v_denominator = a_denominator
        p[].t_expr.reserve(1)
        var r = recv[].rational(v_numerator, v_denominator)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_arithmetic_inverse(s: UInt64, self_h: UInt64, a_value: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def inverse(self, value: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_arithmetic.ptr(self_h)
        var v_value = p[].t_expr.ptr(a_value)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].inverse(v_value)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_arithmetic_laws_new(s: UInt64, a_entries_0_p: Int, a_entries_0_n: Int, a_entries_1_p: Int, a_entries_1_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __init__(out self, var entries: List[Tuple[String, Fact]])`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_arithmetic_laws = p[].t_arithmetic_laws.reserved
    var status = OK
    try:
        fail_context()
        var c0_entries = strings(a_entries_0_p, a_entries_0_n)
        var c1_entries = List[Fact]()
        for h in words(a_entries_1_p, a_entries_1_n):
            c1_entries.append(p[].t_fact.ptr(h)[].copy())
        if len(c1_entries) != len(c0_entries):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_entries = List[Tuple[String, Fact]]()
        for i in range(len(c0_entries)):
            v_entries.append((c0_entries[i].copy(), c1_entries[i].copy()))
        p[].t_arithmetic_laws.reserve(1)
        var r = ArithmeticLaws(v_entries^)
        store(out_r0, p[].put_arithmetic_laws(r^))
    except f:
        status = report(f, err, s)
    p[].t_arithmetic_laws.reserved = res_arithmetic_laws
    leave(s)
    return status


@export
def jd_axiom_builder_type_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_sort_p: Int, a_sort_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_var(mut self, name: String, sort: List[Class] = List()) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_axiom_builder.ptr(self_h)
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
def jd_axiom_builder_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def var(mut self, name: String, kind: TypeExpr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_axiom_builder.ptr(self_h)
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
def jd_axiom_builder_vars(s: UInt64, self_h: UInt64, a_names_p: Int, a_names_n: Int, a_kind: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def vars(mut self, names: String, kind: TypeExpr) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_axiom_builder.ptr(self_h)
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
def jd_axiom_builder_prop(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prop(mut self, name: String) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_axiom_builder.ptr(self_h)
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
def jd_axiom_builder_props(s: UInt64, self_h: UInt64, a_names_p: Int, a_names_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def props(mut self, names: String) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_axiom_builder.ptr(self_h)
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
def jd_axiom_builder_finish(s: UInt64, self_h: UInt64, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self, proposition: Expr) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_axiom_builder.ptr(self_h)
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_fact.reserve(1)
        var r = recv[].finish(v_proposition)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_binder_focus_variable(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def variable(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_binder_focus.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].variable()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_binder_focus_body(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def body(self) -> Transformation`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_transformation = p[].t_transformation.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_binder_focus.ptr(self_h)
        p[].t_transformation.reserve(1)
        var r = recv[].body()
        store(out_r0, p[].put_transformation(r^))
    except f:
        status = report(f, err, s)
    p[].t_transformation.reserved = res_transformation
    leave(s)
    return status


@export
def jd_binder_focus_finish(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(self) -> Focus`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_binder_focus.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].finish()
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_calculation_eq_expr_step_string_list_step(s: UInt64, self_h: UInt64, a_to: UInt64, a_using: UInt64, a_label_p: Int, a_label_n: Int, a_premises_p: Int, a_premises_n: Int, err: Int) abi("C") -> Int32:
    """`def eq(mut self, to: Expr, using: Step, label: String = "", premises: List[Step] = List())`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        var v_to = p[].t_expr.ptr(a_to)[].copy()
        var v_using = p[].t_step.ptr(a_using)[].copy()
        var v_label = text(a_label_p, a_label_n)
        var l_premises = List[Step]()
        for h in words(a_premises_p, max(a_premises_n, 0)):
            l_premises.append(p[].t_step.ptr(h)[].copy())
        var v_premises = l_premises^
        recv[].eq(v_to, v_using, v_label, v_premises)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_calculation_eq_expr_fact_string_list_step(s: UInt64, self_h: UInt64, a_to: UInt64, a_using: UInt64, a_label_p: Int, a_label_n: Int, a_premises_p: Int, a_premises_n: Int, err: Int) abi("C") -> Int32:
    """`def eq(mut self, to: Expr, using: Fact, label: String = "", premises: List[Step] = List())`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        var v_to = p[].t_expr.ptr(a_to)[].copy()
        var v_using = p[].t_fact.ptr(a_using)[].copy()
        var v_label = text(a_label_p, a_label_n)
        var l_premises = List[Step]()
        for h in words(a_premises_p, max(a_premises_n, 0)):
            l_premises.append(p[].t_step.ptr(h)[].copy())
        var v_premises = l_premises^
        recv[].eq(v_to, v_using, v_label, v_premises)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_calculation_change(s: UInt64, self_h: UInt64, a_to: UInt64, a_unfold_p: Int, a_unfold_n: Int, a_label_p: Int, a_label_n: Int, err: Int) abi("C") -> Int32:
    """`def change(mut self, to: Expr, unfold: List[Definition] = List(), label: String = "")`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        var v_to = p[].t_expr.ptr(a_to)[].copy()
        var l_unfold = List[Definition]()
        for h in words(a_unfold_p, max(a_unfold_n, 0)):
            l_unfold.append(p[].t_definition.ptr(h)[].copy())
        var v_unfold = l_unfold^
        var v_label = text(a_label_p, a_label_n)
        recv[].change(v_to, v_unfold, v_label)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_calculation_step(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_to: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def step(mut self, name: String, to: Expr) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_to = p[].t_expr.ptr(a_to)[].copy()
        p[].t_proof.reserve(1)
        var r = recv[].step(v_name, v_to)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_calculation_obligations(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def obligations(self) -> List[Goal]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_goal = p[].t_goal.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        p[].t_goal.reserve(LIST_RESERVE)
        var r = recv[].obligations()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_goal(x.copy()))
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
    p[].t_goal.reserved = res_goal
    leave(s)
    return status


@export
def jd_calculation_select_string(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def select(self, name: String) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        p[].t_proof.reserve(1)
        var r = recv[].select(v_name)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_calculation_select_list_string(s: UInt64, self_h: UInt64, a_path_p: Int, a_path_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def select(self, path: List[String]) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        var v_path = strings(a_path_p, a_path_n)
        p[].t_proof.reserve(1)
        var r = recv[].select(v_path)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_calculation_select_goal(s: UInt64, self_h: UInt64, a_goal: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def select(self, goal: Goal) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        var v_goal = p[].t_goal.ptr(a_goal)[].copy()
        p[].t_proof.reserve(1)
        var r = recv[].select(v_goal)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_calculation_current(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def current(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].current()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_calculation_format(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        var r = recv[].format()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_calculation_finish(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(self) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_calculation.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].finish()
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_candidate_new(a_path_p: Int, a_path_n: Int, a_revision: UInt64, a_tactic: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __init__(out self, path: List[String], revision: UInt64, tactic: TacticData)`."""
    var a_res_candidate = 0
    var status = OK
    try:
        fail_context()
        var v_path = strings(a_path_p, a_path_n)
        var v_revision = a_revision
        var v_tactic = arena_get_tactic_data(a_tactic)
        arena_reserve_candidate(1)
        a_res_candidate += 1
        var r = Candidate(v_path, v_revision, v_tactic)
        var h0 = arena_put_candidate(r^, True)
        a_res_candidate -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_candidate(a_res_candidate)
    return status


@export
def jd_candidate_path(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def path(self) -> List[String]`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_candidate(self_h)
        var r = recv.path()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_candidate_revision(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def revision(self) -> UInt64`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_candidate(self_h)
        var r = recv.revision()
        store(out_r0, r)
    except f:
        status = report(f, err)
    return status


@export
def jd_candidate_tactic(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def tactic(self) -> TacticData`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var recv = arena_get_candidate(self_h)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = recv.tactic()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status
