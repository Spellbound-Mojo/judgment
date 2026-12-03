"""Generated shims from `session_1` on; part 13 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_session_require_expression_signature(s: UInt64, a_frame: UInt64, a_expression: UInt64, err: Int) abi("C") -> Int32:
    """`def require_expression_signature(self, frame: Frame, expression: Expr)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_expression = p[].t_expr.ptr(a_expression)[].copy()
        p[].session.require_expression_signature(v_frame, v_expression)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_equal_at(s: UInt64, a_frame: UInt64, a_left: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def equal_at(self, frame: Frame, left: Expr, right: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_left = p[].t_expr.ptr(a_left)[].copy()
        var v_right = p[].t_expr.ptr(a_right)[].copy()
        p[].t_expr.reserve(1)
        var r = p[].session.equal_at(v_frame, v_left, v_right)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_apply_at(s: UInt64, a_frame: UInt64, a_function: UInt64, a_arguments_p: Int, a_arguments_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply_at(self, frame: Frame, function: Expr, arguments: List[Expr]) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_function = p[].t_expr.ptr(a_function)[].copy()
        var l_arguments = List[Expr]()
        for h in words(a_arguments_p, max(a_arguments_n, 0)):
            l_arguments.append(p[].t_expr.ptr(h)[].copy())
        var v_arguments = l_arguments^
        p[].t_expr.reserve(1)
        var r = p[].session.apply_at(v_frame, v_function, v_arguments)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_lambda_at(s: UInt64, a_frame: UInt64, a_variable: UInt64, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def lambda_at(self, frame: Frame, variable: Expr, body: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_variable = p[].t_expr.ptr(a_variable)[].copy()
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_expr.reserve(1)
        var r = p[].session.lambda_at(v_frame, v_variable, v_body)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_replace_positions_at(s: UInt64, a_frame: UInt64, a_source: UInt64, a_original: UInt64, a_replacement: UInt64, a_positions_p: Int, a_positions_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def replace_positions_at(self, frame: Frame, source: Expr, original: Expr, replacement: Expr, positions: List[List[Int]]) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_source = p[].t_expr.ptr(a_source)[].copy()
        var v_original = p[].t_expr.ptr(a_original)[].copy()
        var v_replacement = p[].t_expr.ptr(a_replacement)[].copy()
        var v_positions = List[List[Int]]()
        for row in nested_words(a_positions_p, a_positions_n):
            var l = List[Int]()
            for h in row:
                l.append(Int(h))
            v_positions.append(l^)
        p[].t_expr.reserve(1)
        var r = p[].session.replace_positions_at(v_frame, v_source, v_original, v_replacement, v_positions)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_session_root(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def root(self) -> Frame`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        p[].t_frame.reserve(1)
        var r = p[].session.root()
        store(out_r0, p[].put_frame(r^))
    except f:
        status = report(f, err, s)
    p[].t_frame.reserved = res_frame
    leave(s)
    return status


@export
def jd_session_select_default_frame(s: UInt64, a_frame: UInt64, err: Int) abi("C") -> Int32:
    """`def select_default_frame(self, frame: Frame)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        p[].session.select_default_frame(v_frame)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_base(s: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def base(self) -> Frame`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        p[].t_frame.reserve(1)
        var r = p[].session.base()
        store(out_r0, p[].put_frame(r^))
    except f:
        status = report(f, err, s)
    p[].t_frame.reserved = res_frame
    leave(s)
    return status


@export
def jd_session_fix(s: UInt64, a_frame: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, out_r1: Int, err: Int) abi("C") -> Int32:
    """`def fix(self, frame: Frame, name: String, kind: TypeExpr) -> Tuple[Frame, Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_name = text(a_name_p, a_name_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        p[].t_frame.reserve(1)
        p[].t_expr.reserve(1)
        var r = p[].session.fix(v_frame, v_name, v_kind)
        var _th = List[UInt64]()
        try:
            var r_0 = r[0].copy()
            _th.append(p[].put_frame(r_0^))
            var r_1 = r[1].copy()
            _th.append(p[].put_expr(r_1^))
        except f:
            for h in _th:
                try:
                    p[].release(h)
                except:
                    pass
            raise f^
        store(out_r0, _th[0])
        store(out_r1, _th[1])
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    p[].t_frame.reserved = res_frame
    leave(s)
    return status


@export
def jd_session_assume(s: UInt64, a_frame: UInt64, a_proposition: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def assume(self, frame: Frame, proposition: Expr, name: String = "") -> Frame`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_frame = p[].t_frame.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        var v_name = text(a_name_p, a_name_n)
        p[].t_frame.reserve(1)
        var r = p[].session.assume(v_frame, v_proposition, v_name)
        store(out_r0, p[].put_frame(r^))
    except f:
        status = report(f, err, s)
    p[].t_frame.reserved = res_frame
    leave(s)
    return status


@export
def jd_session_register_claim(s: UInt64, a_frame: UInt64, a_proposition: UInt64, a_query_p: Int, a_query_n: Int, a_decider_p: Int, a_decider_n: Int, a_version_p: Int, a_version_n: Int, err: Int) abi("C") -> Int32:
    """`def register_claim(self, frame: Frame, proposition: Expr, query: String, decider: String, version: String)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        var v_query = text(a_query_p, a_query_n)
        var v_decider = text(a_decider_p, a_decider_n)
        var v_version = text(a_version_p, a_version_n)
        p[].session.register_claim(v_frame, v_proposition, v_query, v_decider, v_version)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_hypothesis_frame(s: UInt64, a_assumed: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def hypothesis(self, assumed: Frame) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_assumed = p[].t_frame.ptr(a_assumed)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.hypothesis(v_assumed)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_hypothesis_frame_frame(s: UInt64, a_assumed: UInt64, a_at: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def hypothesis(self, assumed: Frame, at: Frame) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_assumed = p[].t_frame.ptr(a_assumed)[].copy()
        var v_at = p[].t_frame.ptr(a_at)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.hypothesis(v_assumed, v_at)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_truth(s: UInt64, a_frame: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def truth(self, frame: Frame) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.truth(v_frame)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_imp_intro(s: UInt64, a_frame: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def imp_intro(self, frame: Frame, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.imp_intro(v_frame, v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_imp_elim(s: UInt64, a_implication: UInt64, a_antecedent: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def imp_elim(self, implication: Step, antecedent: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_implication = p[].t_step.ptr(a_implication)[].copy()
        var v_antecedent = p[].t_step.ptr(a_antecedent)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.imp_elim(v_implication, v_antecedent)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_and_intro(s: UInt64, a_left: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def and_intro(self, left: Step, right: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_left = p[].t_step.ptr(a_left)[].copy()
        var v_right = p[].t_step.ptr(a_right)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.and_intro(v_left, v_right)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_and_left(s: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def and_left(self, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.and_left(v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_and_right(s: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def and_right(self, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.and_right(v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_or_left(s: UInt64, a_step: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def or_left(self, step: Step, right: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var v_right = p[].t_expr.ptr(a_right)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.or_left(v_step, v_right)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_or_right(s: UInt64, a_left: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def or_right(self, left: Expr, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_left = p[].t_expr.ptr(a_left)[].copy()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.or_right(v_left, v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_or_elim(s: UInt64, a_disjunction: UInt64, a_left: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def or_elim(self, disjunction: Step, left: Step, right: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_disjunction = p[].t_step.ptr(a_disjunction)[].copy()
        var v_left = p[].t_step.ptr(a_left)[].copy()
        var v_right = p[].t_step.ptr(a_right)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.or_elim(v_disjunction, v_left, v_right)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_false_elim(s: UInt64, a_falsehood: UInt64, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def false_elim(self, falsehood: Step, proposition: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_falsehood = p[].t_step.ptr(a_falsehood)[].copy()
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.false_elim(v_falsehood, v_proposition)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_eq_refl(s: UInt64, a_frame: UInt64, a_term: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def eq_refl(self, frame: Frame, term: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_term = p[].t_expr.ptr(a_term)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.eq_refl(v_frame, v_term)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_eq_sym(s: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def eq_sym(self, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.eq_sym(v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_eq_trans(s: UInt64, a_first: UInt64, a_second: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def eq_trans(self, first: Step, second: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_first = p[].t_step.ptr(a_first)[].copy()
        var v_second = p[].t_step.ptr(a_second)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.eq_trans(v_first, v_second)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_congruence(s: UInt64, a_function: UInt64, a_arguments_p: Int, a_arguments_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def congruence(self, function: Step, arguments: List[Step]) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_function = p[].t_step.ptr(a_function)[].copy()
        var l_arguments = List[Step]()
        for h in words(a_arguments_p, max(a_arguments_n, 0)):
            l_arguments.append(p[].t_step.ptr(h)[].copy())
        var v_arguments = l_arguments^
        p[].t_step.reserve(1)
        var r = p[].session.congruence(v_function, v_arguments)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_eq_subst(s: UInt64, a_predicate: UInt64, a_equation: UInt64, a_premise: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def eq_subst(self, predicate: Expr, equation: Step, premise: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_predicate = p[].t_expr.ptr(a_predicate)[].copy()
        var v_equation = p[].t_step.ptr(a_equation)[].copy()
        var v_premise = p[].t_step.ptr(a_premise)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.eq_subst(v_predicate, v_equation, v_premise)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_eq_abstract(s: UInt64, a_frame: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def eq_abstract(self, frame: Frame, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.eq_abstract(v_frame, v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_lift(s: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def lift(self, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.lift(v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_lift_to(s: UInt64, a_step: UInt64, a_target: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def lift_to(self, step: Step, target: Frame) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var v_target = p[].t_frame.ptr(a_target)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.lift_to(v_step, v_target)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_convert(s: UInt64, a_step: UInt64, a_target: UInt64, a_unfold_p: Int, a_unfold_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def convert(self, step: Step, target: Expr, unfold: List[Expr] = List()) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var v_target = p[].t_expr.ptr(a_target)[].copy()
        var l_unfold = List[Expr]()
        for h in words(a_unfold_p, max(a_unfold_n, 0)):
            l_unfold.append(p[].t_expr.ptr(h)[].copy())
        var v_unfold = l_unfold^
        p[].t_step.reserve(1)
        var r = p[].session.convert(v_step, v_target, v_unfold)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status
