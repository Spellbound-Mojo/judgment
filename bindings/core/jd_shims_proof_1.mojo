"""Generated shims from `proof_1` on; part 9 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_proof_exact_step(s: UInt64, self_h: UInt64, a_fact: UInt64, err: Int) abi("C") -> Int32:
    """`def exact(mut self, fact: Step)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_fact = p[].t_step.ptr(a_fact)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        recv[].exact(v_fact)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_exact_fact(s: UInt64, self_h: UInt64, a_fact: UInt64, err: Int) abi("C") -> Int32:
    """`def exact(mut self, fact: Fact)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_fact = p[].t_fact.ptr(a_fact)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        recv[].exact(v_fact)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_refresh(s: UInt64, self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def refresh(mut self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        recv[].refresh()
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_finish_none(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_fact.reserve(1)
        var r = recv[].finish()
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_proof_finish_step(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self, fact: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_fact = p[].t_step.ptr(a_fact)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].finish(v_fact)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_finish_fact(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def finish(mut self, fact: Fact) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_fact = p[].t_fact.ptr(a_fact)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].finish(v_fact)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_fact_none(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fact(self) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].fact()
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_fact_string(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fact(self, name: String) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var recv = p[].t_proof.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].fact(v_name)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_variable(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def variable(self, name: String) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var recv = p[].t_proof.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].variable(v_name)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_proof_truth(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def truth(self) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].truth()
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_false_elim(s: UInt64, self_h: UInt64, a_contradiction: UInt64, a_target: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def false_elim(self, contradiction: Step, target: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_contradiction = p[].t_step.ptr(a_contradiction)[].copy()
        var v_target = p[].t_expr.ptr(a_target)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].false_elim(v_contradiction, v_target)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_contradiction(s: UInt64, self_h: UInt64, a_negative: UInt64, a_positive: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def contradiction(self, negative: Step, positive: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_negative = p[].t_step.ptr(a_negative)[].copy()
        var v_positive = p[].t_step.ptr(a_positive)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].contradiction(v_negative, v_positive)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_refl(s: UInt64, self_h: UInt64, a_expression: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def refl(self, expression: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_expression = p[].t_expr.ptr(a_expression)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_step.reserve(1)
        var r = recv[].refl(v_expression)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_lhs(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def lhs(self) -> Focus`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].lhs()
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_proof_rhs(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rhs(self) -> Focus`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].rhs()
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_proof_transform(s: UInt64, self_h: UInt64, a_expression: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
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
        var recv = p[].t_proof.ptr(self_h)
        p[].t_transformation.reserve(1)
        var r = recv[].transform(v_expression)
        store(out_r0, p[].put_transformation(r^))
    except f:
        status = report(f, err, s)
    p[].t_transformation.reserved = res_transformation
    leave(s)
    return status


@export
def jd_proof_calc(s: UInt64, self_h: UInt64, a_start: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def calc(self, start: Expr) -> Calculation`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_calculation = p[].t_calculation.reserved
    var status = OK
    try:
        fail_context()
        var v_start = p[].t_expr.ptr(a_start)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_calculation.reserve(1)
        var r = recv[].calc(v_start)
        store(out_r0, p[].put_calculation(r^))
    except f:
        status = report(f, err, s)
    p[].t_calculation.reserved = res_calculation
    leave(s)
    return status


@export
def jd_proof_focus(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def focus(self) -> Focus`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_focus = p[].t_focus.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_focus.reserve(1)
        var r = recv[].focus()
        store(out_r0, p[].put_focus(r^))
    except f:
        status = report(f, err, s)
    p[].t_focus.reserved = res_focus
    leave(s)
    return status


@export
def jd_proof_change(s: UInt64, self_h: UInt64, a_target: UInt64, a_unfold_p: Int, a_unfold_n: Int, err: Int) abi("C") -> Int32:
    """`def change(mut self, target: Expr, unfold: List[Definition] = List())`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_target = p[].t_expr.ptr(a_target)[].copy()
        var l_unfold = List[Definition]()
        for h in words(a_unfold_p, max(a_unfold_n, 0)):
            l_unfold.append(p[].t_definition.ptr(h)[].copy())
        var v_unfold = l_unfold^
        var recv = p[].t_proof.ptr(self_h)
        recv[].change(v_target, v_unfold)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_unfold_definition(s: UInt64, self_h: UInt64, a_definition: UInt64, err: Int) abi("C") -> Int32:
    """`def unfold(mut self, definition: Definition)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_definition = p[].t_definition.ptr(a_definition)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        recv[].unfold(v_definition)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_unfold_expr(s: UInt64, self_h: UInt64, a_symbol: UInt64, err: Int) abi("C") -> Int32:
    """`def unfold(mut self, symbol: Expr)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_symbol = p[].t_expr.ptr(a_symbol)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        recv[].unfold(v_symbol)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_rfl(s: UInt64, self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def rfl(mut self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        recv[].rfl()
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_assumption(s: UInt64, self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def assumption(mut self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        recv[].assumption()
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_sorry(s: UInt64, self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def sorry(mut self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        recv[].sorry()
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_admit(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_reason_p: Int, a_reason_n: Int, err: Int) abi("C") -> Int32:
    """`def admit(mut self, name: String, reason: String)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_reason = text(a_reason_p, a_reason_n)
        var recv = p[].t_proof.ptr(self_h)
        recv[].admit(v_name, v_reason)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_refine(s: UInt64, self_h: UInt64, a_plan: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def refine(mut self, plan: ProofRecipe) -> Refinement`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_refinement = p[].t_refinement.reserved
    var status = OK
    try:
        fail_context()
        var v_plan = p[].t_proof_recipe.ptr(a_plan)[].copy()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_refinement.reserve(1)
        var r = recv[].refine(v_plan)
        store(out_r0, p[].put_refinement(r^))
    except f:
        status = report(f, err, s)
    p[].t_refinement.reserved = res_refinement
    leave(s)
    return status


@export
def jd_proof_resume(s: UInt64, self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def resume(mut self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        recv[].resume()
    except f:
        status = report(f, err, s)
    leave(s)
    return status
