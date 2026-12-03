"""Generated shims from `tactic_data` on; part 17 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_tactic_data_intro(a_name_p: Int, a_name_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def intro(name: String = "h", fresh: Bool = False) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_fresh = a_fresh != 0
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.intro(v_name, v_fresh)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_intro_var(a_name_p: Int, a_name_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def intro_var(name: String = "x", fresh: Bool = False) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_fresh = a_fresh != 0
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.intro_var(v_name, v_fresh)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_split(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def split() -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.split()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_choose_left(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def choose_left() -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.choose_left()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_choose_right(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def choose_right() -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.choose_right()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_witness(a_value: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def witness(value: ExprData) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_value = arena_get_expr_data(a_value)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.witness(v_value)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_cases(a_evidence_p: Int, a_evidence_n: Int, a_left_name_p: Int, a_left_name_n: Int, a_right_name_p: Int, a_right_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def cases(evidence: String, left_name: String = "left", right_name: String = "right") -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_evidence = text(a_evidence_p, a_evidence_n)
        var v_left_name = text(a_left_name_p, a_left_name_n)
        var v_right_name = text(a_right_name_p, a_right_name_n)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.cases(v_evidence, v_left_name, v_right_name)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_obtain(a_evidence_p: Int, a_evidence_n: Int, a_name_p: Int, a_name_n: Int, a_property_p: Int, a_property_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def obtain(evidence: String, name: String = "w", property: String = "", fresh: Bool = False) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_evidence = text(a_evidence_p, a_evidence_n)
        var v_name = text(a_name_p, a_name_n)
        var v_property = text(a_property_p, a_property_n)
        var v_fresh = a_fresh != 0
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.obtain(v_evidence, v_name, v_property, v_fresh)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_have(a_name_p: Int, a_name_n: Int, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def have(name: String, proposition: ExprData) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_proposition = arena_get_expr_data(a_proposition)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.have(v_name, v_proposition)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_define(a_name_p: Int, a_name_n: Int, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def define(name: String, body: ExprData) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_body = arena_get_expr_data(a_body)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.define(v_name, v_body)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_exact(a_evidence_p: Int, a_evidence_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def exact(evidence: String) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_evidence = text(a_evidence_p, a_evidence_n)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.exact(v_evidence)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_apply(a_theorem_p: Int, a_theorem_n: Int, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(theorem: String, type_args: List[TypeData] = List(), terms: List[ExprData] = List(), using: List[String] = List()) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_theorem = text(a_theorem_p, a_theorem_n)
        var l_type_args = List[TypeData]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(arena_get_type_data(h))
        var v_type_args = l_type_args^
        var l_terms = List[ExprData]()
        for h in words(a_terms_p, max(a_terms_n, 0)):
            l_terms.append(arena_get_expr_data(h))
        var v_terms = l_terms^
        var v_using = strings(a_using_p, a_using_n)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.apply(v_theorem, v_type_args, v_terms, v_using)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_rfl(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rfl() -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.rfl()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_assumption(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def assumption() -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.assumption()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_rw(a_equality_p: Int, a_equality_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rw(equality: String) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_equality = text(a_equality_p, a_equality_n)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.rw(v_equality)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_change(a_target: UInt64, a_unfold_p: Int, a_unfold_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def change(target: ExprData, unfold: List[String] = List()) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_target = arena_get_expr_data(a_target)
        var v_unfold = strings(a_unfold_p, a_unfold_n)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.change(v_target, v_unfold)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_unfold(a_definition_p: Int, a_definition_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def unfold(definition: String) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_definition = text(a_definition_p, a_definition_n)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.unfold(v_definition)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_sorry(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def sorry() -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.sorry()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_skip(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def skip() -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = TacticData.skip()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_then(self_h: UInt64, a_next: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def then(self, next: Self) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_next = arena_get_tactic_data(a_next)
        var recv = arena_get_tactic_data(self_h)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = recv.then(v_next)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_or_else(self_h: UInt64, a_alternative: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def or_else(self, alternative: Self) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_alternative = arena_get_tactic_data(a_alternative)
        var recv = arena_get_tactic_data(self_h)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = recv.or_else(v_alternative)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_repeat(self_h: UInt64, a_max_steps: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def repeat(self, max_steps: Int = Int(64)) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var v_max_steps = a_max_steps
        var recv = arena_get_tactic_data(self_h)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = recv.repeat(v_max_steps)
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_all_goals(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def all_goals(self) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var recv = arena_get_tactic_data(self_h)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = recv.all_goals()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_data_require_closed(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def require_closed(self) -> Self`."""
    var a_res_tactic_data = 0
    var status = OK
    try:
        fail_context()
        var recv = arena_get_tactic_data(self_h)
        arena_reserve_tactic_data(1)
        a_res_tactic_data += 1
        var r = recv.require_closed()
        var h0 = arena_put_tactic_data(r^, True)
        a_res_tactic_data -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_tactic_data(a_res_tactic_data)
    return status


@export
def jd_tactic_report_goals(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def goals(self) -> List[List[String]]`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_tactic_report(self_h)
        var r = recv.goals()
        give_string_lists(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_tactic_report_work_spent(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def work_spent(self) -> UInt64`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_tactic_report(self_h)
        var r = recv.work_spent()
        store(out_r0, r)
    except f:
        status = report(f, err)
    return status


@export
def jd_tactic_report_status(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def status(self) -> String`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_tactic_report(self_h)
        var r = recv.status()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_tactic_report_changed(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def changed(self) -> Bool`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_tactic_report(self_h)
        var r = recv.changed()
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err)
    return status
