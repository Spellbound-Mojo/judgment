"""Generated shims from `scalar_model` on; part 21 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_build_analysis(a_model: UInt64, a_roots_p: Int, a_roots_n: Int, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def build_analysis(model: ModelTheory, roots: Dict[String, String], mut budget: Budget) -> Snapshot`."""
    var pa = 0  # no session: the values hold no handles
    var c_model = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var o_model = obj_claim_model_theory(a_model)
        c_model = True
        var r_roots = Reader(a_roots_p, a_roots_n)
        var v_roots = dec_Dict_String_String(r_roots, pa)
        r_roots.done()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        arena_reserve_snapshot(1)
        a_res_snapshot += 1
        var r = build_analysis(o_model[], v_roots, v_budget)
        var h0 = arena_put_snapshot(r^, True)
        a_res_snapshot -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    if c_model:
        obj_release_model_theory(a_model)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_build_bridges(a_model: UInt64, a_roots_p: Int, a_roots_n: Int, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def build_bridges(model: ModelTheory, roots: Dict[String, String], mut budget: Budget) -> Snapshot`."""
    var pa = 0  # no session: the values hold no handles
    var c_model = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var o_model = obj_claim_model_theory(a_model)
        c_model = True
        var r_roots = Reader(a_roots_p, a_roots_n)
        var v_roots = dec_Dict_String_String(r_roots, pa)
        r_roots.done()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        arena_reserve_snapshot(1)
        a_res_snapshot += 1
        var r = build_bridges(o_model[], v_roots, v_budget)
        var h0 = arena_put_snapshot(r^, True)
        a_res_snapshot -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    if c_model:
        obj_release_model_theory(a_model)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_build_classes(a_model: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def build_classes(model: ModelTheory, mut budget: Budget) -> Snapshot`."""
    var c_model = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var o_model = obj_claim_model_theory(a_model)
        c_model = True
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        arena_reserve_snapshot(1)
        a_res_snapshot += 1
        var r = build_classes(o_model[], v_budget)
        var h0 = arena_put_snapshot(r^, True)
        a_res_snapshot -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    if c_model:
        obj_release_model_theory(a_model)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_build_classical(a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def build_classical(mut budget: Budget) -> Snapshot`."""
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        arena_reserve_snapshot(1)
        a_res_snapshot += 1
        var r = build_classical(v_budget)
        var h0 = arena_put_snapshot(r^, True)
        a_res_snapshot -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_build_model(a_base: UInt64, a_natives: UInt64, a_roots_p: Int, a_roots_n: Int, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def build_model(base: Snapshot, natives: NativeNames, roots: Dict[String, String], mut budget: Budget) -> ModelTheory`."""
    var pa = 0  # no session: the values hold no handles
    var o_res_model_theory = 0
    var c_natives = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var o_natives = obj_claim_native_names(a_natives)
        c_natives = True
        var v_base = arena_get_snapshot(a_base)
        var r_roots = Reader(a_roots_p, a_roots_n)
        var v_roots = dec_Dict_String_String(r_roots, pa)
        r_roots.done()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        obj_reserve_model_theory(1)
        o_res_model_theory += 1
        var r = build_model(v_base, o_natives[], v_roots, v_budget)
        store(out_r0, obj_put_model_theory(r^, True))
    except f:
        status = report(f, err)
    if c_natives:
        obj_release_native_names(a_natives)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    obj_unreserve_model_theory(o_res_model_theory)
    return status
