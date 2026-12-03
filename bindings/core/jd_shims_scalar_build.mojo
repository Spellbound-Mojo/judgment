"""Generated shims from `scalar_build` on; part 22 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_build_library(a_profile: UInt64, a_budget: Int, a_poly: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def build_library(profile: ScalarProfile, mut budget: Budget, poly: Optional[PolyTheory] = None) -> ScalarLibrary`."""
    var o_res_scalar_library = 0
    var c_profile = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var v_poly = Optional[PolyTheory](None)
    var o_poly = 0
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        if a_poly != 0:
            o_poly = Int(obj_claim_poly_theory(a_poly))
            v_poly = Optional(Pointer[PolyTheory, MutAnyOrigin](unsafe_from_address=o_poly).unsafe_take_pointee())
        obj_reserve_scalar_library(1)
        o_res_scalar_library += 1
        var r = build_library(o_profile[], v_budget, v_poly)
        store(out_r0, obj_put_scalar_library(r^, True))
    except f:
        status = report(f, err)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if o_poly != 0:
        Pointer[PolyTheory, MutAnyOrigin](unsafe_from_address=o_poly).unsafe_write(v_poly.take())
        obj_release_poly_theory(a_poly)
    obj_unreserve_scalar_library(o_res_scalar_library)
    return status


@export
def jd_build_scalar(a_budget: Int, a_upto_p: Int, a_upto_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def build_scalar(mut budget: Budget, upto: ProfileLevel = ProfileLevel.ALL) -> ScalarProfile`."""
    var pa = 0  # no session: the values hold no handles
    var o_res_scalar_profile = 0
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var r_upto = Reader(a_upto_p, a_upto_n)
        var v_upto = dec_ProfileLevel(r_upto, pa)
        r_upto.done()
        obj_reserve_scalar_profile(1)
        o_res_scalar_profile += 1
        var r = build_scalar(v_budget, v_upto)
        store(out_r0, obj_put_scalar_profile(r^, True))
    except f:
        status = report(f, err)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    obj_unreserve_scalar_profile(o_res_scalar_profile)
    return status


@export
def jd_build_scalar_poly(a_profile: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def build_scalar_poly(profile: ScalarProfile, mut budget: Budget) -> PolyTheory`."""
    var o_res_poly_theory = 0
    var c_profile = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        obj_reserve_poly_theory(1)
        o_res_poly_theory += 1
        var r = build_scalar_poly(o_profile[], v_budget)
        store(out_r0, obj_put_poly_theory(r^, True))
    except f:
        status = report(f, err)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    obj_unreserve_poly_theory(o_res_poly_theory)
    return status


@export
def jd_scalar_session(a_profile: UInt64, a_symbols_p: Int, a_symbols_n: Int, a_work: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def session(profile: ScalarProfile, symbols: List[String] = List(), work: UInt64 = UInt64(100000000)) -> Session`."""
    var c_profile = False
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        var v_symbols = strings(a_symbols_p, a_symbols_n)
        var v_work = a_work
        var r = session(o_profile[], v_symbols, v_work)
        store(out_r0, new_session(r^))
    except f:
        status = report(f, err)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    return status
