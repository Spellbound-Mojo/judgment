"""Generated shims from `scalar_numeric` on; part 24 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_decide(s: UInt64, a_profile: UInt64, a_atom_p: Int, a_atom_n: Int, a_at_p: Int, a_at_n: Int, a_precision: Int, a_max_precision: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def decide(session: Session, profile: ScalarProfile, atom: ScalarAtom, at: ExactPoint, precision: Int = Int(64), max_precision: Int = Int(512)) -> GuardDecision`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var c_profile = False
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        var r_atom = Reader(a_atom_p, a_atom_n)
        var v_atom = dec_ScalarAtom(r_atom, pa)
        r_atom.done()
        var r_at = Reader(a_at_p, a_at_n)
        var v_at = dec_ExactPoint(r_at, pa)
        r_at.done()
        var v_precision = a_precision
        var v_max_precision = a_max_precision
        var r = decide(p[].session, o_profile[], v_atom, v_at, v_precision, v_max_precision)
        var w0 = Writer()
        enc_GuardDecision(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    leave(s)
    return status


@export
def jd_evaluate(s: UInt64, a_profile: UInt64, a_term: UInt64, a_at_p: Int, a_at_n: Int, a_precision: Int, a_max_precision: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def evaluate(session: Session, profile: ScalarProfile, term: Expr, at: ExactPoint, precision: Int = Int(64), max_precision: Int = Int(512)) -> NumericValue`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var c_profile = False
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        var v_term = p[].t_expr.ptr(a_term)[].copy()
        var r_at = Reader(a_at_p, a_at_n)
        var v_at = dec_ExactPoint(r_at, pa)
        r_at.done()
        var v_precision = a_precision
        var v_max_precision = a_max_precision
        var r = evaluate(p[].session, o_profile[], v_term, v_at, v_precision, v_max_precision)
        var w0 = Writer()
        enc_NumericValue(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    leave(s)
    return status


@export
def jd_refute(s: UInt64, a_profile: UInt64, a_lhs: UInt64, a_rhs: UInt64, a_guard: UInt64, a_variables_p: Int, a_variables_n: Int, a_config_p: Int, a_config_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def refute(session: Session, profile: ScalarProfile, lhs: Expr, rhs: Expr, guard: Expr, variables: List[Expr], config: FilterConfig = FilterConfig(UInt64(6070695), Int(256), List(Rational(1), Rational(4), Rational(16), __list_literal__=NoneType(None)), Int(80), Int(320), SIMD(0.10000000000000001), Int(0))) -> FilterVerdict`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var pa = b
    var c_profile = False
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var o_profile = obj_claim_shared_scalar_profile(a_profile)
        c_profile = True
        var v_lhs = p[].t_expr.ptr(a_lhs)[].copy()
        var v_rhs = p[].t_expr.ptr(a_rhs)[].copy()
        var v_guard = p[].t_expr.ptr(a_guard)[].copy()
        var l_variables = List[Expr]()
        for h in words(a_variables_p, max(a_variables_n, 0)):
            l_variables.append(p[].t_expr.ptr(h)[].copy())
        var v_variables = l_variables^
        var r_config = Reader(a_config_p, a_config_n)
        var v_config = dec_FilterConfig(r_config, pa)
        r_config.done()
        p[].t_expr.reserve(LIST_RESERVE)
        var r = refute(p[].session, o_profile[], v_lhs, v_rhs, v_guard, v_variables, v_config)
        var w0 = Writer()
        try:
            enc_FilterVerdict(w0, r, pa)
        except f:
            rollback_writer(w0, pa)
            raise f^
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    if c_profile:
        obj_release_shared_scalar_profile(a_profile)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status
