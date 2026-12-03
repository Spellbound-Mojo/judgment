"""Generated shims from `stop_signal` on; part 25 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_stop_signal_new(out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __init__(out self)`."""
    var a_res_stop_signal = 0
    var status = OK
    try:
        fail_context()
        arena_reserve_stop_signal(1)
        a_res_stop_signal += 1
        var r = StopSignal()
        var h0 = arena_put_stop_signal(r^, True)
        a_res_stop_signal -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    arena_unreserve_stop_signal(a_res_stop_signal)
    return status


@export
def jd_stop_signal_request(self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def request(self)`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_stop_signal(self_h)
        recv.request()
    except f:
        status = report(f, err)
    return status


@export
def jd_stop_signal_requested(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def requested(self) -> Bool`."""
    var status = OK
    try:
        fail_context()
        var recv = arena_get_stop_signal(self_h)
        var r = recv.requested()
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err)
    return status


@export
def jd_literal_impl_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(LiteralImpl)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_LiteralImpl(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_literal_op_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(LiteralOp)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_LiteralOp(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_literal_law_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(LiteralLaw)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_LiteralLaw(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_literal_value_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(LiteralValue)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_LiteralValue(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_poly_term_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(PolyTerm)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_PolyTerm(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_poly_value_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(PolyValue)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_PolyValue(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)
