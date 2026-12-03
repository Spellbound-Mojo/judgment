"""Generated shims from `store_publication` on; part 2 of 5 of the store variant; see `libjudgment_store.mojo`. Do not edit."""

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
from judgment_store import Article, Identity, Library, LibraryChange, LibraryRecheck, PreparedInterpretation, Reference, TheoremInfo, TypeImage, prepare_interpretation, reuse, transport_scoped_term, transport_term, transport_type, write_article, StoreError
from termbank import Budget
from jd_runtime import *
from jd_values import *
from jd_core_types import *
from jd_store_types import *


@export
def jd_library_create(a_path_p: Int, a_path_n: Int, a_profile_p: Int, a_profile_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def create(path: String, profile: String) -> Self`."""
    var o_res_library = 0
    var status = OK
    try:
        fail_context()
        var v_path = text(a_path_p, a_path_n)
        var v_profile = text(a_profile_p, a_profile_n)
        obj_reserve_library(1)
        o_res_library += 1
        var r: Library
        try:
            r = Library.create(v_path, v_profile)
        except e:
            raise store_fail(e)
        store(out_r0, obj_put_library(r^, True))
    except f:
        status = report(f, err)
    obj_unreserve_library(o_res_library)
    return status


@export
def jd_library_change_base(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def base(self) -> Identity`."""
    var pa = 0  # no session: the values hold no handles
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library_change(self_h)
        c_self = True
        var r = recv[].base()
        var w0 = Writer()
        enc_Identity(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library_change(self_h)
    return status


@export
def jd_library_change_add_snapshot(self_h: UInt64, a_snapshot: UInt64, a_source_p: Int, a_source_n: Int, a_budget: Int, err: Int) abi("C") -> Int32:
    """`def add_snapshot(mut self, snapshot: Snapshot, source: String, mut budget: Budget)`."""
    var c_self = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library_change(self_h)
        c_self = True
        var v_snapshot = arena_get_snapshot(a_snapshot)
        var v_source = text(a_source_p, a_source_n)
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        try:
            recv[].add_snapshot(v_snapshot, v_source, v_budget)
        except e:
            raise store_fail(e)
    except f:
        status = report(f, err)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if c_self:
        obj_release_library_change(self_h)
    return status


@export
def jd_library_change_add(self_h: UInt64, a_export: UInt64, err: Int) abi("C") -> Int32:
    """`def add(mut self, var export: TheoremExport)`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library_change(self_h)
        c_self = True
        var v_export = arena_get_theorem_export(a_export)
        try:
            recv[].add(v_export^)
        except e:
            raise store_fail(e)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library_change(self_h)
    return status


@export
def jd_library_change_replace(self_h: UInt64, a_name_p: Int, a_name_n: Int, a_export: UInt64, err: Int) abi("C") -> Int32:
    """`def replace(mut self, name: String, var export: TheoremExport)`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library_change(self_h)
        c_self = True
        var v_name = text(a_name_p, a_name_n)
        var v_export = arena_get_theorem_export(a_export)
        try:
            recv[].replace(v_name, v_export^)
        except e:
            raise store_fail(e)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library_change(self_h)
    return status


@export
def jd_library_change_withdraw(self_h: UInt64, a_key_p: Int, a_key_n: Int, err: Int) abi("C") -> Int32:
    """`def withdraw(mut self, key: String)`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library_change(self_h)
        c_self = True
        var v_key = text(a_key_p, a_key_n)
        try:
            recv[].withdraw(v_key)
        except e:
            raise store_fail(e)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library_change(self_h)
    return status


@export
def jd_library_change_publish(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def publish(mut self) -> Identity`."""
    var pa = 0  # no session: the values hold no handles
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library_change(self_h)
        c_self = True
        var r: Identity
        try:
            r = recv[].publish()
        except e:
            raise store_fail(e)
        var w0 = Writer()
        enc_Identity(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library_change(self_h)
    return status


@export
def jd_library_change_rebase(self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def rebase(mut self)`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library_change(self_h)
        c_self = True
        try:
            recv[].rebase()
        except e:
            raise store_fail(e)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library_change(self_h)
    return status
