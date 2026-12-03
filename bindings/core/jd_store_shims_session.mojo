"""Generated shims from `session` on; part 1 of 5 of the store variant; see `libjudgment_store.mojo`. Do not edit."""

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
def jd_session_import_theorems(s: UInt64, a_source: UInt64, a_names_p: Int, a_names_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def import_theorems[S: TheoremSource](self, source: S, names: List[String]) -> List[Fact]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_source = False
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var o_source = obj_claim_library(a_source)
        c_source = True
        var v_names = strings(a_names_p, a_names_n)
        p[].t_fact.reserve(LIST_RESERVE)
        var r = p[].session.import_theorems[Library](o_source[], v_names)
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_fact(x.copy()))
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
    if c_source:
        obj_release_library(a_source)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_import_theorems_article(s: UInt64, a_source: UInt64, a_names_p: Int, a_names_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def import_theorems[S: TheoremSource](self, source: S, names: List[String]) -> List[Fact]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_source = False
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var o_source = obj_claim_article(a_source)
        c_source = True
        var v_names = strings(a_names_p, a_names_n)
        p[].t_fact.reserve(LIST_RESERVE)
        var r = p[].session.import_theorems[Article](o_source[], v_names)
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_fact(x.copy()))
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
    if c_source:
        obj_release_article(a_source)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_import_theorem(s: UInt64, a_source: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def import_theorem[S: TheoremSource](self, source: S, name: String) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_source = False
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var o_source = obj_claim_library(a_source)
        c_source = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = p[].session.import_theorem[Library](o_source[], v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    if c_source:
        obj_release_library(a_source)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_import_theorem_article(s: UInt64, a_source: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def import_theorem[S: TheoremSource](self, source: S, name: String) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var c_source = False
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var o_source = obj_claim_article(a_source)
        c_source = True
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = p[].session.import_theorem[Article](o_source[], v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    if c_source:
        obj_release_article(a_source)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_library_open(a_path_p: Int, a_path_n: Int, a_version_p: Int, a_version_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def open(path: String, version: Optional[Identity] = None) -> Self`."""
    var pa = 0  # no session: the values hold no handles
    var o_res_library = 0
    var status = OK
    try:
        fail_context()
        var v_path = text(a_path_p, a_path_n)
        var r_version = Reader(a_version_p, a_version_n)
        var v_version = dec_Optional_Identity(r_version, pa)
        r_version.done()
        obj_reserve_library(1)
        o_res_library += 1
        var r: Library
        try:
            r = Library.open(v_path, v_version)
        except e:
            raise store_fail(e)
        store(out_r0, obj_put_library(r^, True))
    except f:
        status = report(f, err)
    obj_unreserve_library(o_res_library)
    return status


@export
def jd_library_version(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def version(self) -> Identity`."""
    var pa = 0  # no session: the values hold no handles
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        var r = recv[].version()
        var w0 = Writer()
        enc_Identity(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library(self_h)
    return status


@export
def jd_library_is_current(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def is_current(self) -> Bool`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        var r: Bool
        try:
            r = recv[].is_current()
        except e:
            raise store_fail(e)
        store(out_r0, UInt8(1) if r else UInt8(0))
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library(self_h)
    return status


@export
def jd_library_theorems(self_h: UInt64, a_under_p: Int, a_under_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def theorems(self, under: String = "") -> List[TheoremInfo]`."""
    var pa = 0  # no session: the values hold no handles
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        var v_under = text(a_under_p, a_under_n)
        var r = recv[].theorems(v_under)
        var w0 = Writer()
        enc_List_TheoremInfo(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library(self_h)
    return status


@export
def jd_library_categories(self_h: UInt64, a_under_p: Int, a_under_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def categories(self, under: String = "") -> List[String]`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        var v_under = text(a_under_p, a_under_n)
        var r = recv[].categories(v_under)
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library(self_h)
    return status


@export
def jd_library_find(self_h: UInt64, a_key_p: Int, a_key_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def find(self, key: String) -> Optional[TheoremInfo]`."""
    var pa = 0  # no session: the values hold no handles
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        var v_key = text(a_key_p, a_key_n)
        var r = recv[].find(v_key)
        var w0 = Writer()
        enc_Optional_TheoremInfo(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library(self_h)
    return status


@export
def jd_library_dependents(self_h: UInt64, a_key_p: Int, a_key_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def dependents(self, key: String) -> List[TheoremInfo]`."""
    var pa = 0  # no session: the values hold no handles
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        var v_key = text(a_key_p, a_key_n)
        var r: List[TheoremInfo]
        try:
            r = recv[].dependents(v_key)
        except e:
            raise store_fail(e)
        var w0 = Writer()
        enc_List_TheoremInfo(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library(self_h)
    return status


@export
def jd_library_snapshot(self_h: UInt64, a_budget: Int, a_workers: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def snapshot(self, mut budget: Budget, workers: Int = Int(1)) -> Snapshot`."""
    var c_self = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var v_workers = a_workers
        arena_reserve_snapshot(1)
        a_res_snapshot += 1
        var r: Snapshot
        try:
            r = recv[].snapshot(v_budget, v_workers)
        except e:
            raise store_fail(e)
        var h0 = arena_put_snapshot(r^, True)
        a_res_snapshot -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if c_self:
        obj_release_library(self_h)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_library_profile_snapshot(self_h: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def profile_snapshot(self, mut budget: Budget) -> Snapshot`."""
    var c_self = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var a_res_snapshot = 0
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        arena_reserve_snapshot(1)
        a_res_snapshot += 1
        var r: Snapshot
        try:
            r = recv[].profile_snapshot(v_budget)
        except e:
            raise store_fail(e)
        var h0 = arena_put_snapshot(r^, True)
        a_res_snapshot -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if c_self:
        obj_release_library(self_h)
    arena_unreserve_snapshot(a_res_snapshot)
    return status


@export
def jd_library_recheck(self_h: UInt64, a_budget: Int, a_workers: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def recheck(self, mut budget: Budget, workers: Int = Int(1)) -> LibraryRecheck`."""
    var pa = 0  # no session: the values hold no handles
    var c_self = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var v_workers = a_workers
        var r: LibraryRecheck
        try:
            r = recv[].recheck(v_budget, v_workers)
        except e:
            raise store_fail(e)
        var w0 = Writer()
        enc_LibraryRecheck(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if c_self:
        obj_release_library(self_h)
    return status


@export
def jd_library_change(self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def change(self) -> LibraryChange`."""
    var o_res_library_change = 0
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library(self_h)
        c_self = True
        obj_reserve_library_change(1)
        o_res_library_change += 1
        var r = recv[].change()
        store(out_r0, obj_put_library_change(r^, True))
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library(self_h)
    obj_unreserve_library_change(o_res_library_change)
    return status
