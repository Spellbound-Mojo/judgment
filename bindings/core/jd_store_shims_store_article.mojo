"""Generated shims from `store_article` on; part 3 of 5 of the store variant; see `libjudgment_store.mojo`. Do not edit."""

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
def jd_library_change_add_article(self_h: UInt64, a_path_p: Int, a_path_n: Int, a_source_p: Int, a_source_n: Int, err: Int) abi("C") -> Int32:
    """`def add_article(mut self, path: String, source: String = "")`."""
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_library_change(self_h)
        c_self = True
        var v_path = text(a_path_p, a_path_n)
        var v_source = text(a_source_p, a_source_n)
        try:
            recv[].add_article(v_path, v_source)
        except e:
            raise store_fail(e)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_library_change(self_h)
    return status


@export
def jd_article_open(a_path_p: Int, a_path_n: Int, a_profile_p: Int, a_profile_n: Int, a_source_p: Int, a_source_n: Int, a_scratch_p: Int, a_scratch_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def open(path: String, profile: String = "none", source: String = "", scratch: String = "") -> Self`."""
    var o_res_article = 0
    var status = OK
    try:
        fail_context()
        var v_path = text(a_path_p, a_path_n)
        var v_profile = text(a_profile_p, a_profile_n)
        var v_source = text(a_source_p, a_source_n)
        var v_scratch = text(a_scratch_p, a_scratch_n)
        obj_reserve_article(1)
        o_res_article += 1
        var r: Article
        try:
            r = Article.open(v_path, v_profile, v_source, v_scratch)
        except e:
            raise store_fail(e)
        store(out_r0, obj_put_article(r^, True))
    except f:
        status = report(f, err)
    obj_unreserve_article(o_res_article)
    return status


@export
def jd_article_write(a_path_p: Int, a_path_n: Int, a_exports_p: Int, a_exports_n: Int, a_budget: Int, a_library_p: Int, a_library_n: Int, a_profile_p: Int, a_profile_n: Int, a_verify: UInt8, a_scratch_p: Int, a_scratch_n: Int, err: Int) abi("C") -> Int32:
    """`def write(path: String, exports: List[TheoremExport], mut budget: Budget, library: String = "", profile: String = "none", verify: Bool = True, scratch: String = "")`."""
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var v_path = text(a_path_p, a_path_n)
        var l_exports = List[TheoremExport]()
        for h in words(a_exports_p, max(a_exports_n, 0)):
            l_exports.append(arena_get_theorem_export(h))
        var v_exports = l_exports^
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var v_library = text(a_library_p, a_library_n)
        var v_profile = text(a_profile_p, a_profile_n)
        var v_verify = a_verify != 0
        var v_scratch = text(a_scratch_p, a_scratch_n)
        try:
            Article.write(v_path, v_exports, v_budget, v_library, v_profile, v_verify, v_scratch)
        except e:
            raise store_fail(e)
    except f:
        status = report(f, err)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    return status


@export
def jd_article_theorems(self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def theorems(self) -> List[TheoremInfo]`."""
    var pa = 0  # no session: the values hold no handles
    var c_self = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_article(self_h)
        c_self = True
        var r = recv[].theorems()
        var w0 = Writer()
        enc_List_TheoremInfo(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    if c_self:
        obj_release_article(self_h)
    return status


@export
def jd_write_article(a_path_p: Int, a_path_n: Int, a_exports_p: Int, a_exports_n: Int, a_budget: Int, a_library_p: Int, a_library_n: Int, a_profile_p: Int, a_profile_n: Int, a_verify: UInt8, a_scratch_p: Int, a_scratch_n: Int, err: Int) abi("C") -> Int32:
    """`def write_article(path: String, exports: List[TheoremExport], mut budget: Budget, library: String = "", profile: String = "none", verify: Bool = True, scratch: String = "")`."""
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var v_path = text(a_path_p, a_path_n)
        var l_exports = List[TheoremExport]()
        for h in words(a_exports_p, max(a_exports_n, 0)):
            l_exports.append(arena_get_theorem_export(h))
        var v_exports = l_exports^
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var v_library = text(a_library_p, a_library_n)
        var v_profile = text(a_profile_p, a_profile_n)
        var v_verify = a_verify != 0
        var v_scratch = text(a_scratch_p, a_scratch_n)
        try:
            write_article(v_path, v_exports, v_budget, v_library, v_profile, v_verify, v_scratch)
        except e:
            raise store_fail(e)
    except f:
        status = report(f, err)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    return status
