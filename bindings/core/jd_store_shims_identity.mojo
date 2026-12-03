"""Generated shims from `identity` on; part 5 of 5 of the store variant; see `libjudgment_store.mojo`. Do not edit."""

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
def jd_identity_from_hex(a_text_p: Int, a_text_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def from_hex(text: String) -> Self`."""
    var pa = 0  # no session: the values hold no handles
    var status = OK
    try:
        fail_context()
        var v_text = text(a_text_p, a_text_n)
        var r: Identity
        try:
            r = Identity.from_hex(v_text)
        except e:
            raise store_fail(e)
        var w0 = Writer()
        enc_Identity(w0, r, pa)
        w0.give(out_r0_p, out_r0_n)
    except f:
        status = report(f, err)
    return status


@export
def jd_identity_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(Identity)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_Identity(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_reference_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(Reference)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_Reference(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_theorem_info_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(TheoremInfo)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_TheoremInfo(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)


@export
def jd_library_recheck_write(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:
    """`String(LibraryRecheck)` of a value in the value encoding: its `write_to` text."""
    try:
        fail_context()
        var r = Reader(v_p, v_n)
        var v = dec_LibraryRecheck(r, 0)
        r.done()
        give_bytes(String(v), out_p, out_n)
        return OK
    except f:
        return report(f, err)
