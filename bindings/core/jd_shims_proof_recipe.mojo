"""Generated shims from `proof_recipe` on; part 11 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_proof_recipe_conjoin(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def conjoin(self, other: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof_recipe.ptr(self_h)
        var v_other = p[].t_proof_recipe.ptr(a_other)[].copy()
        p[].t_proof_recipe.reserve(1)
        var r = recv[].conjoin(v_other)
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_proof_recipe_left(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def left(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof_recipe.ptr(self_h)
        p[].t_proof_recipe.reserve(1)
        var r = recv[].left()
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_proof_recipe_right(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def right(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof_recipe.ptr(self_h)
        p[].t_proof_recipe.reserve(1)
        var r = recv[].right()
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_proof_recipe_apply(s: UInt64, self_h: UInt64, a_premise: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(self, premise: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof_recipe.ptr(self_h)
        var v_premise = p[].t_proof_recipe.ptr(a_premise)[].copy()
        p[].t_proof_recipe.reserve(1)
        var r = recv[].apply(v_premise)
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_proof_recipe_symm(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def symm(self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof_recipe.ptr(self_h)
        p[].t_proof_recipe.reserve(1)
        var r = recv[].symm()
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_proof_recipe_trans(s: UInt64, self_h: UInt64, a_other: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def trans(self, other: Self) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof_recipe = p[].t_proof_recipe.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof_recipe.ptr(self_h)
        var v_other = p[].t_proof_recipe.ptr(a_other)[].copy()
        p[].t_proof_recipe.reserve(1)
        var r = recv[].trans(v_other)
        store(out_r0, p[].put_proof_recipe(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof_recipe.reserved = res_proof_recipe
    leave(s)
    return status


@export
def jd_refinement_getitem(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def __getitem__(self, name: String) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_refinement.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        p[].t_proof.reserve(1)
        var r = recv[].__getitem__(v_name)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_refinement_names(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def names(self) -> List[String]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_refinement.ptr(self_h)
        var r = recv[].names()
        give_strings(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_retained_expressions(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def expressions(self) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_retained.ptr(self_h)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].expressions()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_expr(x.copy()))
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
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_retained_types(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def types(self) -> List[TypeExpr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_retained.ptr(self_h)
        p[].t_type_expr.reserve(LIST_RESERVE)
        var r = recv[].types()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_type_expr(x.copy()))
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
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_retained_facts(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def facts(self) -> List[Fact]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_retained.ptr(self_h)
        p[].t_fact.reserve(LIST_RESERVE)
        var r = recv[].facts()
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
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_retained_steps(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def steps(self) -> List[Step]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_retained.ptr(self_h)
        p[].t_step.reserve(LIST_RESERVE)
        var r = recv[].steps()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_step(x.copy()))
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
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_retained_declarations(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def declarations(self) -> List[Declaration]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_declaration = p[].t_declaration.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_retained.ptr(self_h)
        p[].t_declaration.reserve(LIST_RESERVE)
        var r = recv[].declarations()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_declaration(x.copy()))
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
    p[].t_declaration.reserved = res_declaration
    leave(s)
    return status


@export
def jd_retained_definitions(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def definitions(self) -> List[Definition]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_definition = p[].t_definition.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_retained.ptr(self_h)
        p[].t_definition.reserve(LIST_RESERVE)
        var r = recv[].definitions()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_definition(x.copy()))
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
    p[].t_definition.reserved = res_definition
    leave(s)
    return status


@export
def jd_retained_subsets(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def subsets(self) -> List[Subset]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_subset = p[].t_subset.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_retained.ptr(self_h)
        p[].t_subset.reserve(LIST_RESERVE)
        var r = recv[].subsets()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_subset(x.copy()))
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
    p[].t_subset.reserved = res_subset
    leave(s)
    return status
