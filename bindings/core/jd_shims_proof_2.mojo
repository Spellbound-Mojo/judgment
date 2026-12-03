"""Generated shims from `proof_2` on; part 10 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_proof_have(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def have(mut self, name: String, proposition: Expr) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_proof.reserve(1)
        var r = recv[].have(v_name, v_proposition)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_rewrite(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_at: UInt64, a_to: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rewrite(mut self, name: String, at: Focus, to: Expr) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_at = p[].t_focus.ptr(a_at)[].copy()
        var v_to = p[].t_expr.ptr(a_to)[].copy()
        p[].t_proof.reserve(1)
        var r = recv[].rewrite(v_name, v_at, v_to)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_define(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def define(mut self, name: String, body: Expr) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].define(v_name, v_body)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_proof_defining_eq(s: UInt64, self_h: UInt64, a_symbol: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def defining_eq(self, symbol: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_symbol = p[].t_expr.ptr(a_symbol)[].copy()
        p[].t_step.reserve(1)
        var r = recv[].defining_eq(v_symbol)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_cases_step_string_string(s: UInt64, self_h: UInt64, a_disjunction: UInt64, a_left_name_p: Int, a_left_name_n: Int, a_right_name_p: Int, a_right_name_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def cases(mut self, disjunction: Step, left_name: String = "left", right_name: String = "right") -> List[Self]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_disjunction = p[].t_step.ptr(a_disjunction)[].copy()
        var v_left_name = text(a_left_name_p, a_left_name_n)
        var v_right_name = text(a_right_name_p, a_right_name_n)
        p[].t_proof.reserve(LIST_RESERVE)
        var r = recv[].cases(v_disjunction, v_left_name, v_right_name)
        var w0 = List[UInt64]()
        r.reverse()
        try:
            while len(r):
                w0.append(p[].put_proof(r.pop()))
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
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_cases_fact_string_string(s: UInt64, self_h: UInt64, a_disjunction: UInt64, a_left_name_p: Int, a_left_name_n: Int, a_right_name_p: Int, a_right_name_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def cases(mut self, disjunction: Fact, left_name: String = "left", right_name: String = "right") -> List[Self]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_disjunction = p[].t_fact.ptr(a_disjunction)[].copy()
        var v_left_name = text(a_left_name_p, a_left_name_n)
        var v_right_name = text(a_right_name_p, a_right_name_n)
        p[].t_proof.reserve(LIST_RESERVE)
        var r = recv[].cases(v_disjunction, v_left_name, v_right_name)
        var w0 = List[UInt64]()
        r.reverse()
        try:
            while len(r):
                w0.append(p[].put_proof(r.pop()))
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
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_obtain_step_string_string_bool(s: UInt64, self_h: UInt64, a_existence: UInt64, a_name_p: Int, a_name_n: Int, a_property_p: Int, a_property_n: Int, a_fresh: UInt8, out_r0: Int, out_r1: Int, err: Int) abi("C") -> Int32:
    """`def obtain(mut self, existence: Step, var name: String = "w", var property: String = "", fresh: Bool = False) -> Tuple[Expr, Step]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_existence = p[].t_step.ptr(a_existence)[].copy()
        var v_name = text(a_name_p, a_name_n)
        var v_property = text(a_property_p, a_property_n)
        var v_fresh = a_fresh != 0
        p[].t_expr.reserve(1)
        p[].t_step.reserve(1)
        var r = recv[].obtain(v_existence, v_name^, v_property^, v_fresh)
        var _th = List[UInt64]()
        try:
            var r_0 = r[0].copy()
            _th.append(p[].put_expr(r_0^))
            var r_1 = r[1].copy()
            _th.append(p[].put_step(r_1^))
        except f:
            for h in _th:
                try:
                    p[].release(h)
                except:
                    pass
            raise f^
        store(out_r0, _th[0])
        store(out_r1, _th[1])
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_obtain_fact_string_string_bool(s: UInt64, self_h: UInt64, a_existence: UInt64, a_name_p: Int, a_name_n: Int, a_property_p: Int, a_property_n: Int, a_fresh: UInt8, out_r0: Int, out_r1: Int, err: Int) abi("C") -> Int32:
    """`def obtain(mut self, existence: Fact, var name: String = "w", var property: String = "", fresh: Bool = False) -> Tuple[Expr, Step]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_existence = p[].t_fact.ptr(a_existence)[].copy()
        var v_name = text(a_name_p, a_name_n)
        var v_property = text(a_property_p, a_property_n)
        var v_fresh = a_fresh != 0
        p[].t_expr.reserve(1)
        p[].t_step.reserve(1)
        var r = recv[].obtain(v_existence, v_name^, v_property^, v_fresh)
        var _th = List[UInt64]()
        try:
            var r_0 = r[0].copy()
            _th.append(p[].put_expr(r_0^))
            var r_1 = r[1].copy()
            _th.append(p[].put_step(r_1^))
        except f:
            for h in _th:
                try:
                    p[].release(h)
                except:
                    pass
            raise f^
        store(out_r0, _th[0])
        store(out_r1, _th[1])
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_use_step_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_theorem: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def use(self, theorem: Step, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_theorem = p[].t_step.ptr(a_theorem)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var l_terms = List[Expr]()
        for h in words(a_terms_p, max(a_terms_n, 0)):
            l_terms.append(p[].t_expr.ptr(h)[].copy())
        var v_terms = l_terms^
        var l_using = List[Step]()
        for h in words(a_using_p, max(a_using_n, 0)):
            l_using.append(p[].t_step.ptr(h)[].copy())
        var v_using = l_using^
        p[].t_step.reserve(1)
        var r = recv[].use(v_theorem, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_use_fact_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_theorem: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def use(self, theorem: Fact, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_theorem = p[].t_fact.ptr(a_theorem)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var l_terms = List[Expr]()
        for h in words(a_terms_p, max(a_terms_n, 0)):
            l_terms.append(p[].t_expr.ptr(h)[].copy())
        var v_terms = l_terms^
        var l_using = List[Step]()
        for h in words(a_using_p, max(a_using_n, 0)):
            l_using.append(p[].t_step.ptr(h)[].copy())
        var v_using = l_using^
        p[].t_step.reserve(1)
        var r = recv[].use(v_theorem, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_suggest(s: UInt64, self_h: UInt64, a_prefix_p: Int, a_prefix_n: Int, a_limit: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def suggest(self, prefix: String = "", limit: Int = Int(20)) -> List[Suggestion]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_suggestion = p[].t_suggestion.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_prefix = text(a_prefix_p, a_prefix_n)
        var v_limit = a_limit
        p[].t_suggestion.reserve(LIST_RESERVE)
        var r = recv[].suggest(v_prefix, v_limit)
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_suggestion(x.copy()))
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
    p[].t_suggestion.reserved = res_suggestion
    leave(s)
    return status


@export
def jd_proof_apply_suggestion(s: UInt64, self_h: UInt64, a_suggestion: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def apply(mut self, suggestion: Suggestion) -> List[Self]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_suggestion = p[].t_suggestion.ptr(a_suggestion)[].copy()
        p[].t_proof.reserve(LIST_RESERVE)
        var r = recv[].apply(v_suggestion)
        var w0 = List[UInt64]()
        r.reverse()
        try:
            while len(r):
                w0.append(p[].put_proof(r.pop()))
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
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_apply_fact_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_theorem: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def apply(mut self, theorem: Fact, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> List[Self]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_theorem = p[].t_fact.ptr(a_theorem)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var l_terms = List[Expr]()
        for h in words(a_terms_p, max(a_terms_n, 0)):
            l_terms.append(p[].t_expr.ptr(h)[].copy())
        var v_terms = l_terms^
        var l_using = List[Step]()
        for h in words(a_using_p, max(a_using_n, 0)):
            l_using.append(p[].t_step.ptr(h)[].copy())
        var v_using = l_using^
        p[].t_proof.reserve(LIST_RESERVE)
        var r = recv[].apply(v_theorem, v_type_args, v_terms, v_using)
        var w0 = List[UInt64]()
        r.reverse()
        try:
            while len(r):
                w0.append(p[].put_proof(r.pop()))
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
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_apply_step_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_theorem: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def apply(mut self, theorem: Step, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> List[Self]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_theorem = p[].t_step.ptr(a_theorem)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        var l_terms = List[Expr]()
        for h in words(a_terms_p, max(a_terms_n, 0)):
            l_terms.append(p[].t_expr.ptr(h)[].copy())
        var v_terms = l_terms^
        var l_using = List[Step]()
        for h in words(a_using_p, max(a_using_n, 0)):
            l_using.append(p[].t_step.ptr(h)[].copy())
        var v_using = l_using^
        p[].t_proof.reserve(LIST_RESERVE)
        var r = recv[].apply(v_theorem, v_type_args, v_terms, v_using)
        var w0 = List[UInt64]()
        r.reverse()
        try:
            while len(r):
                w0.append(p[].put_proof(r.pop()))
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
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_tactics(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def tactics(self) -> Tactics`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactics = p[].t_tactics.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_tactics.reserve(1)
        var r = recv[].tactics()
        store(out_r0, p[].put_tactics(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactics.reserved = res_tactics
    leave(s)
    return status


@export
def jd_proof_by_tactic(s: UInt64, self_h: UInt64, a_tactic: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def by(mut self, tactic: Tactic) -> TacticReport`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_tactic_report = 0
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_tactic = p[].t_tactic.ptr(a_tactic)[].copy()
        arena_reserve_tactic_report(1)
        a_res_tactic_report += 1
        var r = recv[].by(v_tactic)
        var h0 = arena_put_tactic_report(r^, True)
        a_res_tactic_report -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err, s)
    arena_unreserve_tactic_report(a_res_tactic_report)
    leave(s)
    return status


@export
def jd_proof_by_tactic_uint64(s: UInt64, self_h: UInt64, a_tactic: UInt64, a_work: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def by(mut self, tactic: Tactic, work: UInt64) -> TacticReport`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_tactic_report = 0
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_tactic = p[].t_tactic.ptr(a_tactic)[].copy()
        var v_work = a_work
        arena_reserve_tactic_report(1)
        a_res_tactic_report += 1
        var r = recv[].by(v_tactic, v_work)
        var h0 = arena_put_tactic_report(r^, True)
        a_res_tactic_report -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err, s)
    arena_unreserve_tactic_report(a_res_tactic_report)
    leave(s)
    return status


@export
def jd_proof_by_candidate(s: UInt64, self_h: UInt64, a_candidate: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def by(mut self, candidate: Candidate) -> TacticReport`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_tactic_report = 0
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_candidate = arena_get_candidate(a_candidate)
        arena_reserve_tactic_report(1)
        a_res_tactic_report += 1
        var r = recv[].by(v_candidate)
        var h0 = arena_put_tactic_report(r^, True)
        a_res_tactic_report -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err, s)
    arena_unreserve_tactic_report(a_res_tactic_report)
    leave(s)
    return status


@export
def jd_proof_trial(s: UInt64, self_h: UInt64, a_tactic: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def trial(mut self, tactic: Tactic) -> TacticReport`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var a_res_tactic_report = 0
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_tactic = p[].t_tactic.ptr(a_tactic)[].copy()
        arena_reserve_tactic_report(1)
        a_res_tactic_report += 1
        var r = recv[].trial(v_tactic)
        var h0 = arena_put_tactic_report(r^, True)
        a_res_tactic_report -= 1
        store(out_r0, h0)
    except f:
        status = report(f, err, s)
    arena_unreserve_tactic_report(a_res_tactic_report)
    leave(s)
    return status


@export
def jd_proof_compile(s: UInt64, self_h: UInt64, a_data: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def compile(self, data: TacticData) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_data = arena_get_tactic_data(a_data)
        p[].t_tactic.reserve(1)
        var r = recv[].compile(v_data)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_proof_resolve(s: UInt64, self_h: UInt64, a_data: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def resolve(self, data: ExprData) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_data = arena_get_expr_data(a_data)
        p[].t_expr.reserve(1)
        var r = recv[].resolve(v_data)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_proof_fork(s: UInt64, self_h: UInt64, a_work: UInt64, a_stop: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fork(self, work: UInt64, stop: Optional[StopSignal] = None) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_work = a_work
        var v_stop = Optional[StopSignal](None)
        if a_stop != 0:
            v_stop = Optional(arena_get_stop_signal(a_stop))
        p[].t_proof.reserve(1)
        var r = recv[].fork(v_work, v_stop)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_fork_cost(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fork_cost(self) -> UInt64`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var r = recv[].fork_cost()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_work_remaining(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def work_remaining(self) -> UInt64`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var r = recv[].work_remaining()
        store(out_r0, r)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_spend(s: UInt64, self_h: UInt64, a_amount: UInt64, err: Int) abi("C") -> Int32:
    """`def spend(self, amount: UInt64)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_amount = a_amount
        recv[].spend(v_amount)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_checkpoint(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def checkpoint(self) -> Checkpoint`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_checkpoint = p[].t_checkpoint.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_checkpoint.reserve(1)
        var r = recv[].checkpoint()
        store(out_r0, p[].put_checkpoint(r^))
    except f:
        status = report(f, err, s)
    p[].t_checkpoint.reserved = res_checkpoint
    leave(s)
    return status


@export
def jd_proof_restore(s: UInt64, self_h: UInt64, a_checkpoint: UInt64, err: Int) abi("C") -> Int32:
    """`def restore(mut self, checkpoint: Checkpoint)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_checkpoint = p[].t_checkpoint.ptr(a_checkpoint)[].copy()
        recv[].restore(v_checkpoint)
    except f:
        status = report(f, err, s)
    leave(s)
    return status
