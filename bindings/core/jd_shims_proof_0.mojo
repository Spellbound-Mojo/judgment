"""Generated shims from `proof_0` on; part 8 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_proof_type_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_sort_p: Int, a_sort_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_var(mut self, name: String, sort: List[Class] = List()) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var l_sort = List[Class]()
        for h in words(a_sort_p, max(a_sort_n, 0)):
            l_sort.append(p[].t_class.ptr(h)[].copy())
        var v_sort = l_sort^
        p[].t_type_expr.reserve(1)
        var r = recv[].type_var(v_name, v_sort)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_proof_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def var(mut self, name: String, kind: TypeExpr) -> Expr`."""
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
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].var(v_name, v_kind)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_proof_bound_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_kind: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def bound_var(self, name: String, kind: TypeExpr) -> Expr`."""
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
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        p[].t_expr.reserve(1)
        var r = recv[].bound_var(v_name, v_kind)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_proof_vars(s: UInt64, self_h: UInt64, a_names_p: Int, a_names_n: Int, a_kind: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def vars(mut self, names: String, kind: TypeExpr) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_names = text(a_names_p, a_names_n)
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].vars(v_names, v_kind)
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
def jd_proof_prop(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prop(mut self, name: String) -> Expr`."""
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
        p[].t_expr.reserve(1)
        var r = recv[].prop(v_name)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_proof_props(s: UInt64, self_h: UInt64, a_names_p: Int, a_names_n: Int, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def props(mut self, names: String) -> List[Expr]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_names = text(a_names_p, a_names_n)
        p[].t_expr.reserve(LIST_RESERVE)
        var r = recv[].props(v_names)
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
def jd_proof_format_fact_step(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format_fact(self, fact: Step) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_fact = p[].t_step.ptr(a_fact)[].copy()
        var r = recv[].format_fact(v_fact)
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_format_fact_fact(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format_fact(self, fact: Fact) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_fact = p[].t_fact.ptr(a_fact)[].copy()
        var r = recv[].format_fact(v_fact)
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_given(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def given(mut self, name: String, proposition: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_step.reserve(1)
        var r = recv[].given(v_name, v_proposition)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_goal(s: UInt64, self_h: UInt64, a_target: UInt64, err: Int) abi("C") -> Int32:
    """`def goal(mut self, target: Expr)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_target = p[].t_expr.ptr(a_target)[].copy()
        recv[].goal(v_target)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_target(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def target(self) -> Expr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_expr = p[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_expr.reserve(1)
        var r = recv[].target()
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_proof_obligations(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def obligations(self) -> List[Goal]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_goal = p[].t_goal.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_goal.reserve(LIST_RESERVE)
        var r = recv[].obligations()
        var w0 = List[UInt64]()
        try:
            for x in r:
                w0.append(p[].put_goal(x.copy()))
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
    p[].t_goal.reserved = res_goal
    leave(s)
    return status


@export
def jd_proof_current_goal(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def current_goal(self) -> Goal`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_goal = p[].t_goal.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_goal.reserve(1)
        var r = recv[].current_goal()
        store(out_r0, p[].put_goal(r^))
    except f:
        status = report(f, err, s)
    p[].t_goal.reserved = res_goal
    leave(s)
    return status


@export
def jd_proof_select_string(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def select(self, name: String) -> Self`."""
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
        p[].t_proof.reserve(1)
        var r = recv[].select(v_name)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_select_list_string(s: UInt64, self_h: UInt64, a_path_p: Int, a_path_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def select(self, path: List[String]) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_path = strings(a_path_p, a_path_n)
        p[].t_proof.reserve(1)
        var r = recv[].select(v_path)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_select_goal(s: UInt64, self_h: UInt64, a_goal: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def select(self, goal: Goal) -> Self`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_goal = p[].t_goal.ptr(a_goal)[].copy()
        p[].t_proof.reserve(1)
        var r = recv[].select(v_goal)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_proof_format(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def format(self) -> String`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var r = recv[].format()
        give_bytes(r, out_r0_p, out_r0_n)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_intro(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def intro(mut self, var name: String = "h", fresh: Bool = False) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_fresh = a_fresh != 0
        p[].t_step.reserve(1)
        var r = recv[].intro(v_name^, v_fresh)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_intro_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def intro_var(mut self, var name: String = "x", fresh: Bool = False) -> Expr`."""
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
        var v_fresh = a_fresh != 0
        p[].t_expr.reserve(1)
        var r = recv[].intro_var(v_name^, v_fresh)
        store(out_r0, p[].put_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_expr.reserved = res_expr
    leave(s)
    return status


@export
def jd_proof_witness(s: UInt64, self_h: UInt64, a_value: UInt64, err: Int) abi("C") -> Int32:
    """`def witness(mut self, value: Expr)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_value = p[].t_expr.ptr(a_value)[].copy()
        recv[].witness(v_value)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_split(s: UInt64, self_h: UInt64, out_r0_p: Int, out_r0_n: Int, err: Int) abi("C") -> Int32:
    """`def split(mut self) -> List[Self]`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        p[].t_proof.reserve(LIST_RESERVE)
        var r = recv[].split()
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
def jd_proof_choose_left(s: UInt64, self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def choose_left(mut self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        recv[].choose_left()
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_choose_right(s: UInt64, self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def choose_right(mut self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        recv[].choose_right()
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_proof_assume(s: UInt64, self_h: UInt64, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def assume(mut self, proposition: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_step.reserve(1)
        var r = recv[].assume(v_proposition)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_left(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def left(self, fact: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_fact = p[].t_step.ptr(a_fact)[].copy()
        p[].t_step.reserve(1)
        var r = recv[].left(v_fact)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_right(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def right(self, fact: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_fact = p[].t_step.ptr(a_fact)[].copy()
        p[].t_step.reserve(1)
        var r = recv[].right(v_fact)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_proof_conjoin(s: UInt64, self_h: UInt64, a_left: UInt64, a_right: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def conjoin(self, left: Step, right: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_proof.ptr(self_h)
        var v_left = p[].t_step.ptr(a_left)[].copy()
        var v_right = p[].t_step.ptr(a_right)[].copy()
        p[].t_step.reserve(1)
        var r = recv[].conjoin(v_left, v_right)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status
