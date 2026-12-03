"""Generated shims from `tactics` on; part 18 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_tactics_exact_step(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def exact(self, fact: Step) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_fact = p[].t_step.ptr(a_fact)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].exact(v_fact)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_exact_fact(s: UInt64, self_h: UInt64, a_fact: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def exact(self, fact: Fact) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_fact = p[].t_fact.ptr(a_fact)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].exact(v_fact)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_exact_string(s: UInt64, self_h: UInt64, a_premise_p: Int, a_premise_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def exact(self, premise: String) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_premise = text(a_premise_p, a_premise_n)
        p[].t_tactic.reserve(1)
        var r = recv[].exact(v_premise)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_apply_fact_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_theorem: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(self, theorem: Fact, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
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
        p[].t_tactic.reserve(1)
        var r = recv[].apply(v_theorem, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_apply_step_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_theorem: UInt64, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(self, theorem: Step, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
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
        p[].t_tactic.reserve(1)
        var r = recv[].apply(v_theorem, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_apply_string_list_type_expr_list_expr_list_step(s: UInt64, self_h: UInt64, a_premise_p: Int, a_premise_n: Int, a_type_args_p: Int, a_type_args_n: Int, a_terms_p: Int, a_terms_n: Int, a_using_p: Int, a_using_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def apply(self, premise: String, type_args: List[TypeExpr] = List(), terms: List[Expr] = List(), using: List[Step] = List()) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_premise = text(a_premise_p, a_premise_n)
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
        p[].t_tactic.reserve(1)
        var r = recv[].apply(v_premise, v_type_args, v_terms, v_using)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_rfl(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rfl(self) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].rfl()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_assumption(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def assumption(self) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].assumption()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_intro(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def intro(self, name: String = "h", fresh: Bool = False) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_fresh = a_fresh != 0
        p[].t_tactic.reserve(1)
        var r = recv[].intro(v_name, v_fresh)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_split(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def split(self) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].split()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_choose_left(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def choose_left(self) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].choose_left()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_choose_right(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def choose_right(self) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].choose_right()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_skip(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def skip(self) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].skip()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_rw_step(s: UInt64, self_h: UInt64, a_equality: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rw(self, equality: Step) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_equality = p[].t_step.ptr(a_equality)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].rw(v_equality)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_rw_fact(s: UInt64, self_h: UInt64, a_equality: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rw(self, equality: Fact) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_equality = p[].t_fact.ptr(a_equality)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].rw(v_equality)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_rw_string(s: UInt64, self_h: UInt64, a_premise_p: Int, a_premise_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def rw(self, premise: String) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_premise = text(a_premise_p, a_premise_n)
        p[].t_tactic.reserve(1)
        var r = recv[].rw(v_premise)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_intro_var(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def intro_var(self, name: String = "x", fresh: Bool = False) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_fresh = a_fresh != 0
        p[].t_tactic.reserve(1)
        var r = recv[].intro_var(v_name, v_fresh)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_witness_expr(s: UInt64, self_h: UInt64, a_value: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def witness(self, value: Expr) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_value = p[].t_expr.ptr(a_value)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].witness(v_value)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_witness_string(s: UInt64, self_h: UInt64, a_variable_p: Int, a_variable_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def witness(self, variable: String) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_variable = text(a_variable_p, a_variable_n)
        p[].t_tactic.reserve(1)
        var r = recv[].witness(v_variable)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_cases_step_string_string(s: UInt64, self_h: UInt64, a_disjunction: UInt64, a_left_name_p: Int, a_left_name_n: Int, a_right_name_p: Int, a_right_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def cases(self, disjunction: Step, left_name: String = "left", right_name: String = "right") -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_disjunction = p[].t_step.ptr(a_disjunction)[].copy()
        var v_left_name = text(a_left_name_p, a_left_name_n)
        var v_right_name = text(a_right_name_p, a_right_name_n)
        p[].t_tactic.reserve(1)
        var r = recv[].cases(v_disjunction, v_left_name, v_right_name)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_cases_string_string_string(s: UInt64, self_h: UInt64, a_premise_p: Int, a_premise_n: Int, a_left_name_p: Int, a_left_name_n: Int, a_right_name_p: Int, a_right_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def cases(self, premise: String, left_name: String = "left", right_name: String = "right") -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_premise = text(a_premise_p, a_premise_n)
        var v_left_name = text(a_left_name_p, a_left_name_n)
        var v_right_name = text(a_right_name_p, a_right_name_n)
        p[].t_tactic.reserve(1)
        var r = recv[].cases(v_premise, v_left_name, v_right_name)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_obtain_step_string_string_bool(s: UInt64, self_h: UInt64, a_existence: UInt64, a_name_p: Int, a_name_n: Int, a_property_p: Int, a_property_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def obtain(self, existence: Step, name: String = "w", property: String = "", fresh: Bool = False) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_existence = p[].t_step.ptr(a_existence)[].copy()
        var v_name = text(a_name_p, a_name_n)
        var v_property = text(a_property_p, a_property_n)
        var v_fresh = a_fresh != 0
        p[].t_tactic.reserve(1)
        var r = recv[].obtain(v_existence, v_name, v_property, v_fresh)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_obtain_string_string_string_bool(s: UInt64, self_h: UInt64, a_premise_p: Int, a_premise_n: Int, a_name_p: Int, a_name_n: Int, a_property_p: Int, a_property_n: Int, a_fresh: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def obtain(self, premise: String, name: String = "w", property: String = "", fresh: Bool = False) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_premise = text(a_premise_p, a_premise_n)
        var v_name = text(a_name_p, a_name_n)
        var v_property = text(a_property_p, a_property_n)
        var v_fresh = a_fresh != 0
        p[].t_tactic.reserve(1)
        var r = recv[].obtain(v_premise, v_name, v_property, v_fresh)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_have(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def have(self, name: String, proposition: Expr) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].have(v_name, v_proposition)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_define(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_body: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def define(self, name: String, body: Expr) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_body = p[].t_expr.ptr(a_body)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].define(v_name, v_body)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_change(s: UInt64, self_h: UInt64, a_target: UInt64, a_unfold_p: Int, a_unfold_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def change(self, target: Expr, unfold: List[Definition] = List()) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_target = p[].t_expr.ptr(a_target)[].copy()
        var l_unfold = List[Definition]()
        for h in words(a_unfold_p, max(a_unfold_n, 0)):
            l_unfold.append(p[].t_definition.ptr(h)[].copy())
        var v_unfold = l_unfold^
        p[].t_tactic.reserve(1)
        var r = recv[].change(v_target, v_unfold)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_unfold_definition(s: UInt64, self_h: UInt64, a_definition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def unfold(self, definition: Definition) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_definition = p[].t_definition.ptr(a_definition)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].unfold(v_definition)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_unfold_expr(s: UInt64, self_h: UInt64, a_symbol: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def unfold(self, symbol: Expr) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_symbol = p[].t_expr.ptr(a_symbol)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].unfold(v_symbol)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_refine(s: UInt64, self_h: UInt64, a_plan: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def refine(self, plan: ProofRecipe) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        var v_plan = p[].t_proof_recipe.ptr(a_plan)[].copy()
        p[].t_tactic.reserve(1)
        var r = recv[].refine(v_plan)
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_tactics_sorry(s: UInt64, self_h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def sorry(self) -> Tactic`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_tactic = p[].t_tactic.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_tactics.ptr(self_h)
        p[].t_tactic.reserve(1)
        var r = recv[].sorry()
        store(out_r0, p[].put_tactic(r^))
    except f:
        status = report(f, err, s)
    p[].t_tactic.reserved = res_tactic
    leave(s)
    return status


@export
def jd_theory_snapshot_fact(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def fact(self, name: String) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_theory_snapshot.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        p[].t_fact.reserve(1)
        var r = recv[].fact(v_name)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_theory_snapshot_theorem_string(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def theorem(self, name: String) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_theory_snapshot.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        p[].t_proof.reserve(1)
        var r = recv[].theorem(v_name)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_theory_snapshot_theorem_string_expr(s: UInt64, self_h: UInt64, a_name_p: Int, a_name_n: Int, a_target: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def theorem(self, name: String, target: Expr) -> Proof`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_proof = p[].t_proof.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_theory_snapshot.ptr(self_h)
        var v_name = text(a_name_p, a_name_n)
        var v_target = p[].t_expr.ptr(a_target)[].copy()
        p[].t_proof.reserve(1)
        var r = recv[].theorem(v_name, v_target)
        store(out_r0, p[].put_proof(r^))
    except f:
        status = report(f, err, s)
    p[].t_proof.reserved = res_proof
    leave(s)
    return status


@export
def jd_transaction_discard(s: UInt64, self_h: UInt64, err: Int) abi("C") -> Int32:
    """`def discard(self)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transaction.ptr(self_h)
        recv[].discard()
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_transaction_commit(s: UInt64, self_h: UInt64, a_expressions_p: Int, a_expressions_n: Int, a_facts_p: Int, a_facts_n: Int, a_types_p: Int, a_types_n: Int, a_definitions_p: Int, a_definitions_n: Int, a_subsets_p: Int, a_subsets_n: Int, a_steps_p: Int, a_steps_n: Int, a_declarations_p: Int, a_declarations_n: Int, a_exprs_p: Int, a_exprs_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def commit(self, expressions: List[Expr] = List(), facts: List[Fact] = List(), types: List[TypeExpr] = List(), definitions: List[Definition] = List(), subsets: List[Subset] = List(), steps: List[Step] = List(), declarations: List[Declaration] = List(), exprs: List[Expr] = List()) -> Retained`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_retained = p[].t_retained.reserved
    var status = OK
    try:
        fail_context()
        var recv = p[].t_transaction.ptr(self_h)
        var l_expressions = List[Expr]()
        for h in words(a_expressions_p, max(a_expressions_n, 0)):
            l_expressions.append(p[].t_expr.ptr(h)[].copy())
        var v_expressions = l_expressions^
        var l_facts = List[Fact]()
        for h in words(a_facts_p, max(a_facts_n, 0)):
            l_facts.append(p[].t_fact.ptr(h)[].copy())
        var v_facts = l_facts^
        var l_types = List[TypeExpr]()
        for h in words(a_types_p, max(a_types_n, 0)):
            l_types.append(p[].t_type_expr.ptr(h)[].copy())
        var v_types = l_types^
        var l_definitions = List[Definition]()
        for h in words(a_definitions_p, max(a_definitions_n, 0)):
            l_definitions.append(p[].t_definition.ptr(h)[].copy())
        var v_definitions = l_definitions^
        var l_subsets = List[Subset]()
        for h in words(a_subsets_p, max(a_subsets_n, 0)):
            l_subsets.append(p[].t_subset.ptr(h)[].copy())
        var v_subsets = l_subsets^
        var l_steps = List[Step]()
        for h in words(a_steps_p, max(a_steps_n, 0)):
            l_steps.append(p[].t_step.ptr(h)[].copy())
        var v_steps = l_steps^
        var l_declarations = List[Declaration]()
        for h in words(a_declarations_p, max(a_declarations_n, 0)):
            l_declarations.append(p[].t_declaration.ptr(h)[].copy())
        var v_declarations = l_declarations^
        var l_exprs = List[Expr]()
        for h in words(a_exprs_p, max(a_exprs_n, 0)):
            l_exprs.append(p[].t_expr.ptr(h)[].copy())
        var v_exprs = l_exprs^
        p[].t_retained.reserve(1)
        var r = recv[].commit(v_expressions, v_facts, v_types, v_definitions, v_subsets, v_steps, v_declarations, v_exprs)
        store(out_r0, p[].put_retained(r^))
    except f:
        status = report(f, err, s)
    p[].t_retained.reserved = res_retained
    leave(s)
    return status
