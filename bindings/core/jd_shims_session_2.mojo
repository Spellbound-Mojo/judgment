"""Generated shims from `session_2` on; part 14 of 25 of the default variant; see `libjudgment.mojo`. Do not edit."""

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
def jd_session_use(s: UInt64, a_frame: UInt64, a_fact: UInt64, a_terms_p: Int, a_terms_n: Int, a_type_args_p: Int, a_type_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def use(self, frame: Frame, fact: Fact, terms: List[Expr] = List(), type_args: List[TypeExpr] = List()) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_fact = p[].t_fact.ptr(a_fact)[].copy()
        var l_terms = List[Expr]()
        for h in words(a_terms_p, max(a_terms_n, 0)):
            l_terms.append(p[].t_expr.ptr(h)[].copy())
        var v_terms = l_terms^
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        p[].t_step.reserve(1)
        var r = p[].session.use(v_frame, v_fact, v_terms, v_type_args)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_transport(s: UInt64, a_step: UInt64, a_target: UInt64, a_locals_0_p: Int, a_locals_0_n: Int, a_locals_1_p: Int, a_locals_1_n: Int, a_hypotheses_0_p: Int, a_hypotheses_0_n: Int, a_hypotheses_1_p: Int, a_hypotheses_1_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def transport(self, step: Step, target: Frame, locals: List[Tuple[Frame, Expr]], hypotheses: List[Tuple[Frame, Step]]) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var v_target = p[].t_frame.ptr(a_target)[].copy()
        var c0_locals = List[Frame]()
        for h in words(a_locals_0_p, a_locals_0_n):
            c0_locals.append(p[].t_frame.ptr(h)[].copy())
        var c1_locals = List[Expr]()
        for h in words(a_locals_1_p, a_locals_1_n):
            c1_locals.append(p[].t_expr.ptr(h)[].copy())
        if len(c1_locals) != len(c0_locals):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_locals = List[Tuple[Frame, Expr]]()
        for i in range(len(c0_locals)):
            v_locals.append((c0_locals[i].copy(), c1_locals[i].copy()))
        var c0_hypotheses = List[Frame]()
        for h in words(a_hypotheses_0_p, a_hypotheses_0_n):
            c0_hypotheses.append(p[].t_frame.ptr(h)[].copy())
        var c1_hypotheses = List[Step]()
        for h in words(a_hypotheses_1_p, a_hypotheses_1_n):
            c1_hypotheses.append(p[].t_step.ptr(h)[].copy())
        if len(c1_hypotheses) != len(c0_hypotheses):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_hypotheses = List[Tuple[Frame, Step]]()
        for i in range(len(c0_hypotheses)):
            v_hypotheses.append((c0_hypotheses[i].copy(), c1_hypotheses[i].copy()))
        p[].t_step.reserve(1)
        var r = p[].session.transport(v_step, v_target, v_locals, v_hypotheses)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_discharge(s: UInt64, a_step: UInt64, a_frames_p: Int, a_frames_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def discharge(self, step: Step, frames: List[Frame]) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var l_frames = List[Frame]()
        for h in words(a_frames_p, max(a_frames_n, 0)):
            l_frames.append(p[].t_frame.ptr(h)[].copy())
        var v_frames = l_frames^
        p[].t_step.reserve(1)
        var r = p[].session.discharge(v_step, v_frames)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_forall_intro(s: UInt64, a_frame: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def forall_intro(self, frame: Frame, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_frame = p[].t_frame.ptr(a_frame)[].copy()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.forall_intro(v_frame, v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_forall_elim(s: UInt64, a_step: UInt64, a_term: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def forall_elim(self, step: Step, term: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var v_term = p[].t_expr.ptr(a_term)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.forall_elim(v_step, v_term)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_refl(s: UInt64, a_term: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def refl(self, term: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_term = p[].t_expr.ptr(a_term)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.refl(v_term)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_sequent_assume(s: UInt64, a_proposition: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def sequent_assume(self, proposition: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.sequent_assume(v_proposition)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_sym(s: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def sym(self, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.sym(v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_trans(s: UInt64, a_first: UInt64, a_second: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def trans(self, first: Step, second: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_first = p[].t_step.ptr(a_first)[].copy()
        var v_second = p[].t_step.ptr(a_second)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.trans(v_first, v_second)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_eq_mp(s: UInt64, a_equation: UInt64, a_premise: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def eq_mp(self, equation: Step, premise: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_equation = p[].t_step.ptr(a_equation)[].copy()
        var v_premise = p[].t_step.ptr(a_premise)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.eq_mp(v_equation, v_premise)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_abs_thm(s: UInt64, a_variable: UInt64, a_step: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def abs_thm(self, variable: Expr, step: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_variable = p[].t_expr.ptr(a_variable)[].copy()
        var v_step = p[].t_step.ptr(a_step)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.abs_thm(v_variable, v_step)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_app_thm(s: UInt64, a_function: UInt64, a_argument: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def app_thm(self, function: Step, argument: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_function = p[].t_step.ptr(a_function)[].copy()
        var v_argument = p[].t_step.ptr(a_argument)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.app_thm(v_function, v_argument)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_deduct_antisym(s: UInt64, a_first: UInt64, a_second: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def deduct_antisym(self, first: Step, second: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_first = p[].t_step.ptr(a_first)[].copy()
        var v_second = p[].t_step.ptr(a_second)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.deduct_antisym(v_first, v_second)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_prove_hyp(s: UInt64, a_first: UInt64, a_second: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prove_hyp(self, first: Step, second: Step) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_first = p[].t_step.ptr(a_first)[].copy()
        var v_second = p[].t_step.ptr(a_second)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.prove_hyp(v_first, v_second)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_axiom_string_expr_optional_list_type_expr(s: UInt64, a_name_p: Int, a_name_n: Int, a_proposition: UInt64, a_header_params_p: Int, a_header_params_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def axiom(self, name: String, proposition: Expr, *, header_params: Optional[List[TypeExpr]] = None) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        var v_header_params = Optional[List[TypeExpr]](None)
        if a_header_params_n != -1:
            var l_header_params = List[TypeExpr]()
            for h in words(a_header_params_p, max(a_header_params_n, 0)):
                l_header_params.append(p[].t_type_expr.ptr(h)[].copy())
            v_header_params = Optional(l_header_params^)
        p[].t_fact.reserve(1)
        var r = p[].session.axiom(v_name, v_proposition, header_params=v_header_params)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_axiom_string(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def axiom(self, name: String) -> AxiomBuilder`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_axiom_builder = p[].t_axiom_builder.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_axiom_builder.reserve(1)
        var r = p[].session.axiom(v_name)
        store(out_r0, p[].put_axiom_builder(r^))
    except f:
        status = report(f, err, s)
    p[].t_axiom_builder.reserved = res_axiom_builder
    leave(s)
    return status


@export
def jd_session_profile_axiom(s: UInt64, a_name_p: Int, a_name_n: Int, a_proposition: UInt64, a_header_params_p: Int, a_header_params_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def profile_axiom(self, name: String, proposition: Expr, *, header_params: Optional[List[TypeExpr]] = None) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_proposition = p[].t_expr.ptr(a_proposition)[].copy()
        var v_header_params = Optional[List[TypeExpr]](None)
        if a_header_params_n != -1:
            var l_header_params = List[TypeExpr]()
            for h in words(a_header_params_p, max(a_header_params_n, 0)):
                l_header_params.append(p[].t_type_expr.ptr(h)[].copy())
            v_header_params = Optional(l_header_params^)
        p[].t_fact.reserve(1)
        var r = p[].session.profile_axiom(v_name, v_proposition, header_params=v_header_params)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_definition_equation(s: UInt64, a_symbol: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def definition_equation(self, symbol: Expr) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_symbol = p[].t_expr.ptr(a_symbol)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.definition_equation(v_symbol)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_prove_step(s: UInt64, a_name_p: Int, a_name_n: Int, a_step: UInt64, a_keep_evidence: UInt8, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prove_step(self, name: String, step: Step, *, keep_evidence: Bool = False) -> Fact`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_fact = p[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_step = p[].t_step.ptr(a_step)[].copy()
        var v_keep_evidence = a_keep_evidence != 0
        p[].t_fact.reserve(1)
        var r = p[].session.prove_step(v_name, v_step, keep_evidence=v_keep_evidence)
        store(out_r0, p[].put_fact(r^))
    except f:
        status = report(f, err, s)
    p[].t_fact.reserved = res_fact
    leave(s)
    return status


@export
def jd_session_cite(s: UInt64, a_fact: UInt64, a_type_args_p: Int, a_type_args_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def cite(self, fact: Fact, type_args: List[TypeExpr] = List()) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_fact = p[].t_fact.ptr(a_fact)[].copy()
        var l_type_args = List[TypeExpr]()
        for h in words(a_type_args_p, max(a_type_args_n, 0)):
            l_type_args.append(p[].t_type_expr.ptr(h)[].copy())
        var v_type_args = l_type_args^
        p[].t_step.reserve(1)
        var r = p[].session.cite(v_fact, v_type_args)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_type_var(s: UInt64, a_name_p: Int, a_name_n: Int, a_sort_p: Int, a_sort_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_var(self, name: String, sort: List[Class] = List()) -> TypeExpr`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_expr = p[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var l_sort = List[Class]()
        for h in words(a_sort_p, max(a_sort_n, 0)):
            l_sort.append(p[].t_class.ptr(h)[].copy())
        var v_sort = l_sort^
        p[].t_type_expr.reserve(1)
        var r = p[].session.type_var(v_name, v_sort)
        store(out_r0, p[].put_type_expr(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_expr.reserved = res_type_expr
    leave(s)
    return status


@export
def jd_session_class(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def class_(self, name: String) -> ClassBuilder`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_class_builder = p[].t_class_builder.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_class_builder.reserve(1)
        var r = p[].session.class_(v_name)
        store(out_r0, p[].put_class_builder(r^))
    except f:
        status = report(f, err, s)
    p[].t_class_builder.reserved = res_class_builder
    leave(s)
    return status


@export
def jd_session_import_class(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def import_class(self, name: String) -> Class`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_class = p[].t_class.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_class.reserve(1)
        var r = p[].session.import_class(v_name)
        store(out_r0, p[].put_class(r^))
    except f:
        status = report(f, err, s)
    p[].t_class.reserved = res_class
    leave(s)
    return status


@export
def jd_session_of_class(s: UInt64, a_kind: UInt64, a_class_: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def of_class(self, kind: TypeExpr, class_: Class) -> Step`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_step = p[].t_step.reserved
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var v_class_ = p[].t_class.ptr(a_class_)[].copy()
        p[].t_step.reserve(1)
        var r = p[].session.of_class(v_kind, v_class_)
        store(out_r0, p[].put_step(r^))
    except f:
        status = report(f, err, s)
    p[].t_step.reserved = res_step
    leave(s)
    return status


@export
def jd_session_import_constructor(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def import_constructor(self, name: String) -> TypeConstructor`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_constructor = p[].t_type_constructor.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_type_constructor.reserve(1)
        var r = p[].session.import_constructor(v_name)
        store(out_r0, p[].put_type_constructor(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_constructor.reserved = res_type_constructor
    leave(s)
    return status


@export
def jd_session_import_type_constructor(s: UInt64, a_name_p: Int, a_name_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def import_type_constructor(self, name: String) -> TypeConstructor`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_constructor = p[].t_type_constructor.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        p[].t_type_constructor.reserve(1)
        var r = p[].session.import_type_constructor(v_name)
        store(out_r0, p[].put_type_constructor(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_constructor.reserved = res_type_constructor
    leave(s)
    return status


@export
def jd_session_type_constructor(s: UInt64, a_name_p: Int, a_name_n: Int, a_arity: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_constructor(self, name: String, arity: Int) -> TypeConstructor`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var res_type_constructor = p[].t_type_constructor.reserved
    var status = OK
    try:
        fail_context()
        var v_name = text(a_name_p, a_name_n)
        var v_arity = a_arity
        p[].t_type_constructor.reserve(1)
        var r = p[].session.type_constructor(v_name, v_arity)
        store(out_r0, p[].put_type_constructor(r^))
    except f:
        status = report(f, err, s)
    p[].t_type_constructor.reserved = res_type_constructor
    leave(s)
    return status


@export
def jd_session_instance_type_constructor_list_list_class_class_fact(s: UInt64, a_constructor: UInt64, a_argument_sorts_p: Int, a_argument_sorts_n: Int, a_class_: UInt64, a_witness: UInt64, err: Int) abi("C") -> Int32:
    """`def instance(self, constructor: TypeConstructor, argument_sorts: List[List[Class]], class_: Class, witness: Fact)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_constructor = p[].t_type_constructor.ptr(a_constructor)[].copy()
        var v_argument_sorts = List[List[Class]]()
        for row in nested_words(a_argument_sorts_p, a_argument_sorts_n):
            var l = List[Class]()
            for h in row:
                l.append(p[].t_class.ptr(h)[].copy())
            v_argument_sorts.append(l^)
        var v_class_ = p[].t_class.ptr(a_class_)[].copy()
        var v_witness = p[].t_fact.ptr(a_witness)[].copy()
        p[].session.instance(v_constructor, v_argument_sorts, v_class_, v_witness)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_instance_type_expr_class_fact(s: UInt64, a_kind: UInt64, a_class_: UInt64, a_witness: UInt64, err: Int) abi("C") -> Int32:
    """`def instance(self, kind: TypeExpr, class_: Class, witness: Fact)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var v_class_ = p[].t_class.ptr(a_class_)[].copy()
        var v_witness = p[].t_fact.ptr(a_witness)[].copy()
        p[].session.instance(v_kind, v_class_, v_witness)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_instance_type_expr_class_step(s: UInt64, a_kind: UInt64, a_class_: UInt64, a_witness: UInt64, err: Int) abi("C") -> Int32:
    """`def instance(self, kind: TypeExpr, class_: Class, witness: Step)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_kind = p[].t_type_expr.ptr(a_kind)[].copy()
        var v_class_ = p[].t_class.ptr(a_class_)[].copy()
        var v_witness = p[].t_step.ptr(a_witness)[].copy()
        p[].session.instance(v_kind, v_class_, v_witness)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_class_relation_class_class_fact(s: UInt64, a_sub: UInt64, a_super_: UInt64, a_witness: UInt64, err: Int) abi("C") -> Int32:
    """`def class_relation(self, sub: Class, super_: Class, witness: Fact)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_sub = p[].t_class.ptr(a_sub)[].copy()
        var v_super_ = p[].t_class.ptr(a_super_)[].copy()
        var v_witness = p[].t_fact.ptr(a_witness)[].copy()
        p[].session.class_relation(v_sub, v_super_, v_witness)
    except f:
        status = report(f, err, s)
    leave(s)
    return status


@export
def jd_session_class_relation_class_class_step(s: UInt64, a_sub: UInt64, a_super_: UInt64, a_witness: UInt64, err: Int) abi("C") -> Int32:
    """`def class_relation(self, sub: Class, super_: Class, witness: Step)`."""
    var b = open_session(s)
    if b <= 0:
        return Int32(-b)
    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)
    var status = OK
    try:
        fail_context()
        var v_sub = p[].t_class.ptr(a_sub)[].copy()
        var v_super_ = p[].t_class.ptr(a_super_)[].copy()
        var v_witness = p[].t_step.ptr(a_witness)[].copy()
        p[].session.class_relation(v_sub, v_super_, v_witness)
    except f:
        status = report(f, err, s)
    leave(s)
    return status
