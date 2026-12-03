"""Generated shims from `store_interpret` on; part 4 of 5 of the store variant; see `libjudgment_store.mojo`. Do not edit."""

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
def jd_prepared_interpretation_type(self_h: UInt64, a_source: UInt64, a_target: UInt64, a_base: UInt64, a_kind: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def type_(mut self, source: Session, target: Session, base: Snapshot, kind: TypeExpr, mut budget: Budget) -> TypeExpr`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var c_self = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_type_expr = p_target[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_prepared_interpretation(self_h)
        c_self = True
        var v_base = arena_get_snapshot(a_base)
        err_s = a_source
        var v_kind = p_source[].t_type_expr.ptr(a_kind)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p_target[].t_type_expr.reserve(1)
        var r = recv[].type_(p_source[].session, p_target[].session, v_base, v_kind, v_budget)
        store(out_r0, p_target[].put_type_expr(r^))
    except f:
        status = report(f, err, err_s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if c_self:
        obj_release_prepared_interpretation(self_h)
    p_target[].t_type_expr.reserved = res_type_expr
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status


@export
def jd_prepared_interpretation_term(self_h: UInt64, a_source: UInt64, a_target: UInt64, a_base: UInt64, a_term: UInt64, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def term(mut self, source: Session, target: Session, base: Snapshot, term: Expr, mut budget: Budget) -> Expr`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var c_self = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p_target[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_prepared_interpretation(self_h)
        c_self = True
        var v_base = arena_get_snapshot(a_base)
        err_s = a_source
        var v_term = p_source[].t_expr.ptr(a_term)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p_target[].t_expr.reserve(1)
        var r = recv[].term(p_source[].session, p_target[].session, v_base, v_term, v_budget)
        store(out_r0, p_target[].put_expr(r^))
    except f:
        status = report(f, err, err_s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if c_self:
        obj_release_prepared_interpretation(self_h)
    p_target[].t_expr.reserved = res_expr
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status


@export
def jd_prepared_interpretation_scoped_term(self_h: UInt64, a_source: UInt64, a_target: UInt64, a_base: UInt64, a_source_frame: UInt64, a_target_frame: UInt64, a_term: UInt64, a_locals_0_p: Int, a_locals_0_n: Int, a_locals_1_p: Int, a_locals_1_n: Int, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def scoped_term(mut self, source: Session, target: Session, base: Snapshot, source_frame: Frame, target_frame: Frame, term: Expr, locals: List[Tuple[Expr, Expr]], mut budget: Budget) -> Expr`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var c_self = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p_target[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_prepared_interpretation(self_h)
        c_self = True
        var v_base = arena_get_snapshot(a_base)
        err_s = a_source
        var v_source_frame = p_source[].t_frame.ptr(a_source_frame)[].copy()
        err_s = a_target
        var v_target_frame = p_target[].t_frame.ptr(a_target_frame)[].copy()
        err_s = a_source
        var v_term = p_source[].t_expr.ptr(a_term)[].copy()
        var c0_locals = List[Expr]()
        for h in words(a_locals_0_p, a_locals_0_n):
            err_s = a_source
            c0_locals.append(p_source[].t_expr.ptr(h)[].copy())
        var c1_locals = List[Expr]()
        for h in words(a_locals_1_p, a_locals_1_n):
            err_s = a_target
            c1_locals.append(p_target[].t_expr.ptr(h)[].copy())
        if len(c1_locals) != len(c0_locals):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_locals = List[Tuple[Expr, Expr]]()
        for i in range(len(c0_locals)):
            v_locals.append((c0_locals[i].copy(), c1_locals[i].copy()))
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p_target[].t_expr.reserve(1)
        var r = recv[].scoped_term(p_source[].session, p_target[].session, v_base, v_source_frame, v_target_frame, v_term, v_locals, v_budget)
        store(out_r0, p_target[].put_expr(r^))
    except f:
        status = report(f, err, err_s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if c_self:
        obj_release_prepared_interpretation(self_h)
    p_target[].t_expr.reserved = res_expr
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status


@export
def jd_prepared_interpretation_bind_literal(self_h: UInt64, a_source: UInt64, a_target: UInt64, a_base: UInt64, a_source_kind: UInt64, a_target_kind: UInt64, a_budget: Int, err: Int) abi("C") -> Int32:
    """`def bind_literal(mut self, source: Session, target: Session, base: Snapshot, source_kind: Declaration, target_kind: Declaration, mut budget: Budget)`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var c_self = False
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var recv = obj_claim_prepared_interpretation(self_h)
        c_self = True
        var v_base = arena_get_snapshot(a_base)
        err_s = a_source
        var v_source_kind = p_source[].t_declaration.ptr(a_source_kind)[].copy()
        err_s = a_target
        var v_target_kind = p_target[].t_declaration.ptr(a_target_kind)[].copy()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        recv[].bind_literal(p_source[].session, p_target[].session, v_base, v_source_kind, v_target_kind, v_budget)
    except f:
        status = report(f, err, err_s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    if c_self:
        obj_release_prepared_interpretation(self_h)
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status


@export
def jd_prepare_interpretation(a_source: UInt64, a_target: UInt64, a_base: UInt64, a_constants_0_p: Int, a_constants_0_n: Int, a_constants_1_p: Int, a_constants_1_n: Int, a_budget: Int, a_type_images_p: Int, a_type_images_n: Int, a_literal_images_0_p: Int, a_literal_images_0_n: Int, a_literal_images_1_p: Int, a_literal_images_1_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def prepare_interpretation(source: Session, target: Session, base: Snapshot, constants: List[Tuple[Expr, Expr]], mut budget: Budget, type_images: List[TypeImage] = List(), literal_images: List[Tuple[Declaration, Declaration]] = List()) -> DagPreparedInterpretation`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var o_res_prepared_interpretation = 0
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var status = OK
    try:
        fail_context()
        var v_base = arena_get_snapshot(a_base)
        var c0_constants = List[Expr]()
        for h in words(a_constants_0_p, a_constants_0_n):
            err_s = a_source
            c0_constants.append(p_source[].t_expr.ptr(h)[].copy())
        var c1_constants = List[Expr]()
        for h in words(a_constants_1_p, a_constants_1_n):
            err_s = a_target
            c1_constants.append(p_target[].t_expr.ptr(h)[].copy())
        if len(c1_constants) != len(c0_constants):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_constants = List[Tuple[Expr, Expr]]()
        for i in range(len(c0_constants)):
            v_constants.append((c0_constants[i].copy(), c1_constants[i].copy()))
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var r_type_images = Reader(a_type_images_p, a_type_images_n)
        var v_type_images = dec2_List_TypeImage(r_type_images, b_source, b_target, a_source, a_target, err_s)
        r_type_images.done()
        var c0_literal_images = List[Declaration]()
        for h in words(a_literal_images_0_p, a_literal_images_0_n):
            err_s = a_source
            c0_literal_images.append(p_source[].t_declaration.ptr(h)[].copy())
        var c1_literal_images = List[Declaration]()
        for h in words(a_literal_images_1_p, a_literal_images_1_n):
            err_s = a_target
            c1_literal_images.append(p_target[].t_declaration.ptr(h)[].copy())
        if len(c1_literal_images) != len(c0_literal_images):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_literal_images = List[Tuple[Declaration, Declaration]]()
        for i in range(len(c0_literal_images)):
            v_literal_images.append((c0_literal_images[i].copy(), c1_literal_images[i].copy()))
        obj_reserve_prepared_interpretation(1)
        o_res_prepared_interpretation += 1
        var r = prepare_interpretation(p_source[].session, p_target[].session, v_base, v_constants, v_budget, v_type_images, v_literal_images)
        store(out_r0, obj_put_prepared_interpretation(r^, True))
    except f:
        status = report(f, err, err_s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    obj_unreserve_prepared_interpretation(o_res_prepared_interpretation)
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status


@export
def jd_transport_term(a_source: UInt64, a_target: UInt64, a_base: UInt64, a_term: UInt64, a_constants_0_p: Int, a_constants_0_n: Int, a_constants_1_p: Int, a_constants_1_n: Int, a_budget: Int, a_type_images_p: Int, a_type_images_n: Int, a_literal_images_0_p: Int, a_literal_images_0_n: Int, a_literal_images_1_p: Int, a_literal_images_1_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def transport_term(source: Session, target: Session, base: Snapshot, term: Expr, constants: List[Tuple[Expr, Expr]], mut budget: Budget, type_images: List[TypeImage] = List(), literal_images: List[Tuple[Declaration, Declaration]] = List()) -> Expr`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p_target[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_base = arena_get_snapshot(a_base)
        err_s = a_source
        var v_term = p_source[].t_expr.ptr(a_term)[].copy()
        var c0_constants = List[Expr]()
        for h in words(a_constants_0_p, a_constants_0_n):
            err_s = a_source
            c0_constants.append(p_source[].t_expr.ptr(h)[].copy())
        var c1_constants = List[Expr]()
        for h in words(a_constants_1_p, a_constants_1_n):
            err_s = a_target
            c1_constants.append(p_target[].t_expr.ptr(h)[].copy())
        if len(c1_constants) != len(c0_constants):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_constants = List[Tuple[Expr, Expr]]()
        for i in range(len(c0_constants)):
            v_constants.append((c0_constants[i].copy(), c1_constants[i].copy()))
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var r_type_images = Reader(a_type_images_p, a_type_images_n)
        var v_type_images = dec2_List_TypeImage(r_type_images, b_source, b_target, a_source, a_target, err_s)
        r_type_images.done()
        var c0_literal_images = List[Declaration]()
        for h in words(a_literal_images_0_p, a_literal_images_0_n):
            err_s = a_source
            c0_literal_images.append(p_source[].t_declaration.ptr(h)[].copy())
        var c1_literal_images = List[Declaration]()
        for h in words(a_literal_images_1_p, a_literal_images_1_n):
            err_s = a_target
            c1_literal_images.append(p_target[].t_declaration.ptr(h)[].copy())
        if len(c1_literal_images) != len(c0_literal_images):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_literal_images = List[Tuple[Declaration, Declaration]]()
        for i in range(len(c0_literal_images)):
            v_literal_images.append((c0_literal_images[i].copy(), c1_literal_images[i].copy()))
        p_target[].t_expr.reserve(1)
        var r = transport_term(p_source[].session, p_target[].session, v_base, v_term, v_constants, v_budget, v_type_images, v_literal_images)
        store(out_r0, p_target[].put_expr(r^))
    except f:
        status = report(f, err, err_s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p_target[].t_expr.reserved = res_expr
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status


@export
def jd_transport_type(a_source: UInt64, a_target: UInt64, a_base: UInt64, a_kind: UInt64, a_images_p: Int, a_images_n: Int, a_budget: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def transport_type(source: Session, target: Session, base: Snapshot, kind: TypeExpr, images: List[TypeImage], mut budget: Budget) -> TypeExpr`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_type_expr = p_target[].t_type_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_base = arena_get_snapshot(a_base)
        err_s = a_source
        var v_kind = p_source[].t_type_expr.ptr(a_kind)[].copy()
        var r_images = Reader(a_images_p, a_images_n)
        var v_images = dec2_List_TypeImage(r_images, b_source, b_target, a_source, a_target, err_s)
        r_images.done()
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        p_target[].t_type_expr.reserve(1)
        var r = transport_type(p_source[].session, p_target[].session, v_base, v_kind, v_images, v_budget)
        store(out_r0, p_target[].put_type_expr(r^))
    except f:
        status = report(f, err, err_s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p_target[].t_type_expr.reserved = res_type_expr
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status


@export
def jd_transport_scoped_term(a_source: UInt64, a_target: UInt64, a_base: UInt64, a_source_frame: UInt64, a_target_frame: UInt64, a_term: UInt64, a_constants_0_p: Int, a_constants_0_n: Int, a_constants_1_p: Int, a_constants_1_n: Int, a_locals_0_p: Int, a_locals_0_n: Int, a_locals_1_p: Int, a_locals_1_n: Int, a_budget: Int, a_type_images_p: Int, a_type_images_n: Int, a_literal_images_0_p: Int, a_literal_images_0_n: Int, a_literal_images_1_p: Int, a_literal_images_1_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def transport_scoped_term(source: Session, target: Session, base: Snapshot, source_frame: Frame, target_frame: Frame, term: Expr, constants: List[Tuple[Expr, Expr]], locals: List[Tuple[Expr, Expr]], mut budget: Budget, type_images: List[TypeImage] = List(), literal_images: List[Tuple[Declaration, Declaration]] = List()) -> Expr`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var v_budget = Budget(UInt64(0))
    var g_budget = False
    var res_expr = p_target[].t_expr.reserved
    var status = OK
    try:
        fail_context()
        var v_base = arena_get_snapshot(a_base)
        err_s = a_source
        var v_source_frame = p_source[].t_frame.ptr(a_source_frame)[].copy()
        err_s = a_target
        var v_target_frame = p_target[].t_frame.ptr(a_target_frame)[].copy()
        err_s = a_source
        var v_term = p_source[].t_expr.ptr(a_term)[].copy()
        var c0_constants = List[Expr]()
        for h in words(a_constants_0_p, a_constants_0_n):
            err_s = a_source
            c0_constants.append(p_source[].t_expr.ptr(h)[].copy())
        var c1_constants = List[Expr]()
        for h in words(a_constants_1_p, a_constants_1_n):
            err_s = a_target
            c1_constants.append(p_target[].t_expr.ptr(h)[].copy())
        if len(c1_constants) != len(c0_constants):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_constants = List[Tuple[Expr, Expr]]()
        for i in range(len(c0_constants)):
            v_constants.append((c0_constants[i].copy(), c1_constants[i].copy()))
        var c0_locals = List[Expr]()
        for h in words(a_locals_0_p, a_locals_0_n):
            err_s = a_source
            c0_locals.append(p_source[].t_expr.ptr(h)[].copy())
        var c1_locals = List[Expr]()
        for h in words(a_locals_1_p, a_locals_1_n):
            err_s = a_target
            c1_locals.append(p_target[].t_expr.ptr(h)[].copy())
        if len(c1_locals) != len(c0_locals):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_locals = List[Tuple[Expr, Expr]]()
        for i in range(len(c0_locals)):
            v_locals.append((c0_locals[i].copy(), c1_locals[i].copy()))
        v_budget = Budget(budget_in(a_budget))
        g_budget = True
        var r_type_images = Reader(a_type_images_p, a_type_images_n)
        var v_type_images = dec2_List_TypeImage(r_type_images, b_source, b_target, a_source, a_target, err_s)
        r_type_images.done()
        var c0_literal_images = List[Declaration]()
        for h in words(a_literal_images_0_p, a_literal_images_0_n):
            err_s = a_source
            c0_literal_images.append(p_source[].t_declaration.ptr(h)[].copy())
        var c1_literal_images = List[Declaration]()
        for h in words(a_literal_images_1_p, a_literal_images_1_n):
            err_s = a_target
            c1_literal_images.append(p_target[].t_declaration.ptr(h)[].copy())
        if len(c1_literal_images) != len(c0_literal_images):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_literal_images = List[Tuple[Declaration, Declaration]]()
        for i in range(len(c0_literal_images)):
            v_literal_images.append((c0_literal_images[i].copy(), c1_literal_images[i].copy()))
        p_target[].t_expr.reserve(1)
        var r = transport_scoped_term(p_source[].session, p_target[].session, v_base, v_source_frame, v_target_frame, v_term, v_constants, v_locals, v_budget, v_type_images, v_literal_images)
        store(out_r0, p_target[].put_expr(r^))
    except f:
        status = report(f, err, err_s)
    if g_budget:
        budget_out(a_budget, v_budget.remaining)
    p_target[].t_expr.reserved = res_expr
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status


@export
def jd_reuse(a_source: UInt64, a_target: UInt64, a_base: UInt64, a_theorem: UInt64, a_name_p: Int, a_name_n: Int, a_constants_0_p: Int, a_constants_0_n: Int, a_constants_1_p: Int, a_constants_1_n: Int, a_proofs_0_p: Int, a_proofs_0_n: Int, a_proofs_1_p: Int, a_proofs_1_n: Int, a_work: Int, a_type_images_p: Int, a_type_images_n: Int, out_r0: Int, err: Int) abi("C") -> Int32:
    """`def reuse(source: Session, target: Session, base: Snapshot, theorem: Fact, name: String, constants: List[Tuple[Expr, Expr]], proofs: List[Tuple[Fact, Fact]], mut work: Budget, type_images: List[TypeImage] = List()) -> Fact`."""
    var b_source = open_session(a_source)
    if b_source <= 0:
        return Int32(-b_source)
    var same_session = a_target == a_source
    var b_target = b_source
    if not same_session:
        b_target = open_session(a_target)
        if b_target <= 0:
            leave(a_source)
            return Int32(-b_target)
    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)
    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)
    var err_s = a_source
    var v_work = Budget(UInt64(0))
    var g_work = False
    var res_fact = p_target[].t_fact.reserved
    var status = OK
    try:
        fail_context()
        var v_base = arena_get_snapshot(a_base)
        err_s = a_source
        var v_theorem = p_source[].t_fact.ptr(a_theorem)[].copy()
        var v_name = text(a_name_p, a_name_n)
        var c0_constants = List[Expr]()
        for h in words(a_constants_0_p, a_constants_0_n):
            err_s = a_source
            c0_constants.append(p_source[].t_expr.ptr(h)[].copy())
        var c1_constants = List[Expr]()
        for h in words(a_constants_1_p, a_constants_1_n):
            err_s = a_target
            c1_constants.append(p_target[].t_expr.ptr(h)[].copy())
        if len(c1_constants) != len(c0_constants):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_constants = List[Tuple[Expr, Expr]]()
        for i in range(len(c0_constants)):
            v_constants.append((c0_constants[i].copy(), c1_constants[i].copy()))
        var c0_proofs = List[Fact]()
        for h in words(a_proofs_0_p, a_proofs_0_n):
            err_s = a_source
            c0_proofs.append(p_source[].t_fact.ptr(h)[].copy())
        var c1_proofs = List[Fact]()
        for h in words(a_proofs_1_p, a_proofs_1_n):
            err_s = a_target
            c1_proofs.append(p_target[].t_fact.ptr(h)[].copy())
        if len(c1_proofs) != len(c0_proofs):
            raise Fail.lib(LIB_SHAPE, "list components of different lengths")
        var v_proofs = List[Tuple[Fact, Fact]]()
        for i in range(len(c0_proofs)):
            v_proofs.append((c0_proofs[i].copy(), c1_proofs[i].copy()))
        v_work = Budget(budget_in(a_work))
        g_work = True
        var r_type_images = Reader(a_type_images_p, a_type_images_n)
        var v_type_images = dec2_List_TypeImage(r_type_images, b_source, b_target, a_source, a_target, err_s)
        r_type_images.done()
        p_target[].t_fact.reserve(1)
        var r = reuse(p_source[].session, p_target[].session, v_base, v_theorem, v_name, v_constants, v_proofs, v_work, v_type_images)
        store(out_r0, p_target[].put_fact(r^))
    except f:
        status = report(f, err, err_s)
    if g_work:
        budget_out(a_work, v_work.remaining)
    p_target[].t_fact.reserved = res_fact
    if not same_session:
        leave(a_target)
    leave(a_source)
    return status
