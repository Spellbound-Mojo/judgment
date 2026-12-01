"""The independent reference check of natural-deduction rows (P3, G16): `use`, `export`, `transport`, LIFT,
`hypothesis`, `truth`, the
∧ and ∨ rules, `false_elim`, `eq_sym`, `eq_trans`, `eq_apply` and `eq_subst`, from the local-checking page.

`reference_check` decides a natural-deduction row from Definitions LC-8 to LC-11 and LC-21 alone (see its module
docstring); these fixtures are rows the construction engine made and the session proved, each accepted, and the same
rows with a stored field changed, each refused.

1. `use`: of a `Proven` theorem with no type parameter (the profile's T), of a polymorphic one at bool (∀'s), of a
   definition's equation (¬), and of the core's propext with two term arguments (∀E at ⊤ and F).
2. `export`: ⊢ ∀x. x ⇒ x from x's hypothesis exported to the base frame (a hypothesis discharged, a local
   generalized), and x ⇒ x exported only to x's own frame.
3. `eq_sym` and `eq_trans` over ¬'s equation, `eq_apply` of it to ⊤ = ⊤ (β after the congruence), and `eq_subst` of
   ⊤ = ⊤ into ⊢ ⊤ at P = λz. z.
4. `hypothesis`, `truth`, `and_intro`, `and_left`, `and_right`, `or_left`, `or_right`, `false_elim` under an
   assumption of F, and `or_elim` of ⊤ ∨ F with ⊤ ⇒ ⊤ and F ⇒ ⊤.
5. `transport` of x's hypothesis to the base frame (x := ⊤, its assumption := ⊢ ⊤), and of ⊢ x ⇒ x (x := F).
6. LIFT of ⊤ from the root frame in the root theory to the session's theory.
7. Sorted type variables (Y-13): ⊤ by and_right from (λy:α^C. y) = (λy:α^C. y) ∧ ⊤, with the lost {C} a sort
   hypothesis; and (λz:β^D. z) = (λz:β^D. z) by and_right from the conjunction of the two equations, α^C lost but
   entailed by β^D (D ≤ C, C a superclass of D): no sort hypothesis.
   Then a Proven with the sorted parameter α^C, cited by `use` at α^C (the membership α^C : C); `of_class` of α^C
   at C and of β^D at C; ∀E at of_class_D(TYPE[β^D]), β^D lost through the introduced term; `unconstrain` of id_α = id_α at α^C, and of id_γ = id_γ at γ^{C,E} (the class premises' order).
   A witnessed sort: ref_wt an instance of C, and α^C lost from (id_α = id_α) ∧ of_class_C(TYPE[ref_wt]) with
   no sort hypothesis ({C} witnessed in the home, which includes the instance).
   And ⊤ exported from under an unused x:α^C: {C}, lost through the premise's frame, a sort hypothesis.
8. Refused: each row with another row's conclusion, a `use` row with a nonempty set of hypothesis propositions, an
   `export` row stored off its site, a `use` with a missing declaration, and an `export` that keeps
   the hypothesis it discharged; a transport keeping p's hypothesis; a LIFT off its site. The kernel's own chunk
   check refuses every one of them too, each with a decided refusal (the differential check, G16).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import CtxId, DagBank, NONE, DagView, DagWriter, DeclId, DSetId, HSetId, NodeId, ProofId, T_DECL, TheoryId
from judgment_core import DerivationsWithError, Scratch, ScratchLimits
from judgment_shell import LibError
from judgment_core.checker import DagCheckView, check_dag_chunk
from judgment_core.checker_base import Chunk, RefusalKind
from judgment_core.checker import core_prefix
from judgment_core.checker_base import (
    RULE_APP_THM, RULE_ASSUME, RULE_DEFINE_CONST, RULE_REFL, RULE_SUBST, RULE_SYM, RULE_EQ_APPLY, RULE_EQ_REFL, RULE_EQ_SUBST, RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EXPORT, RULE_HYPOTHESIS,
    RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_FALSE_ELIM, RULE_IMP_INTRO, RULE_OR_ELIM, RULE_OR_LEFT,
    RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_ND_LIFT, RULE_ND_OF_CLASS, RULE_OR_RIGHT, RULE_UNCONSTRAIN, RULE_TRANSPORT, RULE_TRUTH, RULE_USE,
)
from judgment_core.testing.reference_checker import reference_check
from judgment_shell._ws_snapshots import ProfileMarker
from judgment_shell.ws_session import Session
from judgment_store._check_dag import _check_all
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, _foundation_engine
from judgment_store._st9_bank import _st9_decide_theories
from store.support.session import classical_session


def decl_named(view: DagView, name: String) raises -> UInt32:
    for d in range(Int(view.count[T_DECL]())):
        var bytes = List[UInt8]()
        view.append_bytes(view.decl(DeclId(UInt32(d))).name, bytes)
        if String(unsafe_from_utf8=bytes) == name:
            return UInt32(d)
    raise Error(String("no declaration ", name))


def mutated(session: Session, row: UInt32, conclusion: UInt32, hyps_from: UInt32, hset_from: UInt32 = NONE,
            context: UInt32 = NONE) raises -> ProofId:
    # The row with another conclusion and another row's dependency set (and, when given, another row's hypothesis
    # set or another frame), as a raw row: interned, never checked.
    var b = Budget(UInt64.MAX)
    ref st = session._state[]
    var v = st.engine.w[].view()
    var r = v.proof(ProofId(row))
    var ops = List[UInt32]()
    for i in range(Int(v.proof_ops_count(ProofId(row)))):
        ops.append(v.proof_operand(ProofId(row), i))
    var deps = v.proof(ProofId(hyps_from)).deps
    var hyps = r.hyps if hset_from == NONE else v.proof(ProofId(hset_from)).hyps
    var ctx = r.context if context == NONE else CtxId(context)
    return st.engine.w[].intern_proof(r.rule, Span(ops), NodeId(conclusion), hyps, deps, ctx, r.signature, r.home, b)


def run() raises:
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var view = st.engine.w[].view()
    var core = view.core()
    var base = session.base().context()
    # 1. use
    var d_t = decl_named(view, "judgment_store.hol.definition.Data.Bool.T")
    var d_all = decl_named(view, "judgment_store.hol.definition.Data.Bool.!")
    var d_not = decl_named(view, "core.not")
    var propext = st.engine.core_axiom("core.propext", b).index
    var uses = List[UInt32]()
    uses.append(st.engine.nd_row(RULE_USE, [UInt64(base), UInt64(d_t), 0, 0], b))
    uses.append(st.engine.nd_row(RULE_USE, [UInt64(base), UInt64(d_all), 1, UInt64(core.prop), 0], b))
    uses.append(st.engine.nd_row(RULE_USE, [UInt64(base), UInt64(d_not), 0, 0], b))
    uses.append(st.engine.nd_row(RULE_USE, [UInt64(base), UInt64(propext), 0, 2, UInt64(core.true_), UInt64(core.false_)], b))
    # 2. export
    var x_pool = st.engine.w[].intern_bytes(String("x").as_bytes(), b)
    var fixed = st.engine.nd_fix(base, UInt64(x_pool.index), UInt64(core.prop), b)
    var x = st.engine.variable_term(UInt64(fixed[0]), b)
    var a = st.engine.nd_assume(fixed[1], x, b)
    var h = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(a), UInt64(a)], b)
    var exports = List[UInt32]()
    exports.append(st.engine.nd_row(RULE_EXPORT, [UInt64(h), UInt64(base)], b))
    exports.append(st.engine.nd_row(RULE_EXPORT, [UInt64(h), UInt64(fixed[1])], b))
    # 3. eq_sym, eq_trans, eq_apply, eq_subst over ¬'s equation and Refl.
    var neg = uses[2]
    var eqs = List[UInt32]()
    var sym = st.engine.nd_row(RULE_EQ_SYM, [UInt64(neg)], b)
    eqs.append(sym)
    eqs.append(st.engine.nd_row(RULE_EQ_TRANS, [UInt64(sym), UInt64(neg)], b))
    var refl_t = st.engine.nd_row(RULE_EQ_REFL, [UInt64(base), UInt64(core.true_)], b)
    eqs.append(st.engine.nd_row(RULE_EQ_APPLY, [UInt64(neg), 1, UInt64(refl_t)], b))
    var z_pool = st.engine.w[].intern_bytes(String("z").as_bytes(), b)
    var z = st.engine.nd_fix(base, UInt64(z_pool.index), UInt64(core.prop), b)
    var ident = st.engine.abstraction(UInt64(z[0]), st.engine.variable_term(UInt64(z[0]), b), b)
    var t = st.engine.nd_row(RULE_TRUTH, [UInt64(base)], b)
    eqs.append(st.engine.nd_row(RULE_EQ_SUBST, [ident, UInt64(refl_t), UInt64(t)], b))
    # 4. hypothesis, truth, the ∧ and ∨ rules, false_elim.
    var logic = List[UInt32]()
    logic.append(h)
    logic.append(t)
    var tt = st.engine.nd_row(RULE_AND_INTRO, [UInt64(t), UInt64(t)], b)
    logic.append(tt)
    logic.append(st.engine.nd_row(RULE_AND_LEFT, [UInt64(tt)], b))
    logic.append(st.engine.nd_row(RULE_AND_RIGHT, [UInt64(tt)], b))
    var tf = st.engine.nd_row(RULE_OR_LEFT, [UInt64(t), UInt64(core.false_)], b)
    logic.append(tf)
    logic.append(st.engine.nd_row(RULE_OR_RIGHT, [UInt64(core.false_), UInt64(t)], b))
    var at = st.engine.nd_assume(base, UInt64(core.true_), b)
    var l = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(at), UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(at), UInt64(at)], b))], b)
    var af = st.engine.nd_assume(base, UInt64(core.false_), b)
    var ex_falso = st.engine.nd_row(RULE_FALSE_ELIM, [UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(af), UInt64(af)], b)),
                                                      UInt64(core.true_)], b)
    logic.append(ex_falso)
    var case_r = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(af), UInt64(ex_falso)], b)
    logic.append(st.engine.nd_row(RULE_OR_ELIM, [UInt64(tf), UInt64(l), UInt64(case_r)], b))
    # 5. transport: x's hypothesis (A = x, H = {a}, x used) to the base frame with x := ⊤ and a := ⊢ ⊤; and
    # ⊢ x ⇒ x in x's frame (x used, no hypothesis) with x := F.
    var transports = List[UInt32]()
    transports.append(st.engine.nd_row(RULE_TRANSPORT, [UInt64(h), UInt64(base), 1, UInt64(fixed[0]), UInt64(core.true_),
                                                        1, UInt64(a), UInt64(t)], b))
    transports.append(st.engine.nd_row(RULE_TRANSPORT, [UInt64(exports[1]), UInt64(base), 1, UInt64(fixed[0]),
                                                        UInt64(core.false_), 0], b))
    # 6. LIFT: ⊤ at the root frame, in its theory, lifted to the session's theory after a declaration enlarged it.
    var t0 = st.engine.nd_row(RULE_TRUTH, [0], b)
    _ = session.declare_type("lift_marker")
    var lifted = st.engine.nd_row(RULE_ND_LIFT, [UInt64(t0)], b)
    var off_site = st.engine.nd_assume(session.base().context(), UInt64(core.true_), b)
    # 7. Sorted type variables (Definition Y-13, LC-10): classes C and D, C a superclass of D (D ≤ C); α^C and β^D.
    var c_pool = st.engine.w[].intern_bytes(String("ref_c").as_bytes(), b)
    var class_c = st.engine.declare_class(UInt64(c_pool.index), List[UInt64](), List[UInt64](), UInt64(core.true_), b).index
    var d_pool = st.engine.w[].intern_bytes(String("ref_d").as_bytes(), b)
    var class_d = st.engine.declare_class(UInt64(d_pool.index), [UInt64(class_c)], List[UInt64](), UInt64(core.true_), b).index
    var a_pool = st.engine.w[].intern_bytes(String("a").as_bytes(), b)
    var alpha = st.engine.sorted_type_variable(UInt64(a_pool.index), [UInt64(class_c)], b)
    var bb_pool = st.engine.w[].intern_bytes(String("bb").as_bytes(), b)
    var beta = st.engine.sorted_type_variable(UInt64(bb_pool.index), [UInt64(class_d)], b)
    var sbase = session.base().context()
    var sorted_first = st.engine.w[].view().top()
    var y_pool = st.engine.w[].intern_bytes(String("y").as_bytes(), b)
    var y = st.engine.nd_fix(sbase, UInt64(y_pool.index), alpha, b)
    var id_a = st.engine.abstraction(UInt64(y[0]), st.engine.variable_term(UInt64(y[0]), b), b)
    var z2_pool = st.engine.w[].intern_bytes(String("z2").as_bytes(), b)
    var z2 = st.engine.nd_fix(sbase, UInt64(z2_pool.index), beta, b)
    var id_b = st.engine.abstraction(UInt64(z2[0]), st.engine.variable_term(UInt64(z2[0]), b), b)
    var refl_a = st.engine.nd_row(RULE_EQ_REFL, [UInt64(sbase), id_a], b)
    var refl_b = st.engine.nd_row(RULE_EQ_REFL, [UInt64(sbase), id_b], b)
    var st_t = st.engine.nd_row(RULE_TRUTH, [UInt64(sbase)], b)
    # ⊤ from (id_a = id_a) ∧ ⊤: α^C lost, its sort {C} a sort hypothesis.
    var lost = st.engine.nd_row(RULE_AND_RIGHT, [UInt64(st.engine.nd_row(RULE_AND_INTRO, [UInt64(refl_a), UInt64(st_t)], b))], b)
    # id_b = id_b from (id_a = id_a) ∧ (id_b = id_b): α^C lost, entailed by β^D's sort (D ≤ C): no sort hypothesis.
    var entailed = st.engine.nd_row(RULE_AND_RIGHT, [UInt64(st.engine.nd_row(RULE_AND_INTRO, [UInt64(refl_a), UInt64(refl_b)], b))], b)
    var sorted_rows: List[UInt32] = [lost, entailed]
    var sorted_end = st.engine.w[].view().top()
    # 7b. A Proven with a sorted parameter (id_α = id_α, α^C), cited by use at α^C itself (the membership α^C : C).
    var sorted_fact = session.prove("ref.sorted_refl", UInt64(refl_a))
    var d_sorted = sorted_fact.declaration()
    var nbase = session.base().context()
    var witnessed_first = st.engine.w[].view().top()
    var use_alpha = st.engine.nd_row(RULE_USE, [UInt64(nbase), UInt64(d_sorted), 1, alpha, 0], b)
    var witnessed_end = st.engine.w[].view().top()
    # 7c. of_class and unconstrain (Definition Y-14): of_class of α^C at C and of β^D at C (D ≤ C); unconstrain of
    # id_α = id_α at α^C, and of id_γ = id_γ at γ^{C,E} (two unrelated classes: the premises' order).
    var e_pool = st.engine.w[].intern_bytes(String("ref_e").as_bytes(), b)
    var class_e = st.engine.declare_class(UInt64(e_pool.index), List[UInt64](), List[UInt64](), UInt64(core.true_), b).index
    var g_pool = st.engine.w[].intern_bytes(String("g").as_bytes(), b)
    var gamma = st.engine.sorted_type_variable(UInt64(g_pool.index), [UInt64(class_c), UInt64(class_e)], b)
    var cbase = session.base().context()
    var w_pool = st.engine.w[].intern_bytes(String("w").as_bytes(), b)
    var wfix = st.engine.nd_fix(cbase, UInt64(w_pool.index), gamma, b)
    var id_g = st.engine.abstraction(UInt64(wfix[0]), st.engine.variable_term(UInt64(wfix[0]), b), b)
    var class_first = st.engine.w[].view().top()
    var class_rows = List[UInt32]()
    class_rows.append(st.engine.nd_row(RULE_ND_OF_CLASS, [UInt64(cbase), alpha, UInt64(class_c)], b))
    class_rows.append(st.engine.nd_row(RULE_ND_OF_CLASS, [UInt64(cbase), beta, UInt64(class_c)], b))
    var refl_a3 = st.engine.nd_row(RULE_EQ_REFL, [UInt64(cbase), id_a], b)
    class_rows.append(st.engine.nd_row(RULE_UNCONSTRAIN, [UInt64(refl_a3), alpha], b))
    var refl_g = st.engine.nd_row(RULE_EQ_REFL, [UInt64(cbase), id_g], b)
    class_rows.append(st.engine.nd_row(RULE_UNCONSTRAIN, [UInt64(refl_g), gamma], b))
    # 7d. A sort lost through an introduced term: ∀E of ⊢ ∀x:bool. ⊤ at of_class_D(TYPE[β^D]) gives ⊤, β^D lost and
    # not entailed (no kept variable): {D} a sort hypothesis (LC-10's introduced terms).
    var oc_d = st.engine.nd_row(RULE_ND_OF_CLASS, [UInt64(cbase), beta, UInt64(class_d)], b)
    var oc_d_term = UInt64(st.engine.w[].view().proof(ProofId(oc_d)).conclusion.index)
    var xb_pool = st.engine.w[].intern_bytes(String("xb").as_bytes(), b)
    var xb = st.engine.nd_fix(cbase, UInt64(xb_pool.index), UInt64(core.prop), b)
    var all_t = st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(xb[0]), UInt64(st.engine.nd_row(RULE_TRUTH, [UInt64(xb[1])], b))], b)
    var term_lost = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(all_t), oc_d_term], b)
    class_rows.append(term_lost)
    # 7d'. A sort lost through a premise's frame (LC-10's inputs, LC-7(5)): ⊤ under an unused x:α^C, exported to the
    # base frame: x generalized away, {C} a sort hypothesis.
    var xa_pool = st.engine.w[].intern_bytes(String("xa").as_bytes(), b)
    var xa = st.engine.nd_fix(cbase, UInt64(xa_pool.index), alpha, b)
    var frame_lost = st.engine.nd_row(RULE_EXPORT, [UInt64(st.engine.nd_row(RULE_TRUTH, [UInt64(xa[1])], b)), UInt64(cbase)], b)
    class_rows.append(frame_lost)
    var class_end = st.engine.w[].view().top()
    # 7e. A witnessed sort (Y-13, LC-10): the type ref_wt an instance of C, its witness ⊢ of_class_C(TYPE[ref_wt])
    # from C's equation (⊢ of_class_C = λ_:itself(α). ⊤ at α := ref_wt, applied to TYPE[ref_wt], turned round, and
    # ⊢ ⊤ rewritten by it); then of_class_C(TYPE[ref_wt]) by and_right from (id_a = id_a) ∧ of_class_C(TYPE[ref_wt]):
    # α^C lost, and the home includes the instance (of_class's used declarations; the frame's theory alone would
    # not, LC-10), so {C} is witnessed there: no sort hypothesis, and the instance is among the declarations.
    _ = session.declare_type("ref_wt")
    var wt_pool = st.engine.w[].intern_bytes(String("ref_wt").as_bytes(), b)
    var wt_op = st.engine.type_operator(UInt64(wt_pool.index), b)
    var wt = st.engine.type_application(wt_op, Span(List[UInt64]()), b)
    var cv = DagCheckView(st.engine.w[].view())
    var predicate = cv.part_head(UInt32(class_c), 1)
    _ = st.engine.definition_theorem(UInt64(predicate), b)
    var c_eq = st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(class_c), 1], b)
    cv = DagCheckView(st.engine.w[].view())
    var c_alpha = UInt64(cv.node_child(cv.node_child(cv.node_child(cv.proof_conclusion(c_eq), 2), 0), 0))
    var c_ops: List[UInt64] = [UInt64(c_eq), 1, c_alpha, wt, 0]
    st.engine.subst_operands(c_ops, b)
    var c_inst = st.engine.nd_row(RULE_SUBST, c_ops, b)
    cv = DagCheckView(st.engine.w[].view())
    var itself = UInt64(cv.node_child(cv.node_child(cv.proof_conclusion(c_inst), 2), 0))
    var type_wt = st.engine.constant_term(UInt64(core.type_), itself, b)
    var c_refl = st.engine.nd_row(RULE_REFL, [type_wt], b)
    var c_app = st.engine.nd_row(RULE_APP_THM, [UInt64(c_inst), UInt64(c_refl), 0], b)
    var c_sym = st.engine.nd_row(RULE_SYM, [UInt64(c_app)], b)
    var c_truth = st.engine.nd_row(RULE_TRUTH, [UInt64(st.engine.top)], b)
    var pp_pool = st.engine.w[].intern_bytes(String("pp").as_bytes(), b)
    var pp = st.engine.variable(UInt64(pp_pool.index), UInt64(core.prop), b)
    var identity = st.engine.abstraction(pp, st.engine.variable_term(pp, b), b)
    var derivations = DerivationsWithError[LibError]()
    var wit_proof = derivations.eq_subst(st.engine, identity, c_sym, c_truth, b)
    var wit_name = st.engine.w[].intern_bytes(String("ref.wt_c").as_bytes(), b)
    var wit = st.engine.named_witness(UInt64(wit_proof), b, name=UInt64(wit_name.index))
    var inst_c = st.engine.declare_instance(wt_op, Span(List[UInt64]()), UInt64(class_c), UInt64(wit.index), b)
    var wbase = session.base().context()
    var wit_first = st.engine.w[].view().top()
    var w_refl = st.engine.nd_row(RULE_EQ_REFL, [UInt64(wbase), id_a], b)
    var w_oc = st.engine.nd_row(RULE_ND_OF_CLASS, [UInt64(wbase), wt, UInt64(class_c)], b)
    var wit_row = st.engine.nd_row(RULE_AND_RIGHT, [UInt64(st.engine.nd_row(RULE_AND_INTRO, [UInt64(w_refl), UInt64(w_oc)], b))], b)
    var wit_end = st.engine.w[].view().top()
    # The kernel's own check of each, through the session.
    var names: List[String] = ["ref.use_t", "ref.use_forall", "ref.use_not", "ref.use_propext", "ref.export_all"]
    for i in range(len(uses)):
        _ = session.prove(names[i], UInt64(uses[i]))
    _ = session.prove(names[4], UInt64(exports[0]))
    var eq_names: List[String] = ["ref.eq_sym", "ref.eq_trans", "ref.eq_apply", "ref.eq_subst"]
    for i in range(len(eqs)):
        _ = session.prove(eq_names[i], UInt64(eqs[i]))
    var v = st.engine.w[].view()
    for r in uses:
        assert_true(reference_check(v, ProofId(r)), String("use row ", r, " accepted"))
    for r in exports:
        assert_true(reference_check(v, ProofId(r)), String("export row ", r, " accepted"))
    for r in eqs:
        assert_true(reference_check(v, ProofId(r)), String("equality row ", r, " accepted"))
    for r in logic:
        assert_true(reference_check(v, ProofId(r)), String("logic row ", r, " accepted"))
    for r in transports:
        assert_true(reference_check(v, ProofId(r)), String("transport row ", r, " accepted"))
    assert_true(reference_check(v, ProofId(t0)), "truth at the root frame accepted")
    assert_true(reference_check(v, ProofId(lifted)), "LIFT accepted")
    for r in sorted_rows:
        assert_true(reference_check(v, ProofId(r)), String("sorted row ", r, " accepted"))
    var lost_sorts = 0
    var lost_deps = v.proof(ProofId(lost)).deps
    for i in range(v.dset_count(lost_deps)):
        if (v.dset_item(lost_deps, i) >> 32) == 2:
            lost_sorts += 1
    assert_equal(lost_sorts, 1, "the lost sort is a sort hypothesis")
    var entailed_deps = v.proof(ProofId(entailed)).deps
    for i in range(v.dset_count(entailed_deps)):
        assert_true((v.dset_item(entailed_deps, i) >> 32) != 2, "an entailed lost sort is no sort hypothesis")
    # The kernel's own check of the sorted section's rows: none refused (the accept side, differentially).
    var ks = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var kv = check_dag_chunk(DagCheckView(v), Chunk(sorted_first, sorted_end), Budget(UInt64.MAX), ks)
    for f in kv.refused:
        print("kernel refused", f)
    assert_true(not kv.stop and len(kv.refused) == 0, "the kernel accepts the sorted rows")
    assert_true(reference_check(v, ProofId(use_alpha)), "use at a sorted parameter accepted")
    var kv2 = check_dag_chunk(DagCheckView(v), Chunk(witnessed_first, witnessed_end), Budget(UInt64.MAX), ks)
    for f in kv2.refused:
        print("kernel refused", f)
    assert_true(not kv2.stop and len(kv2.refused) == 0, "the kernel accepts the sorted use")
    for r in class_rows:
        assert_true(reference_check(v, ProofId(r)), String("class row ", r, " accepted"))
    var kv3 = check_dag_chunk(DagCheckView(v), Chunk(class_first, class_end), Budget(UInt64.MAX), ks)
    for f in kv3.refused:
        print("kernel refused", f)
    assert_true(not kv3.stop and len(kv3.refused) == 0, "the kernel accepts of_class and unconstrain")
    var tl_sorts = 0
    var tl_deps = v.proof(ProofId(term_lost)).deps
    for i in range(v.dset_count(tl_deps)):
        if (v.dset_item(tl_deps, i) >> 32) == 2:
            tl_sorts += 1
    assert_equal(tl_sorts, 1, "a sort lost through an introduced term is a sort hypothesis")
    var fl_sorts = 0
    var fl_deps = v.proof(ProofId(frame_lost)).deps
    for i in range(v.dset_count(fl_deps)):
        if (v.dset_item(fl_deps, i) >> 32) == 2:
            fl_sorts += 1
    assert_equal(fl_sorts, 1, "a sort lost through a premise's frame is a sort hypothesis")
    assert_true(reference_check(v, ProofId(wit_row)), "a witnessed lost sort accepted")
    var kv4 = check_dag_chunk(DagCheckView(v), Chunk(wit_first, wit_end), Budget(UInt64.MAX), ks)
    for f in kv4.refused:
        print("kernel refused", f)
    assert_true(not kv4.stop and len(kv4.refused) == 0, "the kernel accepts the witnessed row")
    var wit_deps = v.proof(ProofId(wit_row)).deps
    var wit_inst = False
    for i in range(v.dset_count(wit_deps)):
        var item = v.dset_item(wit_deps, i)
        assert_true((item >> 32) != 2, "a witnessed lost sort is no sort hypothesis")
        if item == ((UInt64(1) << 32) | UInt64(inst_c.index)):
            wit_inst = True
    assert_true(wit_inst, "the witness's instance joins the declarations")
    assert_true(v.proof(ProofId(lifted)).context != v.proof(ProofId(t0)).context, "a lift to another theory")
    print("reference nd: use (Proven, polymorphic Proven, definition, axiom with terms), export, eq_sym, eq_trans, eq_apply, eq_subst accepted")
    # 3. Refused: another row's conclusion, kept the dependency set.
    # An assume row (a sequent with one hypothesis proposition), made before the mutated rows, so that those are the
    # only rows from `first` on.
    var assumed = st.engine.nd_row(RULE_ASSUME, [UInt64(core.true_)], b)
    var first = st.engine.w[].view().top()
    var refused = List[ProofId]()
    for i in range(len(uses)):
        var other = uses[(i + 1) % len(uses)]
        refused.append(mutated(session, uses[i], v.proof(ProofId(other)).conclusion.index, uses[i]))
    refused.append(mutated(session, exports[0], v.proof(ProofId(exports[1])).conclusion.index, exports[0]))
    refused.append(mutated(session, exports[1], v.proof(ProofId(exports[0])).conclusion.index, exports[1]))
    for i in range(len(logic)):
        var other = logic[(i + 1) % len(logic)]
        if v.proof(ProofId(other)).conclusion != v.proof(ProofId(logic[i])).conclusion:
            refused.append(mutated(session, logic[i], v.proof(ProofId(other)).conclusion.index, logic[i]))
    refused.append(mutated(session, transports[0], v.proof(ProofId(transports[1])).conclusion.index, transports[0]))
    refused.append(mutated(session, transports[1], v.proof(ProofId(transports[0])).conclusion.index, transports[1]))
    # The lost sort dropped (the entailed row's dependency set), and a sort hypothesis added to the entailed row.
    refused.append(mutated(session, lost, v.proof(ProofId(lost)).conclusion.index, entailed))
    refused.append(mutated(session, entailed, v.proof(ProofId(entailed)).conclusion.index, lost))
    # The witnessed row with lost's dependency set (a sort hypothesis, no instance), and lost with the witnessed
    # row's (the instance, no sort hypothesis: lost's home does not include the instance).
    refused.append(mutated(session, wit_row, v.proof(ProofId(wit_row)).conclusion.index, lost))
    refused.append(mutated(session, lost, v.proof(ProofId(lost)).conclusion.index, wit_row))
    for i in range(len(class_rows)):
        var other = class_rows[(i + 1) % len(class_rows)]
        if v.proof(ProofId(other)).conclusion != v.proof(ProofId(class_rows[i])).conclusion:
            refused.append(mutated(session, class_rows[i], v.proof(ProofId(other)).conclusion.index, class_rows[i]))
    # The frame-lost export without its sort hypothesis (the root truth's empty set).
    refused.append(mutated(session, frame_lost, v.proof(ProofId(frame_lost)).conclusion.index, t0))
    # The sorted use with another dependency set (lost's: its sort hypothesis, not the Proven).
    refused.append(mutated(session, use_alpha, v.proof(ProofId(use_alpha)).conclusion.index, lost))
    # LIFT stored at an assume frame of the row's theory instead of its premise's frame rebased to that theory.
    refused.append(mutated(session, lifted, v.proof(ProofId(lifted)).conclusion.index, lifted, context=off_site))
    # A transport that keeps p's hypothesis instead of q's summary (h's dependency set).
    refused.append(mutated(session, transports[0], v.proof(ProofId(transports[0])).conclusion.index, h))
    for i in range(len(eqs)):
        var other = eqs[(i + 1) % len(eqs)]
        refused.append(mutated(session, eqs[i], v.proof(ProofId(other)).conclusion.index, eqs[i]))
    # A use row whose declarations miss d (the export's empty set), and an export that keeps its hypothesis (h's).
    refused.append(mutated(session, uses[0], v.proof(ProofId(uses[0])).conclusion.index, exports[0]))
    refused.append(mutated(session, exports[0], v.proof(ProofId(exports[0])).conclusion.index, h))
    # A natural-deduction row with a nonempty set of hypothesis propositions (an assume row's), and one placed off
    # its site (the export to the base frame, stored in x's frame).
    var v1 = st.engine.w[].view()
    refused.append(mutated(session, uses[0], v1.proof(ProofId(uses[0])).conclusion.index, uses[0], hset_from=assumed))
    refused.append(mutated(session, exports[0], v1.proof(ProofId(exports[0])).conclusion.index, exports[0],
                           context=fixed[1]))
    var v2 = st.engine.w[].view()
    for r in refused:
        assert_false(reference_check(v2, r), String("mutated row ", r.index, " refused"))
    # The kernel's own check of the same rows refuses each of them too (S1's differential check, G16).
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(v2), Chunk(first, v2.top()), Budget(UInt64.MAX), s)
    assert_true(not verdict.stop, "the kernel's check runs to the end")
    var kernel_refused = List[UInt64]()
    for f in verdict.refused:
        assert_true(f.kind != RefusalKind.UNREADY, String("a decided refusal, not UNREADY: ", f))
        if f.row not in kernel_refused:
            kernel_refused.append(f.row)
    assert_equal(len(kernel_refused), Int(v2.top() - first), "the kernel refuses every mutated row")
    print("reference nd: rows with another conclusion, a missing declaration, a kept hypothesis, hypothesis propositions or another frame refused")
    print("test_reference_nd: ok")


def main() raises:
    run()
