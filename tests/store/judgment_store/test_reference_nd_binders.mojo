"""The independent reference check of `imp_intro`, `imp_elim`, `forall_intro`, `forall_elim`, `eq_refl`,
`eq_abstract` and `convert` (P3, G16), written from the local-checking page by an author who has not read the
kernel's checker.

Rows the construction engine made, each accepted by `reference_check`; then the same rows with a stored field or an
operand changed, each refused.

1. `imp_intro`: ⊢ ⊤ ⇒ ⊤ and ⊢ F ⇒ F from the base frame, and x ⇒ x discharged at x's own frame (the site is the
   assume frame's parent, x's frame).
2. `forall_intro`: ⊢ ∀x. x ⇒ x, generalizing x (the site is the base frame).
3. `forall_elim` of it at ⊤ (⊢ ⊤ ⇒ ⊤) and at the local x (placed at x's frame by the term's scope).
4. `imp_elim`: ⊢ ⊤ from ⊢ ⊤ ⇒ ⊤ and ⊢ ⊤; x ⊢ x from x ⇒ x and the hypothesis x (H = {h}).
5. `eq_refl` of ⊤ at the base frame and of x at x's frame; `eq_abstract` of the latter: ⊢ (λx. x) = (λx. x).
6. `convert`: ⊢ F ⇒ F to ⊢ ¬F unfolding ¬, and ⊢ ⊤ to itself with ¬ in U (U joins the declarations).
7. Refused: each row with another row's conclusion; `imp_intro` discharging a frame that is not e(Γ_p);
   `forall_intro` and `eq_abstract` generalizing a local whose frame is not e(Γ_p); `forall_elim` at a term of
   another type; `imp_elim` with its premises swapped; `convert` with ¬ left out of U; `convert` whose U names a
   declaration that is not a transparent definition.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagView, DeclId, NodeId, ProofId, T_DECL
from judgment_core import ScratchLimits
from judgment_core.checker import core_prefix
from judgment_core.checker_base import (
    RULE_CONVERT, RULE_EQ_ABSTRACT, RULE_EQ_REFL, RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_ELIM,
    RULE_IMP_INTRO, RULE_TRUTH,
)
from judgment_core.testing.reference_checker import reference_check
from judgment_shell._ws_snapshots import ProfileMarker
from judgment_shell.ws_session import Session
from judgment_store._check_dag import _check_all
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, _foundation_engine
from judgment_store._st9_bank import _st9_decide_theories
from termbank.dag import DagWriter
from store.support.session import classical_session


def decl_named(view: DagView, name: String) raises -> UInt32:
    for d in range(Int(view.count[T_DECL]())):
        var bytes = List[UInt8]()
        view.append_bytes(view.decl(DeclId(UInt32(d))).name, bytes)
        if String(unsafe_from_utf8=bytes) == name:
            return UInt32(d)
    raise Error(String("no declaration ", name))


def operands(view: DagView, row: UInt32) raises -> List[UInt32]:
    var ops = List[UInt32]()
    for i in range(Int(view.proof_ops_count(ProofId(row)))):
        ops.append(view.proof_operand(ProofId(row), i))
    return ops^


def raw(session: Session, row: UInt32, ops: List[UInt32], conclusion: UInt32) raises -> ProofId:
    # The row with these operands and this conclusion, its other fields kept, interned raw: never checked.
    var b = Budget(UInt64.MAX)
    ref st = session._state[]
    var v = st.engine.w[].view()
    var r = v.proof(ProofId(row))
    return st.engine.w[].intern_proof(r.rule, Span(ops), NodeId(conclusion), r.hyps, r.deps, r.context, r.signature,
                                      r.home, b)


def run() raises:
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var view = st.engine.w[].view()
    var core = view.core()
    var base = UInt64(session.base().context())
    var top = UInt64(core.true_)
    var bottom = UInt64(core.false_)
    var negation = decl_named(view, "core.not")
    assert_true((view.decl_flags(DeclId(negation)) & 0x10) != 0, "¬ is a transparent definition")
    var truth = st.engine.nd_row(RULE_TRUTH, [base], b)
    # 1. imp_intro
    var at = st.engine.nd_assume(UInt32(base), top, b)
    var tt = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(at), UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(at), UInt64(at)], b))], b)
    var af = st.engine.nd_assume(UInt32(base), bottom, b)
    var ff = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(af), UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(af), UInt64(af)], b))], b)
    var x_pool = st.engine.w[].intern_bytes(String("x").as_bytes(), b)
    var fixed = st.engine.nd_fix(UInt32(base), UInt64(x_pool.index), UInt64(core.prop), b)
    var x = st.engine.variable_term(UInt64(fixed[0]), b)
    var ax = st.engine.nd_assume(fixed[1], x, b)
    var hx = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(ax), UInt64(ax)], b)
    var xx = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(ax), UInt64(hx)], b)
    # 2. forall_intro; 3. forall_elim
    var all_xx = st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(fixed[0]), UInt64(xx)], b)
    var at_top = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(all_xx), top], b)
    var at_x = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(all_xx), x], b)
    # 4. imp_elim
    var mp_top = st.engine.nd_row(RULE_IMP_ELIM, [UInt64(tt), UInt64(truth)], b)
    var mp_x = st.engine.nd_row(RULE_IMP_ELIM, [UInt64(xx), UInt64(hx)], b)
    # 5. eq_refl, eq_abstract
    var refl_top = st.engine.nd_row(RULE_EQ_REFL, [base, top], b)
    var refl_x = st.engine.nd_row(RULE_EQ_REFL, [UInt64(fixed[1]), x], b)
    var abs_x = st.engine.nd_row(RULE_EQ_ABSTRACT, [UInt64(fixed[0]), UInt64(refl_x)], b)
    # 6. convert
    var not_head = view.head_of(DeclId(negation), 0).value()
    var not_c = st.engine.w[].intern_node(not_head, 0, List[NodeId](), b)
    var not_f = st.engine.application(UInt64(not_c.index), bottom, b)
    var unfolded = st.engine.nd_row(RULE_CONVERT, [UInt64(ff), not_f, 1, UInt64(negation)], b)
    var same = st.engine.nd_row(RULE_CONVERT, [UInt64(truth), top, 1, UInt64(negation)], b)
    # The kernel's own check of the closed ones, through the session.
    var closed: List[UInt32] = [tt, ff, all_xx, at_top, mp_top, abs_x, unfolded, same]
    for i in range(len(closed)):
        _ = session.prove(String("ref.binders_", i), UInt64(closed[i]))
    var accepted: List[UInt32] = [tt, ff, xx, all_xx, at_top, at_x, mp_top, mp_x, refl_top, refl_x, abs_x, unfolded, same]
    var v = st.engine.w[].view()
    for r in accepted:
        assert_true(reference_check(v, ProofId(r)), String("row ", r, " accepted"))
    print("reference nd binders: imp_intro, forall_intro, forall_elim, imp_elim, eq_refl, eq_abstract, convert accepted")
    # 7. Refused: another row's conclusion, the rest kept.
    var refused = List[ProofId]()
    for i in range(len(accepted)):
        var mine = v.proof(ProofId(accepted[i])).conclusion
        for j in range(1, len(accepted)):
            var other = v.proof(ProofId(accepted[(i + j) % len(accepted)])).conclusion
            if other != mine:
                refused.append(raw(session, accepted[i], operands(v, accepted[i]), other.index))
                break
    # Targeted operands, the stored conclusion kept.
    var c = v.proof(ProofId(tt)).conclusion.index
    refused.append(raw(session, tt, [af, operands(v, tt)[1]], c))  # discharges F's frame, not e(Γ_p)
    var z_pool = st.engine.w[].intern_bytes(String("z").as_bytes(), b)
    var other_fix = st.engine.nd_fix(UInt32(base), UInt64(z_pool.index), UInt64(core.prop), b)
    refused.append(raw(session, all_xx, [other_fix[0], xx], v.proof(ProofId(all_xx)).conclusion.index))
    refused.append(raw(session, abs_x, [other_fix[0], refl_x], v.proof(ProofId(abs_x)).conclusion.index))
    refused.append(raw(session, at_top, [all_xx, UInt32(st.engine.abstraction(UInt64(fixed[0]), x, b))],
                       v.proof(ProofId(at_top)).conclusion.index))  # λx. x : Prop → Prop, not Prop
    refused.append(raw(session, mp_top, [truth, tt], v.proof(ProofId(mp_top)).conclusion.index))
    refused.append(raw(session, unfolded, [ff, UInt32(not_f), 0], v.proof(ProofId(unfolded)).conclusion.index))
    var propext = st.engine.core_axiom("core.propext", b).index
    refused.append(raw(session, unfolded, [ff, UInt32(not_f), 1, propext], v.proof(ProofId(unfolded)).conclusion.index))
    var v2 = st.engine.w[].view()
    for r in refused:
        assert_false(reference_check(v2, r), String("mutated row ", r.index, " refused"))
    print("reference nd binders: other conclusions, wrong discharged entries, an ill-typed instance, swapped premises",
          "and wrong unfolding sets refused")
    print("test_reference_nd_binders: ok")


def main() raises:
    run()
