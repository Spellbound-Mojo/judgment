"""`Article.write` of natural deduction's `transport` (Theorem D-5, K1.12; P5.1 articles step 14), classical profile.

Transport is OpenTheory's `subst` of the map's locals (simultaneous, hypotheses included), then `proveHyp` of each
hypothesis the premise uses by its pair's judgment.

1. fix x; assume x; the hypothesis x, moved to the base with x ↦ F ⇒ F and the assumption discharged by
   ⊢ F ⇒ F (`imp_intro` of the hypothesis F): ⊢ F ⇒ F.
2. fix x; assume x ∧ ⊤; `and_left` gives x, moved with x ↦ ⊤ and the assumption discharged by ⊢ ⊤ ∧ ⊤: ⊢ ⊤.
3. fix g : bool → bool; assume g ⊤; `and_intro` of the hypothesis and ⊤ gives g ⊤ ∧ ⊤, moved with g ↦ λz. z and the
   assumption discharged by ⊢ ⊤: `subst` leaves (λz. z) ⊤ in the hypothesis and the conclusion, which the writer
   β-normalizes to the rule's canonical ⊤ and ⊤ ∧ ⊤ (S4's review).
Written and read back; written twice, the same bytes.
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, HeadId, NodeId
from judgment_core.checker_base import (
    RULE_AND_INTRO, RULE_AND_LEFT, RULE_HYPOTHESIS, RULE_IMP_INTRO, RULE_TRANSPORT, RULE_TRUTH,
)
from judgment_shell import TheoremExport
from judgment_store import Article
from store.support.session import classical_session, read


def main() raises:
    var dir = mkdtemp()
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var core = st.engine.w[].view().core()
    var base = session.base().context()
    var x_pool = st.engine.w[].intern_bytes(String("x").as_bytes(), b)
    var fixed = st.engine.nd_fix(base, UInt64(x_pool.index), UInt64(core.prop), b)
    var x = st.engine.variable_term(UInt64(fixed[0]), b)
    # 1. x under x, moved with x ↦ F ⇒ F.
    var ax = st.engine.nd_assume(fixed[1], x, b)
    var hyp = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(ax), UInt64(ax)], b)
    var af = st.engine.nd_assume(base, UInt64(core.false_), b)
    var ff = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(af), UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(af), UInt64(af)], b))], b)
    var f_imp_f = UInt64(st.engine.w[].intern_node(HeadId(core.imp), 0, [NodeId(core.false_), NodeId(core.false_)], b).index)
    var moved = st.engine.nd_row(RULE_TRANSPORT, [UInt64(hyp), UInt64(base), 1, UInt64(fixed[0]), f_imp_f, 1, UInt64(ax), UInt64(ff)], b)
    # 2. and_left under x ∧ ⊤, moved with x ↦ ⊤.
    var conj = UInt64(st.engine.w[].intern_node(HeadId(core.and_), 0, [NodeId(UInt32(x)), NodeId(core.true_)], b).index)
    var ac = st.engine.nd_assume(fixed[1], conj, b)
    var left = st.engine.nd_row(RULE_AND_LEFT, [UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(ac), UInt64(ac)], b))], b)
    var t = st.engine.nd_row(RULE_TRUTH, [UInt64(base)], b)
    var tt = st.engine.nd_row(RULE_AND_INTRO, [UInt64(t), UInt64(t)], b)
    var moved_and = st.engine.nd_row(RULE_TRANSPORT, [UInt64(left), UInt64(base), 1, UInt64(fixed[0]), UInt64(core.true_), 1, UInt64(ac), UInt64(tt)], b)
    # 3. g ↦ λz. z, applied in the hypothesis and the conclusion.
    var fun = UInt64(st.engine.w[].intern_node(HeadId(core.arrow), 0, [NodeId(core.prop), NodeId(core.prop)], b).index)
    var g_pool = st.engine.w[].intern_bytes(String("g").as_bytes(), b)
    var gfix = st.engine.nd_fix(base, UInt64(g_pool.index), fun, b)
    var g_top = st.engine.application(st.engine.variable_term(UInt64(gfix[0]), b), UInt64(core.true_), b)
    var ag = st.engine.nd_assume(gfix[1], g_top, b)
    var g_and = st.engine.nd_row(RULE_AND_INTRO, [UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(ag), UInt64(ag)], b)), UInt64(t)], b)
    var z_pool = st.engine.w[].intern_bytes(String("z").as_bytes(), b)
    var z = st.engine.variable(UInt64(z_pool.index), UInt64(core.prop), b)
    var ident = st.engine.abstraction(z, st.engine.variable_term(z, b), b)
    var moved_beta = st.engine.nd_row(RULE_TRANSPORT, [UInt64(g_and), UInt64(base), 1, UInt64(gfix[0]), ident, 1, UInt64(ag), UInt64(t)], b)
    var exports = List[TheoremExport]()
    exports.append(session.export(session.prove("nd.transport", UInt64(moved)), "nd.transport"))
    exports.append(session.export(session.prove("nd.transport_and", UInt64(moved_and)), "nd.transport_and"))
    exports.append(session.export(session.prove("nd.transport_beta", UInt64(moved_beta)), "nd.transport_beta"))
    var path = String(dir, "/transport.art")
    Article.write(path, exports, b, profile="classical", scratch=dir)
    assert_true(exists(path), "written and read back")
    var art = Article.open(path, profile="classical", scratch=dir)
    var theorems = 0
    var axioms = 0
    for th in art.theorems():
        if th.kind == "theorem":
            theorems += 1
        elif th.kind == "axiom":
            axioms += 1
    assert_equal(theorems, 3, "⊢ F ⇒ F, ⊢ ⊤ and ⊢ ⊤ ∧ ⊤")
    assert_equal(axioms, 0, "no assumption of the article's own")
    print("article nd transport: locals substituted and hypotheses discharged, written and read back")
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, profile="classical", scratch=dir)
    assert_true(read(path) == read(again), "the same bytes (G1)")
    print("article nd transport: deterministic")
