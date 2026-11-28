"""`Article.write` of natural deduction's `export` (Theorem D-4, K1.9; P5.1 articles step 14), over the classical profile.

The writer walks the premise's chain as the checker does, innermost first: each hypothesis the premise uses is
discharged (DISCH, as `imp_intro`), each local it uses generalized (GEN, as `forall_intro`); unused entries are skipped.

1. fix x; assume x; assume ⊤ (unused); the hypothesis x under both, exported to the base: ⊢ ∀x. x ⇒ x, ⊤ skipped.
2. The same hypothesis exported to x's fix frame (x ⇒ x under x), then that exported to the base: the same theorem.
3. fix x; assume x ∧ ⊤; `and_left` gives x, exported to the base: ⊢ ∀x. (x ∧ ⊤) ⇒ x.
Each written and read back; written twice, the same bytes.
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, HeadId, NodeId
from judgment_core.checker_base import RULE_AND_LEFT, RULE_EXPORT, RULE_HYPOTHESIS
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
    var base = UInt64(session.base().context())
    var x_pool = st.engine.w[].intern_bytes(String("x").as_bytes(), b)
    var fixed = st.engine.nd_fix(UInt32(base), UInt64(x_pool.index), UInt64(core.prop), b)
    var x = st.engine.variable_term(UInt64(fixed[0]), b)
    # 1. x under an unused ⊤, exported to the base.
    var ax = st.engine.nd_assume(fixed[1], x, b)
    var at = st.engine.nd_assume(ax, UInt64(core.true_), b)
    var hyp = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(at), UInt64(ax)], b)
    var whole = st.engine.nd_row(RULE_EXPORT, [UInt64(hyp), base], b)
    # 2. To x's fix frame, then to the base.
    var inner = st.engine.nd_row(RULE_EXPORT, [UInt64(hyp), UInt64(fixed[1])], b)
    var twice = st.engine.nd_row(RULE_EXPORT, [UInt64(inner), base], b)
    # 3. and_left under x ∧ ⊤.
    var conj = UInt64(st.engine.w[].intern_node(HeadId(core.and_), 0, [NodeId(UInt32(x)), NodeId(core.true_)], b).index)
    var ac = st.engine.nd_assume(fixed[1], conj, b)
    var left = st.engine.nd_row(RULE_AND_LEFT, [UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(ac), UInt64(ac)], b))], b)
    var conj_export = st.engine.nd_row(RULE_EXPORT, [UInt64(left), base], b)
    var exports = List[TheoremExport]()
    exports.append(session.export(session.prove("nd.export", UInt64(whole)), "nd.export"))
    exports.append(session.export(session.prove("nd.export_twice", UInt64(twice)), "nd.export_twice"))
    exports.append(session.export(session.prove("nd.export_and", UInt64(conj_export)), "nd.export_and"))
    var path = String(dir, "/export.art")
    Article.write(path, exports, b, profile="classical", scratch=dir)
    assert_true(exists(path), "written and read back")
    var art = Article.open(path, profile="classical", scratch=dir)
    var theorems = 0
    var axioms = 0
    for t in art.theorems():
        if t.kind == "theorem":
            theorems += 1
        elif t.kind == "axiom":
            axioms += 1
    assert_equal(theorems, 2, "∀x. x ⇒ x (twice) and ∀x. (x ∧ ⊤) ⇒ x")
    assert_equal(axioms, 0, "no assumption of the article's own")
    print("article nd export: discharged and generalized, an unused hypothesis skipped, written and read back")
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, profile="classical", scratch=dir)
    assert_true(read(path) == read(again), "the same bytes (G1)")
    print("article nd export: deterministic")
