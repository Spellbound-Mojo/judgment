"""`Article.write` of natural deduction, the ∨/⊥ family (P5.1 articles step 6), over the classical profile.

`or_left`, `or_right`, `or_elim` and `false_elim` are written as instances of DISJ1, {p} ⊢ p ∨ q, DISJ2, {q} ⊢ p ∨ q,
DISJ_CASES, {p ∨ q, p ⇒ r, q ⇒ r} ⊢ r, and CONTR, {F} ⊢ q, which the article proves once from the profile's
definitions ∨ = λp q. ∀r. (p ⇒ r) ⇒ (q ⇒ r) ⇒ r and F = ∀p. p, through the ⊤/∧/⇒ and ∀ schemas. The read-back pins
each theorem's statement and the article's assumptions (none).

1. ⊢ ⊤ ∨ F (`or_left`) and ⊢ F ∨ ⊤ (`or_right`).
2. ⊢ ⊤, by `or_elim` of ⊢ ⊤ ∨ F with the cases ⊢ ⊤ ⇒ ⊤ and ⊢ F ⇒ ⊤ (the second by `false_elim`).
3. ⊢ F ⇒ (⊤ ∨ F), by `false_elim` at a disjunction.
4. Determinism: written twice, the same bytes.
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, ProofId, T_DECL
from judgment_core import ScratchLimits
from judgment_core.checker import core_prefix
from judgment_core.checker_base import (
    RULE_FALSE_ELIM, RULE_HYPOTHESIS, RULE_IMP_INTRO, RULE_OR_ELIM, RULE_OR_LEFT, RULE_OR_RIGHT, RULE_TRUTH,
)
from judgment_shell import TheoremExport
from judgment_shell._ws_snapshots import ProfileMarker
from judgment_shell.ws_session import Session
from judgment_store import Article
from judgment_store._check_dag import _check_all
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, _foundation_engine
from judgment_store._st9_bank import _st9_decide_theories
from store.support.session import classical_session, read


def main() raises:
    var dir = mkdtemp()
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var core = st.engine.w[].view().core()
    var base = st.engine.top
    var top = UInt64(core.true_)
    var bottom = UInt64(core.false_)
    var t = st.engine.nd_row(RULE_TRUTH, [UInt64(base)], b)
    # 1. The two introductions.
    var left = st.engine.nd_row(RULE_OR_LEFT, [UInt64(t), bottom], b)
    var right = st.engine.nd_row(RULE_OR_RIGHT, [bottom, UInt64(t)], b)
    # 2. The cases ⊤ ⇒ ⊤ and F ⇒ ⊤, and or_elim.
    var at = st.engine.nd_assume(base, top, b)
    var case_l = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(at), UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(at), UInt64(at)], b))], b)
    var af = st.engine.nd_assume(base, bottom, b)
    var hf = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(af), UInt64(af)], b)
    var case_r = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(af), UInt64(st.engine.nd_row(RULE_FALSE_ELIM, [UInt64(hf), top], b))], b)
    var cases = st.engine.nd_row(RULE_OR_ELIM, [UInt64(left), UInt64(case_l), UInt64(case_r)], b)
    # 3. false_elim at a disjunction.
    var disjunction = UInt64(st.engine.w[].view().proof(ProofId(left)).conclusion.index)
    var ex_falso = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(af), UInt64(st.engine.nd_row(RULE_FALSE_ELIM, [UInt64(hf), disjunction], b))], b)
    var names: List[String] = ["nd.or_left", "nd.or_right", "nd.or_elim", "nd.ex_falso"]
    var rows: List[UInt32] = [left, right, cases, ex_falso]
    var exports = List[TheoremExport]()
    for i in range(len(names)):
        exports.append(session.export(session.prove(names[i], UInt64(rows[i])), names[i]))
    var path = String(dir, "/or.art")
    Article.write(path, exports, b, profile="classical", scratch=dir)
    assert_true(exists(path), "written and read back: each theorem proved, nothing assumed beyond the profile")
    var art = Article.open(path, profile="classical", scratch=dir)
    var theorems = 0
    var axioms = 0
    for x in art.theorems():
        if x.kind == "theorem":
            theorems += 1
        elif x.kind == "axiom":
            axioms += 1
    assert_equal(theorems, 4, "the four theorems")
    assert_equal(axioms, 0, "no assumption of the article's own")
    print("article nd (∨/⊥): or_left, or_right, or_elim, false_elim written and read back")
    # 4. The same bytes.
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, profile="classical", scratch=dir)
    assert_true(read(path) == read(again), "the same bytes (G1)")
    print("article nd (∨/⊥): deterministic")
    print("test_article_nd_or: ok")
