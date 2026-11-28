"""`Article.write` of natural deduction, the ⊤/∧/⇒ family (P5.1 articles step 4), over the classical profile.

The rules `truth`, `hypothesis`, `and_intro`, `and_left`, `and_right`, `imp_intro` and `imp_elim` are written as
instances of schemas the article proves once from the profile's definitions of T, ∧ and ⇒ (HOL Light's TRUTH, CONJ,
CONJUNCT1/2, DISCH and MP), and read back through the checking converter, which pins each theorem's statement and
the article's assumptions (none: the definitions resolve to the profile).

1. ⊢ ⊤ (`truth`).
2. ⊢ ⊤ ∧ ⊤, by `imp_elim` of ⊢ (⊤ ∧ ⊤) ⇒ (⊤ ∧ ⊤) (`imp_intro` of an assumption, its conjuncts by `and_left` and
   `and_right`, rejoined by `and_intro`) and ⊤ ∧ ⊤ (`and_intro` of two `truth`s): every rule of the family.
3. Determinism: written twice, the same bytes.
4. A vacuous discharge: ⊢ (⊤ ∧ ⊤) ⇒ ⊤ by `imp_intro` of `truth` under the assumption, which it does not use.
5. A schema derivation missing a step (TRUTH without its `sym`) is refused by the read-back, and no file is left.
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, ProofId, T_DECL
from judgment_core import ScratchLimits
from judgment_core.checker import core_prefix
from judgment_core.checker_base import (
    RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_HYPOTHESIS, RULE_IMP_ELIM, RULE_IMP_INTRO, RULE_TRUTH,
)
from judgment_shell import TheoremExport
from judgment_shell._ws_snapshots import ProfileMarker
from judgment_shell.ws_session import Session
from judgment_store import Article, Library, StoreErrorKind
from judgment_store.article_source import _write_article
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
    var base = st.engine.top
    # 1. ⊢ ⊤
    var t = st.engine.nd_row(RULE_TRUTH, [UInt64(base)], b)
    var truth = session.prove("nd.truth", UInt64(t))
    # 2. ⊢ ⊤ ∧ ⊤ through every rule of the family.
    var tt = st.engine.nd_row(RULE_AND_INTRO, [UInt64(t), UInt64(t)], b)
    var tt_prop = st.engine.w[].view().proof(ProofId(tt)).conclusion.index
    var a = st.engine.nd_assume(base, UInt64(tt_prop), b)
    var h = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(a), UInt64(a)], b)
    var l = st.engine.nd_row(RULE_AND_LEFT, [UInt64(h)], b)
    var r = st.engine.nd_row(RULE_AND_RIGHT, [UInt64(h)], b)
    var c = st.engine.nd_row(RULE_AND_INTRO, [UInt64(l), UInt64(r)], b)
    var i = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(a), UInt64(c)], b)
    var e = st.engine.nd_row(RULE_IMP_ELIM, [UInt64(i), UInt64(tt)], b)
    var family = session.prove("nd.family", UInt64(e))
    var exports = List[TheoremExport]()
    exports.append(session.export(truth, "nd.truth"))
    exports.append(session.export(family, "nd.family"))
    var path = String(dir, "/nd.art")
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
    assert_equal(theorems, 2, "the two theorems")
    var text = read(path)
    for cmd in ["subst", "proveHyp", "deductAntisym", "absThm", "betaConv", "axiom"]:
        assert_true(String("\n", cmd, "\n") in text, String("the schemas' derivations use ", cmd))
    print("article nd: ", text.byte_length(), "bytes")
    assert_equal(axioms, 0, "no assumption of the article's own")
    print("article nd (⊤/∧/⇒): truth, hypothesis, and_intro/left/right, imp_intro/elim written and read back")
    # 3. The same bytes.
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, profile="classical", scratch=dir)
    assert_true(read(path) == read(again), "the same bytes (G1)")
    print("article nd: deterministic")
    # 4. DISCH of an assumption the premise does not use.
    var t_under = st.engine.nd_row(RULE_TRUTH, [UInt64(a)], b)
    var vacuous = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(a), UInt64(t_under)], b)
    var v_exports = List[TheoremExport]()
    v_exports.append(session.export(session.prove("nd.vacuous", UInt64(vacuous)), "nd.vacuous"))
    var v_path = String(dir, "/vacuous.art")
    Article.write(v_path, v_exports, b, profile="classical", scratch=dir)
    assert_true(exists(v_path), "a vacuous discharge, written and read back")
    print("article nd: a vacuous discharge")
    # 5. A corrupted schema step.
    var c_path = String(dir, "/corrupt.art")
    var refused = False
    try:
        _write_article(c_path, exports, b, profile="classical", scratch=dir, corrupt=True)
    except e:
        refused = e.kind == StoreErrorKind.KERNEL or e.kind == StoreErrorKind.LIBRARY
        print("corrupted schema refused:", e)
    assert_true(refused, "a schema step missing is refused by the read-back")
    assert_false(exists(c_path), "no file")
    print("test_article_nd_imp: ok")
