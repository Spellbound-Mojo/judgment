"""`Article.write` of `use` and `convert` rows (P5.1 articles step 8), over the classical profile.

A `use` row of a declaration's fact (an axiom's or a theorem's statement, a definition's or an instance definition's
equation, a specification's or a type definition's fact) is written as an `axiom` of the fact, which the read-back
resolves to the declaration's provider: an import's, the profile's or the core's. `convert` to its premise's claim
(always so with no definition unfolded) is the premise's theorem; a conversion to another term is ⊢ A = D_U(A) and
⊢ Q = D_U(Q), by δ for U and β, joined.

1. Every transparent definition of the core and the profile (¬, ⇔, ∃, ∃!, cond; three of them polymorphic) cited
   by `defineConst` and turned by `sym`: written and read back, nothing assumed beyond the profile.
2. `convert` of ⊢ ⊤ to itself, with ¬ unfolded and with nothing unfolded, conjoined with ⊤: written and read back.
3. `convert` of ⊢ F ⇒ F to ⊢ ¬F, unfolding ¬ (δ, then β), and of ⊢ ∃ = ∃ at bool to ∃'s equation at bool (δ at the
   type instance α := bool, by `subst` of the equation): written and read back (P5.1 articles step 9).
4. A sequent premise with a hypothesis ({⊤} ⊢ ⊤ by `assume`, read by `and_intro` as its closure ⊤ ⇒ ⊤): written and
   read back, the closure by DISCH (P5.1 articles step 11).
5. Determinism: written twice, the same bytes.
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagView, DagBank, DagWriter, DeclId, DECL_DEFINITION, NodeId, ProofId, T_DECL
from judgment_core import ScratchLimits
from judgment_core.checker import core_prefix
from judgment_core.checker_base import (
    RULE_AND_INTRO, RULE_ASSUME, RULE_CONVERT, RULE_DEFINE_CONST, RULE_HYPOTHESIS, RULE_IMP_INTRO, RULE_REFL, RULE_SUBST, RULE_SYM, RULE_TRUTH,
)
from judgment_shell import TheoremExport
from judgment_shell._ws_snapshots import ProfileMarker
from judgment_shell.ws_session import Session
from judgment_store import Article, StoreErrorKind
from judgment_store._check_dag import _check_all
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, _foundation_engine
from judgment_store._st9_bank import _st9_decide_theories
from store.support.session import classical_session, name_of, read


def main() raises:
    var dir = mkdtemp()
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var view = st.engine.w[].view()
    # ¬, found first. Natural-deduction rows are authored over the session's base frame, not the engine's top, which
    # exports and citations move.
    var negation = -1
    for d in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(d))) == DECL_DEFINITION and name_of(view, d) == "core.not":
            negation = d
    assert_true(negation >= 0, "¬ is a transparent definition")
    var exports = List[TheoremExport]()
    # 2. convert of ⊢ ⊤ to itself, with ¬ unfolded and with nothing unfolded.
    var base = session.base().context()
    var t = st.engine.nd_row(RULE_TRUTH, [UInt64(base)], b)
    var top = UInt64(st.engine.w[].view().core().true_)
    var same_unfolded = st.engine.nd_row(RULE_CONVERT, [UInt64(t), top, 1, UInt64(negation)], b)
    var same_plain = st.engine.nd_row(RULE_CONVERT, [UInt64(same_unfolded), top, 0], b)
    var both = st.engine.nd_row(RULE_AND_INTRO, [UInt64(same_plain), UInt64(t)], b)
    # 3 (its rows). ⊢ F ⇒ F converted to ⊢ ¬F, unfolding ¬: another term.
    var bottom = UInt64(st.engine.w[].view().core().false_)
    var af = st.engine.nd_assume(base, bottom, b)
    var ff = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(af), UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(af), UInt64(af)], b))], b)
    var not_head = view.head_of(DeclId(UInt32(negation)), 0).value()
    var not_c = st.engine.w[].intern_node(not_head, 0, List[NodeId](), b)
    var not_f = st.engine.application(UInt64(not_c.index), bottom, b)
    var unfolded = st.engine.nd_row(RULE_CONVERT, [UInt64(ff), not_f, 1, UInt64(negation)], b)
    # 3b (its rows). A δ at a polymorphic definition's type instance: ∃'s equation at bool by subst, ⊢ ∃ = b[α := bool];
    # ⊢ ∃ = ∃ at bool converted to it, unfolding ∃ (δ by ∃'s equation at α := bool, on both sides).
    var existential = -1
    for d in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(d))) == DECL_DEFINITION and name_of(view, d) == "core.exists":
            existential = d
    assert_true(existential >= 0, "∃ is a transparent definition")
    var ex_row = st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(existential), 0], b)
    var alpha = UInt64(view.decl_operand(DeclId(UInt32(existential)), 5))
    var prop = UInt64(view.core().prop)
    var ex_bool = st.engine.nd_row(RULE_SUBST, [UInt64(ex_row), 1, alpha, prop, 0], b)
    var cv = st.engine.w[].view()
    var ex_eq = UInt64(cv.proof(ProofId(ex_bool)).conclusion.index)
    var ex_const = UInt64(cv.child(NodeId(UInt32(ex_eq)), 1).index)
    var ex_refl = st.engine.nd_row(RULE_REFL, [ex_const], b)
    var ex_unfolded = st.engine.nd_row(RULE_CONVERT, [UInt64(ex_refl), ex_eq, 1, UInt64(existential)], b)
    # 4 (its rows). A sequent premise with a hypothesis, {⊤} ⊢ ⊤ by assume, read by and_intro as its closure ⊤ ⇒ ⊤.
    var assumed = st.engine.nd_row(RULE_ASSUME, [top], b)
    var hypothetical = st.engine.nd_row(RULE_AND_INTRO, [UInt64(assumed), UInt64(t)], b)
    exports.append(session.export(session.prove("use.convert", UInt64(both)), "use.convert"))
    exports.append(session.export(session.prove("use.unfolded", UInt64(unfolded)), "use.unfolded"))
    exports.append(session.export(session.prove("use.unfolded_poly", UInt64(ex_unfolded)), "use.unfolded_poly"))
    exports.append(session.export(session.prove("use.hypothetical", UInt64(hypothetical)), "use.hypothetical"))
    # 1. Each transparent definition, cited and turned around.
    var cited = List[String]()
    for d in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(d))) != DECL_DEFINITION:
            continue
        var name = name_of(view, d)
        cited.append(name)
        var row = st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(d), 0], b)
        var export = String("use.definition_", len(cited))
        exports.append(session.export(session.prove(export, UInt64(st.engine.nd_row(RULE_SYM, [UInt64(row)], b))), export))
    assert_equal(len(cited), 5, "¬, ⇔, ∃, ∃! and cond")
    var path = String(dir, "/use.art")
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
    assert_equal(theorems, 9, "the nine theorems")
    assert_equal(axioms, 0, "no assumption of the article's own")
    print("article use: definitions cited; convert by δ and β and at a type instance; a hypothesis's closure: written and read back")
    # 5. The same bytes.
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, profile="classical", scratch=dir)
    assert_true(read(path) == read(again), "the same bytes (G1)")
    print("article use: deterministic")
    print("test_article_use: ok")
