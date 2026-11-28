"""`Article.write` of natural deduction, ξ (`eq_abstract`; P5.1 articles step 7), over the classical profile.

ξ is OpenTheory's `absThm`: Γ ⊢ a = b gives Γ ⊢ (λx. a) = (λx. b), with x not free in Γ by the rule's eigenvariable
condition; it needs no schema. A natural-deduction row reads a sequent premise as its closure (Definition LC-21(1));
the writer proves the closure: each hypothesis discharged, each local generalized.

1. ⊢ (λx. x) = (λx. x): x = x in x's fix frame from the core's propext at (x, x) and x ⇒ x twice, then ξ.
   ⊢ (λf. f ⊤) = (λf. f ⊤): `eq_refl` of f ⊤ in f's fix frame (written as `refl`; P5.1 articles step 10), then ξ.
2. Determinism: written twice, the same bytes.
3. Sequent premises read as their closures (P5.1 articles step 11): ⊢ y = y for a local y, read as ∀y. y = y, and
   {y} ⊢ y, read as ∀y. y ⇒ y, each instantiated at ⊤; {y, z} ⊢ y = z (two hypotheses, two locals, in the kernel's
   orders), instantiated at ⊤ and F: written and read back.
4. {⊤ ⇒ F, F ⇒ ⊤} ⊢ …, by `deductAntisym` of the two assumptions taken in either order, read by `and_intro` as its
   closure: the hypotheses are discharged in the closure's structural order (the engine's `claim`), not their ids'.
   (A writer discharging them in id order fails this case at read-back.)
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, HeadId, NodeId, ProofId, T_DECL
from judgment_core import ScratchLimits
from judgment_core.checker import core_prefix
from judgment_core.checker_base import (
    RULE_AND_INTRO, RULE_ASSUME, RULE_AXIOM, RULE_DEDUCT_ANTISYM, RULE_EQ_ABSTRACT, RULE_EQ_REFL, RULE_TRUTH, RULE_FORALL_ELIM, RULE_HYPOTHESIS, RULE_IMP_ELIM, RULE_IMP_INTRO, RULE_REFL,
)
from judgment_shell import TheoremExport
from judgment_shell._ws_snapshots import ProfileMarker
from judgment_shell.ws_session import Session
from judgment_store import Article, StoreErrorKind
from judgment_store._check_dag import _check_all
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, _foundation_engine
from judgment_store._st9_bank import _st9_decide_theories
from store.support.session import classical_session, read


def two_hypotheses(dir: String, swapped: Bool) raises:
    # {⊤ ⇒ F, F ⇒ ⊤} ⊢ … = … by deductAntisym of two assumptions, read by and_intro as its closure h₁ ⇒ h₂ ⇒ … in
    # the structural order. The writer's bank is the export's replay, which makes nodes in the order the proof first
    # mentions them: assuming the two in either order makes their ids disagree with the structural order in one run.
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var core = st.engine.w[].view().core()
    var tf = st.engine.w[].intern_node(HeadId(core.imp), 0, [NodeId(core.true_), NodeId(core.false_)], b).index
    var ft = st.engine.w[].intern_node(HeadId(core.imp), 0, [NodeId(core.false_), NodeId(core.true_)], b).index
    var a1 = st.engine.nd_row(RULE_ASSUME, [UInt64(ft if swapped else tf)], b)
    var a2 = st.engine.nd_row(RULE_ASSUME, [UInt64(tf if swapped else ft)], b)
    var two = st.engine.nd_row(RULE_DEDUCT_ANTISYM, [UInt64(a1), UInt64(a2)], b)
    var t = st.engine.nd_row(RULE_TRUTH, [UInt64(session.base().context())], b)
    var both = st.engine.nd_row(RULE_AND_INTRO, [UInt64(two), UInt64(t)], b)
    var exports = List[TheoremExport]()
    exports.append(session.export(session.prove("nd.two_hypotheses", UInt64(both)), "nd.two_hypotheses"))
    var path = String(dir, "/two", "_swapped" if swapped else "", ".art")
    Article.write(path, exports, b, profile="classical", scratch=dir)
    assert_true(exists(path), "written and read back")


def main() raises:
    var dir = mkdtemp()
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var core = st.engine.w[].view().core()
    var base = st.engine.top
    # 1. x = x under x by propext, then ξ.
    var x_pool = st.engine.w[].intern_bytes(String("x").as_bytes(), b)
    var fixed = st.engine.nd_fix(base, UInt64(x_pool.index), UInt64(core.prop), b)
    var x = st.engine.variable_term(UInt64(fixed[0]), b)
    var a = st.engine.nd_assume(fixed[1], x, b)
    var xx = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(a), UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(a), UInt64(a)], b))], b)
    var propext = st.engine.core_axiom("core.propext", b).index
    var rule = st.engine.nd_row(RULE_AXIOM, [UInt64(propext), 0], b)
    rule = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(rule), x], b)
    rule = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(rule), x], b)
    rule = st.engine.nd_row(RULE_IMP_ELIM, [UInt64(rule), UInt64(xx)], b)
    var equation = st.engine.nd_row(RULE_IMP_ELIM, [UInt64(rule), UInt64(xx)], b)
    var xi = st.engine.nd_row(RULE_EQ_ABSTRACT, [UInt64(fixed[0]), UInt64(equation)], b)
    # 1b. eq_refl of f ⊤ in f's fix frame, f : bool → bool, then ξ: ⊢ (λf. f ⊤) = (λf. f ⊤).
    var fun = st.engine.w[].intern_node(HeadId(core.arrow), 0, [NodeId(core.prop), NodeId(core.prop)], b)
    var f_pool = st.engine.w[].intern_bytes(String("f").as_bytes(), b)
    var ffix = st.engine.nd_fix(base, UInt64(f_pool.index), UInt64(fun.index), b)
    var ft = st.engine.application(st.engine.variable_term(UInt64(ffix[0]), b), UInt64(core.true_), b)
    var refl_ft = st.engine.nd_row(RULE_EQ_REFL, [UInt64(ffix[1]), ft], b)
    var xi_refl = st.engine.nd_row(RULE_EQ_ABSTRACT, [UInt64(ffix[0]), UInt64(refl_ft)], b)
    var exports = List[TheoremExport]()
    exports.append(session.export(session.prove("nd.xi", UInt64(xi)), "nd.xi"))
    exports.append(session.export(session.prove("nd.xi_refl", UInt64(xi_refl)), "nd.xi_refl"))
    var path = String(dir, "/xi.art")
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
    assert_equal(theorems, 2, "the two theorems")
    assert_equal(axioms, 0, "no assumption of the article's own")
    print("article nd (ξ, Refl): eq_abstract over an equation from propext and over eq_refl written and read back")
    # 2. The same bytes.
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, profile="classical", scratch=dir)
    assert_true(read(path) == read(again), "the same bytes (G1)")
    print("article nd (ξ): deterministic")
    # 3. Sequent premises read as their closures, in a fresh session: ⊢ y = y (refl, y a local) as ∀y. y = y, and
    # {y} ⊢ y (assume) as ∀y. y ⇒ y, each instantiated at ⊤.
    var bank2 = DagBank()
    var w2 = ArcPointer(bank2.writer())
    var fresh = classical_session(bank2, w2)
    ref fs = fresh._state[]
    var y_pool = fs.engine.w[].intern_bytes(String("y").as_bytes(), b)
    var y = fs.engine.variable_term(fs.engine.variable(UInt64(y_pool.index), UInt64(core.prop), b), b)
    var refl = fs.engine.nd_row(RULE_REFL, [y], b)
    var at_top = fs.engine.nd_row(RULE_FORALL_ELIM, [UInt64(refl), UInt64(core.true_)], b)
    var assumed = fs.engine.nd_row(RULE_ASSUME, [y], b)
    var at_top_hyp = fs.engine.nd_row(RULE_FORALL_ELIM, [UInt64(assumed), UInt64(core.true_)], b)
    # {y, z} ⊢ y = z by deductAntisym of two assumptions: two hypotheses and two locals, read as
    # ∀y z. h₁ ⇒ h₂ ⇒ y = z in the kernel's orders, instantiated at ⊤ and F.
    var z_pool = fs.engine.w[].intern_bytes(String("z").as_bytes(), b)
    var z = fs.engine.variable_term(fs.engine.variable(UInt64(z_pool.index), UInt64(core.prop), b), b)
    var two = fs.engine.nd_row(RULE_DEDUCT_ANTISYM, [UInt64(assumed), UInt64(fs.engine.nd_row(RULE_ASSUME, [z], b))], b)
    var first = fs.engine.nd_row(RULE_FORALL_ELIM, [UInt64(two), UInt64(core.true_)], b)
    var both = fs.engine.nd_row(RULE_FORALL_ELIM, [UInt64(first), UInt64(core.false_)], b)
    var closure_exports = List[TheoremExport]()
    closure_exports.append(fresh.export(fresh.prove("nd.closure", UInt64(at_top)), "nd.closure"))
    closure_exports.append(fresh.export(fresh.prove("nd.closure_hyp", UInt64(at_top_hyp)), "nd.closure_hyp"))
    closure_exports.append(fresh.export(fresh.prove("nd.closure_two", UInt64(both)), "nd.closure_two"))
    var closure_path = String(dir, "/closure.art")
    Article.write(closure_path, closure_exports, b, profile="classical", scratch=dir)
    var closed = Article.open(closure_path, profile="classical", scratch=dir)
    var closure_theorems = 0
    for t in closed.theorems():
        if t.kind == "theorem":
            closure_theorems += 1
    assert_equal(closure_theorems, 3, "⊤ = ⊤, ⊤ ⇒ ⊤, and the two-hypothesis one")
    print("article nd: sequent premises read as their closures (a local; a local and a hypothesis) written and read back")
    # 4. Two hypotheses, made in either order.
    two_hypotheses(dir, False)
    two_hypotheses(dir, True)
    print("article nd: a closure's two hypotheses in the structural order, whatever their ids, written and read back")
    print("test_article_nd_eq: ok")
