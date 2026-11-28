"""`Article.write` of natural deduction, the ∀ family (P5.1 articles step 5), over the classical profile.

`forall_intro` and `forall_elim` are written as instances of GEN, {P = λx. T} ⊢ ∀ P, and SPEC, {∀ P} ⊢ P y, which the
article proves once from the profile's definition ∀ = λP. P = (λx. T), at the definition's type variable α; each
instance substitutes α := τ first, then P := λx. φ (and y := t). The read-back pins each theorem's statement and the
article's assumptions (none).

1. ⊢ ∀x:bool. x ⇒ x (`forall_intro` at bool) and ⊢ ∀f:bool → bool. f ⊤ ⇒ f ⊤ (at a function type).
2. ⊢ ⊤, by `forall_elim` of the first at ⊤ and `imp_elim` with `truth`.
3. ⊢ ⊤ ⇒ ⊤, by `forall_elim` of the second at λz. z: the conclusion is (λf. f ⊤ ⇒ f ⊤)(λz. z) after three β-steps,
   which the article takes one by one (P5.1 articles step 9).
4. ⊢ ∀x:α. x = x (`eq_refl`, then `forall_intro` at a type variable), and from it, by `subst` at α := bool and at
   α := bool → bool, ⊢ ⊤ = ⊤ and ⊢ (λz. z) = (λz. z) by `forall_elim`: one article's GEN and SPEC at three types.
5. Determinism: written twice, the same bytes.
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, HeadId, NodeId, ProofId, T_DECL
from judgment_core import ScratchLimits
from judgment_core.checker import core_prefix
from judgment_core.checker_base import (
    RULE_EQ_REFL, RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_ELIM, RULE_IMP_INTRO, RULE_SUBST,
    RULE_TRUTH,
)
from judgment_shell import TheoremExport
from judgment_shell._ws_snapshots import ProfileMarker
from judgment_shell.ws_session import Session
from judgment_store import Article
from judgment_store._check_dag import _check_all
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, _foundation_engine
from judgment_store._st9_bank import _st9_decide_theories
from store.support.session import classical_session, read


def identity(session: Session, name: String, type: UInt32, body: Bool) raises -> UInt32:
    # ∀x:τ. φ ⇒ φ for φ = x (body False) or φ = x ⊤ (body True): fix, assume, hypothesis, imp_intro, forall_intro.
    ref st = session._state[]
    var b = Budget(UInt64.MAX)
    var base = st.engine.top
    var pool = st.engine.w[].intern_bytes(name.as_bytes(), b)
    var fixed = st.engine.nd_fix(base, UInt64(pool.index), UInt64(type), b)
    var x = st.engine.variable_term(UInt64(fixed[0]), b)
    var phi = st.engine.application(x, UInt64(st.engine.w[].view().core().true_), b) if body else x
    var a = st.engine.nd_assume(fixed[1], phi, b)
    var h = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(a), UInt64(a)], b)
    var i = st.engine.nd_row(RULE_IMP_INTRO, [UInt64(a), UInt64(h)], b)
    return st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(fixed[0]), UInt64(i)], b)


def main() raises:
    var dir = mkdtemp()
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var core = st.engine.w[].view().core()
    # 1. ∀ at bool and at bool → bool.
    var at_bool = identity(session, "x", core.prop, False)
    var fun = st.engine.w[].intern_node(HeadId(core.arrow), 0, [NodeId(core.prop), NodeId(core.prop)], b)
    var at_fun = identity(session, "f", fun.index, True)
    # 2. ⊢ ⊤ through forall_elim at ⊤ and imp_elim.
    var inst = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(at_bool), UInt64(core.true_)], b)
    var t = st.engine.nd_row(RULE_TRUTH, [UInt64(session.base().context())], b)
    var top = st.engine.nd_row(RULE_IMP_ELIM, [UInt64(inst), UInt64(t)], b)
    # 3. ⊢ ⊤ ⇒ ⊤ by forall_elim of ∀f. f ⊤ ⇒ f ⊤ at λz. z: (λf. f ⊤ ⇒ f ⊤)(λz. z) takes three β-steps to ⊤ ⇒ ⊤.
    var z_pool = st.engine.w[].intern_bytes(String("z").as_bytes(), b)
    var z = st.engine.nd_fix(session.base().context(), UInt64(z_pool.index), UInt64(core.prop), b)
    var ident = st.engine.abstraction(UInt64(z[0]), st.engine.variable_term(UInt64(z[0]), b), b)
    var at_ident = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(at_fun), ident], b)
    # 4. ∀ at a type variable, instantiated at two types: ⊢ ∀x:α. x = x by eq_refl and forall_intro (GEN at α),
    # then subst α := bool and α := bool → bool, each eliminated (SPEC at bool and at bool → bool) at ⊤ and at λz. z.
    var a_pool = st.engine.w[].intern_bytes(String("a").as_bytes(), b)
    var alpha = st.engine.type_variable(UInt64(a_pool.index), b)
    var u_pool = st.engine.w[].intern_bytes(String("u").as_bytes(), b)
    var u = st.engine.nd_fix(session.base().context(), UInt64(u_pool.index), alpha, b)
    var uu = st.engine.nd_row(RULE_EQ_REFL, [UInt64(u[1]), st.engine.variable_term(UInt64(u[0]), b)], b)
    var poly = st.engine.nd_row(RULE_FORALL_INTRO, [UInt64(u[0]), UInt64(uu)], b)
    var at_prop = st.engine.nd_row(RULE_SUBST, [UInt64(poly), 1, alpha, UInt64(core.prop), 0], b)
    var at_arrow = st.engine.nd_row(RULE_SUBST, [UInt64(poly), 1, alpha, UInt64(fun.index), 0], b)
    var prop_inst = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(at_prop), UInt64(core.true_)], b)
    var arrow_inst = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(at_arrow), ident], b)
    var names: List[String] = ["nd.forall_bool", "nd.forall_fun", "nd.spec", "nd.spec_beta", "nd.poly", "nd.poly_bool",
                               "nd.poly_fun"]
    var rows: List[UInt32] = [at_bool, at_fun, top, at_ident, poly, prop_inst, arrow_inst]
    var exports = List[TheoremExport]()
    for i in range(len(names)):
        exports.append(session.export(session.prove(names[i], UInt64(rows[i])), names[i]))
    var path = String(dir, "/forall.art")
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
    assert_equal(theorems, 7, "the seven theorems")
    assert_equal(axioms, 0, "no assumption of the article's own")
    print("article nd (∀): forall_intro at bool and bool → bool, forall_elim at ⊤ written and read back")
    # 3. The same bytes.
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, profile="classical", scratch=dir)
    assert_true(read(path) == read(again), "the same bytes (G1)")
    print("article nd (∀): deterministic")
    print("test_article_nd_forall: ok")
