"""`Article.write` of natural deduction's equational kinds (P5.1 articles step 14), over the classical profile.

`eq_sym` is OpenTheory's `sym`, `eq_trans` its `trans`; the natural-deduction `lift` (Theorem D-7) has no command, an
article having one theory. Each row is written and the article read back through the checking converter.

1. From ¬'s defining equation ⊢ ¬ = λp. p ⇒ F (a sequent premise, read as its closure): `eq_sym` gives
   ⊢ (λp. p ⇒ F) = ¬, `eq_trans` of the equation and that gives ⊢ ¬ = ¬, and `lift` of it the same theorem
   (one statement of the article, under two exports).
2. Determinism: written twice, the same bytes.
3. `eq_apply` is an `appThm` chain, `eq_subst` `appThm` of `refl P` then `eqMp`; each side is β-normalized to the
   rule's canonical application. From the equation and ⊢ F = F (`eq_refl`): ⊢ ¬ F = (F ⇒ F). With
   P := λh. h F = h F and q : ⊢ ¬ F = ¬ F (`eq_refl`): ⊢ (F ⇒ F) = (F ⇒ F).
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DECL_DEFINITION, DeclId, HeadId, NodeId, T_DECL
from judgment_core.checker_base import (
    RULE_DEFINE_CONST, RULE_EQ_APPLY, RULE_EQ_REFL, RULE_EQ_SUBST, RULE_EQ_SYM, RULE_EQ_TRANS, RULE_ND_LIFT,
)
from judgment_shell import TheoremExport
from judgment_store import Article
from store.support.session import classical_session, name_of, read


def count(path: String, dir: String) raises -> Tuple[Int, Int]:
    var art = Article.open(path, profile="classical", scratch=dir)
    var theorems = 0
    var axioms = 0
    for t in art.theorems():
        if t.kind == "theorem":
            theorems += 1
        elif t.kind == "axiom":
            axioms += 1
    return (theorems, axioms)


def main() raises:
    var dir = mkdtemp()
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var view = st.engine.w[].view()
    var negation = -1
    for d in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(d))) == DECL_DEFINITION and name_of(view, d) == "core.not":
            negation = d
    assert_true(negation >= 0, "¬ is a transparent definition")
    # 1. sym, trans and lift over ¬'s equation.
    var equation = st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(negation), 0], b)
    var turned = st.engine.nd_row(RULE_EQ_SYM, [UInt64(equation)], b)
    var chained = st.engine.nd_row(RULE_EQ_TRANS, [UInt64(equation), UInt64(turned)], b)
    var lifted = st.engine.nd_row(RULE_ND_LIFT, [UInt64(chained)], b)
    var exports = List[TheoremExport]()
    exports.append(session.export(session.prove("nd.eq_sym", UInt64(turned)), "nd.eq_sym"))
    exports.append(session.export(session.prove("nd.eq_trans", UInt64(chained)), "nd.eq_trans"))
    exports.append(session.export(session.prove("nd.lift", UInt64(lifted)), "nd.lift"))
    var path = String(dir, "/equations.art")
    Article.write(path, exports, b, profile="classical", scratch=dir)
    assert_true(exists(path), "written and read back")
    var got = count(path, dir)
    assert_equal(got[0], 2, "two statements: lift's is eq_trans's, one theorem of the article")
    assert_equal(got[1], 0, "no assumption of the article's own")
    print("article nd equations: eq_sym, eq_trans and lift written and read back")
    # 2. The same bytes.
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, profile="classical", scratch=dir)
    assert_true(read(path) == read(again), "the same bytes (G1)")
    print("article nd equations: deterministic")
    # 3. eq_apply and eq_subst.
    var core = st.engine.w[].view().core()
    var base = UInt64(session.base().context())
    var bottom = UInt64(core.false_)
    var not_head = view.head_of(DeclId(UInt32(negation)), 0).value()
    var not_c = UInt64(st.engine.w[].intern_node(not_head, 0, List[NodeId](), b).index)
    var refl_f = st.engine.nd_row(RULE_EQ_REFL, [base, bottom], b)
    var applied = st.engine.nd_row(RULE_EQ_APPLY, [UInt64(equation), 1, UInt64(refl_f)], b)
    var fun = st.engine.w[].intern_node(HeadId(core.arrow), 0, [NodeId(core.prop), NodeId(core.prop)], b).index
    var h_pool = st.engine.w[].intern_bytes(String("h").as_bytes(), b)
    var h = st.engine.variable(UInt64(h_pool.index), UInt64(fun), b)
    var hf = st.engine.application(st.engine.variable_term(h, b), bottom, b)
    var hfhf = st.engine.w[].intern_node(HeadId(core.eq), 0, [NodeId(core.prop), NodeId(UInt32(hf)), NodeId(UInt32(hf))], b).index
    var pred = st.engine.abstraction(h, UInt64(hfhf), b)
    var not_f = st.engine.application(not_c, bottom, b)
    var q = st.engine.nd_row(RULE_EQ_REFL, [base, not_f], b)
    var substituted = st.engine.nd_row(RULE_EQ_SUBST, [pred, UInt64(equation), UInt64(q)], b)
    var congruences = List[TheoremExport]()
    congruences.append(session.export(session.prove("nd.eq_apply", UInt64(applied)), "nd.eq_apply"))
    congruences.append(session.export(session.prove("nd.eq_subst", UInt64(substituted)), "nd.eq_subst"))
    var cpath = String(dir, "/congruences.art")
    Article.write(cpath, congruences, b, profile="classical", scratch=dir)
    var cgot = count(cpath, dir)
    assert_equal(cgot[0], 2, "the two theorems")
    assert_equal(cgot[1], 0, "no assumption of the article's own")
    print("article nd equations: eq_apply (β on its sides) and eq_subst written and read back")
