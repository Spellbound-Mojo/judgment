"""The construction engine as a producer drives it: every row it produces passes the checker (P1.3).

A bank gets the core prefix, then terms, locals, declarations and proof
rows from `Constructor`, committed as a producer commits them. The
minimal theory pass decides the declarations and theories, and
`check_dag_chunk` then checks every row.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import (
    CtxId, DeclId, DECL_AXIOM, DECL_CLASS, DECL_SPECIFICATION, DECL_TYPE_DEFINITION, DSetId, DagBank, DagWriter, HSetId, NodeId,
    ProofId, T_DECL, TheoryId,
)
from judgment_core.checker_base import (
    Chunk, RefusalKind, DETAIL_NOT_PROP, DETAIL_DECL_FORM, DETAIL_CONTEXT, RULE_REFL, RULE_HYPOTHESIS, RULE_IMP_INTRO, RULE_IMP_ELIM,
    RULE_FORALL_INTRO, RULE_FORALL_ELIM, RULE_TRUTH, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_OR_LEFT,
    RULE_OR_RIGHT, RULE_OR_ELIM, RULE_FALSE_ELIM, RULE_SYM, RULE_TRANS, RULE_ASSUME, RULE_EQ_REFL, RULE_EXPORT, RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EQ_MP, RULE_DEDUCT_ANTISYM, RULE_ABS_THM,
    RULE_APP_THM, RULE_PROVE_HYP, RULE_SUBST, RULE_AXIOM, RULE_THM, RULE_DEFINE_CONST, RULE_DEFINE_TYPE_OP,
    RULE_DEFINE_CONST_LIST,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Derivations, Constructor, DagCheckView, check_dag_chunk, core_prefix
from judgment_core.checker.theory import check_theory
from checker_support import _commit, _name


def _provided(mut c: Constructor, mut w: ArcPointer[DagWriter], d: UInt32, part: UInt32, row: UInt64) raises:
    # provided_statement(d, part) is the statement of the Proven the engine declares from the row [d, part]: the key
    # of its closure (Definitions I-5, Q-17), which a library writes for the part's statement identity.
    var b = Budget(UInt64.MAX)
    var conclusion = UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(row)))
    var thm = c.theorem(row, List[UInt64](), conclusion, b)
    var provided = c.provided_statement(d, b, part=part)
    assert_equal(DagCheckView(w[].view()).decl_operand(thm[0].index, 1), provided.index, "the provided statement")


def test_produce_and_check() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var p = c.variable(_name(w, "p"), bool_, b)
    var pt = c.variable_term(p, b)
    var x = c.variable(_name(w, "x"), nat, b)
    var xt = c.variable_term(x, b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var suc = c.constant_term(c.constant(_name(w, "suc"), b), c.type_application(c.type_operator(_name(w, "->"), b), [nat, nat], b), b)
    var suc_x = c.application(suc, xt, b)
    # Sequent rules.
    var a = _commit(c, w, RULE_ASSUME, [pt])
    var r = _commit(c, w, RULE_REFL, [suc_x])
    var s1 = _commit(c, w, RULE_SYM, [r])
    var t1 = _commit(c, w, RULE_TRANS, [r, s1])
    var pp = _commit(c, w, RULE_DEDUCT_ANTISYM, [a, a])
    var mp = _commit(c, w, RULE_EQ_MP, [pp, a])
    var ph = _commit(c, w, RULE_PROVE_HYP, [a, mp])
    var ab = _commit(c, w, RULE_ABS_THM, [x, r])
    var rs = _commit(c, w, RULE_REFL, [suc])
    var ap = _commit(c, w, RULE_APP_THM, [rs, r, 0])
    # inst x := zero in refl suc(x).
    var sub = _commit(c, w, RULE_SUBST, [r, 0, 1, x, zero])
    # Declarations and their rows.
    var lam = c.abstraction(x, suc_x, b)
    var k = c.define_constant(_name(w, "k"), lam, b)
    var kr = _commit(c, w, RULE_DEFINE_CONST, [UInt64(k.index), 0])
    # Regression (bool-def's crash): the body λx:nat. λp:bool. λz:nat. x has the type nat → bool → nat → nat, two of
    # whose arrows no row holds, so its type is a scratch node past what a fresh scratch holds; the definition must
    # intern it before the scratch is reset (it read the stale reference out of bounds).
    var z = c.variable(_name(w, "z"), nat, b)
    var body = c.abstraction(x, c.abstraction(p, c.abstraction(z, xt, b), b), b)
    var ident = c.define_constant(_name(w, "first"), body, b)
    var ir = _commit(c, w, RULE_DEFINE_CONST, [UInt64(ident.index), 0])
    _ = ir
    # definitionThm: the defining theorem of the article's own k, again, and of the core's not, through the name map.
    var k_again = c.definition_theorem(c.constant(_name(w, "k"), b), b)
    _ = _commit(c, w, RULE_DEFINE_CONST, [UInt64(k_again[0].index), UInt64(k_again[1])])
    var not_d = c.definition_theorem(c.constant(_name(w, "Data.Bool.~"), b), b)
    _ = _commit(c, w, RULE_DEFINE_CONST, [UInt64(not_d[0].index), UInt64(not_d[1])])
    # A class, as the Isabelle foundation declares HOL.type: no superclass, no parameter, the axiom True; then its
    # predicate's defining theorem through definitionThm on class.HOL.type (Definition Y-8), part 1.
    var true_t = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    var cls = c.declare_class(_name(w, "HOL.type"), List[UInt64](), List[UInt64](), true_t, b)
    var cls_thm = c.definition_theorem(c.constant(_name(w, "class.HOL.type"), b), b)
    assert_equal(cls_thm[0].index, cls.index, "the class's predicate theorem")
    assert_equal(cls_thm[1], UInt32(1), "is part 1")
    _ = _commit(c, w, RULE_DEFINE_CONST, [UInt64(cls_thm[0].index), 1])
    # A subclass of HOL.type, as Isabelle's Lattices classes are declared: its predicate's equation is
    # λ_:itself(a). class.HOL.type(TYPE[a]) ∧ True (Definition Y-8), checked through definitionThm, part 1.
    var supers: List[UInt64] = [UInt64(cls.index)]
    var subclass = c.declare_class(_name(w, "HOL.sub"), Span(supers), List[UInt64](), true_t, b)
    var sub_thm = c.definition_theorem(c.constant(_name(w, "class.HOL.sub"), b), b)
    assert_equal(sub_thm[0].index, subclass.index, "the subclass's predicate theorem")
    _ = _commit(c, w, RULE_DEFINE_CONST, [UInt64(sub_thm[0].index), 1])
    # constTerm of the predicate class.HOL.type at itself(nat) → bool, its one type argument nat (K2.8, Y-7), as an
    # article's first use of it; refl of it is checked. Another type is refused.
    var itself_nat = c.type_application(c.type_operator(_name(w, "core.itself"), b), [nat], b)
    var of_class_t = c.type_application(c.type_operator(_name(w, "->"), b), [itself_nat, bool_], b)
    var of_class = c.constant_term(c.constant(_name(w, "class.HOL.type"), b), of_class_t, b)
    _ = _commit(c, w, RULE_REFL, [of_class])
    var wrong = False
    try:
        _ = c.constant_term(c.constant(_name(w, "class.HOL.type"), b),
                            c.type_application(c.type_operator(_name(w, "->"), b), [nat, bool_], b), b)
    except:
        wrong = True
    assert_true(wrong, "a class predicate at another type is refused")
    # The predicate's equation is over the empty-sort `a`, as the old kernel names it: an article's subst a ↦ nat of
    # it, then appThm with refl(TYPE[nat]), as the Isabelle article does (2.8 MB prefix, command 28,866).
    var cls_row = _commit(c, w, RULE_DEFINE_CONST, [UInt64(cls_thm[0].index), 1])
    var ta_lower = c.type_variable(_name(w, "a"), b)
    var at_nat = _commit(c, w, RULE_SUBST, [cls_row, 1, ta_lower, nat, 0])
    var type_nat = c.constant_term(c.constant(_name(w, "core.TYPE"), b), itself_nat, b)
    _ = _commit(c, w, RULE_APP_THM, [at_nat, _commit(c, w, RULE_REFL, [type_nat]), 0])
    # An overloaded constant (K2.7), declared and used.
    var nnn = c.type_application(c.type_operator(_name(w, "->"), b), [nat, c.type_application(c.type_operator(_name(w, "->"), b), [nat, nat], b)], b)
    var plus = c.overloaded_constant(_name(w, "plus"), nnn, b)
    var plus_xx = c.application(c.application(c.constant_term(plus, nnn, b), xt, b), xt, b)
    _ = _commit(c, w, RULE_REFL, [plus_xx])
    # A natural-deduction derivation off the chain: ⊢ ∀q:bool. q → q by fix, assume, hypothesis, →I and ∀I, then
    # ∀E at T and →E with the hypothesis of T; the closed result is declared Proven (Definition LC-21(2)).
    var top_q = c.top
    var qf = c.nd_fix(top_q, _name(w, "q"), bool_, b)
    var qt = c.variable_term(UInt64(qf[0]), b)
    var af = c.nd_assume(qf[1], qt, b)
    var h = c.nd_row(RULE_HYPOTHESIS, [UInt64(af), UInt64(af)], b)
    var ii = c.nd_row(RULE_IMP_INTRO, [UInt64(af), UInt64(h)], b)
    var all_q = c.nd_row(RULE_FORALL_INTRO, [UInt64(qf[0]), UInt64(ii)], b)
    var t_t = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    var fe = c.nd_row(RULE_FORALL_ELIM, [UInt64(all_q), t_t], b)
    var nd_view = DagCheckView(w[].view())
    var nd_thm = c.theorem(UInt64(all_q), List[UInt64](), UInt64(nd_view.proof_conclusion(all_q)), b)
    _ = _commit(c, w, RULE_THM, [UInt64(nd_thm[1]), UInt64(nd_thm[0].index)])
    var tf = c.nd_assume(c.top, t_t, b)
    var ht = c.nd_row(RULE_HYPOTHESIS, [UInt64(tf), UInt64(tf)], b)
    _ = c.nd_row(RULE_IMP_ELIM, [UInt64(fe), UInt64(ht)], b)
    # The propositional rules at T's assume frame: ⊤I, ∧I, ∧E₂, ∨I₁, ∨I₂, ∨E with cases by →I, and ⊥E under F.
    var tr = c.nd_row(RULE_TRUTH, [UInt64(tf)], b)
    var conj = c.nd_row(RULE_AND_INTRO, [UInt64(ht), UInt64(tr)], b)
    var right = c.nd_row(RULE_AND_RIGHT, [UInt64(conj)], b)
    _ = c.nd_row(RULE_AND_LEFT, [UInt64(conj)], b)
    var f_t = c.constant_term(c.constant(_name(w, "Data.Bool.F"), b), bool_, b)
    var disj = c.nd_row(RULE_OR_LEFT, [UInt64(right), f_t], b)
    _ = c.nd_row(RULE_OR_RIGHT, [f_t, UInt64(right)], b)
    var case_t = c.nd_row(RULE_IMP_INTRO, [UInt64(tf), UInt64(ht)], b)
    var ff = c.nd_assume(c.top, f_t, b)
    var hf = c.nd_row(RULE_HYPOTHESIS, [UInt64(ff), UInt64(ff)], b)
    var case_f = c.nd_row(RULE_IMP_INTRO, [UInt64(ff), UInt64(c.nd_row(RULE_FALSE_ELIM, [UInt64(hf), t_t], b))], b)
    _ = c.nd_row(RULE_OR_ELIM, [UInt64(disj), UInt64(case_t), UInt64(case_f)], b)
    # Refl as a checked kind: at T's assume frame on T, and on the fixed q at its fix frame.
    var refl_t = c.nd_row(RULE_EQ_REFL, [UInt64(tf), t_t], b)
    _ = c.nd_row(RULE_EQ_TRANS, [UInt64(c.nd_row(RULE_EQ_SYM, [UInt64(refl_t)], b)), UInt64(refl_t)], b)
    _ = c.nd_row(RULE_EQ_REFL, [UInt64(qf[1]), qt], b)
    # export of q's hypothesis to the frame q was fixed over: ∀q. q → q by discharging and generalizing, as all_q.
    var ex = c.nd_row(RULE_EXPORT, [UInt64(h), UInt64(top_q)], b)
    var ex_view = DagCheckView(w[].view())
    assert_true(ex_view.proof_conclusion(ex) == ex_view.proof_conclusion(all_q), "export as →I then ∀I")
    # Derived equality steps from checked rows only (Derivations): over a fixed y and the hypothesis y = zero.
    var der = Derivations()
    var arrow_op = c.type_operator(_name(w, "->"), b)
    var nat_prop = c.type_application(arrow_op, [nat, bool_], b)
    var eq_nat = c.constant_term(c.constant(_name(w, "="), b), c.type_application(arrow_op, [nat, nat_prop], b), b)
    var yf = c.nd_fix(c.top, _name(w, "y"), nat, b)
    var yt = c.variable_term(UInt64(yf[0]), b)
    var y_zero = c.application(c.application(eq_nat, yt, b), zero, b)
    var hf_y = c.nd_assume(yf[1], y_zero, b)
    var hy = c.nd_row(RULE_HYPOTHESIS, [UInt64(hf_y), UInt64(hf_y)], b)
    var sym_y = der.eq_sym(c, hy, b)
    var trans_y = der.eq_trans(c, hy, sym_y, b)
    var refl_suc = der.eq_refl(c, suc, c.type_application(arrow_op, [nat, nat], b), b)
    var cong = der.eq_apply(c, refl_suc, [hy], b)
    var refl_y = der.eq_refl(c, yt, nat, b)
    var pred = c.abstraction(x, c.application(c.application(eq_nat, xt, b), xt, b), b)
    var subst = der.eq_subst(c, pred, hy, refl_y, b)
    var xi = Derivations.eq_abstract(c, yf[0], refl_y, b)
    _ = Derivations.and_left(c, conj, b)
    _ = Derivations.and_right(c, conj, b)
    var dview = DagCheckView(w[].view())
    var suc_y = c.application(suc, yt, b)
    var suc_zero = c.application(suc, zero, b)
    assert_equal(UInt64(dview.proof_conclusion(sym_y)), c.application(c.application(eq_nat, zero, b), yt, b), "eq_sym")
    assert_equal(UInt64(dview.proof_conclusion(trans_y)), c.application(c.application(eq_nat, yt, b), yt, b), "eq_trans")
    var eq_nat_nat = c.application(c.application(eq_nat, suc_y, b), suc_zero, b)
    assert_equal(UInt64(dview.proof_conclusion(cong)), eq_nat_nat, "eq_apply")
    assert_equal(UInt64(dview.proof_conclusion(subst)), c.application(c.application(eq_nat, zero, b), zero, b), "eq_subst")
    assert_equal(dview.proof_context(sym_y), hf_y, "a derived step lies at its premise's site")
    _ = xi
    # A lemma is made once per rule and type: refl at nat → nat and at nat, sym, trans, cong and subst.
    assert_equal(len(der.lemmas), 6, "one lemma per rule and type")
    _ = der.eq_sym(c, sym_y, b)
    assert_equal(len(der.lemmas), 6, "the sym lemma is reused")
    # ∃I and ∃E, derived through convert: ∃x. x = x from zero = zero, and True from it with a branch under x.
    var refl_zero = der.eq_refl(c, zero, nat, b)
    var ex_row = Derivations.exists_intro(c, pred, nat, zero, refl_zero, b)
    var zf = c.nd_fix(c.top, _name(w, "z"), nat, b)
    var zt = c.variable_term(UInt64(zf[0]), b)
    var hz = c.nd_assume(zf[1], c.application(pred, zt, b), b)
    var branch = c.nd_row(RULE_TRUTH, [UInt64(hz)], b)
    var elim = Derivations.exists_elim(c, ex_row, zf[0], hz, branch, b)
    dview = DagCheckView(w[].view())
    var exists_nat = c.application(c.constant_term(c.constant(_name(w, "Data.Bool.?"), b),
        c.type_application(arrow_op, [nat_prop, bool_], b), b), pred, b)
    assert_equal(UInt64(dview.proof_conclusion(ex_row)), exists_nat, "exists_intro")
    assert_equal(UInt64(dview.proof_conclusion(elim)), t_t, "exists_elim")
    var k_term = c.constant_term(c.defined_constant(UInt64(k.index), 0), c.type_application(c.type_operator(_name(w, "->"), b), [nat, nat], b), b)
    var kz = c.application(k_term, zero, b)
    var rk = _commit(c, w, RULE_REFL, [kz])
    var arrow = c.type_operator(_name(w, "->"), b)
    var nat_bool = c.type_application(arrow, [nat, bool_], b)
    var eqc = c.constant_term(c.constant(_name(w, "="), b), c.type_application(arrow, [nat, nat_bool], b), b)
    var eq_sz = c.application(c.application(eqc, suc_x, b), zero, b)
    # The axiom states K of {pt} ⊢ suc x = zero; its row for that sequent comes from resolve_axiom (Rule L1).
    _ = c.axiom([pt], eq_sz, b)
    var axr = c.resolve_axiom([pt], eq_sz, b)
    assert_true(axr != UInt64.MAX, "the axiom provides its own sequent")
    var view = DagCheckView(w[].view())
    var th = c.theorem(pp, List[UInt64](), UInt64(view.proof_conclusion(UInt32(pp))), b)
    var thr = _commit(c, w, RULE_THM, [UInt64(th[1]), UInt64(th[0].index)])
    # A polymorphic theorem ⊢ y = y, y : b, is declared in key form, K of its sequent, and thm cites its proof.
    var tb = c.type_variable(_name(w, "b"), b)
    var y = c.variable(_name(w, "y"), tb, b)
    var ry = _commit(c, w, RULE_REFL, [c.variable_term(y, b)])
    view = DagCheckView(w[].view())
    var thy = c.theorem(ry, List[UInt64](), UInt64(view.proof_conclusion(UInt32(ry))), b)
    assert_equal(UInt64(thy[1]), ry, "the theorem cites its proof")
    var thyr = _commit(c, w, RULE_THM, [UInt64(thy[1]), UInt64(thy[0].index)])
    _ = thyr
    _ = (t1, ph, ab, ap, sub, kr, rk, axr, thr)
    # The theory pass decides every declaration and theory row, with the empty signature theory for each.
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "the theory pass accepts every produced declaration")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    if verdict.stop:
        print("stopped", verdict.stop.value())
    assert_equal(len(verdict.refused), 0, "every produced row passes")
    assert_true(not verdict.stop, "nothing stops the chunk")
    assert_equal(verdict.passed_end, top, "the whole bank passes")


def test_authored_sequent_placement() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var core = w[].view().core()
    _ = c.define_constant(_name(w, "first"), UInt64(core.true_), b)
    _ = c.define_constant(_name(w, "second"), UInt64(core.true_), b)
    var base = w[].intern_context(CtxId(0), TheoryId(c.theory), DSetId(c.no_sorts)).index
    assert_true(base != c.top)
    var at_base = c.nd_row(RULE_TRUTH, [UInt64(base)], b)
    var fixed = c.nd_fix(base, _name(w, "unused"), UInt64(core.prop), b)
    var at_fix = c.nd_row(RULE_EQ_REFL, [UInt64(fixed[1]), UInt64(core.true_)], b)
    var forward = c.nd_row(RULE_EQ_MP, [UInt64(at_fix), UInt64(at_base)], b)
    var reverse = c.nd_row(RULE_DEDUCT_ANTISYM, [UInt64(at_base), UInt64(forward)], b)
    var base_refl = c.nd_row(RULE_EQ_REFL, [UInt64(base), UInt64(core.true_)], b)
    var abstracted = c.nd_row(RULE_ABS_THM, [UInt64(fixed[0]), UInt64(base_refl)], b)
    var view = w[].view()
    for proof in [forward, reverse, abstracted]:
        assert_equal(view.proof_context(ProofId(proof)).index, fixed[1])
    var sibling = c.nd_fix(base, _name(w, "sibling"), UInt64(core.prop), b)
    var at_sibling = c.nd_row(RULE_TRUTH, [UInt64(sibling[1])], b)
    var refused = False
    try:
        _ = c.nd_row(RULE_EQ_MP, [UInt64(at_fix), UInt64(at_sibling)], b)
    except e:
        refused = String(RefusalKind.SCOPE, "/", DETAIL_CONTEXT, "@0") in String(e)
    assert_true(refused, "sibling premises have no common descendant")
    _check_all(bank, w)


def test_theory_refusals() raises:
    # The pass stops at the first bad declaration: a type as an axiom's statement, wrong parameters, a type as a
    # class's axiom.
    var refusals: List[Tuple[UInt8, UInt16]] = [(UInt8(RefusalKind.ILL_TYPED.code), DETAIL_NOT_PROP), (UInt8(RefusalKind.MISMATCH.code), DETAIL_DECL_FORM), (UInt8(RefusalKind.ILL_TYPED.code), DETAIL_NOT_PROP)]
    for k in range(3):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        var core = core_prefix(w[], b)
        var g = w[].new_segment(TheoryId(core.root))
        var ops: List[UInt32]
        if k == 0:
            ops = [UInt32(_name(w, "bad")), core.prop, 0]
        else:
            ops = [UInt32(_name(w, "bad")), core.true_, 1, core.prop]
        # The third: a class whose axiom is a type.
        if k == 2:
            ops = [UInt32(_name(w, "bad")), 0, 0, core.prop]
        _ = w[].declare(DECL_CLASS if k == 2 else DECL_AXIOM, g, TheoryId(core.root), Span(ops))
        var dv = w[].view()
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
        assert_true(Bool(tv.stop), "the bad axiom stops the pass")
        var r = tv.stop.value()
        assert_equal(UInt8(r.kind.code), refusals[k][0], "refusal kind")
        assert_equal(r.detail, refusals[k][1], "refusal detail")
        assert_equal(r.row, dv.top() - 1, "at the axiom's row")


def _check_all(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises:
    # The theory pass, then the checker over the whole bank: nothing refused.
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "the theory pass accepts every produced declaration")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    if verdict.stop:
        print("stopped", verdict.stop.value())
    assert_equal(len(verdict.refused), 0, "every produced row passes")
    assert_true(not verdict.stop, "nothing stops the chunk")
    assert_equal(verdict.passed_end, top, "the whole bank passes")


def test_witnesses() raises:
    # K2.6's witnesses, derived by the engine with natural-deduction rows and convert (Definitions Y-1, Y-2).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var ta = c.type_variable(_name(w, "a"), b)
    var a_bool = c.type_application(arrow, [ta, bool_], b)
    var a_a_bool = c.type_application(arrow, [ta, a_bool], b)
    var eq_a = c.constant_term(c.constant(_name(w, "="), b), a_a_bool, b)
    # A polymorphic type definition by a λ: P = λx:a. x = x, from ⊢ P arb, whose conclusion is arb = arb after β.
    var arb = c.constant_term(c.constant(_name(w, "arb"), b), ta, b)
    var x = c.variable(_name(w, "x"), ta, b)
    var xt = c.variable_term(x, b)
    var pred = c.abstraction(x, c.application(c.application(eq_a, xt, b), xt, b), b)
    var p_arb = c.application(pred, arb, b)
    var refl = _commit(c, w, RULE_REFL, [arb])
    assert_equal(UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(refl))), p_arb, "⊢ P arb is arb = arb")
    var td = c.define_type_operator(_name(w, "T"), _name(w, "absT"), _name(w, "repT"), [_name(w, "a")], refl, b)
    _ = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(td[0].index), 3])
    _ = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(td[0].index), 4])
    # Its type and constants are usable: refl at absT(arb).
    var t_a = c.type_application(c.defined_type_operator(UInt64(td[0].index)), [ta], b)
    var abs_t = c.constant_term(c.defined_constant(UInt64(td[0].index), 0), c.type_application(arrow, [ta, t_a], b), b)
    _ = _commit(c, w, RULE_REFL, [c.application(abs_t, arb, b)])
    # A monomorphic type definition by a constant: P = isz : nat → bool, from the axiom ⊢ isz zero.
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var isz = c.constant_term(c.constant(_name(w, "isz"), b), c.type_application(arrow, [nat, bool_], b), b)
    var ax = c.axiom(List[UInt64](), c.application(isz, zero, b), b)
    var axr = _commit(c, w, RULE_AXIOM, [UInt64(ax.index), 0])
    var tz = c.define_type_operator(_name(w, "Z"), _name(w, "absZ"), _name(w, "repZ"), List[UInt64](), axr, b)
    _ = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(tz[0].index), 3])
    _ = _commit(c, w, RULE_DEFINE_TYPE_OP, [UInt64(tz[0].index), 4])
    # The core's itself and TYPE under their core names (Definition Y-7): refl at TYPE[a] : itself(a).
    var itself_a = c.type_application(c.type_operator(_name(w, "core.itself"), b), [ta], b)
    _ = _commit(c, w, RULE_REFL, [c.constant_term(c.constant(_name(w, "core.TYPE"), b), itself_a, b)])
    # A named axiom, as a foundation declares one: its row concludes ∅ ⊢ φ.
    var p0 = c.constant_term(c.constant(_name(w, "p0"), b), bool_, b)
    var named = c.axiom_named(_name(w, "classical.p0"), p0, b)
    _ = _commit(c, w, RULE_AXIOM, [UInt64(named.index), 0])
    # A specification of one constant: {v = zero} ⊢ v = zero.
    var v = c.variable(_name(w, "v"), nat, b)
    var vt = c.variable_term(v, b)
    var nat_nat_bool = c.type_application(arrow, [nat, c.type_application(arrow, [nat, bool_], b)], b)
    var eq_nat = c.constant_term(c.constant(_name(w, "="), b), nat_nat_bool, b)
    var v_zero = c.application(c.application(eq_nat, vt, b), zero, b)
    var as1 = _commit(c, w, RULE_ASSUME, [v_zero])
    var sp = c.define_constant_list([_name(w, "c0")], [v], as1, b)
    assert_equal(sp[1], UInt32(2), "the fact is part k + 1")
    _ = _commit(c, w, RULE_DEFINE_CONST_LIST, [UInt64(sp[0].index), UInt64(sp[1])])
    # Two constants, one polymorphic, from {u = arb, v = zero} ⊢ (u = arb) = (v = zero), by deductAntisym.
    var u = c.variable(_name(w, "u"), ta, b)
    var u_arb = c.application(c.application(eq_a, c.variable_term(u, b), b), arb, b)
    var as2 = _commit(c, w, RULE_ASSUME, [u_arb])
    var da = _commit(c, w, RULE_DEDUCT_ANTISYM, [as2, as1])
    var sp2 = c.define_constant_list([_name(w, "c1"), _name(w, "c2")], [u, v], da, b)
    var sp2_row = _commit(c, w, RULE_DEFINE_CONST_LIST, [UInt64(sp2[0].index), UInt64(sp2[1])])
    _provided(c, w, sp2[0].index, sp2[1], sp2_row)
    # A conclusion two different applications of a λ reach is ambiguous: (λy. arb = y) arb is arb = arb as well.
    var y = c.variable(_name(w, "y"), ta, b)
    var pred2 = c.abstraction(y, c.application(c.application(eq_a, arb, b), c.variable_term(y, b), b), b)
    assert_equal(c.application(pred2, arb, b), p_arb, "the same conclusion")
    var ambiguous = False
    try:
        _ = c.define_type_operator(_name(w, "T2"), _name(w, "absT2"), _name(w, "repT2"), [_name(w, "a")], refl, b)
    except:
        ambiguous = True
    assert_true(ambiguous, "an ambiguous predicate is refused")
    # Refused inputs: a theorem with hypotheses for a type definition; a specification missing a variable.
    var refused = False
    try:
        _ = c.define_type_operator(_name(w, "Bad"), _name(w, "absB"), _name(w, "repB"), List[UInt64](), as1, b)
    except:
        refused = True
    assert_true(refused, "a type definition needs a theorem without hypotheses")
    refused = False
    try:
        _ = c.define_constant_list([_name(w, "c3")], [v], da, b)
    except:
        refused = True
    assert_true(refused, "a specification defines every free variable")
    var capacity = c.s.limits.max_bytes
    refused = False
    try:
        _ = c.define_constant_list([_name(w, "duplicate.1"), _name(w, "duplicate.2")], [v, v], as1, b)
    except:
        refused = True
    assert_true(refused, "duplicate locals are refused before matching equations")
    assert_equal(c.s.limits.max_bytes, capacity, "a failed definition restores its storage allowance")
    var extra = c.type_variable(_name(w, "extra"), b)
    var from_extra = c.constant_term(c.constant(_name(w, "from_extra"), b), c.type_application(arrow, [extra, ta], b), b)
    var extra_value = c.constant_term(c.constant(_name(w, "extra_value"), b), extra, b)
    var rhs = c.application(from_extra, extra_value, b)
    var equation = c.application(c.application(eq_a, c.variable_term(u, b), b), rhs, b)
    var assumption = _commit(c, w, RULE_ASSUME, [equation])
    refused = False
    try:
        _ = c.define_constant_list([_name(w, "bad.extra")], [u], assumption, b)
    except:
        refused = True
    assert_true(refused, "a closed RHS cannot introduce an extra type variable")
    assert_equal(c.s.temporary_bytes, UInt64(0), "subset refusal releases its index")
    assert_equal(c.s.limits.max_bytes, capacity)
    _check_all(bank, w)


def test_witness_refusals() raises:
    # The theory pass refuses a type definition whose witness does not state ∃x:σ. P x, and a specification whose
    # witness is not ∀v̄. v₁ = t₁ → … → φ: here both cite the axiom ⊢ isz zero (K2.6). Names are fresh: a type
    # definition whose abs is named like the constant isz, and a specification naming one constant twice, are refused
    # at the name's operand before their witnesses are read.
    var operands: List[UInt32] = [5, 2, 1, 2]
    for k in range(4):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var arrow = c.type_operator(_name(w, "->"), b)
        var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
        var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
        var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
        var isz = c.constant_term(c.constant(_name(w, "isz"), b), c.type_application(arrow, [nat, bool_], b), b)
        var ax = c.axiom(List[UInt64](), c.application(isz, zero, b), b)
        var ops: List[UInt32]
        if k == 0:
            ops = [UInt32(_name(w, "Z")), UInt32(_name(w, "absZ")), UInt32(_name(w, "repZ")), 0, UInt32(isz), ax.index]
        elif k == 1:
            ops = [1, UInt32(_name(w, "c0")), ax.index]
        elif k == 2:
            ops = [UInt32(_name(w, "Z")), UInt32(_name(w, "isz")), UInt32(_name(w, "repZ")), 0, UInt32(isz), ax.index]
        else:
            ops = [2, UInt32(_name(w, "c0")), UInt32(_name(w, "c0")), ax.index]
        _ = c._declare(DECL_TYPE_DEFINITION if k % 2 == 0 else DECL_SPECIFICATION, ops, b)
        var dv = w[].view()
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
        assert_true(Bool(tv.stop), "the bad witness stops the pass")
        var r = tv.stop.value()
        assert_equal(UInt8(r.kind.code), UInt8(RefusalKind.MISMATCH.code), "refusal kind")
        assert_equal(r.detail, DETAIL_DECL_FORM, "refusal detail")
        assert_equal(r.operand, operands[k], "refusal operand")


def test_scratch_hypothesis() raises:
    # Regression (S3's prefix, line 2,977): an inst row whose hypothesis' image is a new node. Interning it used the
    # list the row's hypotheses were collected in, which then held the image's children as hypotheses.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var ta = c.type_variable(_name(w, "a"), b)
    var p_a = c.constant_term(c.constant(_name(w, "p"), b), c.type_application(arrow, [ta, bool_], b), b)
    var arb = c.constant_term(c.constant(_name(w, "arb"), b), ta, b)
    var as1 = _commit(c, w, RULE_ASSUME, [c.application(p_a, arb, b)])
    var inst = _commit(c, w, RULE_SUBST, [as1, 1, ta, nat, 0])
    var view = w[].view()
    assert_equal(view.hset_count(view.proof(ProofId(UInt32(inst))).hyps), 1, "one hypothesis, p[nat](arb[nat])")
    # A named axiom and a named Proven, as a foundation declares them: ⊢ p0, and ⊢ arb = arb in key form.
    var p0 = c.constant_term(c.constant(_name(w, "p0"), b), bool_, b)
    var named = c.axiom_named(_name(w, "classical.p0"), p0, b)
    _ = _commit(c, w, RULE_AXIOM, [UInt64(named.index), 0])
    var refl = _commit(c, w, RULE_REFL, [arb])
    var refl_c = UInt64(w[].view().proof(ProofId(UInt32(refl))).conclusion.index)
    var pv = c.proven(_name(w, "foundation.refl"), refl_c, refl, b)
    _ = _commit(c, w, RULE_THM, [UInt64(pv[1]), UInt64(pv[0].index)])
    var names = w[].view()
    assert_equal(names.decl(pv[0]).name.index, UInt32(_name(w, "foundation.refl")), "the Proven keeps its name")
    assert_equal(names.decl(named).name.index, UInt32(_name(w, "classical.p0")), "the axiom keeps its name")
    view = w[].view()
    var top = view.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), top, Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts every produced declaration")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    assert_equal(len(verdict.refused), 0, "every produced row passes")
    assert_equal(verdict.passed_end, top, "the whole bank passes")


def test_statement_resolution() raises:
    # Rule L1: an axiom whose statement a provider already states declares nothing. ⊢ x = x at a is a Proven in key
    # form; the axiom ⊢ y = y at b has its key, so it is proved by an axiom row of the Proven over the sequent
    # renamed to the key's variable, then an inst row back. A definition's restated equation uses its definition row.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var ta = c.type_variable(_name(w, "a"), b)
    var tb = c.type_variable(_name(w, "b"), b)
    var x = c.variable(_name(w, "x"), ta, b)
    var rx = _commit(c, w, RULE_REFL, [c.variable_term(x, b)])
    var view = DagCheckView(w[].view())
    _ = c.theorem(rx, List[UInt64](), UInt64(view.proof_conclusion(UInt32(rx))), b)
    var decls = Int(w[].view().count[T_DECL]())
    var y = c.variable(_name(w, "y"), tb, b)
    var ry = _commit(c, w, RULE_REFL, [c.variable_term(y, b)])
    var yy = UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(ry)))
    var p = c.resolve_axiom(List[UInt64](), yy, b)
    assert_true(p != UInt64.MAX, "the Proven provides y = y")
    view = DagCheckView(w[].view())
    assert_equal(UInt64(view.proof_conclusion(UInt32(p))), yy, "the resolved row concludes the article's sequent")
    assert_equal(Int(w[].view().count[T_DECL]()), decls, "nothing is declared")
    # A definition's equation, restated.
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var k = c.define_constant(_name(w, "k"), zero, b)
    _ = _commit(c, w, RULE_DEFINE_CONST, [UInt64(k.index), 0])
    var eq_k = UInt64(c.sequents[Int(k.index)].conclusion)
    decls = Int(w[].view().count[T_DECL]())
    var pk = c.resolve_axiom(List[UInt64](), eq_k, b)
    assert_true(pk != UInt64.MAX, "the definition provides its equation")
    assert_equal(Int(w[].view().count[T_DECL]()), decls, "nothing is declared")
    # A new axiom with a type variable states its key (canonical names), and resolution proves the article's own
    # sequent from it through an inst row: ⊢ f = f at b, for a constant f : b.
    var f_b = c.constant_term(c.constant(_name(w, "f"), b), tb, b)
    var rf = _commit(c, w, RULE_REFL, [f_b])
    var ff = UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(rf)))
    var ax = c.axiom(List[UInt64](), ff, b)
    assert_true(UInt64(w[].view().decl_operand(ax, 1)) != ff, "the axiom states the key, not the article's statement")
    # Its own axiom row over the article's sequent would conclude another statement: refused up front, by name.
    var named = False
    try:
        _ = c.nd_row(RULE_AXIOM, [UInt64(ax.index), 0], b)
    except e:
        named = "resolve_axiom" in String(e)
    assert_true(named, "an axiom row of a key-form axiom is refused, naming resolve_axiom")
    var pf = c.resolve_axiom(List[UInt64](), ff, b)
    assert_equal(UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(pf))), ff, "proved at the article's b")
    # A core axiom restated: propext's statement resolves to its axiom row, and nothing is declared.
    var propext = UInt64(w[].view().decl_operand(DeclId(c.core.propext), 1))
    decls = Int(w[].view().count[T_DECL]())
    assert_true(c.resolve_axiom(List[UInt64](), propext, b) != UInt64.MAX, "the core provides propext")
    assert_equal(Int(w[].view().count[T_DECL]()), decls, "nothing is declared")
    # A statement nobody provides.
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var p0 = c.constant_term(c.constant(_name(w, "p0"), b), bool_, b)
    assert_equal(c.resolve_axiom(List[UInt64](), p0, b), UInt64.MAX, "no provider")
    _check_all(bank, w)


def test_axiom_keys() raises:
    # One axiom key (K(q), k, n) however an axiom enters the table (Rule L1): a named axiom of ⊢ (λx. x) = (λx. x) at
    # a, then an article axiom of the same at b, which has its canonical closure, reuses it and declares nothing.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var ta = c.type_variable(_name(w, "a"), b)
    var tb = c.type_variable(_name(w, "b"), b)
    var xa = c.variable(_name(w, "x"), ta, b)
    var xb = c.variable(_name(w, "x"), tb, b)
    var f_a = c.abstraction(xa, c.variable_term(xa, b), b)
    var f_b = c.abstraction(xb, c.variable_term(xb, b), b)
    var ra = c.nd_row(RULE_REFL, [f_a], b)
    var rb = c.nd_row(RULE_REFL, [f_b], b)
    var ffa = UInt64(DagCheckView(w[].view()).proof_conclusion(ra))
    var ffb = UInt64(DagCheckView(w[].view()).proof_conclusion(rb))
    var named = c.axiom_named(_name(w, "profile.ff"), ffa, b)
    var decls = Int(w[].view().count[T_DECL]())
    assert_equal(c.axiom(List[UInt64](), ffb, b).index, named.index, "the article axiom reuses the named one")
    assert_equal(c.axiom(List[UInt64](), ffa, b).index, named.index, "and so does its own statement")
    assert_equal(Int(w[].view().count[T_DECL]()), decls, "nothing is declared")
    var p = c.resolve_axiom(List[UInt64](), ffb, b)
    assert_equal(UInt64(DagCheckView(w[].view()).proof_conclusion(UInt32(p))), ffb, "proved at the article's b")
    _check_all(bank, w)


def _l1_world(query: Bool) raises -> Tuple[UInt64, UInt64, UInt64, UInt64]:
    # Two axioms of one shape (1, 0) and different K, ∀x. P x and ∀x. Q x; with `query`, statement_provided and
    # statement_provider of a missing and a provided sequent first. Returns the writer's sequence after the
    # queries' setup and after the queries, then after declaring ∀x. R x, and that axiom's row.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var pty = c.type_application(arrow, [nat, bool_], b)
    var p = c.constant_term(c.constant(_name(w, "P"), b), pty, b)
    var q = c.constant_term(c.constant(_name(w, "Q"), b), pty, b)
    var r = c.constant_term(c.constant(_name(w, "R"), b), pty, b)
    var x = c.variable_term(c.variable(_name(w, "x"), nat, b), b)
    var px = c.application(p, x, b)
    var qx = c.application(q, x, b)
    var rx = c.application(r, x, b)
    var ap = c.axiom(List[UInt64](), px, b)
    var aq = c.axiom(List[UInt64](), qx, b)
    var before = UInt64(w[].sequence())
    if query:
        assert_true(not c.statement_provided(List[UInt64](), rx, b), "R x has no provider")
        assert_true(c.statement_provided(List[UInt64](), qx, b), "Q x is provided")
        var found = c.statement_provider(List[UInt64](), qx, b)
        assert_true(Bool(found) and found.value()[0] == aq.index, "by ∀x. Q x, past ∀x. P x of the same shape")
        found = c.statement_provider(List[UInt64](), px, b)
        assert_true(Bool(found) and found.value()[0] == ap.index, "and P x by ∀x. P x")
    var after = UInt64(w[].sequence())
    var ar = c.axiom(List[UInt64](), rx, b)
    return (before, after, UInt64(w[].sequence()), UInt64(ar.index))


def test_lookups_write_nothing() raises:
    # Rule L1 lookups open providers in the scratch: a miss and a hit leave the bank as it was, so a bank built with
    # queries has the same rows as one built without them. Under the weak_hash test build every structural hash
    # collides, so P and Q share an index key and each lookup resolves the collision by recomputing K(o).
    var with_queries = _l1_world(True)
    var without = _l1_world(False)
    assert_equal(with_queries[1], with_queries[0], "statement_provided and statement_provider write nothing")
    assert_equal(with_queries[2], without[2], "the same rows with and without the queries")
    assert_equal(with_queries[3], without[3], "the same axiom row")


def test_statement_resolution_binding_order() raises:
    # Rule L1 by K (Proposition Q-3f): s₁ = ({x, y}, x shallower ⊢ Q x y) and s₂ = ({u, v}, v shallower ⊢ Q u v)
    # have one canonical closure but different binding orders, so the axiom declared from s₁ accepts at most one of
    # them. Both resolve to rows concluding their own sequents, through an opened statement and an inst row where the
    # statement does not accept the sequent, and nothing more is declared.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var qty = c.type_application(arrow, [nat, c.type_application(arrow, [nat, bool_], b)], b)
    var q = c.constant_term(c.constant(_name(w, "Q"), b), qty, b)
    var x = c.variable_term(c.variable(_name(w, "x"), nat, b), b)
    var y = c.variable_term(c.variable(_name(w, "y"), nat, b), b)
    var v = c.variable_term(c.variable(_name(w, "v"), nat, b), b)
    var u = c.variable_term(c.variable(_name(w, "u"), nat, b), b)
    var qxy = c.application(c.application(q, x, b), y, b)
    var quv = c.application(c.application(q, u, b), v, b)
    var ax = c.axiom(List[UInt64](), qxy, b)
    var decls = Int(w[].view().count[T_DECL]())
    assert_equal(c.axiom(List[UInt64](), quv, b).index, ax.index, "one axiom for one canonical closure")
    var p1 = c.resolve_axiom(List[UInt64](), qxy, b)
    var p2 = c.resolve_axiom(List[UInt64](), quv, b)
    var view = DagCheckView(w[].view())
    assert_equal(UInt64(view.proof_conclusion(UInt32(p1))), qxy, "s₁ is concluded")
    assert_equal(UInt64(view.proof_conclusion(UInt32(p2))), quv, "s₂ is concluded")
    assert_true(c.statement_provided(List[UInt64](), quv, b), "s₂ is provided")
    assert_equal(Int(w[].view().count[T_DECL]()), decls, "nothing more is declared")
    _check_all(bank, w)


def test_close_segment() raises:
    # A closed segment: the next declaration opens a new segment over the current theory, and every row checks.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var p0 = c.constant_term(c.constant(_name(w, "p0"), b), bool_, b)
    var a0 = c.axiom_named(_name(w, "profile.p0"), p0, b)
    _ = _commit(c, w, RULE_AXIOM, [UInt64(a0.index), 0])
    c.close_segment()
    var p1 = c.constant_term(c.constant(_name(w, "p1"), b), bool_, b)
    var a1 = c.axiom_named(_name(w, "article.p1"), p1, b)
    _ = _commit(c, w, RULE_AXIOM, [UInt64(a1.index), 0])
    var view = w[].view()
    assert_true(view.decl(a0).segment != view.decl(a1).segment, "a new segment")
    # Its theory includes the closed segment's declarations, the profile's.
    var parent = view.decl(a1).parent
    var includes = False
    for i in range(view.theory_count(parent)):
        var e = view.theory_entry(parent, i)
        if e[0] == view.decl(a0).segment and e[1] >= view.decl(a0).position:
            includes = True
    assert_true(includes, "the new segment's theory includes the profile's")
    _check_all(bank, w)


def test_match_shared_type_dag() raises:
    """`_match_term_params` memoizes `(pattern, target)` pairs so depth-28 shared type DAGs match in O(depth)."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var pair_op = c.type_operator(_name(w, "pair"), b)
    var unit_op = c.type_operator(_name(w, "unit"), b)
    var unit_ = c.type_application(unit_op, List[UInt64](), b)
    var alpha = c.type_variable(_name(w, "a"), b)
    var p = alpha
    var t = bool_
    var t_bad = unit_
    # 28 levels of sharing = 2^28 (~2.68e8) tree paths, 29 distinct nodes.
    for _ in range(28):
        p = c.type_application(pair_op, [p, p], b)
        t_bad = c.type_application(pair_op, [t, t_bad], b)
        t = c.type_application(pair_op, [t, t], b)
    var sym = c.declare_constant(_name(w, "diamond_const"), p, b)
    # 16 repeated matches on the depth-28 diamond must finish almost instantaneously.
    for _ in range(16):
        var inst = c.constant_term(sym, t, b)
        assert_equal(c.term_type(inst, b), t, "instantiated constant has target diamond type")
    # Inconsistent binding at leaf (left branch binds a -> bool, right binds a -> unit) must still be refused.
    var refused = False
    try:
        _ = c.constant_term(sym, t_bad, b)
    except _:
        refused = True
    assert_true(refused, "inconsistent diamond leaf binding is refused")
    _check_all(bank, w)


def test_theorem_retyped_locals() raises:
    # ⊢ f x q = f x q with x : a and q : bool. Its statement is K of the proof's sequent, which does not depend on the
    # type variable's name, so the theorem cites the proof itself and no local is retyped (Theorems Q-3a, Q-3e).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var ta = c.type_variable(_name(w, "a"), b)
    var x = c.variable(_name(w, "x"), ta, b)
    var q = c.variable(_name(w, "q"), bool_, b)
    # variant_e (D10): the cache holds x : a, so a new local of that type takes x′.
    assert_true(c.holds_variable(_name(w, "x"), ta), "the cache holds x : a")
    assert_equal(c.variant_e(String("x"), ta, b), _name(w, "x′"), "x′")
    assert_equal(c.variant_e(String("y"), ta, b), _name(w, "y"), "an unused name is its own variant")
    var fty = c.type_application(arrow, [ta, c.type_application(arrow, [bool_, bool_], b)], b)
    var f = c.constant_term(c.constant(_name(w, "f"), b), fty, b)
    var fxq = c.application(c.application(f, c.variable_term(x, b), b), c.variable_term(q, b), b)
    var r = _commit(c, w, RULE_REFL, [fxq])
    var view = DagCheckView(w[].view())
    var thm = c.theorem(r, List[UInt64](), UInt64(view.proof_conclusion(UInt32(r))), b)
    assert_equal(UInt64(thm[1]), r, "the theorem cites its proof")
    _ = _commit(c, w, RULE_THM, [UInt64(thm[1]), UInt64(thm[0].index)])
    _check_all(bank, w)


def test_theorem_renamed_hypotheses() raises:
    # {g x, h x} ⊢ g x = h x for eight pairs of constants g, h : a → bool. The hypotheses' order in K is the search's,
    # not the structural order under a renaming of the type variable, so each declaration is K of the proof's own
    # sequent and the theory pass accepts it (Theorems Q-3a, Q-3e).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var ta = c.type_variable(_name(w, "a"), b)
    var x = c.variable(_name(w, "x"), ta, b)
    var xt = c.variable_term(x, b)
    var pty = c.type_application(arrow, [ta, bool_], b)
    for k in range(8):
        var g = c.application(c.constant_term(c.constant(_name(w, String("g", k)), b), pty, b), xt, b)
        var h = c.application(c.constant_term(c.constant(_name(w, String("h", k)), b), pty, b), xt, b)
        var both = _commit(c, w, RULE_DEDUCT_ANTISYM, [_commit(c, w, RULE_ASSUME, [g]), _commit(c, w, RULE_ASSUME, [h])])
        var view = DagCheckView(w[].view())
        var thm = c.theorem(both, [g, h], UInt64(view.proof_conclusion(UInt32(both))), b)
        # closure_local_order gives K(s), π* and σ*: one local, and the two hypotheses in K's antecedent order.
        var order = c.closure_local_order(both, b)
        assert_equal(order.key, DagCheckView(w[].view()).decl_operand(thm[0].index, 1), "K(s) is the statement")
        assert_equal(len(order.locals), 1, "π*: x")
        assert_equal(len(order.hyps), 2, "σ*: both hypotheses")
        assert_true((UInt64(order.hyps[0]) == g and UInt64(order.hyps[1]) == h)
                    or (UInt64(order.hyps[0]) == h and UInt64(order.hyps[1]) == g), "σ* orders Γ")
        assert_equal(len(order.type_variables), 1, "θ* renames a")
        _ = _commit(c, w, RULE_THM, [UInt64(thm[1]), UInt64(thm[0].index)])
    _check_all(bank, w)


def test_subst_retypes_to_article_variable() raises:
    # An article's subst a ↦ nat renames its variable x:a to x:nat, the variable the article names x:nat in later
    # steps: the inst row's local is the engine's variable of that name and type (subst_operands, D10).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var ta = c.type_variable(_name(w, "a"), b)
    var x = c.variable(_name(w, "x"), ta, b)
    var r = _commit(c, w, RULE_REFL, [c.variable_term(x, b)])
    var ops: List[UInt64] = [r, 1, ta, nat, 0]
    c.subst_operands(ops, b)
    var row = _commit(c, w, RULE_SUBST, ops)
    var xn = c.variable(_name(w, "x"), nat, b)
    var r2 = _commit(c, w, RULE_REFL, [c.variable_term(xn, b)])
    var view = DagCheckView(w[].view())
    assert_equal(view.proof_conclusion(UInt32(row)), view.proof_conclusion(UInt32(r2)), "x:a becomes the article's x:nat")
    _check_all(bank, w)


def test_subst_duplicate_pairs() raises:
    # Composition uses premise-local order, the last matching article pair,
    # and no pair for an unrelated local. Reuse cannot retain old mappings.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var x = c.variable(_name(w, "x"), nat, b)
    var y = c.variable(_name(w, "y"), nat, b)
    var unused = c.variable(_name(w, "unused"), nat, b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var one = c.constant_term(c.constant(_name(w, "one"), b), nat, b)
    var ty = c.type_application(arrow, [nat, c.type_application(arrow, [nat, nat], b)], b)
    var f = c.constant_term(c.constant(_name(w, "f"), b), ty, b)
    var term = c.application(c.application(f, c.variable_term(x, b), b), c.variable_term(y, b), b)
    var r = _commit(c, w, RULE_REFL, [term])
    var original: List[UInt64] = [r, 0, 4, y, zero, unused, one, x, zero, y, one]
    var ops = original.copy()
    c.subst_operands(ops, b)
    var expected: List[UInt64] = [r, 0, 2, x, zero, y, one]
    assert_equal(len(ops), len(expected))
    for i in range(len(expected)):
        assert_equal(ops[i], expected[i], "last duplicate wins, in premise order")
    _ = _commit(c, w, RULE_SUBST, ops)
    c.s.reset()
    var empty: List[UInt64] = [r, 0, 0]
    c.subst_operands(empty, b)
    assert_equal(len(empty), 3, "the previous term mapping is gone")
    var limited = Budget(0)
    var failed = False
    var alpha = c.type_variable(_name(w, "a"), b)
    ops = [r, 1, alpha, nat, 0]
    try:
        c.subst_operands(ops, limited)
    except:
        failed = True
    assert_true(failed, "finite work allowance still refuses")
    ops = original.copy()
    c.subst_operands(ops, b)
    for i in range(len(expected)):
        assert_equal(ops[i], expected[i], "recovery discards failed operation's index")
    _check_all(bank, w)


def run() raises:
    """Run the test's checks."""
    test_produce_and_check()
    test_authored_sequent_placement()
    test_theory_refusals()
    test_witnesses()
    test_witness_refusals()
    test_statement_resolution()
    test_statement_resolution_binding_order()
    test_axiom_keys()
    test_lookups_write_nothing()
    test_subst_retypes_to_article_variable()
    test_subst_duplicate_pairs()
    test_close_segment()
    test_scratch_hypothesis()
    test_match_shared_type_dag()
    test_theorem_retyped_locals()
    test_theorem_renamed_hypotheses()
    print("test_construct: ok")


def main() raises:
    run()
