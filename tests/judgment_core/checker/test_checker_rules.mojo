"""Local checks of the sequent rules (KC1.7, G11) and `check_chunk` (KC1.9, KC1.10).

Each rule accepts a valid row and refuses each violated side condition and
each altered stored field with its specific refusal. Rows are built in
the test bank by hand: their conclusions are the canonical forms that
Definitions Q-7 to Q-10 give, written out independently of the checker.
"""
from std.testing import assert_equal, assert_true, assert_false

from checker_support import World, MemView, _key
from termbank import Budget
from judgment_core.checker_base import (
    Ref, Refusal, RefusalKind, Chunk, NONE, DEP_DECL, DEP_LOCAL, dep_item, RULE_REFL, RULE_SYM, RULE_TRANS,
    RULE_APP_THM, RULE_ABS_THM, RULE_BETA_CONV, RULE_ASSUME, RULE_EQ_MP, RULE_DEDUCT_ANTISYM, RULE_PROVE_HYP,
    RULE_SUBST, RULE_LIFT, RULE_AXIOM, RULE_THM, RULE_DEFINE_CONST, RULE_DEFINE_TYPE_OP, DETAIL_DECL_FORM,
    DETAIL_PART, DETAIL_PREMISE, RULE_DEFINE_CONST_LIST, RULE_OF_CLASS, RULE_HYPOTHESIS, RULE_IMP_INTRO,
    RULE_IMP_ELIM, RULE_FORALL_INTRO, RULE_FORALL_ELIM, DEP_HYP, DETAIL_EIGENVARIABLE, RULE_TRUTH, RULE_AND_INTRO,
    RULE_AND_LEFT, RULE_AND_RIGHT, RULE_OR_LEFT, RULE_OR_RIGHT, RULE_OR_ELIM, RULE_FALSE_ELIM, RULE_EQ_ABSTRACT,
    RULE_EQ_REFL, RULE_USE, RULE_EXPORT, RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EQ_APPLY, RULE_EQ_SUBST, RULE_TRANSPORT,
    RULE_ND_LIFT, RULE_ND_OF_CLASS, DETAIL_ADMISSIBLE, DECL_AXIOM, RULE_CONVERT, DETAIL_UNFOLD, DETAIL_CONVERT,
    DETAIL_CONCLUSION, DETAIL_LOOKUP_MISS, DETAIL_HYPS, DETAIL_DEPS, DETAIL_HOME, DETAIL_LOCALS,
    DETAIL_NOT_CANONICAL, DETAIL_NOT_PROP, DETAIL_NOT_EQUATION, DETAIL_MIDDLE, DETAIL_TYPE, DETAIL_LAYOUT,
    DETAIL_SIGNATURE, DETAIL_BUDGET, DETAIL_SUBST, DETAIL_CONTEXT, DETAIL_VISIBLE, DETAIL_RULE, DETAIL_ANSWER,
    ENTRY_ASSUME, ENTRY_FIX, ENTRY_NONE,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_rules import check_proof, produce_proof_row
from judgment_core.checker_facts import th_equal
from judgment_core.checker_base import DEP_LOCAL as _DEP_LOCAL, RULE_FIRST_AUTHORING, RULE_LAST_AUTHORING, dep_tag
from judgment_core.checker_chunk import check_chunk, chunk_allowance
from judgment_core.checker_terms import compare_refs


def _row(mut w: World, rule: UInt8, ops: List[UInt32], conclusion: UInt32, hyps: List[UInt32], deps: List[UInt64],
         ctx: UInt32, home: UInt32 = NONE) -> UInt64:
    var items = List[UInt64]()
    for h in hyps:
        items.append(UInt64(h))
    var hs = w.bank[].hset(items^)
    var ds = w.bank[].dset(deps.copy())
    _ = w.bank[].proof(rule, ops, conclusion, hs, ds, ctx, w.thy, w.thy if home == NONE else home)
    return w.bank[].top() - 1


def _pid(w: World, seq: UInt64) -> UInt32:
    return UInt32(w.bank[].log[Int(seq)] & 0xFFFF_FFFF)


def _check(w: World, seq: UInt64) raises -> Optional[Refusal]:
    var v = w.view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var budget = Budget(UInt64.MAX)
    var r = check_proof(v, seq, budget, s)
    if r.is_ok():
        return None
    return r^._take_err()


def _pass(w: World, seq: UInt64, produce: Bool = True) raises:
    var r = _check(w, seq)
    if r:
        print("unexpected", r.value())
    assert_false(Bool(r))
    if produce:
        _produced(w, seq)


def _try_produce(v: MemView, mut s: Scratch, rule: UInt8, ctx: UInt32, sig: UInt32) raises -> Bool:
    # False for the one refusal a producer may get on a valid row: a trivial premise (Definition Q-16).
    try:
        produce_proof_row(v, s, rule, ctx, sig)
    except e:
        if e.kind == RefusalKind.UNSUPPORTED and e.detail == DETAIL_RULE:
            return False
        raise Error(String(e))
    return True


def _produced(w: World, seq: UInt64) raises:
    # Produce mode computes, from the row's operands, context and signature, exactly its stored fields; for a
    # declaration kind the sequent is given and the dependencies and home are computed.
    var v = MemView(w.bank, seq)
    var p = _pid(w, seq)
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    s.steps = UInt64.MAX
    for o in w.bank[].p_ops[Int(p)]:
        s.out_ops.append(o)
    var rule = w.bank[].p_rule[Int(p)]
    var conclusion = Ref(w.bank[].p_conclusion[Int(p)])
    var hyps = w.bank[].p_hyps[Int(p)]
    var deps = w.bank[].p_deps[Int(p)]
    if rule >= 0x10 and rule <= 0x19:
        s.out_conclusion = conclusion
        for i in range(Int(v.hset_count(hyps))):
            s.out_hyps.append(Ref(v.hset_item(hyps, UInt32(i))))
        for i in range(Int(v.dset_count(deps))):
            var item = v.dset_item(deps, UInt32(i))
            if dep_tag(item) == _DEP_LOCAL:
                s.out_locals.append(item)
    if not _try_produce(v, s, rule, w.bank[].p_context[Int(p)], w.bank[].p_signature[Int(p)]):
        return
    assert_equal(s.out_conclusion, conclusion, "produced conclusion")
    assert_equal(len(s.out_hyps), Int(v.hset_count(hyps)), "produced hypotheses")
    for i in range(len(s.out_hyps)):
        assert_equal(s.out_hyps[i], Ref(v.hset_item(hyps, UInt32(i))), "produced hypothesis")
    if len(s.out_deps) != Int(v.dset_count(deps)):
        print("produced deps", len(s.out_deps), "stored", v.dset_count(deps), "rule", rule, "seq", seq, "item0", v.dset_item(deps, 0) >> 32)
    assert_equal(len(s.out_deps), Int(v.dset_count(deps)), "produced dependencies")
    for i in range(len(s.out_deps)):
        assert_equal(s.out_deps[i], v.dset_item(deps, UInt32(i)), "produced dependency")
    assert_true(th_equal(v, s, s.out_home, UInt64(w.bank[].p_home[Int(p)])), "produced home")
    if rule >= 0x40:
        # A natural-deduction row's site: its frame is the entry frame, or that frame rebased to the site's theory.
        var ctx = w.bank[].p_context[Int(p)]
        assert_true(th_equal(v, s, s.out_site_theory, UInt64(v.ctx_theory(ctx))), "produced site theory")
        assert_true(ctx == s.out_site_entry or v.ctx_parent(ctx) == s.out_site_entry, "produced site entry")


def _refuse(w: World, seq: UInt64, kind: RefusalKind, detail: UInt16) raises:
    var r = _check(w, seq)
    assert_true(Bool(r))
    if r.value().kind != kind or r.value().detail != detail:
        print("expected", kind, detail, "got", r.value())
    assert_true(r.value().kind == kind)
    assert_equal(r.value().detail, detail)


def _no_deps() -> List[UInt64]:
    return List[UInt64]()


def test_refl() raises:
    var w = World()
    var cc = w.eq(w.nat, w.c, w.c)
    var cd = w.eq(w.nat, w.c, w.d)
    var xx = w.eq(w.nat, w.x, w.x)
    var raw_cd = w.spine(w.add, [w.c, w.d])
    var raw_dc = w.spine(w.add, [w.d, w.c])
    var two = w.lit(2)
    var ok = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.base_frame)
    var bc = _row(w, RULE_BETA_CONV, [w.c], cc, [], _no_deps(), w.base_frame)
    var wrong = _row(w, RULE_REFL, [w.c], cd, [], _no_deps(), w.base_frame)
    var home = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.base_frame, w.root)
    var no_v = _row(w, RULE_REFL, [w.x], xx, [], _no_deps(), w.x_frame)
    var with_v = _row(w, RULE_REFL, [w.x], xx, [], [dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    # A retained local: V may hold more than V_r.
    var retained = _row(w, RULE_REFL, [w.c], cc, [], [dep_item(DEP_LOCAL, w.y_local)], w.y_frame)
    var layout = _row(w, RULE_REFL, [w.c, w.c], cc, [], _no_deps(), w.base_frame)
    # refl of the literal 2 concludes True: `EQ` evaluates at the carrier.
    var lit = _row(w, RULE_REFL, [two], w.true_, [], _no_deps(), w.base_frame)
    var v = w.view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var raw = raw_dc if compare_refs(v, s, Ref(w.c), Ref(w.d)) < 0 else raw_cd
    var raw_eq = w.eq(w.nat, raw, raw)
    var noncanon = _row(w, RULE_REFL, [raw], raw_eq, [], _no_deps(), w.base_frame)
    _pass(w, ok)
    _pass(w, bc)
    _pass(w, with_v)
    _pass(w, retained, produce=False)  # V ⊋ V_r: a producer computes the minimal V
    _pass(w, lit)
    _refuse(w, wrong, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, home, RefusalKind.MISMATCH, DETAIL_HOME)
    _refuse(w, no_v, RefusalKind.MISMATCH, DETAIL_LOCALS)
    _refuse(w, layout, RefusalKind.MISMATCH, DETAIL_LAYOUT)
    _refuse(w, noncanon, RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL)


def test_assume_sym_trans() raises:
    var w = World()
    var px = w.spine(w.p, [w.x])
    var cd = w.eq(w.nat, w.c, w.d)
    var dc = w.eq(w.nat, w.d, w.c)
    var fc = w.spine(w.f, [w.c])
    var dfc = w.eq(w.nat, w.d, fc)
    var cfc = w.eq(w.nat, w.c, fc)
    var vx: List[UInt64] = [dep_item(DEP_LOCAL, w.x_local)]
    var a = _row(w, RULE_ASSUME, [px], px, [px], vx, w.x_frame)
    var not_prop = _row(w, RULE_ASSUME, [w.c], w.c, [w.c], _no_deps(), w.base_frame)
    var no_hyp = _row(w, RULE_ASSUME, [px], px, [], vx, w.x_frame)
    var a_cd = _row(w, RULE_ASSUME, [cd], cd, [cd], _no_deps(), w.base_frame)
    var a_dfc = _row(w, RULE_ASSUME, [dfc], dfc, [dfc], _no_deps(), w.base_frame)
    var p_cd = _pid(w, a_cd)
    var p_dfc = _pid(w, a_dfc)
    var p_px = _pid(w, a)
    var sym = _row(w, RULE_SYM, [p_cd], dc, [cd], _no_deps(), w.base_frame)
    var sym_wrong = _row(w, RULE_SYM, [p_cd], cd, [cd], _no_deps(), w.base_frame)
    var sym_hyps = _row(w, RULE_SYM, [p_cd], dc, [], _no_deps(), w.base_frame)
    var sym_noeq = _row(w, RULE_SYM, [p_px], px, [px], vx, w.x_frame)
    var trans = _row(w, RULE_TRANS, [p_cd, p_dfc], cfc, [cd, dfc], _no_deps(), w.base_frame)
    var middle = _row(w, RULE_TRANS, [p_cd, p_cd], cd, [cd], _no_deps(), w.base_frame)
    _pass(w, a)
    _pass(w, a_cd)
    _refuse(w, not_prop, RefusalKind.ILL_TYPED, DETAIL_NOT_PROP)
    _refuse(w, no_hyp, RefusalKind.MISMATCH, DETAIL_HYPS)
    _pass(w, sym)
    _refuse(w, sym_wrong, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, sym_hyps, RefusalKind.MISMATCH, DETAIL_HYPS)
    _refuse(w, sym_noeq, RefusalKind.SIDE_CONDITION, DETAIL_NOT_EQUATION)
    _pass(w, trans)
    _refuse(w, middle, RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)


def test_app_abs() raises:
    var w = World()
    var nn = w.n(w.bank[].core.arrow, [w.nat, w.nat])
    var fg = w.eq(nn, w.f, w.g)
    var cd = w.eq(w.nat, w.c, w.d)
    var fc = w.spine(w.f, [w.c])
    var gd = w.spine(w.g, [w.d])
    var fcgd = w.eq(w.nat, fc, gd)
    var a_fg = _row(w, RULE_ASSUME, [fg], fg, [fg], _no_deps(), w.base_frame)
    var a_cd = _row(w, RULE_ASSUME, [cd], cd, [cd], _no_deps(), w.base_frame)
    var app = _row(w, RULE_APP_THM, [_pid(w, a_fg), _pid(w, a_cd), 0], fcgd, [fg, cd], _no_deps(), w.base_frame)
    var ill = _row(w, RULE_APP_THM, [_pid(w, a_cd), _pid(w, a_cd), 0], cd, [cd], _no_deps(), w.base_frame)
    # absThm x on ⊢ f(x) = f(x): λ:nat. f(#0) on both sides; V loses x.
    var fx = w.spine(w.f, [w.x])
    var fxfx = w.eq(w.nat, fx, fx)
    var b0 = w.bank[].leaf(w.bank[].core.bvar, 0)
    var lam = w.n(w.lam, [w.nat, w.spine(w.f, [b0])])
    var lamlam = w.eq(nn, lam, lam)
    var vx: List[UInt64] = [dep_item(DEP_LOCAL, w.x_local)]
    var r_fx = _row(w, RULE_REFL, [fx], fxfx, [], vx, w.x_frame)
    var abs = _row(w, RULE_ABS_THM, [w.x_local, _pid(w, r_fx)], lamlam, [], _no_deps(), w.x_frame)
    var abs_v = _row(w, RULE_ABS_THM, [w.x_local, _pid(w, r_fx)], lamlam, [], vx, w.x_frame)
    # The eigenvariable condition: x occurs in the hypothesis x = c.
    var xc = w.eq(w.nat, w.x, w.c)
    var a_xc = _row(w, RULE_ASSUME, [xc], xc, [xc], vx, w.x_frame)
    var b_c = w.n(w.lam, [w.nat, b0])
    var lc = w.n(w.lam, [w.nat, w.c])
    var eigen = _row(w, RULE_ABS_THM, [w.x_local, _pid(w, a_xc)], w.eq(nn, b_c, lc), [xc], _no_deps(), w.x_frame)
    _pass(w, app)
    _refuse(w, ill, RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _pass(w, r_fx)
    _pass(w, abs)
    _pass(w, abs_v, produce=False)  # V keeps the abstracted local: valid, not minimal
    _refuse(w, eigen, RefusalKind.SIDE_CONDITION, DETAIL_EIGENVARIABLE)


def test_acu_app_thm() raises:
    # refl add(c) and d = c give add(c, d) = add(c, c), sorted.
    var w = World()
    var nn = w.n(w.bank[].core.arrow, [w.nat, w.nat])
    var addc = w.spine(w.add, [w.c])
    var refl_t = w.eq(nn, addc, addc)
    var dc = w.eq(w.nat, w.d, w.c)
    var cc_sum = w.spine(w.add, [w.c, w.c])
    var cd_sum = w.spine(w.add, [w.c, w.d])
    var dc_sum = w.spine(w.add, [w.d, w.c])
    var v = w.view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var sorted = cd_sum if compare_refs(v, s, Ref(w.c), Ref(w.d)) < 0 else dc_sum
    var unsorted = dc_sum if sorted == cd_sum else cd_sum
    var r1 = _row(w, RULE_REFL, [addc], refl_t, [], _no_deps(), w.base_frame)
    var a2 = _row(w, RULE_ASSUME, [dc], dc, [dc], _no_deps(), w.base_frame)
    var good = _row(w, RULE_APP_THM, [_pid(w, r1), _pid(w, a2), 0], w.eq(w.nat, sorted, cc_sum), [dc], _no_deps(), w.base_frame)
    var bad = _row(w, RULE_APP_THM, [_pid(w, r1), _pid(w, a2), 0], w.eq(w.nat, unsorted, cc_sum), [dc], _no_deps(), w.base_frame)
    # 2 + 3 folds to 5, which the bank lacks: LOOKUP_MISS.
    var two = w.lit(2)
    var three = w.lit(3)
    var add2 = w.spine(w.add, [two])
    var r3 = _row(w, RULE_REFL, [add2], w.eq(nn, add2, add2), [], _no_deps(), w.base_frame)
    var r4 = _row(w, RULE_REFL, [three], w.true_, [], _no_deps(), w.base_frame)
    var a5 = w.eq(w.nat, three, three)
    var a5r = _row(w, RULE_ASSUME, [a5], a5, [a5], _no_deps(), w.base_frame)
    _ = r4
    var miss = _row(w, RULE_APP_THM, [_pid(w, r3), _pid(w, a5r), 0], w.true_, [a5], _no_deps(), w.base_frame)
    _pass(w, good)
    _refuse(w, bad, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    # `a5` itself is `True` canonically, so the assume row's operand is not canonical.
    _refuse(w, a5r, RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL)
    # (add 2)(3) folds to 5 in scratch on both sides, and Eq(5, 5) evaluates to True, which the bank holds.
    _pass(w, miss)


def test_eqmp_deduct_provehyp() raises:
    var w = World()
    var pc = w.spine(w.p, [w.c])
    var pd = w.spine(w.p, [w.d])
    var pcpd = w.eq(w.prop, pc, pd)
    var a_eq = _row(w, RULE_ASSUME, [pcpd], pcpd, [pcpd], _no_deps(), w.base_frame)
    var a_pc = _row(w, RULE_ASSUME, [pc], pc, [pc], _no_deps(), w.base_frame)
    var a_pd = _row(w, RULE_ASSUME, [pd], pd, [pd], _no_deps(), w.base_frame)
    var mp = _row(w, RULE_EQ_MP, [_pid(w, a_eq), _pid(w, a_pc)], pd, [pcpd, pc], _no_deps(), w.base_frame)
    var mp_mid = _row(w, RULE_EQ_MP, [_pid(w, a_eq), _pid(w, a_pd)], pd, [pcpd, pd], _no_deps(), w.base_frame)
    var propext: List[UInt64] = [dep_item(DEP_DECL, w.bank[].core.propext)]
    var da = _row(w, RULE_DEDUCT_ANTISYM, [_pid(w, a_pc), _pid(w, a_pd)], pcpd, [pc, pd], propext, w.base_frame)
    var da_deps = _row(w, RULE_DEDUCT_ANTISYM, [_pid(w, a_pc), _pid(w, a_pd)], pcpd, [pc, pd], _no_deps(), w.base_frame)
    # deductAntisym of a theorem with itself discharges it: ⊢ P(c) = P(c).
    var pcpc = w.eq(w.prop, pc, pc)
    var da_self = _row(w, RULE_DEDUCT_ANTISYM, [_pid(w, a_pc), _pid(w, a_pc)], pcpc, [], propext, w.base_frame)
    var cc = w.eq(w.nat, w.c, w.c)
    var r_cc = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.base_frame)
    var a_cc = _row(w, RULE_ASSUME, [cc], cc, [cc], _no_deps(), w.base_frame)
    var ph = _row(w, RULE_PROVE_HYP, [_pid(w, r_cc), _pid(w, a_cc)], cc, [], _no_deps(), w.base_frame)
    var ph_hyps = _row(w, RULE_PROVE_HYP, [_pid(w, r_cc), _pid(w, a_cc)], cc, [cc], _no_deps(), w.base_frame)
    _pass(w, mp)
    _refuse(w, mp_mid, RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)
    _pass(w, da)
    _refuse(w, da_deps, RefusalKind.MISMATCH, DETAIL_DEPS)
    _pass(w, da_self)
    _pass(w, ph)
    _refuse(w, ph_hyps, RefusalKind.MISMATCH, DETAIL_HYPS)


def test_subst_lift() raises:
    var w = World()
    var xx = w.eq(w.nat, w.x, w.x)
    var cc = w.eq(w.nat, w.c, w.c)
    var vx: List[UInt64] = [dep_item(DEP_LOCAL, w.x_local)]
    var r_xx = _row(w, RULE_REFL, [w.x], xx, [], vx, w.x_frame)
    var q = _pid(w, r_xx)
    var sub = _row(w, RULE_SUBST, [q, 0, 1, w.x_local, w.c], cc, [], _no_deps(), w.x_frame)
    var sub_type = _row(w, RULE_SUBST, [q, 0, 1, w.x_local, w.p], cc, [], _no_deps(), w.x_frame)
    var sub_concl = _row(w, RULE_SUBST, [q, 0, 1, w.x_local, w.d], cc, [], _no_deps(), w.x_frame)
    # x ↦ f(y) keeps y: V_r = {y}.
    var fy = w.spine(w.f, [w.y])
    var fyfy = w.eq(w.nat, fy, fy)
    var vy: List[UInt64] = [dep_item(DEP_LOCAL, w.y_local)]
    var sub_y = _row(w, RULE_SUBST, [q, 0, 1, w.x_local, fy], fyfy, [], vy, w.y_frame)
    var sub_y_no_v = _row(w, RULE_SUBST, [q, 0, 1, w.x_local, fy], fyfy, [], _no_deps(), w.y_frame)
    var r_cc = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.base_frame)
    var lift = _row(w, RULE_LIFT, [_pid(w, r_cc)], cc, [], _no_deps(), w.base_frame)
    _pass(w, sub)
    _refuse(w, sub_type, RefusalKind.ILL_TYPED, DETAIL_TYPE)
    # d = d is not in the bank: the rebuilt conclusion misses.
    _refuse(w, sub_concl, RefusalKind.MISMATCH, DETAIL_LOOKUP_MISS)
    _pass(w, sub_y)
    _refuse(w, sub_y_no_v, RefusalKind.MISMATCH, DETAIL_LOCALS)
    _pass(w, lift)


def test_chunk() raises:
    var w = World()
    var cc = w.eq(w.nat, w.c, w.c)
    var cd = w.eq(w.nat, w.c, w.d)
    var dd = w.eq(w.nat, w.d, w.d)
    var start = w.bank[].top()
    _ = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.base_frame)
    var bad = _row(w, RULE_REFL, [w.c], cd, [], _no_deps(), w.base_frame)
    _ = _row(w, RULE_REFL, [w.d], dd, [], _no_deps(), w.base_frame)
    var bad2 = _row(w, RULE_REFL, [w.d], cd, [], _no_deps(), w.base_frame)
    var end = w.bank[].top()
    var v = w.view()
    var chunk = Chunk(start, end)
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var out = check_chunk(v, chunk, chunk_allowance(v, chunk), s)
    # The verdict covers the rows before the first refused row; every later failing row is reported.
    assert_false(Bool(out.stop))
    assert_equal(out.passed_end, bad)
    assert_equal(len(out.refused), 2)
    assert_equal(out.refused[0].row, bad)
    assert_equal(out.refused[1].row, bad2)
    # Deterministic, on a dirty pooled scratch: the same verdict and charges.
    var again = check_chunk(v, chunk, chunk_allowance(v, chunk), s)
    assert_equal(again.steps, out.steps)
    assert_equal(again.passed_end, out.passed_end)
    assert_equal(len(again.facts), len(out.facts))
    # With the facts published, the charges are the same (the P1 budget decision).
    for f in out.facts:

        w.bank[].facts[_key(UInt64(f.key.node), UInt64(f.key.signature))] = f
    var v2 = w.view()
    var cached = check_chunk(v2, chunk, chunk_allowance(v2, chunk), s)
    assert_equal(cached.steps, out.steps)
    # LIMIT stops the chunk; rechecking with more agrees on the rows decided before.
    var small = check_chunk(v, chunk, Budget(out.steps // 3), s)
    assert_true(Bool(small.stop))
    assert_true(small.stop.value().kind == RefusalKind.LIMIT)
    assert_equal(small.stop.value().detail, DETAIL_BUDGET)
    assert_true(small.passed_end <= out.passed_end)
    # An out-of-range chunk is UNREADY.
    var late = check_chunk(v, Chunk(start, end + 5), chunk_allowance(v, chunk), s)
    assert_true(late.stop.value().kind == RefusalKind.UNREADY)


def test_trivial_premises() raises:
    # Definition Q-16: premises that evaluated to True or False have no sides.
    var w = World()
    var nn = w.n(w.bank[].core.arrow, [w.nat, w.nat])
    var two = w.lit(2)
    var cd = w.eq(w.nat, w.c, w.d)
    var pc = w.spine(w.p, [w.c])
    var r_true = _row(w, RULE_REFL, [two], w.true_, [], _no_deps(), w.base_frame)
    var a_cd = _row(w, RULE_ASSUME, [cd], cd, [cd], _no_deps(), w.base_frame)
    var a_false = _row(w, RULE_ASSUME, [w.false_], w.false_, [w.false_], _no_deps(), w.base_frame)
    var t = _pid(w, r_true)
    var sym_true = _row(w, RULE_SYM, [t], w.true_, [], _no_deps(), w.base_frame)
    var trans_true = _row(w, RULE_TRANS, [t, _pid(w, a_cd)], cd, [cd], _no_deps(), w.base_frame)
    var trans_true2 = _row(w, RULE_TRANS, [_pid(w, a_cd), t], cd, [cd], _no_deps(), w.base_frame)
    var trans_wrong = _row(w, RULE_TRANS, [t, _pid(w, a_cd)], w.true_, [cd], _no_deps(), w.base_frame)
    # From False, any proposition, but a proposition.
    var sym_false = _row(w, RULE_SYM, [_pid(w, a_false)], pc, [w.false_], _no_deps(), w.base_frame)
    var sym_false_c = _row(w, RULE_SYM, [_pid(w, a_false)], w.c, [w.false_], _no_deps(), w.base_frame)
    var mp_true = _row(w, RULE_EQ_MP, [t, _pid(w, a_cd)], cd, [cd], _no_deps(), w.base_frame)
    # appThm with a True second premise takes x as an operand: f = g, 2 = 2 give f(2) = g(2).
    var fg = w.eq(nn, w.f, w.g)
    var a_fg = _row(w, RULE_ASSUME, [fg], fg, [fg], _no_deps(), w.base_frame)
    var f2g2 = w.eq(w.nat, w.spine(w.f, [two]), w.spine(w.g, [two]))
    var app_true = _row(w, RULE_APP_THM, [_pid(w, a_fg), t, 1, two], f2g2, [fg], _no_deps(), w.base_frame)
    var app_flag = _row(w, RULE_APP_THM, [_pid(w, a_fg), t, 0], f2g2, [fg], _no_deps(), w.base_frame)
    # absThm on True: Eq(u, u) with u = λ:nat. 2.
    var u = w.n(w.lam, [w.nat, two])
    var vx: List[UInt64] = [dep_item(DEP_LOCAL, w.x_local)]
    var abs_true = _row(w, RULE_ABS_THM, [w.x_local, t], w.eq(nn, u, u), [], _no_deps(), w.x_frame)
    var lc = w.n(w.lam, [w.nat, w.c])
    var abs_bad = _row(w, RULE_ABS_THM, [w.x_local, t], w.eq(nn, lc, lc), [], _no_deps(), w.x_frame)
    # absThm on False keeps the rule's shape (Theorem Q-28). ⊢^{x} False, from an assume with x retained: dropping x
    # with any conclusion, here False itself, would give ⊢ False where nat might be empty; the abstractions pass.
    var a_false_x = _row(w, RULE_ASSUME, [w.false_], w.false_, [w.false_], vx, w.x_frame)
    var fx = _pid(w, a_false_x)
    var u3 = w.n(w.lam, [w.nat, w.lit(3)])
    var abs_false_any = _row(w, RULE_ABS_THM, [w.x_local, fx], w.false_, [w.false_], _no_deps(), w.x_frame)
    var abs_false_eq = _row(w, RULE_ABS_THM, [w.x_local, fx], w.eq(nn, u, u3), [w.false_], _no_deps(), w.x_frame)
    var lx = w.n(w.lam, [w.nat, w.x])
    var abs_false_x = _row(w, RULE_ABS_THM, [w.x_local, fx], w.eq(nn, u, lx), [w.false_], vx, w.x_frame)
    var pp = w.n(w.bank[].core.arrow, [w.prop, w.nat])
    var lp = w.n(w.lam, [w.prop, two])
    var abs_false_tau = _row(w, RULE_ABS_THM, [w.x_local, fx], w.eq(pp, lp, lp), [w.false_], _no_deps(), w.x_frame)
    # A side of the right binder whose body has another type than the equation's: refused by typing.
    var lt = w.n(w.lam, [w.nat, w.true_])
    var abs_false_body = _row(w, RULE_ABS_THM, [w.x_local, fx], w.eq(nn, u, lt), [w.false_], _no_deps(), w.x_frame)
    # A False premise whose hypotheses mention x: Eq(P x, False) and P x give False by eqMp; absThm x refuses on the
    # eigenvariable condition, whatever the conclusion's shape.
    var px = w.spine(w.p, [w.x])
    var e_pf = w.eq(w.prop, px, w.false_)
    var a_epf = _row(w, RULE_ASSUME, [e_pf], e_pf, [e_pf], vx, w.x_frame)
    var a_px = _row(w, RULE_ASSUME, [px], px, [px], vx, w.x_frame)
    var mp_false = _row(w, RULE_EQ_MP, [_pid(w, a_epf), _pid(w, a_px)], w.false_, [e_pf, px], vx, w.x_frame)
    var abs_false_eigen = _row(w, RULE_ABS_THM, [w.x_local, _pid(w, mp_false)], w.eq(nn, u, u3), [e_pf, px],
                               _no_deps(), w.x_frame)
    _pass(w, sym_true)
    _pass(w, trans_true)
    _pass(w, trans_true2)
    _refuse(w, trans_wrong, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _pass(w, sym_false)
    _refuse(w, sym_false_c, RefusalKind.ILL_TYPED, DETAIL_NOT_PROP)
    _pass(w, mp_true)
    _pass(w, app_true)
    _refuse(w, app_flag, RefusalKind.MISMATCH, DETAIL_LAYOUT)
    _pass(w, abs_true)
    _refuse(w, abs_bad, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _pass(w, a_false_x, False)  # its retained local x is not a function of its operands
    _refuse(w, abs_false_any, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _pass(w, abs_false_eq)
    _refuse(w, abs_false_x, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, abs_false_tau, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, abs_false_body, RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _pass(w, mp_false)
    _refuse(w, abs_false_eigen, RefusalKind.SIDE_CONDITION, DETAIL_EIGENVARIABLE)


def test_inst_locals_and_frames() raises:
    var w = World()
    var cc = w.eq(w.nat, w.c, w.c)
    var r_cc = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.x_frame)
    # μ names x, which is not a free local of the premise.
    var sub = _row(w, RULE_SUBST, [_pid(w, r_cc), 0, 1, w.x_local, w.d], cc, [], _no_deps(), w.x_frame)
    _refuse(w, sub, RefusalKind.SIDE_CONDITION, DETAIL_SUBST)
    # Frames are checked rows: the World's frames pass; an assume of a non-proposition, a local's frame that does not
    # follow its local, and a rebase of a rebase do not.
    var start = UInt64(0)
    var bad_assume = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, w.c)
    var bad_seq = w.bank[].top() - 1
    var z = w.bank[].local("z", w.nat)
    _ = w.bank[].bytes(List[UInt8]("between".as_bytes()))
    var late_fix = w.bank[].frame(w.base_frame, w.thy, ENTRY_FIX, z)
    var late_seq = w.bank[].top() - 1
    var rebase = w.bank[].frame(w.base_frame, w.root, ENTRY_NONE, NONE)
    var rebase_seq = w.bank[].top() - 1
    _ = bad_assume
    _ = late_fix
    _ = rebase
    var v = w.view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var out = check_chunk(v, Chunk(start, v.top()), chunk_allowance(v, Chunk(start, v.top())), s)
    # Every frame of the World passes; the refused rows are the `subst` row and the three bad frames.
    assert_false(Bool(out.stop))
    assert_equal(out.passed_end, sub)
    assert_equal(len(out.refused), 4)
    assert_equal(out.refused[0].row, sub)
    assert_equal(out.refused[1].row, bad_seq)
    assert_true(out.refused[1].kind == RefusalKind.ILL_TYPED)
    assert_equal(out.refused[2].row, late_seq)
    assert_equal(out.refused[2].detail, DETAIL_CONTEXT)
    assert_equal(out.refused[3].row, rebase_seq)
    assert_equal(out.refused[3].detail, DETAIL_CONTEXT)



def test_declaration_kinds() raises:
    # Rows of the declaration kinds are `use` of a declaration's statement (Definitions Q-9 and Q-17).
    var w = World()
    var px = w.spine(w.p, [w.x])
    var py = w.spine(w.p, [w.y])
    var cd = w.eq(w.nat, w.c, w.d)
    var cc = w.eq(w.nat, w.c, w.c)
    var kc = w.eq(w.nat, w.k, w.c)
    var vx: List[UInt64] = [dep_item(DEP_DECL, w.ax_d), dep_item(DEP_LOCAL, w.x_local)]
    var vy: List[UInt64] = [dep_item(DEP_DECL, w.ax_d), dep_item(DEP_LOCAL, w.y_local)]
    var ax = _row(w, RULE_AXIOM, [w.ax_d, 0], px, [cd], vx, w.x_frame)
    var ax_part = _row(w, RULE_AXIOM, [w.ax_d, 1], px, [cd], vx, w.x_frame)
    var ax_form = _row(w, RULE_AXIOM, [w.k_d, 0], px, [cd], vx, w.x_frame)
    var ax_no_hyp = _row(w, RULE_AXIOM, [w.ax_d, 0], px, [], vx, w.x_frame)
    var ax_no_decl = _row(w, RULE_AXIOM, [w.ax_d, 0], px, [cd], [dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    # Renaming the quantified local gives the same closure.
    var ax_y = _row(w, RULE_AXIOM, [w.ax_d, 0], py, [cd], vy, w.y_frame)
    var k_eq = _row(w, RULE_DEFINE_CONST, [w.k_d, 0], kc, [], [dep_item(DEP_DECL, w.k_d)], w.base_frame)
    var k_wrong = _row(w, RULE_DEFINE_CONST, [w.k_d, 0], cc, [], [dep_item(DEP_DECL, w.k_d)], w.base_frame)
    var refl = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.base_frame)
    var proof = _pid(w, refl)
    w.bank[].d_ops[Int(w.thm_d)][3] = proof
    var thm = _row(w, RULE_THM, [proof, w.thm_d], cc, [], [dep_item(DEP_DECL, w.thm_d)], w.base_frame)
    var thm_other = _row(w, RULE_THM, [_pid(w, k_eq), w.thm_d], cc, [], [dep_item(DEP_DECL, w.thm_d)], w.base_frame)
    var thm_hyp = _row(w, RULE_THM, [proof, w.thm_d], cc, [cd], [dep_item(DEP_DECL, w.thm_d)], w.base_frame)
    var thm_axiom = _row(w, RULE_AXIOM, [w.thm_d, 0], cc, [], [dep_item(DEP_DECL, w.thm_d)], w.base_frame)
    var type_op = _row(w, RULE_DEFINE_TYPE_OP, [w.ax_d, 3], px, [], vx, w.x_frame)
    var td: List[UInt64] = [dep_item(DEP_DECL, w.td_d)]
    var fact3 = _row(w, RULE_DEFINE_TYPE_OP, [w.td_d, 3], w.td_fact3, [], td.copy(), w.base_frame)
    var fact4 = _row(w, RULE_DEFINE_TYPE_OP, [w.td_d, 4], w.td_fact4, [], td.copy(), w.base_frame)
    var fact_swapped = _row(w, RULE_DEFINE_TYPE_OP, [w.td_d, 3], w.td_fact4, [], td.copy(), w.base_frame)
    var fact_part = _row(w, RULE_DEFINE_TYPE_OP, [w.td_d, 2], w.td_fact3, [], td.copy(), w.base_frame)
    var spec: List[UInt64] = [dep_item(DEP_DECL, w.spec_d)]
    var s_fact = _row(w, RULE_DEFINE_CONST_LIST, [w.spec_d, 2], w.spec_fact, [], spec.copy(), w.base_frame)
    var s_part = _row(w, RULE_DEFINE_CONST_LIST, [w.spec_d, 1], w.spec_fact, [], spec.copy(), w.base_frame)
    var of_class = _row(w, RULE_OF_CLASS, [w.nat, w.td_d], w.true_, [], _no_deps(), w.base_frame)
    # E = {C} ∪ M(nat : {C}): the class and the instance nat :: C its descent uses (Definition Y-11).
    var cls: List[UInt64] = [dep_item(DEP_DECL, w.cls_d), dep_item(DEP_DECL, w.nat_inst)]
    var oc = _row(w, RULE_OF_CLASS, [w.nat, w.cls_d], w.cls_fact, [], cls.copy(), w.base_frame)
    var oc_prop = _row(w, RULE_OF_CLASS, [w.prop, w.cls_d], w.cls_fact, [], cls.copy(), w.base_frame)
    var oc_deps = _row(w, RULE_OF_CLASS, [w.nat, w.cls_d], w.cls_fact, [], _no_deps(), w.base_frame)
    _pass(w, ax)
    _pass(w, ax_y)
    _pass(w, k_eq)
    _pass(w, thm)
    _pass(w, thm_axiom)
    _refuse(w, ax_part, RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    _refuse(w, ax_form, RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    _refuse(w, ax_no_hyp, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, ax_no_decl, RefusalKind.MISMATCH, DETAIL_DEPS)
    _refuse(w, k_wrong, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, thm_other, RefusalKind.MISMATCH, DETAIL_PREMISE)
    _refuse(w, thm_hyp, RefusalKind.MISMATCH, DETAIL_HYPS)
    _refuse(w, type_op, RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    _pass(w, fact3)
    _pass(w, fact4)
    _pass(w, s_fact)
    _refuse(w, fact_swapped, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, fact_part, RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    _refuse(w, s_part, RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    _refuse(w, of_class, RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    _pass(w, oc)
    # Membership is computed per type now (LC-13), so no answer is waited for: of_class_c(TYPE[Prop]) is no node of
    # the bank, and the rebuilt conclusion's lookup refuses the row.
    _refuse(w, oc_prop, RefusalKind.MISMATCH, DETAIL_LOOKUP_MISS)
    _refuse(w, oc_deps, RefusalKind.MISMATCH, DETAIL_DEPS)



def test_natural_deduction() raises:
    # hypothesis, imp_intro, forall_intro, forall_elim and imp_elim rows (Definitions LC-8 to LC-10, K1.8).
    var w = World()
    var px = w.spine(w.p, [w.x])
    var pc = w.spine(w.p, [w.c])
    var imp_head = w.bank[].core.imp
    var a_frame = w.bank[].frame(w.x_frame, w.thy, ENTRY_ASSUME, px)
    var b_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, pc)
    var hx: List[UInt64] = [dep_item(DEP_HYP, a_frame), dep_item(DEP_LOCAL, w.x_local)]
    var hyp = _row(w, RULE_HYPOTHESIS, [a_frame, a_frame], px, [], hx.copy(), a_frame)
    var imp_px = w.n(imp_head, [px, px])
    var ii = _row(w, RULE_IMP_INTRO, [a_frame, _pid(w, hyp)], imp_px, [], [dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    var b0 = w.bank[].leaf(w.bank[].core.bvar, 0)
    var p0 = w.n(w.bank[].n_head[Int(w.p)], [b0])
    var all_imp = w.n(w.forall_head, [w.nat, w.n(w.lam, [w.nat, w.n(imp_head, [p0, p0])])])
    var fi = _row(w, RULE_FORALL_INTRO, [w.x_local, _pid(w, ii)], all_imp, [], _no_deps(), w.base_frame)
    var imp_pc = w.n(imp_head, [pc, pc])
    var fe = _row(w, RULE_FORALL_ELIM, [_pid(w, fi), w.c], imp_pc, [], _no_deps(), w.base_frame)
    var hb: List[UInt64] = [dep_item(DEP_HYP, b_frame)]
    var hyp_b = _row(w, RULE_HYPOTHESIS, [b_frame, b_frame], pc, [], hb.copy(), b_frame)
    var ie = _row(w, RULE_IMP_ELIM, [_pid(w, fe), _pid(w, hyp_b)], pc, [], hb.copy(), b_frame)
    # A sequent premise is read as its closure (Definition LC-21(1)): the axiom row's ∀x. Eq(c, d) → P x.
    var cd = w.eq(w.nat, w.c, w.d)
    var ax = _row(w, RULE_AXIOM, [w.ax_d, 0], px, [cd], [dep_item(DEP_DECL, w.ax_d), dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    var imp_cd = w.n(imp_head, [cd, pc])
    var fe_seq = _row(w, RULE_FORALL_ELIM, [_pid(w, ax), w.c], imp_cd, [], [dep_item(DEP_DECL, w.ax_d)], w.base_frame)
    # Refusals.
    var hyp_wrong = _row(w, RULE_HYPOTHESIS, [a_frame, a_frame], pc, [], hx.copy(), a_frame)
    var hyp_nodep = _row(w, RULE_HYPOTHESIS, [a_frame, a_frame], px, [], [dep_item(DEP_LOCAL, w.x_local)], a_frame)
    var ii_outer = _row(w, RULE_IMP_INTRO, [b_frame, _pid(w, hyp)], imp_px, [], [dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    var fi_site = _row(w, RULE_FORALL_INTRO, [w.x_local, _pid(w, ii)], all_imp, [], _no_deps(), w.x_frame)
    var fe_type = _row(w, RULE_FORALL_ELIM, [_pid(w, fi), w.true_], imp_pc, [], _no_deps(), w.base_frame)
    var sym_open = _row(w, RULE_SYM, [_pid(w, hyp)], px, [], hx.copy(), a_frame)
    _pass(w, hyp)
    _pass(w, ii)
    _pass(w, fi)
    _pass(w, fe)
    _pass(w, hyp_b)
    _pass(w, ie)
    _pass(w, ax)
    _pass(w, fe_seq)
    _refuse(w, hyp_wrong, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, hyp_nodep, RefusalKind.MISMATCH, DETAIL_DEPS)
    _refuse(w, ii_outer, RefusalKind.SIDE_CONDITION, DETAIL_EIGENVARIABLE)
    _refuse(w, fi_site, RefusalKind.MISMATCH, DETAIL_CONTEXT)
    _refuse(w, fe_type, RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _refuse(w, sym_open, RefusalKind.MISMATCH, DETAIL_DEPS)
    # A sequent rule may cite a natural-deduction row only when it has no hypothesis and no local (LC-21(2)).
    var sym_cites_open = _row(w, RULE_SYM, [_pid(w, hyp)], px, [], [dep_item(DEP_LOCAL, w.x_local)], a_frame)
    _refuse(w, sym_cites_open, RefusalKind.SCOPE, DETAIL_PREMISE)
    # →E whose second premise is not the antecedent.
    var ie_middle = _row(w, RULE_IMP_ELIM, [_pid(w, fe), _pid(w, hyp)], pc, [], hx.copy(), a_frame)
    _refuse(w, ie_middle, RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)


def test_convert() raises:
    # convert(p, Q, U) (Conv; Corollary C-8a): P(k) gives P(c) when k := c is transparent and in U.
    var w = World()
    w.bank[].d_ops[Int(w.k_d)][3] = 1
    var pk = w.spine(w.p, [w.k])
    var pc = w.spine(w.p, [w.c])
    var pd = w.spine(w.p, [w.d])
    var f = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, pk)
    var hf: List[UInt64] = [dep_item(DEP_HYP, f)]
    var hyp = _row(w, RULE_HYPOTHESIS, [f, f], pk, [], hf.copy(), f)
    var with_k: List[UInt64] = [dep_item(DEP_HYP, f), dep_item(DEP_DECL, w.k_d)]
    var conv = _row(w, RULE_CONVERT, [_pid(w, hyp), pc, 1, w.k_d], pc, [], with_k.copy(), f)
    # The other direction, and Q = A_p with U empty.
    var hyp_c = _row(w, RULE_HYPOTHESIS, [f, f], pk, [], hf.copy(), f)
    var same = _row(w, RULE_CONVERT, [_pid(w, hyp_c), pk, 0], pk, [], hf.copy(), f)
    _pass(w, hyp)
    _pass(w, conv)
    _pass(w, same)
    # Refusals: k not in U; a different proposition; U naming an axiom; the count disagreeing with the operands; the
    # unfolding's declaration missing from the dependencies.
    var no_u = _row(w, RULE_CONVERT, [_pid(w, hyp), pc, 0], pc, [], hf.copy(), f)
    var other = _row(w, RULE_CONVERT, [_pid(w, hyp), pd, 1, w.k_d], pd, [], with_k.copy(), f)
    var axiom_u = _row(w, RULE_CONVERT, [_pid(w, hyp), pc, 1, w.ax_d], pc, [], hf.copy(), f)
    var count = _row(w, RULE_CONVERT, [_pid(w, hyp), pc, 2, w.k_d], pc, [], with_k.copy(), f)
    var no_dep = _row(w, RULE_CONVERT, [_pid(w, hyp), pc, 1, w.k_d], pc, [], hf.copy(), f)
    _refuse(w, no_u, RefusalKind.SIDE_CONDITION, DETAIL_CONVERT)
    _refuse(w, other, RefusalKind.SIDE_CONDITION, DETAIL_CONVERT)
    _refuse(w, axiom_u, RefusalKind.SIDE_CONDITION, DETAIL_UNFOLD)
    _refuse(w, count, RefusalKind.MISMATCH, DETAIL_LAYOUT)
    _refuse(w, no_dep, RefusalKind.MISMATCH, DETAIL_DEPS)
    # An opaque definition never unfolds (C1.5).
    w.bank[].d_ops[Int(w.k_d)][3] = 0
    _refuse(w, conv, RefusalKind.SIDE_CONDITION, DETAIL_UNFOLD)


def test_nd_logic() raises:
    # truth, the ∧ and ∨ rules and false_elim (Definition LC-11's table; (⊤I) to (⊥E) of the deduction page).
    var w = World()
    var pc = w.spine(w.p, [w.c])
    var px = w.spine(w.p, [w.x])
    var and_h = w.bank[].core.and_
    var or_h = w.bank[].core.or_
    var imp_h = w.bank[].core.imp
    var b_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, pc)
    var c_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, pc)
    var f_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, w.false_)
    var hb: List[UInt64] = [dep_item(DEP_HYP, b_frame)]
    var hf: List[UInt64] = [dep_item(DEP_HYP, f_frame)]
    var hyp_b = _row(w, RULE_HYPOTHESIS, [b_frame, b_frame], pc, [], hb.copy(), b_frame)
    var hyp_c = _row(w, RULE_HYPOTHESIS, [c_frame, c_frame], pc, [], [dep_item(DEP_HYP, c_frame)], c_frame)
    var hyp_f = _row(w, RULE_HYPOTHESIS, [f_frame, f_frame], w.false_, [], hf.copy(), f_frame)
    # truth, at the frame given and at an assume frame.
    var tr = _row(w, RULE_TRUTH, [w.base_frame], w.true_, [], _no_deps(), w.base_frame)
    var tr_b = _row(w, RULE_TRUTH, [b_frame], w.true_, [], _no_deps(), b_frame)
    # ∧I, ∧E₁, ∧E₂.
    var pc_and = w.n(and_h, [pc, pc])
    var ai = _row(w, RULE_AND_INTRO, [_pid(w, hyp_b), _pid(w, hyp_b)], pc_and, [], hb.copy(), b_frame)
    var al = _row(w, RULE_AND_LEFT, [_pid(w, ai)], pc, [], hb.copy(), b_frame)
    var ar = _row(w, RULE_AND_RIGHT, [_pid(w, ai)], pc, [], hb.copy(), b_frame)
    var t_and = w.n(and_h, [w.true_, pc])
    var ai_mixed = _row(w, RULE_AND_INTRO, [_pid(w, tr), _pid(w, hyp_b)], t_and, [], hb.copy(), b_frame)
    var ar_mixed = _row(w, RULE_AND_RIGHT, [_pid(w, ai_mixed)], pc, [], hb.copy(), b_frame)
    # ∨I₁, ∨I₂, and ∨E with cases proved by →I.
    var pc_or_f = w.n(or_h, [pc, w.false_])
    var ol = _row(w, RULE_OR_LEFT, [_pid(w, hyp_b), w.false_], pc_or_f, [], hb.copy(), b_frame)
    var t_or_pc = w.n(or_h, [w.true_, pc])
    var orr = _row(w, RULE_OR_RIGHT, [w.true_, _pid(w, hyp_b)], t_or_pc, [], hb.copy(), b_frame)
    var pc_or_pc = w.n(or_h, [pc, pc])
    var ol2 = _row(w, RULE_OR_LEFT, [_pid(w, hyp_b), pc], pc_or_pc, [], hb.copy(), b_frame)
    var pc_pc = w.n(imp_h, [pc, pc])
    var ii = _row(w, RULE_IMP_INTRO, [c_frame, _pid(w, hyp_c)], pc_pc, [], _no_deps(), w.base_frame)
    var oe = _row(w, RULE_OR_ELIM, [_pid(w, ol2), _pid(w, ii), _pid(w, ii)], pc, [], hb.copy(), b_frame)
    # ⊥E.
    var fe = _row(w, RULE_FALSE_ELIM, [_pid(w, hyp_f), pc], pc, [], hf.copy(), f_frame)
    # A term argument with a local: its scope joins the site (Definition LC-9), its local the summary.
    var pc_or_px = w.n(or_h, [pc, px])
    var hx_frame = w.bank[].frame(w.x_frame, w.thy, ENTRY_ASSUME, pc)
    var hxs: List[UInt64] = [dep_item(DEP_HYP, hx_frame)]
    var hyp_hx = _row(w, RULE_HYPOTHESIS, [hx_frame, hx_frame], pc, [], hxs.copy(), hx_frame)
    var hxl: List[UInt64] = [dep_item(DEP_HYP, hx_frame), dep_item(DEP_LOCAL, w.x_local)]
    var ol_x = _row(w, RULE_OR_LEFT, [_pid(w, hyp_hx), px], pc_or_px, [], hxl.copy(), hx_frame)
    _pass(w, tr)
    _pass(w, tr_b)
    _pass(w, ai)
    _pass(w, al)
    _pass(w, ar)
    _pass(w, ai_mixed)
    _pass(w, ar_mixed)
    _pass(w, ol)
    _pass(w, orr)
    _pass(w, ol2)
    _pass(w, ii)
    _pass(w, oe)
    _pass(w, fe)
    _pass(w, ol_x)
    # Refusals.
    var tr_site = _row(w, RULE_TRUTH, [b_frame], w.true_, [], _no_deps(), w.base_frame)
    _refuse(w, tr_site, RefusalKind.MISMATCH, DETAIL_CONTEXT)
    var ai_nodep = _row(w, RULE_AND_INTRO, [_pid(w, hyp_b), _pid(w, hyp_b)], pc_and, [], _no_deps(), b_frame)
    _refuse(w, ai_nodep, RefusalKind.MISMATCH, DETAIL_DEPS)
    var al_shape = _row(w, RULE_AND_LEFT, [_pid(w, hyp_b)], pc, [], hb.copy(), b_frame)
    _refuse(w, al_shape, RefusalKind.MISMATCH, DETAIL_PREMISE)
    var al_wrong = _row(w, RULE_AND_LEFT, [_pid(w, ai_mixed)], pc, [], hb.copy(), b_frame)
    _refuse(w, al_wrong, RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var ol_term = _row(w, RULE_OR_LEFT, [_pid(w, hyp_b), w.c], pc_or_f, [], hb.copy(), b_frame)
    _refuse(w, ol_term, RefusalKind.ILL_TYPED, DETAIL_NOT_PROP)
    # Two hypotheses on different chains have no common site.
    var ai_chains = _row(w, RULE_AND_INTRO, [_pid(w, hyp_b), _pid(w, hyp_c)], pc_and, [], [dep_item(DEP_HYP, b_frame), dep_item(DEP_HYP, c_frame)], b_frame)
    _refuse(w, ai_chains, RefusalKind.SCOPE, DETAIL_CONTEXT)
    # A term whose local is fixed off the premise's chain.
    var ol_off = _row(w, RULE_OR_LEFT, [_pid(w, hyp_b), px], pc_or_px, [], [dep_item(DEP_HYP, b_frame), dep_item(DEP_LOCAL, w.x_local)], b_frame)
    _refuse(w, ol_off, RefusalKind.SCOPE, DETAIL_CONTEXT)
    var fe_off = _row(w, RULE_FALSE_ELIM, [_pid(w, hyp_f), px], px, [], hf.copy(), f_frame)
    _refuse(w, fe_off, RefusalKind.SCOPE, DETAIL_CONTEXT)
    var oe_case = _row(w, RULE_OR_ELIM, [_pid(w, orr), _pid(w, ii), _pid(w, ii)], pc, [], hb.copy(), b_frame)
    _refuse(w, oe_case, RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)
    var oe_shape = _row(w, RULE_OR_ELIM, [_pid(w, hyp_b), _pid(w, ii), _pid(w, ii)], pc, [], hb.copy(), b_frame)
    _refuse(w, oe_shape, RefusalKind.MISMATCH, DETAIL_PREMISE)
    var fe_shape = _row(w, RULE_FALSE_ELIM, [_pid(w, hyp_b), pc], pc, [], hb.copy(), b_frame)
    _refuse(w, fe_shape, RefusalKind.MISMATCH, DETAIL_PREMISE)
    # ξ: refl x read as its closure ∀x. x = x, instantiated at x, then abstracted over x (eq_abstract).
    var xx = w.eq(w.nat, w.x, w.x)
    var rx = _row(w, RULE_REFL, [w.x], xx, [], [dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    var fex = _row(w, RULE_FORALL_ELIM, [_pid(w, rx), w.x], xx, [], [dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    var lam0 = w.n(w.lam, [w.nat, w.bank[].leaf(w.bank[].core.bvar, 0)])
    var nn = w.bank[].node(w.bank[].core.arrow, 0, [w.nat, w.nat])
    var ea = _row(w, RULE_EQ_ABSTRACT, [w.x_local, _pid(w, fex)], w.eq(nn, lam0, lam0), [], _no_deps(), w.base_frame)
    _pass(w, fex)
    _pass(w, ea)
    var ea_site = _row(w, RULE_EQ_ABSTRACT, [w.x_local, _pid(w, fex)], w.eq(nn, lam0, lam0), [], _no_deps(), w.x_frame)
    _refuse(w, ea_site, RefusalKind.MISMATCH, DETAIL_CONTEXT)
    var ea_inner = _row(w, RULE_EQ_ABSTRACT, [w.x_local, _pid(w, hyp_hx)], w.eq(nn, lam0, lam0), [], hxs.copy(), hx_frame)
    _refuse(w, ea_inner, RefusalKind.SIDE_CONDITION, DETAIL_EIGENVARIABLE)
    var ax_frame = w.bank[].frame(w.x_frame, w.thy, ENTRY_ASSUME, px)
    var hyp_ax = _row(w, RULE_HYPOTHESIS, [ax_frame, ax_frame], px, [], [dep_item(DEP_HYP, ax_frame), dep_item(DEP_LOCAL, w.x_local)], ax_frame)
    var px_px = w.n(imp_h, [px, px])
    var ii_x = _row(w, RULE_IMP_INTRO, [ax_frame, _pid(w, hyp_ax)], px_px, [], [dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    _pass(w, ii_x)
    var ea_shape = _row(w, RULE_EQ_ABSTRACT, [w.x_local, _pid(w, ii_x)], w.eq(nn, lam0, lam0), [], _no_deps(), w.base_frame)
    _refuse(w, ea_shape, RefusalKind.SIDE_CONDITION, DETAIL_NOT_EQUATION)
    # A sequent rule cites an open ∧ row only closed (Definition LC-21(2)).
    var sym_open = _row(w, RULE_SYM, [_pid(w, al)], pc, [], _no_deps(), b_frame)
    _refuse(w, sym_open, RefusalKind.SCOPE, DETAIL_PREMISE)


def test_eq_refl() raises:
    # eq_refl(Γ, t) (Refl; Definition LC-11's table): t = t at t's type, at the site of Γ and t's scope.
    var w = World()
    var pc = w.spine(w.p, [w.c])
    var b_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, pc)
    var cc = w.eq(w.nat, w.c, w.c)
    var xx = w.eq(w.nat, w.x, w.x)
    var xl: List[UInt64] = [dep_item(DEP_LOCAL, w.x_local)]
    var at_base = _row(w, RULE_EQ_REFL, [w.base_frame, w.c], cc, [], _no_deps(), w.base_frame)
    # At an assume frame: no hypothesis joins the summary.
    var under_b = _row(w, RULE_EQ_REFL, [b_frame, w.c], cc, [], _no_deps(), b_frame)
    # A term with a local: its fix frame is the site, its local in the summary.
    var local = _row(w, RULE_EQ_REFL, [w.base_frame, w.x], xx, [], xl.copy(), w.x_frame)
    # A proposition is a term too: T = T at Prop.
    var tt = _row(w, RULE_EQ_REFL, [w.base_frame, w.true_], w.eq(w.bank[].core.prop, w.true_, w.true_), [], _no_deps(), w.base_frame)
    _pass(w, at_base)
    _pass(w, under_b)
    _pass(w, local)
    _pass(w, tt)
    # Refusals: a type; another conclusion; a site other than the join; the local missing; a frame off t's chain.
    _refuse(w, _row(w, RULE_EQ_REFL, [w.base_frame, w.nat], cc, [], _no_deps(), w.base_frame), RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _refuse(w, _row(w, RULE_EQ_REFL, [w.base_frame, w.c], w.eq(w.nat, w.c, w.d), [], _no_deps(), w.base_frame), RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, _row(w, RULE_EQ_REFL, [b_frame, w.c], cc, [], _no_deps(), w.base_frame), RefusalKind.MISMATCH, DETAIL_CONTEXT)
    _refuse(w, _row(w, RULE_EQ_REFL, [w.base_frame, w.x], xx, [], _no_deps(), w.x_frame), RefusalKind.MISMATCH, DETAIL_DEPS)
    _refuse(w, _row(w, RULE_EQ_REFL, [b_frame, w.x], xx, [], xl.copy(), b_frame), RefusalKind.SCOPE, DETAIL_CONTEXT)
    _refuse(w, _row(w, RULE_EQ_REFL, [w.base_frame], cc, [], _no_deps(), w.base_frame), RefusalKind.MISMATCH, DETAIL_LAYOUT)


def test_use_nd() raises:
    # use(Γ, d, τ̄, t̄) (Use, then ∀E; Definition LC-11's table) of an axiom, a definition's equation and a `Proven`
    # statement, none with type parameters here; the sorted and polymorphic cases are test_sorts'.
    var w = World()
    var imp_h = w.bank[].core.imp
    var cd = w.eq(w.nat, w.c, w.d)
    var b0 = w.bank[].leaf(w.bank[].core.bvar, 0)
    var p0 = w.n(w.bank[].n_head[Int(w.p)], [b0])
    var ax_stmt = w.n(w.forall_head, [w.nat, w.n(w.lam, [w.nat, w.n(imp_h, [cd, p0])])])
    var dax: List[UInt64] = [dep_item(DEP_DECL, w.ax_d)]
    var whole = _row(w, RULE_USE, [w.base_frame, w.ax_d, 0, 0], ax_stmt, [], dax.copy(), w.base_frame)
    var at_c = _row(w, RULE_USE, [w.base_frame, w.ax_d, 0, 1, w.c], w.n(imp_h, [cd, w.spine(w.p, [w.c])]), [], dax.copy(), w.base_frame)
    var dx: List[UInt64] = [dep_item(DEP_DECL, w.ax_d), dep_item(DEP_LOCAL, w.x_local)]
    var at_x = _row(w, RULE_USE, [w.base_frame, w.ax_d, 0, 1, w.x], w.n(imp_h, [cd, w.spine(w.p, [w.x])]), [], dx.copy(), w.x_frame)
    var keq = _row(w, RULE_USE, [w.base_frame, w.k_d, 0, 0], w.eq(w.nat, w.k, w.c), [], [dep_item(DEP_DECL, w.k_d)], w.base_frame)
    var thm = _row(w, RULE_USE, [w.base_frame, w.thm_d, 0, 0], w.eq(w.nat, w.c, w.c), [], [dep_item(DEP_DECL, w.thm_d)], w.base_frame)
    _pass(w, whole)
    _pass(w, at_c)
    _pass(w, at_x)
    _pass(w, keq)
    _pass(w, thm)
    # Refusals: more terms than quantifiers; a term of another type; a type argument d has no parameter for; a
    # declaration of another form; the layout's counts; the declaration missing from the dependencies; a site that
    # ignores the term's local.
    var two = _row(w, RULE_USE, [w.base_frame, w.ax_d, 0, 2, w.c, w.c], cd, [], dax.copy(), w.base_frame)
    _refuse(w, two, RefusalKind.MISMATCH, DETAIL_PREMISE)
    var typed = _row(w, RULE_USE, [w.base_frame, w.ax_d, 0, 1, w.true_], cd, [], dax.copy(), w.base_frame)
    _refuse(w, typed, RefusalKind.ILL_TYPED, DETAIL_TYPE)
    var arity = _row(w, RULE_USE, [w.base_frame, w.ax_d, 1, w.nat, 0], ax_stmt, [], dax.copy(), w.base_frame)
    _refuse(w, arity, RefusalKind.ILL_TYPED, DETAIL_TYPE)
    var form = _row(w, RULE_USE, [w.base_frame, w.td_d, 0, 0], ax_stmt, [], [dep_item(DEP_DECL, w.td_d)], w.base_frame)
    _refuse(w, form, RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var count = _row(w, RULE_USE, [w.base_frame, w.ax_d, 0, 2, w.c], ax_stmt, [], dax.copy(), w.base_frame)
    _refuse(w, count, RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var nodep = _row(w, RULE_USE, [w.base_frame, w.ax_d, 0, 0], ax_stmt, [], _no_deps(), w.base_frame)
    _refuse(w, nodep, RefusalKind.MISMATCH, DETAIL_DEPS)
    var site = _row(w, RULE_USE, [w.base_frame, w.ax_d, 0, 1, w.x], w.n(imp_h, [cd, w.spine(w.p, [w.x])]), [], dx.copy(), w.base_frame)
    _refuse(w, site, RefusalKind.SCOPE, DETAIL_CONTEXT)
    # K2.9: thm made polymorphic, ∀x:α. x = x, used at nat → nat: read in its parent's (the root's) signature and
    # lifted. Without the root's SIGNATURE answer the row is UNREADY: the root is not below itself, so a missing
    # answer is never read as the core prefix's.
    var alpha = w.alpha
    var refl_a = w.n(w.forall_head, [alpha, w.n(w.lam, [alpha, w.eq(alpha, b0, b0)])])
    w.bank[].d_ops[Int(w.thm_d)] = [w.bank[].name("thm"), refl_a, 1, alpha, NONE]
    var nn = w.bank[].node(w.bank[].core.arrow, 0, [w.nat, w.nat])
    var refl_nn = w.n(w.forall_head, [nn, w.n(w.lam, [nn, w.eq(nn, b0, b0)])])
    var at_fn = _row(w, RULE_USE, [w.base_frame, w.thm_d, 1, nn, 0], refl_nn, [], [dep_item(DEP_DECL, w.thm_d)], w.base_frame)
    _pass(w, at_fn)
    _ = w.bank[].sig_of.pop(Int(w.root))
    _refuse(w, at_fn, RefusalKind.UNREADY, DETAIL_ANSWER)


def test_export() raises:
    # export(p, Γ_o) (Theorem D-4, K1.9): from {a : P x} under x, discharging and generalizing up to Γ_o, innermost
    # first; unused entries are skipped.
    var w = World()
    var px = w.spine(w.p, [w.x])
    var pc = w.spine(w.p, [w.c])
    var imp_h = w.bank[].core.imp
    var a_frame = w.bank[].frame(w.x_frame, w.thy, ENTRY_ASSUME, px)
    var b_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, pc)
    var hx: List[UInt64] = [dep_item(DEP_HYP, a_frame), dep_item(DEP_LOCAL, w.x_local)]
    var xl: List[UInt64] = [dep_item(DEP_LOCAL, w.x_local)]
    var hyp = _row(w, RULE_HYPOTHESIS, [a_frame, a_frame], px, [], hx.copy(), a_frame)
    var b0 = w.bank[].leaf(w.bank[].core.bvar, 0)
    var p0 = w.n(w.bank[].n_head[Int(w.p)], [b0])
    var all_imp = w.n(w.forall_head, [w.nat, w.n(w.lam, [w.nat, w.n(imp_h, [p0, p0])])])
    var to_base = _row(w, RULE_EXPORT, [_pid(w, hyp), w.base_frame], all_imp, [], _no_deps(), w.base_frame)
    var to_x = _row(w, RULE_EXPORT, [_pid(w, hyp), w.x_frame], w.n(imp_h, [px, px]), [], xl.copy(), w.x_frame)
    var to_self = _row(w, RULE_EXPORT, [_pid(w, hyp), a_frame], px, [], hx.copy(), a_frame)
    # truth under a and x uses neither: both are skipped.
    var tr = _row(w, RULE_TRUTH, [a_frame], w.true_, [], _no_deps(), a_frame)
    var tr_out = _row(w, RULE_EXPORT, [_pid(w, tr), w.base_frame], w.true_, [], _no_deps(), w.base_frame)
    _pass(w, hyp)
    _pass(w, to_base)
    _pass(w, to_x)
    _pass(w, to_self)
    _pass(w, tr)
    _pass(w, tr_out)
    # Refusals: an outer context off p's chain; another conclusion; a kept local missing; a site other than Γ_o.
    _refuse(w, _row(w, RULE_EXPORT, [_pid(w, hyp), b_frame], all_imp, [], _no_deps(), b_frame), RefusalKind.SCOPE, DETAIL_CONTEXT)
    _refuse(w, _row(w, RULE_EXPORT, [_pid(w, hyp), w.base_frame], w.n(imp_h, [px, px]), [], _no_deps(), w.base_frame), RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, _row(w, RULE_EXPORT, [_pid(w, hyp), w.x_frame], w.n(imp_h, [px, px]), [], _no_deps(), w.x_frame), RefusalKind.MISMATCH, DETAIL_DEPS)
    _refuse(w, _row(w, RULE_EXPORT, [_pid(w, hyp), w.x_frame], w.n(imp_h, [px, px]), [], xl.copy(), a_frame), RefusalKind.MISMATCH, DETAIL_CONTEXT)
    # A discharged hypothesis that mentions a local the conclusion does not: fix x; assume f : P c ∧ x = x; and_left
    # gives P c; export to the base generalizes x through the hypothesis's locals: ∀x. (P c ∧ x = x) → P c.
    var and_h = w.bank[].core.and_
    var bx = w.n(and_h, [pc, w.eq(w.nat, w.x, w.x)])
    var f_frame = w.bank[].frame(w.x_frame, w.thy, ENTRY_ASSUME, bx)
    var hf: List[UInt64] = [dep_item(DEP_HYP, f_frame), dep_item(DEP_LOCAL, w.x_local)]
    var hyp_f = _row(w, RULE_HYPOTHESIS, [f_frame, f_frame], bx, [], hf.copy(), f_frame)
    var left = _row(w, RULE_AND_LEFT, [_pid(w, hyp_f)], pc, [], hf.copy(), f_frame)
    var b0x = w.n(and_h, [pc, w.eq(w.nat, b0, b0)])
    var gen = w.n(w.forall_head, [w.nat, w.n(w.lam, [w.nat, w.n(imp_h, [b0x, pc])])])
    var out = _row(w, RULE_EXPORT, [_pid(w, left), w.base_frame], gen, [], _no_deps(), w.base_frame)
    _pass(w, hyp_f)
    _pass(w, left)
    _pass(w, out)


def test_eq_sym_trans() raises:
    # eq_sym(p) and eq_trans(p, q) (Sym, Trans; Definition LC-11's table) over hypotheses c = d and d = c.
    var w = World()
    var cd = w.eq(w.nat, w.c, w.d)
    var dc = w.eq(w.nat, w.d, w.c)
    var cc = w.eq(w.nat, w.c, w.c)
    var f = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, cd)
    var g = w.bank[].frame(f, w.thy, ENTRY_ASSUME, dc)
    var hf: List[UInt64] = [dep_item(DEP_HYP, f)]
    var hfg: List[UInt64] = [dep_item(DEP_HYP, f), dep_item(DEP_HYP, g)]
    var hyp_cd = _row(w, RULE_HYPOTHESIS, [f, f], cd, [], hf.copy(), f)
    var hyp_dc = _row(w, RULE_HYPOTHESIS, [g, g], dc, [], [dep_item(DEP_HYP, g)], g)
    var sym = _row(w, RULE_EQ_SYM, [_pid(w, hyp_cd)], dc, [], hf.copy(), f)
    var trans = _row(w, RULE_EQ_TRANS, [_pid(w, hyp_cd), _pid(w, hyp_dc)], cc, [], hfg.copy(), g)
    # A closed sequent premise is read as its closure, itself here.
    var refl = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.base_frame)
    var sym_seq = _row(w, RULE_EQ_SYM, [_pid(w, refl)], cc, [], _no_deps(), w.base_frame)
    _pass(w, hyp_cd)
    _pass(w, hyp_dc)
    _pass(w, sym)
    _pass(w, trans)
    _pass(w, refl)
    _pass(w, sym_seq)
    # Refusals: a premise that is not an equation; middle terms that differ; another conclusion; a hypothesis missing.
    var tr = _row(w, RULE_TRUTH, [w.base_frame], w.true_, [], _no_deps(), w.base_frame)
    _refuse(w, _row(w, RULE_EQ_SYM, [_pid(w, tr)], w.true_, [], _no_deps(), w.base_frame), RefusalKind.MISMATCH, DETAIL_PREMISE)
    _refuse(w, _row(w, RULE_EQ_TRANS, [_pid(w, hyp_cd), _pid(w, hyp_cd)], cd, [], hf.copy(), f), RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)
    _refuse(w, _row(w, RULE_EQ_SYM, [_pid(w, hyp_cd)], cd, [], hf.copy(), f), RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, _row(w, RULE_EQ_TRANS, [_pid(w, hyp_cd), _pid(w, hyp_dc)], cc, [], hf.copy(), g), RefusalKind.MISMATCH, DETAIL_DEPS)


def test_eq_apply() raises:
    # eq_apply(p, q̄) (Cong; Definition LC-11's table): from f = g and c = d, f c = g d.
    var w = World()
    var nn = w.bank[].node(w.bank[].core.arrow, 0, [w.nat, w.nat])
    var fg = w.eq(nn, w.f, w.g)
    var cd = w.eq(w.nat, w.c, w.d)
    var pp = w.eq(w.bank[].core.prop, w.spine(w.p, [w.c]), w.spine(w.p, [w.c]))
    var a = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, fg)
    var b = w.bank[].frame(a, w.thy, ENTRY_ASSUME, cd)
    var c = w.bank[].frame(b, w.thy, ENTRY_ASSUME, pp)
    var ha: List[UInt64] = [dep_item(DEP_HYP, a)]
    var hab: List[UInt64] = [dep_item(DEP_HYP, a), dep_item(DEP_HYP, b)]
    var hyp_fg = _row(w, RULE_HYPOTHESIS, [a, a], fg, [], ha.copy(), a)
    var hyp_cd = _row(w, RULE_HYPOTHESIS, [b, b], cd, [], [dep_item(DEP_HYP, b)], b)
    var hyp_pp = _row(w, RULE_HYPOTHESIS, [c, c], pp, [], [dep_item(DEP_HYP, c)], c)
    var fcgd = w.eq(w.nat, w.spine(w.f, [w.c]), w.spine(w.g, [w.d]))
    var cong = _row(w, RULE_EQ_APPLY, [_pid(w, hyp_fg), 1, _pid(w, hyp_cd)], fcgd, [], hab.copy(), b)
    var none = _row(w, RULE_EQ_APPLY, [_pid(w, hyp_fg), 0], fg, [], ha.copy(), a)
    _pass(w, hyp_fg)
    _pass(w, hyp_cd)
    _pass(w, hyp_pp)
    _pass(w, cong)
    _pass(w, none)
    # β: from (λx. x) = f and c = d, c = f d.
    var lam_id = w.n(w.lam, [w.nat, w.bank[].leaf(w.bank[].core.bvar, 0)])
    var idf = w.eq(nn, lam_id, w.f)
    var e = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, idf)
    var e2 = w.bank[].frame(e, w.thy, ENTRY_ASSUME, cd)
    var hyp_id = _row(w, RULE_HYPOTHESIS, [e, e], idf, [], [dep_item(DEP_HYP, e)], e)
    var hyp_cd2 = _row(w, RULE_HYPOTHESIS, [e2, e2], cd, [], [dep_item(DEP_HYP, e2)], e2)
    var beta = _row(w, RULE_EQ_APPLY, [_pid(w, hyp_id), 1, _pid(w, hyp_cd2)], w.eq(w.nat, w.c, w.spine(w.f, [w.d])), [],
                    [dep_item(DEP_HYP, e), dep_item(DEP_HYP, e2)], e2)
    _pass(w, hyp_id)
    _pass(w, hyp_cd2)
    _pass(w, beta)
    # Refusals: an argument of another type; more arguments than arrows; the count; a premise not an equation;
    # another conclusion; a hypothesis missing.
    var habc: List[UInt64] = [dep_item(DEP_HYP, a), dep_item(DEP_HYP, b), dep_item(DEP_HYP, c)]
    _refuse(w, _row(w, RULE_EQ_APPLY, [_pid(w, hyp_fg), 1, _pid(w, hyp_pp)], fcgd, [], habc.copy(), c), RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _refuse(w, _row(w, RULE_EQ_APPLY, [_pid(w, hyp_fg), 2, _pid(w, hyp_cd), _pid(w, hyp_cd)], fcgd, [], hab.copy(), b), RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _refuse(w, _row(w, RULE_EQ_APPLY, [_pid(w, hyp_fg), 2, _pid(w, hyp_cd)], fcgd, [], hab.copy(), b), RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var tr = _row(w, RULE_TRUTH, [w.base_frame], w.true_, [], _no_deps(), w.base_frame)
    _refuse(w, _row(w, RULE_EQ_APPLY, [_pid(w, tr), 0], w.true_, [], _no_deps(), w.base_frame), RefusalKind.MISMATCH, DETAIL_PREMISE)
    _refuse(w, _row(w, RULE_EQ_APPLY, [_pid(w, hyp_fg), 1, _pid(w, hyp_cd)], w.eq(w.nat, w.spine(w.f, [w.c]), w.spine(w.g, [w.c])), [], hab.copy(), b), RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, _row(w, RULE_EQ_APPLY, [_pid(w, hyp_fg), 1, _pid(w, hyp_cd)], fcgd, [], ha.copy(), b), RefusalKind.MISMATCH, DETAIL_DEPS)
    # An argument equation between equal literals is canonically True, with no sides: a clean refusal (LC-11 note).
    var three = w.lit(3)
    var refl3 = _row(w, RULE_EQ_REFL, [w.base_frame, three], w.true_, [], _no_deps(), w.base_frame)
    _pass(w, refl3)
    var f3 = w.eq(w.nat, w.spine(w.f, [three]), w.spine(w.g, [three]))
    _refuse(w, _row(w, RULE_EQ_APPLY, [_pid(w, hyp_fg), 1, _pid(w, refl3)], f3, [], ha.copy(), a), RefusalKind.MISMATCH, DETAIL_PREMISE)


def test_eq_subst() raises:
    # eq_subst(P, p, q) (Subst; Definition LC-11's table): from c = d and P c, P d; and with P a λ, β on both sides.
    var w = World()
    var cd = w.eq(w.nat, w.c, w.d)
    var pc = w.spine(w.p, [w.c])
    var pd = w.spine(w.p, [w.d])
    var a = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, cd)
    var b = w.bank[].frame(a, w.thy, ENTRY_ASSUME, pc)
    var hab: List[UInt64] = [dep_item(DEP_HYP, a), dep_item(DEP_HYP, b)]
    var hyp_cd = _row(w, RULE_HYPOTHESIS, [a, a], cd, [], [dep_item(DEP_HYP, a)], a)
    var hyp_pc = _row(w, RULE_HYPOTHESIS, [b, b], pc, [], [dep_item(DEP_HYP, b)], b)
    var sub = _row(w, RULE_EQ_SUBST, [w.p, _pid(w, hyp_cd), _pid(w, hyp_pc)], pd, [], hab.copy(), b)
    # P := λz. P z, whose applications reduce to P c and P d.
    var b0 = w.bank[].leaf(w.bank[].core.bvar, 0)
    var lam_p = w.n(w.lam, [w.nat, w.n(w.bank[].n_head[Int(w.p)], [b0])])
    var sub_lam = _row(w, RULE_EQ_SUBST, [lam_p, _pid(w, hyp_cd), _pid(w, hyp_pc)], pd, [], hab.copy(), b)
    _pass(w, hyp_cd)
    _pass(w, hyp_pc)
    _pass(w, sub)
    _pass(w, sub_lam)
    # Refusals: P not a predicate; P of another domain; A_q not P a; A_p not an equation; another conclusion; a
    # hypothesis missing.
    _refuse(w, _row(w, RULE_EQ_SUBST, [w.c, _pid(w, hyp_cd), _pid(w, hyp_pc)], pd, [], hab.copy(), b), RefusalKind.ILL_TYPED, DETAIL_TYPE)
    var lam_bool = w.n(w.lam, [w.bank[].core.prop, b0])
    _refuse(w, _row(w, RULE_EQ_SUBST, [lam_bool, _pid(w, hyp_cd), _pid(w, hyp_pc)], pd, [], hab.copy(), b), RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _refuse(w, _row(w, RULE_EQ_SUBST, [w.p, _pid(w, hyp_cd), _pid(w, hyp_cd)], pd, [], [dep_item(DEP_HYP, a)], a), RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)
    _refuse(w, _row(w, RULE_EQ_SUBST, [w.p, _pid(w, hyp_pc), _pid(w, hyp_pc)], pd, [], hab.copy(), b), RefusalKind.MISMATCH, DETAIL_PREMISE)
    _refuse(w, _row(w, RULE_EQ_SUBST, [w.p, _pid(w, hyp_cd), _pid(w, hyp_pc)], pc, [], hab.copy(), b), RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, _row(w, RULE_EQ_SUBST, [w.p, _pid(w, hyp_cd), _pid(w, hyp_pc)], pd, [], [dep_item(DEP_HYP, b)], b), RefusalKind.MISMATCH, DETAIL_DEPS)


def test_transport() raises:
    # transport(p, m) (Theorem D-5; Definition LC-11's table): {a : P x} under x moved to {b : P c} by x ↦ c and
    # a ↦ the hypothesis b; a closed sequent moved to another frame unchanged.
    var w = World()
    var px = w.spine(w.p, [w.x])
    var pc = w.spine(w.p, [w.c])
    var pd = w.spine(w.p, [w.d])
    var a_frame = w.bank[].frame(w.x_frame, w.thy, ENTRY_ASSUME, px)
    var b_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, pc)
    var hx: List[UInt64] = [dep_item(DEP_HYP, a_frame), dep_item(DEP_LOCAL, w.x_local)]
    var hb: List[UInt64] = [dep_item(DEP_HYP, b_frame)]
    var hyp = _row(w, RULE_HYPOTHESIS, [a_frame, a_frame], px, [], hx.copy(), a_frame)
    var hyp_b = _row(w, RULE_HYPOTHESIS, [b_frame, b_frame], pc, [], hb.copy(), b_frame)
    var moved = _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 1, w.x_local, w.c, 1, a_frame, _pid(w, hyp_b)], pc, [],
                     hb.copy(), b_frame)
    # A closed sequent (the axiom row, read as its closure ∀x. Eq(c, d) → P x) to x's frame: nothing to map.
    var cd = w.eq(w.nat, w.c, w.d)
    var ax = _row(w, RULE_AXIOM, [w.ax_d, 0], px, [cd], [dep_item(DEP_DECL, w.ax_d), dep_item(DEP_LOCAL, w.x_local)], w.x_frame)
    var b0 = w.bank[].leaf(w.bank[].core.bvar, 0)
    var p0 = w.n(w.bank[].n_head[Int(w.p)], [b0])
    var closure = w.n(w.forall_head, [w.nat, w.n(w.lam, [w.nat, w.n(w.bank[].core.imp, [cd, p0])])])
    var ax_moved = _row(w, RULE_TRANSPORT, [_pid(w, ax), w.x_frame, 0, 0], closure, [], [dep_item(DEP_DECL, w.ax_d)], w.x_frame)
    _pass(w, hyp)
    _pass(w, hyp_b)
    _pass(w, moved)
    _pass(w, ax)
    _pass(w, ax_moved)
    # Refusals: an unmapped local; an unmapped hypothesis; a hypothesis judgment of another proposition; a term of
    # another type; a local mapped twice; a hypothesis judgment the target does not extend; the counts.
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 0, 1, a_frame, _pid(w, hyp_b)], pc, [], hb.copy(), b_frame), RefusalKind.SCOPE, DETAIL_SUBST)
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 1, w.x_local, w.c, 0], pc, [], hb.copy(), b_frame), RefusalKind.SCOPE, DETAIL_SUBST)
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 1, w.x_local, w.d, 1, a_frame, _pid(w, hyp_b)], pd, [], hb.copy(), b_frame), RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 1, w.x_local, w.true_, 1, a_frame, _pid(w, hyp_b)], pc, [], hb.copy(), b_frame), RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 2, w.x_local, w.c, w.x_local, w.c, 1, a_frame, _pid(w, hyp_b)], pc, [], hb.copy(), b_frame), RefusalKind.MISMATCH, DETAIL_SUBST)
    var c_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, w.true_)
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), c_frame, 1, w.x_local, w.c, 1, a_frame, _pid(w, hyp_b)], pc, [], hb.copy(), c_frame), RefusalKind.SCOPE, DETAIL_CONTEXT)
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 1, w.x_local, w.c, 2, a_frame, _pid(w, hyp_b)], pc, [], hb.copy(), b_frame), RefusalKind.MISMATCH, DETAIL_LAYOUT)
    # An unused hypothesis pair is validated too: its judgment off the target's chain is refused.
    var off = _row(w, RULE_HYPOTHESIS, [c_frame, c_frame], w.true_, [], [dep_item(DEP_HYP, c_frame)], c_frame)
    _pass(w, off)
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 1, w.x_local, w.c, 2, a_frame, _pid(w, hyp_b), c_frame, _pid(w, off)], pc, [], hb.copy(), b_frame), RefusalKind.SCOPE, DETAIL_CONTEXT)
    # An unused hypothesis pair whose frame is not an assume frame (x's fix frame).
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, hyp), b_frame, 1, w.x_local, w.c, 2, a_frame, _pid(w, hyp_b), w.x_frame, _pid(w, hyp_b)], pc, [], hb.copy(), b_frame), RefusalKind.MISMATCH, DETAIL_CONTEXT)
    # An unused local pair whose term is not visible in the target's theory: ⊤ at the empty frame of the root theory,
    # mapping x to c, which the test theory declares.
    var hs0 = w.bank[].hset(List[UInt64]())
    var ds0 = w.bank[].dset(List[UInt64]())
    _ = w.bank[].proof(RULE_TRUTH, [w.empty_frame], w.true_, hs0, ds0, w.empty_frame, w.root, w.root)
    var tr0 = w.bank[].top() - 1
    _pass(w, tr0)
    _ = w.bank[].proof(RULE_TRANSPORT, [_pid(w, tr0), w.empty_frame, 0, 0], w.true_, hs0, ds0, w.empty_frame, w.root, w.root)
    _pass(w, w.bank[].top() - 1)
    _ = w.bank[].proof(RULE_TRANSPORT, [_pid(w, tr0), w.empty_frame, 1, w.x_local, w.c, 0], w.true_, hs0, ds0, w.empty_frame, w.root, w.root)
    _refuse(w, w.bank[].top() - 1, RefusalKind.SCOPE, DETAIL_VISIBLE)


def test_nd_lift() raises:
    # The natural-deduction LIFT (Theorem D-7): ⊤ proved at the empty frame in the root theory, lifted to the test
    # theory, which includes it, at the base frame (the empty frame rebased).
    var w = World()
    var hs = w.bank[].hset(List[UInt64]())
    var ds = w.bank[].dset(List[UInt64]())
    _ = w.bank[].proof(RULE_TRUTH, [w.empty_frame], w.true_, hs, ds, w.empty_frame, w.root, w.root)
    var tr0 = w.bank[].top() - 1
    var up = _row(w, RULE_ND_LIFT, [_pid(w, tr0)], w.true_, [], _no_deps(), w.base_frame)
    _pass(w, tr0)
    _pass(w, up)
    # Refusals: a premise of a larger signature than the row's; the site other than the rebase.
    _ = w.bank[].proof(RULE_ND_LIFT, [_pid(w, up)], w.true_, hs, ds, w.empty_frame, w.root, w.root)
    _refuse(w, w.bank[].top() - 1, RefusalKind.MISMATCH, DETAIL_SIGNATURE)
    var b_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, w.true_)
    _refuse(w, _row(w, RULE_ND_LIFT, [_pid(w, tr0)], w.true_, [], _no_deps(), b_frame), RefusalKind.MISMATCH, DETAIL_CONTEXT)


def test_nd_of_class() raises:
    # The natural-deduction of_class(Γ, τ, c) (Definition Y-14): nat : {C} by nat :: C, at the base frame and under an
    # assume frame (no hypothesis joins the summary).
    var w = World()
    var cls: List[UInt64] = [dep_item(DEP_DECL, w.cls_d), dep_item(DEP_DECL, w.nat_inst)]
    var b_frame = w.bank[].frame(w.base_frame, w.thy, ENTRY_ASSUME, w.true_)
    var oc = _row(w, RULE_ND_OF_CLASS, [w.base_frame, w.nat, w.cls_d], w.cls_fact, [], cls.copy(), w.base_frame)
    var oc_b = _row(w, RULE_ND_OF_CLASS, [b_frame, w.nat, w.cls_d], w.cls_fact, [], cls.copy(), b_frame)
    _pass(w, oc)
    _pass(w, oc_b)
    # Refusals: Prop has no arity at C; a term, not a type; a declaration other than a class; the instance missing from
    # the dependencies; another site.
    _refuse(w, _row(w, RULE_ND_OF_CLASS, [w.base_frame, w.prop, w.cls_d], w.cls_fact, [], cls.copy(), w.base_frame), RefusalKind.SIDE_CONDITION, DETAIL_ADMISSIBLE)
    _refuse(w, _row(w, RULE_ND_OF_CLASS, [w.base_frame, w.c, w.cls_d], w.cls_fact, [], cls.copy(), w.base_frame), RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _refuse(w, _row(w, RULE_ND_OF_CLASS, [w.base_frame, w.nat, w.td_d], w.cls_fact, [], cls.copy(), w.base_frame), RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    _refuse(w, _row(w, RULE_ND_OF_CLASS, [w.base_frame, w.nat, w.cls_d], w.cls_fact, [], [dep_item(DEP_DECL, w.cls_d)], w.base_frame), RefusalKind.MISMATCH, DETAIL_DEPS)
    _refuse(w, _row(w, RULE_ND_OF_CLASS, [b_frame, w.nat, w.cls_d], w.cls_fact, [], cls.copy(), w.base_frame), RefusalKind.MISMATCH, DETAIL_CONTEXT)


def test_transport_signatures() raises:
    # transport across signatures (Theorem D-5, K1.12): a second theory thy2 extends the test theory by one declaration
    # and is its own signature theory, so Σ = thy ⊊ thy2. A row of signature thy moves into a frame of thy2, its claim
    # lifted (accepted); a row of signature thy2 cannot move into a frame of thy, whose signature lacks it (refused).
    var w = World()
    var entries = w.bank[].theories[Int(w.thy)].copy()
    var seg2 = w.bank[].segment()
    _ = w.bank[].decl(DECL_AXIOM, seg2, 1, w.thy)
    entries.append((UInt64(seg2) << 32) | 1)
    var thy2 = w.bank[].theory(entries^)
    w.bank[].sig_of[Int(thy2)] = Int(thy2)
    var px = w.spine(w.p, [w.x])
    var pc = w.spine(w.p, [w.c])
    var a_frame = w.bank[].frame(w.x_frame, w.thy, ENTRY_ASSUME, px)
    var hx: List[UInt64] = [dep_item(DEP_HYP, a_frame), dep_item(DEP_LOCAL, w.x_local)]
    var hyp = _row(w, RULE_HYPOTHESIS, [a_frame, a_frame], px, [], hx.copy(), a_frame)
    var base2 = w.bank[].frame(w.empty_frame, thy2, ENTRY_NONE, NONE)
    var b2 = w.bank[].frame(base2, thy2, ENTRY_ASSUME, pc)
    var hb2: List[UInt64] = [dep_item(DEP_HYP, b2)]
    var hyp_b2 = _row(w, RULE_HYPOTHESIS, [b2, b2], pc, [], hb2.copy(), b2)
    w.bank[].p_signature[_pid(w, hyp_b2)] = thy2
    w.bank[].p_home[_pid(w, hyp_b2)] = thy2
    var moved = _row(w, RULE_TRANSPORT, [_pid(w, hyp), b2, 1, w.x_local, w.c, 1, a_frame, _pid(w, hyp_b2)], pc, [],
                     hb2.copy(), b2)
    w.bank[].p_signature[_pid(w, moved)] = thy2
    w.bank[].p_home[_pid(w, moved)] = thy2
    _pass(w, hyp)
    _pass(w, hyp_b2)
    _pass(w, moved)
    # The other way: ⊤ at b2 (signature thy2) into the base frame of thy.
    var tr2 = _row(w, RULE_TRUTH, [b2], w.true_, [], _no_deps(), b2)
    w.bank[].p_signature[_pid(w, tr2)] = thy2
    w.bank[].p_home[_pid(w, tr2)] = thy2
    _pass(w, tr2)
    _refuse(w, _row(w, RULE_TRANSPORT, [_pid(w, tr2), w.base_frame, 0, 0], w.true_, [], _no_deps(), w.base_frame), RefusalKind.MISMATCH, DETAIL_SIGNATURE)


def test_dispatch_unknown() raises:
    # KC1.7: the dispatcher refuses a code outside its cases. An authoring code without a checker, CERTIFICATE
    # (0x40 + 22) or SEALED (0x40 + 25), is UNSUPPORTED (RULE); a code that is no kind at all is a MISMATCH (LAYOUT).
    var w = World()
    var cc = w.eq(w.nat, w.c, w.c)
    var certificate = _row(w, RULE_FIRST_AUTHORING + 22, [w.base_frame], cc, [], _no_deps(), w.base_frame)
    var sealed = _row(w, RULE_FIRST_AUTHORING + 25, [], cc, [], _no_deps(), w.base_frame)
    var unknown = _row(w, 0x30, [w.c], cc, [], _no_deps(), w.base_frame)
    var past = _row(w, RULE_LAST_AUTHORING + 1, [w.c], cc, [], _no_deps(), w.base_frame)
    _refuse(w, certificate, RefusalKind.UNSUPPORTED, DETAIL_RULE)
    _refuse(w, sealed, RefusalKind.UNSUPPORTED, DETAIL_RULE)
    _refuse(w, unknown, RefusalKind.MISMATCH, DETAIL_LAYOUT)
    _refuse(w, past, RefusalKind.MISMATCH, DETAIL_LAYOUT)


def run() raises:
    """Run the test's checks."""
    test_declaration_kinds()
    test_natural_deduction()
    test_convert()
    test_nd_logic()
    test_eq_refl()
    test_use_nd()
    test_export()
    test_eq_sym_trans()
    test_eq_apply()
    test_eq_subst()
    test_transport()
    test_transport_signatures()
    test_nd_lift()
    test_nd_of_class()
    test_refl()
    test_assume_sym_trans()
    test_app_abs()
    test_acu_app_thm()
    test_eqmp_deduct_provehyp()
    test_subst_lift()
    test_chunk()
    test_trivial_premises()
    test_inst_locals_and_frames()
    test_dispatch_unknown()
    print("test_checker_rules: ok")


def main() raises:
    run()
