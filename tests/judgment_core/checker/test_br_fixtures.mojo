"""The bridge-rule expansion generator on hand-built rows (KC1.14; sequents page, Definition Q-13).

Articles never produce the literal True/False premises, absThm on a False
premise, or LIFT. These rows are built in the checker's test bank, as in
`test_checker_rules`, and each must first pass the checker. `br_expand`
must then give the expected case of Definition Q-13, within its bound,
with premises citing earlier steps only, and a last claim that is the
row's stored conclusion. The generator is untrusted: this checks its
shape only. The reference checker judges the instances.
"""
from std.testing import assert_equal, assert_true, assert_false

from checker_support import World
from termbank import Budget
from judgment_core.checker_base import (
    DEP_LOCAL, NONE, RULE_ABS_THM, RULE_APP_THM, RULE_ASSUME, RULE_EQ_MP, RULE_LIFT, RULE_REFL, RULE_SYM, RULE_TRANS,
    dep_item,
)
from judgment_core.checker_rules import check_proof
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.testing.br_expand import br_expand
from judgment_core.testing.br_format import (
    CASE_ABS_FALSE, CASE_ABS_TRUE, CASE_APP_FALSE, CASE_APP_TRUE, CASE_EQ_MP_FALSE, CASE_EQ_MP_TRUE, CASE_LIFT,
    CASE_SYM_FALSE, CASE_SYM_TRUE, CASE_TRANS_FALSE, CASE_TRANS_TRUE, J_STEP, REF_BANK, bound, case_fits, dump,
)


def _row(mut w: World, rule: UInt8, ops: List[UInt32], conclusion: UInt32, hyps: List[UInt32], deps: List[UInt64],
         ctx: UInt32) -> UInt64:
    var items = List[UInt64]()
    for h in hyps:
        items.append(UInt64(h))
    var hs = w.bank[].hset(items^)
    var ds = w.bank[].dset(deps.copy())
    _ = w.bank[].proof(rule, ops, conclusion, hs, ds, ctx, w.thy, w.thy)
    return w.bank[].top() - 1


def _pid(w: World, seq: UInt64) -> UInt32:
    return UInt32(w.bank[].log[Int(seq)] & 0xFFFF_FFFF)


def _no_deps() -> List[UInt64]:
    return List[UInt64]()


def _expands(w: World, seq: UInt64, line: UInt8, rule: UInt8, conclusion: UInt32) raises:
    var v = w.view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var budget = Budget(UInt64.MAX)
    var r = check_proof(v, seq, budget, s)
    if not r.is_ok():
        print("fixture refused by the checker:", r^._take_err())
        assert_true(False, "the fixture is a valid row")
    var got = br_expand(v, seq)
    assert_true(Bool(got), "the row is expanded")
    var m = got.take()
    if m.line != line or len(m.steps) > bound(m.line, m.peel):
        print(dump(m))
    assert_equal(Int(m.line), Int(line), "the expected case")
    assert_true(case_fits(m.line, rule), "the case fits the row's kind")
    assert_true(len(m.steps) > 0 and len(m.steps) <= bound(m.line, m.peel), "within the bound")
    for i in range(len(m.steps)):
        for p in m.steps[i].premises:
            if p.kind == J_STEP:
                assert_true(Int(p.index) < i, "a step cites earlier steps")
    ref last = m.steps[len(m.steps) - 1].claim.conclusion
    assert_true(last.kind == REF_BANK and last.index == conclusion, "the last claim is the stored conclusion")


def test_true_false_premises() raises:
    var w = World()
    var nn = w.n(w.bank[].core.arrow, [w.nat, w.nat])
    var two = w.lit(2)
    var cd = w.eq(w.nat, w.c, w.d)
    var pc = w.spine(w.p, [w.c])
    var r_true = _row(w, RULE_REFL, [two], w.true_, [], _no_deps(), w.base_frame)
    var a_cd = _row(w, RULE_ASSUME, [cd], cd, [cd], _no_deps(), w.base_frame)
    var a_false = _row(w, RULE_ASSUME, [w.false_], w.false_, [w.false_], _no_deps(), w.base_frame)
    var t = _pid(w, r_true)
    var f = _pid(w, a_false)
    var sym_true = _row(w, RULE_SYM, [t], w.true_, [], _no_deps(), w.base_frame)
    var sym_false = _row(w, RULE_SYM, [f], pc, [w.false_], _no_deps(), w.base_frame)
    var trans_true = _row(w, RULE_TRANS, [t, _pid(w, a_cd)], cd, [cd], _no_deps(), w.base_frame)
    var trans_true2 = _row(w, RULE_TRANS, [_pid(w, a_cd), t], cd, [cd], _no_deps(), w.base_frame)
    var trans_false = _row(w, RULE_TRANS, [f, _pid(w, a_cd)], pc, [w.false_, cd], _no_deps(), w.base_frame)
    var trans_false2 = _row(w, RULE_TRANS, [_pid(w, a_cd), f], pc, [w.false_, cd], _no_deps(), w.base_frame)
    var mp_true = _row(w, RULE_EQ_MP, [t, _pid(w, a_cd)], cd, [cd], _no_deps(), w.base_frame)
    var mp_false = _row(w, RULE_EQ_MP, [f, _pid(w, a_cd)], pc, [w.false_, cd], _no_deps(), w.base_frame)
    var fg = w.eq(nn, w.f, w.g)
    var a_fg = _row(w, RULE_ASSUME, [fg], fg, [fg], _no_deps(), w.base_frame)
    var f2g2 = w.eq(w.nat, w.spine(w.f, [two]), w.spine(w.g, [two]))
    var app_true = _row(w, RULE_APP_THM, [_pid(w, a_fg), t, 1, two], f2g2, [fg], _no_deps(), w.base_frame)
    var app_false = _row(w, RULE_APP_THM, [_pid(w, a_fg), f, 0], pc, [fg, w.false_], _no_deps(), w.base_frame)
    var u = w.n(w.lam, [w.nat, two])
    var uu = w.eq(nn, u, u)
    var abs_true = _row(w, RULE_ABS_THM, [w.x_local, t], uu, [], _no_deps(), w.x_frame)
    _expands(w, sym_true, CASE_SYM_TRUE, RULE_SYM, w.true_)
    _expands(w, sym_false, CASE_SYM_FALSE, RULE_SYM, pc)
    _expands(w, trans_true, CASE_TRANS_TRUE, RULE_TRANS, cd)
    _expands(w, trans_true2, CASE_TRANS_TRUE, RULE_TRANS, cd)
    _expands(w, trans_false, CASE_TRANS_FALSE, RULE_TRANS, pc)
    _expands(w, trans_false2, CASE_TRANS_FALSE, RULE_TRANS, pc)
    _expands(w, mp_true, CASE_EQ_MP_TRUE, RULE_EQ_MP, cd)
    _expands(w, mp_false, CASE_EQ_MP_FALSE, RULE_EQ_MP, pc)
    _expands(w, app_true, CASE_APP_TRUE, RULE_APP_THM, f2g2)
    _expands(w, app_false, CASE_APP_FALSE, RULE_APP_THM, pc)
    _expands(w, abs_true, CASE_ABS_TRUE, RULE_ABS_THM, uu)


def test_abs_false() raises:
    # Theorem Q-28: ⊢^{x} False gives Eq(λ:nat. 2, λ:nat. 3), with x dropped and with x retained.
    var w = World()
    var nn = w.n(w.bank[].core.arrow, [w.nat, w.nat])
    var vx: List[UInt64] = [dep_item(DEP_LOCAL, w.x_local)]
    var a_false_x = _row(w, RULE_ASSUME, [w.false_], w.false_, [w.false_], vx, w.x_frame)
    var fx = _pid(w, a_false_x)
    var u2 = w.n(w.lam, [w.nat, w.lit(2)])
    var u3 = w.n(w.lam, [w.nat, w.lit(3)])
    var phi = w.eq(nn, u2, u3)
    var dropped = _row(w, RULE_ABS_THM, [w.x_local, fx], phi, [w.false_], _no_deps(), w.x_frame)
    _expands(w, dropped, CASE_ABS_FALSE, RULE_ABS_THM, phi)


def test_lift() raises:
    var w = World()
    var cc = w.eq(w.nat, w.c, w.c)
    var r_cc = _row(w, RULE_REFL, [w.c], cc, [], _no_deps(), w.base_frame)
    var lift = _row(w, RULE_LIFT, [_pid(w, r_cc)], cc, [], _no_deps(), w.base_frame)
    _expands(w, lift, CASE_LIFT, RULE_LIFT, cc)


def run() raises:
    """Run the test's checks."""
    test_true_false_premises()
    test_abs_false()
    test_lift()
    print("test_br_fixtures: ok")


def main() raises:
    run()
