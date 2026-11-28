"""Rational-function transfer over a proof-DAG `Session` (X3, Definition X-5)."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Expr, Session, Snapshot, Step, arrow, forall, implies
from scalar import TransferResult
from scalar._dag_classical import _DagProfile, _dag_build_classical
from scalar._dag_proofs import _DagProofs
from scalar._dag_transfer import _dag_transfer
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from std.time import perf_counter_ns
from scalar._dag_transfer_poly import _Monomial, _normal
from scalar._dag_transfer_equalities import _refl
from scalar._primitive_tags import _FINITE, _INV, _NEG, _ONE, _PLUS, _TIMES, _ZERO


def test_transfer(base: Snapshot, template: _DagProfile) raises:
    var budget = Budget(100_000_000)
    var d = Session.open(base, work=1_000_000_000)
    var profile = _DagProfile.reopen(d, template)
    var p = _DagProofs(d, profile, "test.transfer")
    var ds = p.s.copy()
    var dx = p.fix(d, d.base(), ds.scalar, "x")
    var dxt = dx[1]
    var done = ds.op(_ONE, [])
    var dminus = ds.op(_NEG, [done])
    var denom = ds.op(_PLUS, [dxt, dminus])
    var dlhs = ds.op(_TIMES, [ds.op(_PLUS, [ds.op(_TIMES, [dxt, dxt]), dminus]), ds.op(_INV, [denom])])
    var drhs = ds.op(_PLUS, [dxt, done])

    var dproved = _dag_transfer(d, p, dx[0], dlhs, drhs, budget)
    assert_equal(Int(dproved[0]), Int(TransferResult.PROVED), "transfer proves (x*x - 1)*(x - 1)^-1 = x + 1")
    assert_equal(len(dproved[1]), 2, "two generic guard atoms (finite x, x - 1 != 0)")
    assert_equal(dproved[1][0].node(), ds.op(_FINITE, [dxt]).node())
    assert_equal(dproved[1][1].node(), (~(denom == ds.op(_ZERO, []))).node())
    var step = dproved[2].value()
    assert_equal(len(step.hypotheses()), 0)
    var g0 = dproved[1][0]
    var g1 = dproved[1][1]
    var expected = implies(g0 & g1, dlhs == drhs)
    assert_equal(step.statement().node(), expected.node())

    var dunequal = _dag_transfer(d, p, dx[0], dxt, drhs, budget)
    assert_equal(Int(dunequal[0]), Int(TransferResult.NOT_EQUAL), "transfer separates x and x + 1")

    # X3.2: x/x = 1 under exactly finite x and x != 0; x/x = x is NOT_EQUAL.
    var ratio = ds.op(_TIMES, [dxt, ds.op(_INV, [dxt])])
    var unit = _dag_transfer(d, p, dx[0], ratio, done, budget)
    assert_equal(Int(unit[0]), Int(TransferResult.PROVED), "transfer proves x * x^-1 = 1")
    assert_equal(len(unit[1]), 2, "two generic guard atoms (finite x, x != 0)")
    assert_equal(unit[1][0].node(), ds.op(_FINITE, [dxt]).node())
    assert_equal(unit[1][1].node(), (~(dxt == ds.op(_ZERO, []))).node())
    var u0 = unit[1][0]
    var u1 = unit[1][1]
    var unit_step = unit[2].value()
    assert_equal(len(unit_step.hypotheses()), 0)
    assert_equal(unit_step.statement().node(), implies(u0 & u1, ratio == done).node())
    var not_x = _dag_transfer(d, p, dx[0], ratio, dxt, budget)
    assert_equal(Int(not_x[0]), Int(TransferResult.NOT_EQUAL), "transfer separates x/x and x")


def test_normal_grouping_and_scale(base: Snapshot, template: _DagProfile) raises:
    var budget = Budget(100_000_000)
    var d = Session.open(base, work=1_000_000_000)
    var profile = _DagProfile.reopen(d, template)
    var p = _DagProofs(d, profile, "test.normal")
    var ds = p.s.copy()
    var one = ds.op(_ONE, [])
    var two = ds.op(_PLUS, [one, one])
    var three = ds.op(_PLUS, [two, one])
    var five = ds.op(_PLUS, [two, three])
    var seven = ds.op(_PLUS, [five, two])
    var ten = ds.op(_PLUS, [seven, three])
    var neg_one = ds.op(_NEG, [one])
    var neg_two = ds.op(_NEG, [two])
    var zero = ds.op(_ZERO, [])
    var g0 = d.symbol("test.norm.g0", arrow(ds.scalar, ds.scalar))
    var g1 = d.symbol("test.norm.g1", arrow(ds.scalar, ds.scalar))
    var bv = d.bound_var("test.norm.v", ds.scalar)
    var g0_fin = d.axiom("test.norm.g0_fin", forall(bv, implies(ds.op(_FINITE, [bv]), ds.op(_FINITE, [g0(bv)]))))
    var g1_fin = d.axiom("test.norm.g1_fin", forall(bv, implies(ds.op(_FINITE, [bv]), ds.op(_FINITE, [g1(bv)]))))

    # Case A: duplicate combining, first-occurrence order, and zero cancellation.
    var fx0 = p.fix(d, d.base(), ds.scalar, "f0")
    var fx1 = p.fix(d, fx0[0], ds.scalar, "f1")
    var fx2 = p.fix(d, fx1[0], ds.scalar, "f2")
    var h0 = d.assume(fx2[0], ds.op(_FINITE, [fx0[1]]))
    var h1 = d.assume(h0, ds.op(_FINITE, [fx1[1]]))
    var h2 = d.assume(h1, ds.op(_FINITE, [fx2[1]]))
    var f_one = p.g2(d, h2, 1, [], [])
    var f_two = p.g2(d, h2, 3, [one, one], [f_one, f_one])
    var f_three = p.g2(d, h2, 3, [two, one], [f_two, f_one])
    var f_five = p.g2(d, h2, 3, [two, three], [f_two, f_three])
    var f_seven = p.g2(d, h2, 3, [five, two], [f_five, f_two])
    var f_neg_one = p.g2(d, h2, 5, [one], [f_one])
    var f_neg_two = p.g2(d, h2, 5, [two], [f_two])
    var ff0 = d.lift_to(d.hypothesis(h0), h2)
    var ff1 = d.lift_to(d.hypothesis(h1), h2)
    var ff2 = d.hypothesis(h2)
    var rows: List[_Monomial] = [
        _Monomial(two, fx0[1], f_two, ff0),
        _Monomial(three, fx1[1], f_three, ff1),
        _Monomial(neg_two, fx0[1], f_neg_two, ff0),
        _Monomial(five, fx2[1], f_five, ff2),
        _Monomial(seven, fx1[1], f_seven, ff1),
    ]
    var norm = _normal(d, p, h2, rows^, budget)
    assert_equal(len(norm[0].rows), 2, "cancelled f0 dropped; f1 and f2 kept in first-occurrence order")
    assert_equal(norm[0].rows[0].factor.node(), fx1[1].node(), "f1 precedes f2")
    assert_equal(norm[0].rows[0].coefficient.node(), ten.node(), "3 + 7 = 10")
    assert_equal(norm[0].rows[1].factor.node(), fx2[1].node(), "f2 second")
    assert_equal(norm[0].rows[1].coefficient.node(), five.node(), "f2 coeff unchanged")
    assert_equal(norm[1].right.node(), norm[0].term.node(), "checked proof concludes normalized term")

    # Case B: all-vanishing polynomial -> empty rows, term == zero.
    var cancel: List[_Monomial] = [
        _Monomial(one, fx0[1], f_one, ff0),
        _Monomial(neg_one, fx0[1], f_neg_one, ff0),
    ]
    var zeroed = _normal(d, p, h2, cancel^, budget)
    assert_equal(len(zeroed[0].rows), 0, "all-vanishing polynomial has 0 rows")
    assert_equal(zeroed[0].term.node(), zero.node(), "all-vanishing polynomial equals zero")
    assert_equal(zeroed[1].right.node(), zero.node(), "checked proof concludes zero")

    # Case C: 1,024 distinct bounded-depth factors (binary tree of unary tags g0/g1, depth <= 10)
    # under a tight linear budget (quadratic 523,776 comparisons would exhaust LIMIT).
    comptime N = 1024
    var distinct = List[_Monomial](capacity=N)
    var factors = List[Expr](capacity=N)
    var finites = List[Step](capacity=N)
    factors.append(fx0[1])
    finites.append(ff0)
    var cur_idx = 0
    while len(factors) < N:
        var base_f = factors[cur_idx]
        var base_fin = finites[cur_idx]
        factors.append(g0(base_f))
        finites.append(d.imp_elim(d.use(h2, g0_fin, [base_f]), base_fin))
        if len(factors) < N:
            factors.append(g1(base_f))
            finites.append(d.imp_elim(d.use(h2, g1_fin, [base_f]), base_fin))
        cur_idx += 1
    for i in range(N):
        distinct.append(_Monomial(one, factors[i], f_one, finites[i]))
    var tight = Budget(30_000)
    var t0 = perf_counter_ns()
    var linear_res = _normal(d, p, h2, distinct^, tight)
    var ms = (perf_counter_ns() - t0) // 1_000_000
    assert_equal(len(linear_res[0].rows), N, "all 1024 distinct factors preserved")
    assert_true(tight.remaining > 0, "linear budget suffices for 1024 distinct factors")
    print("dag transfer _normal (1024 distinct factors):", ms, "ms, charged", 30_000 - Int(tight.remaining))


def main() raises:
    # Both consumers use the same checked arithmetic basis; their mutations and handles stay local.
    var source = Session(work=1_000_000_000)
    var profile = _dag_build_x2(source, _dag_build_x1(source, _dag_build_classical(source)), False)
    profile = _dag_build_x3(source, profile^)
    var base = source.seal()
    test_transfer(base, profile)
    test_normal_grouping_and_scale(base, profile)
    print("dag transfer: ok")
