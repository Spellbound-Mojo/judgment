"""Evaluate Scalar expressions, decide branch-cut guards, and refute missing conditions."""
from apn_mojo import Rational
from apn_mojo.ball import Ball
from apn_mojo.complex_ball import ComplexBall, contains
from judgment import (
    ExactPoint, ExactValue, FilterConfig, FilterVerdict, GuardDecision, InfiniteClass, NumericValue,
    ProfileLevel, build_scalar, decide, evaluate, refute, session,
)
from scalar import ScalarAtom
from std.testing import assert_equal, assert_true
from termbank import Budget


def main() raises:
    var budget = Budget(20_000_000)
    var profile = build_scalar(budget, ProfileLevel.FOUNDATION)
    var s = session(profile, ["x"], work=200_000_000)
    var x = s.import_symbol("x")
    var zero = profile.constant(s, "zero")
    var one = profile.constant(s, "one")
    var plus = profile.constant(s, "plus")
    var times = profile.constant(s, "times")
    var neg = profile.constant(s, "neg")
    var inv = profile.constant(s, "inv")
    var finite = profile.constant(s, "finite")

    # Compare (x^2 - 1) / (x - 1) with x + 1 at x = 1.
    var x_minus_one = plus(x, neg(one))
    var lhs = times(plus(times(x, x), neg(one)), inv(x_minus_one))
    var rhs = plus(x, one)
    var at_one = ExactPoint([(x, ExactValue(Rational(1)))])
    var lhs_val = evaluate(s, profile, lhs, at_one)
    var rhs_val = evaluate(s, profile, rhs, at_one)
    assert_equal(lhs_val.kind, NumericValue.INFINITE)
    assert_equal(lhs_val.infinite.value().kind, InfiniteClass.INDETERMINATE)
    assert_equal(rhs_val.kind, NumericValue.BALL)
    assert_true(contains(rhs_val.ball.value(), ComplexBall(Ball("2"), Ball("0"))))
    print("At x = 1: lhs is Indeterminate, rhs encloses 2")

    # Decide guard atoms at exact points (nonzero and principal-strip unwound checks).
    var nonzero_atom = ScalarAtom(ScalarAtom.NONZERO, [x])
    var unwound_atom = ScalarAtom(ScalarAtom.UNWOUND, [x])
    var at_one_nz = decide(s, profile, nonzero_atom, ExactPoint([(x, ExactValue(Rational(1)))]))
    var at_zero_nz = decide(s, profile, nonzero_atom, ExactPoint([(x, ExactValue(Rational(0)))]))
    var at_strip = decide(s, profile, unwound_atom, ExactPoint([(x, ExactValue(Rational(0), Rational(1)))]))
    var outside_strip = decide(s, profile, unwound_atom, ExactPoint([(x, ExactValue(Rational(0), Rational(4)))]))
    assert_true(at_one_nz == GuardDecision.HOLDS and at_zero_nz == GuardDecision.FAILS)
    assert_true(at_strip == GuardDecision.HOLDS and outside_strip == GuardDecision.FAILS)
    print("Guards: nonzero(1) HOLDS, nonzero(0) FAILS | unwound(i) HOLDS, unwound(4i) FAILS")

    # Refute the missing-guard conjecture under finite(x) alone; pass with x - 1 != 0.
    var config = FilterConfig(random_points=16)
    var missing_guard = refute(s, profile, lhs, rhs, finite(x), [x], config)
    assert_equal(missing_guard.kind, FilterVerdict.REFUTED)
    ref witness = missing_guard.witness.value().assignment[0][1]
    assert_equal(witness.re.to_string(), Rational(1).to_string())
    assert_equal(witness.im.to_string(), Rational(0).to_string())
    print("Under finite(x) alone: REFUTED at x = 1")

    var full_guard = finite(x) & ~(x_minus_one == zero)
    var guarded = refute(s, profile, lhs, rhs, full_guard, [x], config)
    assert_equal(guarded.kind, FilterVerdict.PASSED)
    assert_true(guarded.points > 0)
    print("Under finite(x) and x - 1 != 0: PASSED (testing evidence, not a proof)")
