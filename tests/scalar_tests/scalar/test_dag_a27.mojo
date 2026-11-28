"""A27 (architecture-note test, X3.2 and X7.3): the pole counterexample $(x^2 - 1)/(x - 1) = x + 1$ at $x = 1$.

Through Scalar's public API over the X3 profile, with $x^2$ written $x \\cdot x$ and the quotient as $\\cdot(x - 1)^{-1}$:

1. **Not a strict equality.** At the exact point $x = 1$ the left side is $0 \\cdot 0^{-1} = 0/0 = I$ (Proposition
   F-2's indeterminate class) and the right side is $2$; the two differ, so the unguarded rule is false in the numeric
   semantics and, the profile being sound for it, not derivable as a strict equality.
2. **Derivable under the generic guard.** `transfer` proves it under exactly $\\mathrm{finite}(x)$ and
   $x - 1 \\ne 0$ (Definition X-6), as a closed step of $G \\Rightarrow \\mathit{lhs} = \\mathit{rhs}$.
3. **The filter refutes the unguarded rule at $x = 1$.** `refute` with the guard `True`, and with
   $\\mathrm{finite}(x)$ alone, returns `REFUTED` with the exact witness $x = 1$ and the values $I$ and $2$; with the
   generic guard it finds no counterexample.

Expected values come from the arithmetic of the carrier (G5, Proposition F-2), not from the implementation.
"""
from apn_mojo import Rational
from apn_mojo.ball import Ball
from apn_mojo.complex_ball import ComplexBall, contains
from judgment_shell import Expr, Session, implies
from scalar import (
    ExactPoint, ExactValue, FilterConfig, FilterVerdict, InfiniteClass, NumericValue, ProfileLevel, ScalarProfile,
    TransferResult, build_scalar, evaluate, refute, session, transfer,
)
from std.testing import assert_equal, assert_true
from termbank import Budget


def _is_indeterminate(value: NumericValue, what: String) raises:
    assert_equal(value.kind, NumericValue.INFINITE, what)
    assert_true(Bool(value.infinite) and not value.ball, what)
    assert_equal(value.infinite.value().kind, InfiniteClass.INDETERMINATE, String(what, " is I"))


def _is_two(value: NumericValue, what: String) raises:
    assert_equal(value.kind, NumericValue.BALL, what)
    assert_true(contains(value.ball.value(), ComplexBall(Ball("2"), Ball("0"))), String(what, " encloses 2"))
    assert_true(not contains(value.ball.value(), ComplexBall(Ball("1.75"), Ball("0"))), String(what, " is tight"))


def _exact_one(value: ExactValue) raises:
    assert_equal(value.re.to_string(), Rational(1).to_string(), "witness x = 1")
    assert_equal(value.im.to_string(), Rational(0).to_string(), "witness x = 1 is real")
    assert_equal(value.pi_re.sign(), 0)
    assert_equal(value.pi_im.sign(), 0)
    assert_equal(len(value.roots), 0)


def _refuted_at_one(s: Session, profile: ScalarProfile, lhs: Expr, rhs: Expr, guard: Expr, x: Expr,
                    what: String) raises:
    var verdict = refute(s, profile, lhs, rhs, guard, [x], FilterConfig())
    assert_equal(verdict.kind, FilterVerdict.REFUTED, what)
    assert_true(Bool(verdict.witness) and Bool(verdict.lhs) and Bool(verdict.rhs), what)
    ref witness = verdict.witness.value()
    assert_equal(len(witness.assignment), 1)
    assert_true(witness.assignment[0][0].same_as(x))
    _exact_one(witness.assignment[0][1])
    _is_indeterminate(verdict.lhs.value(), String(what, ": the left side at the witness"))
    _is_two(verdict.rhs.value(), String(what, ": the right side at the witness"))
    # Deterministic: the same verdict and witness again.
    var again = refute(s, profile, lhs, rhs, guard, [x], FilterConfig())
    assert_equal(again.kind, verdict.kind)
    assert_equal(again.points, verdict.points)
    assert_equal(again.total, verdict.total)
    _exact_one(again.witness.value().assignment[0][1])


def run() raises:
    var budget = Budget(1_000_000_000)
    var profile = build_scalar(budget, ProfileLevel.POWERS_AND_ROOTS)
    var s = session(profile, ["a27.x"], work=1_000_000_000)
    var x = s.import_symbol("a27.x")
    var one = profile.constant(s, "one")
    var plus = profile.constant(s, "plus")
    var times = profile.constant(s, "times")
    var neg = profile.constant(s, "neg")
    var inv = profile.constant(s, "inv")
    var finite = profile.constant(s, "finite")
    var x_minus_one = plus(x, neg(one))
    var lhs = times(plus(times(x, x), neg(one)), inv(x_minus_one))
    var rhs = plus(x, one)

    # 1. At x = 1 the two sides are I and 2.
    var at_one = ExactPoint([(x, ExactValue(Rational(1)))])
    _is_indeterminate(evaluate(s, profile, lhs, at_one), "(1*1 - 1)*(1 - 1)^-1")
    _is_two(evaluate(s, profile, rhs, at_one), "1 + 1")
    print("A27: at x = 1 the left side is I and the right side is 2")

    # 2. Derivable under exactly the generic guard: finite(x) and x - 1 != 0.
    var tb = Budget(100_000_000)
    var proved = transfer(s, profile, s.base(), lhs, rhs, tb)
    assert_equal(Int(proved.kind()), Int(TransferResult.PROVED), "transfer proves the guarded identity")
    var guard = proved.guard()
    assert_equal(len(guard), 2, "the generic guard has exactly two atoms")
    assert_equal(guard[0].node(), finite(x).node(), "finite(x)")
    assert_equal(guard[1].node(), (~(x_minus_one == profile.constant(s, "zero"))).node(), "x - 1 != 0")
    var step = proved.step()
    assert_equal(len(step.hypotheses()), 0, "a closed step")
    var g0 = guard[0]
    var g1 = guard[1]
    var generic = g0 & g1
    assert_equal(step.statement().node(), implies(generic, lhs == rhs).node(), "G -> lhs = rhs")
    print("A27: transfer proves it under exactly finite(x) and x - 1 != 0")

    # 3. The filter refutes the unguarded rule at x = 1, and also the rule under finiteness alone.
    _refuted_at_one(s, profile, lhs, rhs, s.true_(), x, "unguarded")
    _refuted_at_one(s, profile, lhs, rhs, finite(x), x, "under finite(x) alone")
    var kept = refute(s, profile, lhs, rhs, generic, [x], FilterConfig())
    assert_equal(kept.kind, FilterVerdict.PASSED, "no counterexample under the generic guard")
    assert_true(not kept.witness and kept.points > 0)
    print("A27: the filter refutes the unguarded rule at x = 1 and passes the guarded one")
    print("test_dag_a27: ok")


def main() raises:
    run()
