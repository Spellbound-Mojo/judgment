"""N-1/N-3/N-4 over X1, which has no rational literal kind, and the unchanged X2 literal path.

The old profile-state test evaluates zero at every phase. Here the session must also evaluate exact assignments,
decide atoms and run the filter before X2, without declaring a literal kind or accepting invalid assignments.
Expected enclosures are the exact rational identities 0 and (1/2 - i/4) + 1 = 3/2 - i/4, not a value table.
"""
from apn_mojo import Rational
from apn_mojo.ball import Ball
from apn_mojo.complex_ball import ComplexBall, contains
from judgment_core import LiteralValue
from judgment_shell import Expr, LibErrorKind, Session
from scalar import ExactValue, FilterConfig, FilterVerdict, GuardDecision, NumericValue, ScalarAtom
from scalar._primitive_tags import _ZERO, _ONE, _PLUS
from scalar._dag_classical import _dag_build_classical
from scalar._dag_filter import _dag_refute
from scalar._dag_numeric import _dag_decide, _dag_evaluate
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from std.testing import TestSuite, assert_equal, assert_true


def _no_rational_kind(d: Session) raises:
    var absent = False
    try:
        _ = d.literal_kind_named("scalar.rationals")
    except e:
        absent = e.kind == LibErrorKind.NO_MATCH
    assert_true(absent, "X1 has no rational literal kind")


def _invalid_assignment(d: Session, mut p: _DagProofs, term: Expr, constants: List[Expr],
                        values: List[ExactValue]) raises:
    var refused = False
    try:
        _ = _dag_evaluate(d, p, term, constants, values, 40, 40)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "invalid assignments remain SHAPE even without a literal kind")


def test_x1_numeric_without_literals() raises:
    var d = Session(work=1000000000)
    var profile = _dag_build_x1(d, _dag_build_classical(d))
    var p = _DagProofs(d, profile, "test.numeric.x1")
    var syntax = p.s.copy()
    var zero = syntax.op(_ZERO, [])
    var one = syntax.op(_ONE, [])
    var a = d.symbol("test.numeric.a", syntax.scalar)
    _no_rational_kind(d)

    var value = _dag_evaluate(d, p, zero, [], [], 40, 40)
    assert_equal(value.kind, NumericValue.BALL)
    assert_true(contains(value.ball.value(), ComplexBall(0)))
    assert_true(not contains(value.ball.value(), ComplexBall(1)), "zero's enclosure separates it from one")
    var assigned: List[ExactValue] = [ExactValue(Rational(1, 2), Rational(-1, 4))]
    var sum = syntax.op(_PLUS, [a, one])
    var assigned_value = _dag_evaluate(d, p, sum, [a], assigned, 40, 40)
    assert_equal(assigned_value.kind, NumericValue.BALL)
    assert_true(contains(assigned_value.ball.value(), ComplexBall(Ball("1.5"), Ball("-0.25"))))
    assert_equal(_dag_evaluate(d, p, a, [], [], 40, 40).kind, NumericValue.INCONCLUSIVE)

    var real = _dag_decide(d, p, ScalarAtom.REAL, [a], 2, None, [a], [ExactValue(Rational(1, 2))], 40, 40)
    assert_equal(real.code, GuardDecision.HOLDS.code)
    var nonzero = _dag_decide(d, p, ScalarAtom.NONZERO, [zero], 2, None, [], [], 40, 40)
    assert_equal(nonzero.code, GuardDecision.FAILS.code)
    var unknown = _dag_decide(d, p, ScalarAtom.NONZERO, [a], 2, None, [], [], 40, 40)
    assert_equal(unknown.code, GuardDecision.UNDECIDED.code)

    var verdict = _dag_refute(d, p, zero, one, d.true_(), [], FilterConfig(random_points=0))
    assert_equal(verdict.kind, FilterVerdict.REFUTED)
    assert_equal(verdict.total, 1)
    assert_equal(verdict.points, 0)
    assert_equal(verdict.undecided, 0)
    assert_true(Bool(verdict.witness), "the closed counterexample has an empty exact point")
    assert_equal(len(verdict.witness.value()), 0)
    assert_equal(verdict.lhs.value().kind, NumericValue.BALL)
    assert_equal(verdict.rhs.value().kind, NumericValue.BALL)
    assert_true(contains(verdict.lhs.value().ball.value(), ComplexBall(0)))
    assert_true(contains(verdict.rhs.value().ball.value(), ComplexBall(1)))

    # Even unused assignments are validated (X7.1): no overrides, duplicates, wrong types or unmatched values.
    _invalid_assignment(d, p, one, [zero], [ExactValue()])
    _invalid_assignment(d, p, one, [a, a], [ExactValue(), ExactValue()])
    _invalid_assignment(d, p, one, [d.true_()], [ExactValue()])
    _invalid_assignment(d, p, one, [a], [])
    assert_true(not p.rationals, "numeric operations do not synthesize X2 capabilities")
    _no_rational_kind(d)


def test_x2_numeric_literals() raises:
    var d = Session(work=1000000000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)))
    var p = _DagProofs(d, profile, "test.numeric.x2")
    var syntax = p.s.copy()
    var kind = d.literal_kind_named("scalar.rationals")
    var half = d.literal(kind, LiteralValue(Rational(1, 2)))
    var one = syntax.op(_ONE, [])
    var sum = syntax.op(_PLUS, [half, one])
    assert_true(not p.rationals, "the evaluator starts without a cached literal kind")
    var value = _dag_evaluate(d, p, sum, [], [], 40, 40)
    assert_equal(value.kind, NumericValue.BALL)
    assert_true(contains(value.ball.value(), ComplexBall(Ball("1.5"), Ball(0))))
    assert_true(Bool(p.rationals), "the evaluator discovers X2's rational literal kind")
    assert_equal(p.rationals.value().declaration(), kind.declaration())
    var again = _dag_evaluate(d, p, half, [], [], 40, 40)
    assert_equal(again.kind, NumericValue.BALL)
    assert_true(contains(again.ball.value(), ComplexBall(Ball("0.5"), Ball(0))))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
