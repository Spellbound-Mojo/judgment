"""Numeric evaluation, atom decisions, and refutation over a proof-DAG `Session` (X7)."""
from std.testing import assert_equal, assert_true
from apn_mojo import Rational
from apn_mojo.ball import Ball
from apn_mojo.complex_ball import ComplexBall, contains
from judgment_shell import Expr, Session
from scalar import ExactValue, FilterConfig, FilterVerdict, GuardDecision, NumericValue, ScalarAtom
from scalar._dag_classical import _dag_build_classical
from scalar._dag_filter import _dag_refute
from scalar._dag_numeric import _dag_decide, _dag_evaluate
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from scalar._primitive_tags import _ONE, _PLUS, _REAL, _TIMES


def test_numeric() raises:
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var p = _DagProofs(d, profile, "test.numeric")
    var ds = p.s.copy()
    var da = d.symbol("test.a", ds.scalar)
    var done = ds.op(_ONE, [])
    var half = ExactValue(Rational(1, 2))
    var constants: List[Expr] = [da]
    var values: List[ExactValue] = [half.copy()]

    var dvalue = _dag_evaluate(d, p, ds.op(_PLUS, [da, done]), constants, values, 80, 320)
    assert_equal(Int(dvalue.kind), Int(NumericValue.BALL), "a + 1 is a ball")
    assert_true(contains(dvalue.ball.value(), ComplexBall(Ball("1.5"), Ball(0))), "encloses 3/2")

    var dlt = _dag_decide(d, p, ScalarAtom.LT, [da, done], 2, None, constants, values, 80, 320)
    var dreal = _dag_decide(d, p, ScalarAtom.REAL, [da], 2, None, constants, values, 80, 320)
    var dnonzero = _dag_decide(d, p, ScalarAtom.NONZERO, [da], 2, None, constants, values, 80, 320)
    assert_equal(dlt.code, GuardDecision.HOLDS.code, "1/2 < 1 holds")
    assert_equal(dreal.code, GuardDecision.HOLDS.code, "real(1/2) holds")
    assert_equal(dnonzero.code, GuardDecision.HOLDS.code, "1/2 != 0 holds")

    var dverdict = _dag_refute(d, p, ds.op(_TIMES, [da, da]), da, ds.op(_REAL, [da]), constants, FilterConfig())
    assert_equal(Int(dverdict.kind), Int(FilterVerdict.REFUTED), "a * a = a is refuted under real(a)")
    assert_true(dverdict.total > 0, "positive sample count")
    assert_true(Bool(dverdict.witness), "counterexample witness retained")
    # Worker count cannot change the selected counterexample or reported counts.
    for workers in [1, 2, 4]:
        var result = _dag_refute(d, p, ds.op(_TIMES, [da, da]), da, ds.op(_REAL, [da]), constants,
                                 FilterConfig(workers=workers))
        assert_equal(result.kind, dverdict.kind)
        assert_equal(result.total, dverdict.total)
        assert_equal(result.points, dverdict.points)
        assert_equal(result.undecided, dverdict.undecided)
        assert_equal(result.witness.value()[0].re.to_string(), dverdict.witness.value()[0].re.to_string())
        assert_equal(result.witness.value()[0].im.to_string(), dverdict.witness.value()[0].im.to_string())
        var identity = _dag_refute(d, p, ds.op(_PLUS, [da, done]), ds.op(_PLUS, [done, da]), ds.op(_REAL, [da]), constants,
                                   FilterConfig(random_points=32, workers=workers))
        assert_equal(identity.kind, FilterVerdict.PASSED)
        assert_true(identity.total > 8, "more than one sample job is evaluated")


def main() raises:
    test_numeric()
    print("dag numeric: ok")
