"""Compute rational and polynomial literals under explicitly declared laws."""

from apn_mojo import Integer, Rational
from std.testing import assert_true
from judgment import Session
from judgment_shell import LibErrorKind
from arithmetic_theory import arithmetic_theory


def main() raises:
    var s = Session()
    var numbers = arithmetic_theory(s)

    var half = numbers.rational.rational(1, 2)
    var third = numbers.rational.rational(1, 3)
    var sum_def = s.define("half_plus_third", half + third)
    var five_sixths = numbers.rational.rational(5, 6)
    assert_true((half + third).same_as(five_sixths))
    assert_true(numbers.rational.number(0).same_as(numbers.rational.rational(0, 1)))
    assert_true(numbers.rational.inverse(numbers.rational.number(0)).format() == "Q.inv(0)")

    var sum_proof = s.theorem("rational_sum", sum_def.symbol() == five_sixths)
    sum_proof.change(five_sixths == five_sixths, unfold=[sum_def])
    sum_proof.rfl()
    var sum_fact = sum_proof.finish()
    assert_true(len(sum_fact.axioms()) > 0)

    var x = numbers.polynomial.indeterminate(0)
    var one = numbers.polynomial.number(1)
    var product = (x + one) * (x - one)
    # Hand-written canonical coefficients: -1 + X[0]^2, independent of multiplication.
    var expected = numbers.polynomial.polynomial([
        Rational(Integer(-1)), Rational(Integer(0)), Rational(Integer(1)),
    ])
    assert_true(product.same_as(expected))
    var poly_proof = s.theorem("difference_of_squares", product == expected)
    poly_proof.rfl()
    var poly_fact = poly_proof.finish()
    assert_true(poly_fact.statement().same_as(product == expected))
    assert_true(len(poly_fact.axioms()) > 0)

    # A polynomial indeterminate is data inside a literal. A variable is a symbolic term.
    var sym = s.theorem("symbolic_distribution")
    var p = sym.var("p", numbers.polynomial_type)
    var symbolic = p * (p + one)
    var expanded = p * p + p
    assert_true(not symbolic.same_as(expanded))
    sym.goal(symbolic == expanded)
    var refused = False
    try:
        sym.rfl()
    except e:
        refused = e.kind == LibErrorKind.KERNEL or e.kind == LibErrorKind.SHAPE
    assert_true(refused)

    print("Rational literals: 1/2 + 1/3 = 5/6")
    print("Inverse of zero: left unevaluated")
    print("Polynomial literals: (X[0] + 1)(X[0] - 1) = X[0]^2 - 1")
    print("Symbolic distribution: requires a theorem")
