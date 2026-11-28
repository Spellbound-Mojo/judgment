"""Compute rational and polynomial literals under explicitly declared laws."""

from judgment import JudgmentError, LibErrorKind, Session
from arithmetic_theory import arithmetic_theory


def main():
    s = Session()
    numbers = arithmetic_theory(s)

    half = numbers.rational.rational(1, 2)
    third = numbers.rational.rational(1, 3)
    sum_def = s.define("half_plus_third", half + third)
    five_sixths = numbers.rational.rational(5, 6)
    assert (half + third).same_as(five_sixths)
    assert numbers.rational.number(0).same_as(numbers.rational.rational(0, 1))
    assert numbers.rational.inverse(numbers.rational.number(0)).format() == "Q.inv(0)"

    sum_proof = s.theorem("rational_sum", sum_def.symbol() == five_sixths)
    sum_proof.change(five_sixths == five_sixths, unfold=[sum_def])
    sum_proof.rfl()
    sum_fact = sum_proof.finish()
    assert len(sum_fact.axioms()) > 0

    x = numbers.polynomial.indeterminate(0)
    one = numbers.polynomial.number(1)
    product = (x + one) * (x - one)
    # Hand-written canonical coefficients: -1 + X[0]^2, independent of multiplication.
    expected = numbers.polynomial.polynomial([-1, 0, 1])
    assert product.same_as(expected)
    poly_proof = s.theorem("difference_of_squares", product == expected)
    poly_proof.rfl()
    poly_fact = poly_proof.finish()
    assert poly_fact.statement().same_as(product == expected)
    assert len(poly_fact.axioms()) > 0

    # A polynomial indeterminate is data inside a literal. A variable is a symbolic term.
    sym = s.theorem("symbolic_distribution")
    p = sym.var("p", numbers.polynomial_type)
    symbolic = p * (p + one)
    expanded = p * p + p
    assert not symbolic.same_as(expanded)
    sym.goal(symbolic == expanded)
    refused = False
    try:
        sym.rfl()
    except JudgmentError as e:
        refused = e.kind == LibErrorKind.KERNEL or e.kind == LibErrorKind.SHAPE
    assert refused

    print("Rational literals: 1/2 + 1/3 = 5/6")
    print("Inverse of zero: left unevaluated")
    print("Polynomial literals: (X[0] + 1)(X[0] - 1) = X[0]^2 - 1")
    print("Symbolic distribution: requires a theorem")


main()
