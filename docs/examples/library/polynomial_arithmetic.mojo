"""Compute literal polynomials while retaining their declared mathematical laws."""

from apn_mojo import Rational
from judgment import Session
from polynomial_setup import polynomial_setup


def main() raises:
    var s = Session()
    var setup = polynomial_setup(s)
    var p = setup.register_polynomials("polynomials")
    var x = p.indeterminate()
    var expected = p.polynomial([Rational(-1), Rational(0), Rational(1)])
    var proof = s.theorem("difference_of_squares", (x + 1) * (x - 1) == expected)
    proof.rfl()
    var theorem = proof.finish()
    print(theorem)
