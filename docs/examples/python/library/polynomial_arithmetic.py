"""Compute literal polynomials while retaining their declared mathematical laws."""

from judgment import Session
from polynomial_setup import polynomial_setup


def main():
    s = Session()
    setup = polynomial_setup(s)
    p = setup.register_polynomials("polynomials")
    x = p.indeterminate()
    expected = p.polynomial([-1, 0, 1])
    proof = s.theorem("difference_of_squares", (x + 1) * (x - 1) == expected)
    proof.rfl()
    theorem = proof.finish()
    print(theorem)


main()
