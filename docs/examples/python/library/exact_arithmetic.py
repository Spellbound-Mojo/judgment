"""Use compact exact literals with an explicitly registered arithmetic profile."""

from judgment import Session
from exact_arithmetic_setup import numeric_setup


def main():
    s = Session()
    setup = numeric_setup(s, "Q", rational=True)
    q = setup.register_rationals("rational_literals")
    half = q.rational(1, 2)
    third = q.rational(1, 3)
    proof = s.theorem("fraction_sum", half + third == q.rational(5, 6))
    proof.rfl()
    theorem = proof.finish()
    print(theorem)

    # Retrieve the same profile by carrier; its large numeral remains one node.
    again = s.arithmetic(setup.kind)
    large = again.number("123456789012345678901234567890")
    arithmetic = s.theorem("large_sum", large + 1 == q.number("123456789012345678901234567891"))
    arithmetic.rfl()
    print(arithmetic.finish())
    print("Reduced fraction:", q.rational(-10, -12).format())
    print("Inverse of zero:", q.inverse(q.number(0)).format())


if __name__ == "__main__":
    main()
