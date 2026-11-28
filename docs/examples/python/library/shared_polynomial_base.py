"""Two polynomial carriers share one explicitly assumed rational base."""

from judgment import JudgmentError, LibErrorKind, Session
from exact_arithmetic_setup import numeric_setup
from polynomial_setup import polynomial_setup


def main():
    s = Session()
    q = numeric_setup(s, "Q", rational=True)
    q.register_rationals("rationals")

    first = polynomial_setup(s, base_kind=q.kind, carrier_name="First", prefix="A")
    a = first.register_polynomials("A.literals")
    x = a.indeterminate()
    first_proof = s.theorem("A.difference_of_squares", (x + 1) * (x - 1) == a.polynomial([-1, 0, 1]))
    first_proof.rfl()
    first_fact = first_proof.finish()
    assert len(first_fact.axioms()) == 28
    assert len(first_fact.admissions()) == 0
    print("First carrier:")
    print(first_fact)

    second = polynomial_setup(s, base_kind=q.kind, carrier_name="Second", prefix="B")
    b = second.register_polynomials("B.literals")
    y = b.indeterminate()
    second_proof = s.theorem("B.difference_of_squares", (y + 1) * (y - 1) == b.polynomial([-1, 0, 1]))
    second_proof.rfl()
    second_fact = second_proof.finish()
    # Its later canonical signature includes both polynomial registrations.
    assert len(second_fact.axioms()) == 40
    assert len(second_fact.admissions()) == 0
    print("Second carrier:")
    print(second_fact)

    # The base is reused; each polynomial carrier has its own twelve axioms.
    assert len(s.find("Q.", limit=100)) == 16
    assert len(s.find("A.", limit=100)) == 13
    assert len(s.find("B.", limit=100)) == 13
    assert first.base.rational(1, 2).same_as(second.base.rational(1, 2))
    assert not first.kind.same_as(second.kind)
    assert len(first_fact.axioms()) == 28
    print("Shared base: 16 axioms; original theorem still has 28 dependencies")

    # Sharing coefficients does not make the two polynomial types interchangeable.
    x = a.indeterminate()
    refused = False
    try:
        x + y
    except JudgmentError as error:
        refused = error.kind == LibErrorKind.KERNEL
    assert refused
    print("Mixed polynomial carriers refused")


main()
