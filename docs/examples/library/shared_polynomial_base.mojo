"""Two polynomial carriers share one explicitly assumed rational base."""

from apn_mojo import Rational
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind, Session
from exact_arithmetic_setup import numeric_setup
from polynomial_setup import polynomial_setup


def main() raises:
    var s = Session()
    var q = numeric_setup(s, "Q", rational=True)
    _ = q.register_rationals("rationals")

    var first = polynomial_setup(s, base_kind=q.kind, carrier_name="First", prefix="A")
    var a = first.register_polynomials("A.literals")
    var x = a.indeterminate()
    var first_proof = s.theorem("A.difference_of_squares",
        (x + 1) * (x - 1) == a.polynomial([Rational(-1), Rational(0), Rational(1)]))
    first_proof.rfl()
    var first_fact = first_proof.finish()
    assert_equal(len(first_fact.axioms()), 28)
    assert_equal(len(first_fact.admissions()), 0)
    print("First carrier:")
    print(first_fact)

    var second = polynomial_setup(s, base_kind=q.kind, carrier_name="Second", prefix="B")
    var b = second.register_polynomials("B.literals")
    var y = b.indeterminate()
    var second_proof = s.theorem("B.difference_of_squares",
        (y + 1) * (y - 1) == b.polynomial([Rational(-1), Rational(0), Rational(1)]))
    second_proof.rfl()
    var second_fact = second_proof.finish()
    # Its later canonical signature includes both polynomial registrations.
    assert_equal(len(second_fact.axioms()), 40)
    assert_equal(len(second_fact.admissions()), 0)
    print("Second carrier:")
    print(second_fact)

    # The base is reused; each polynomial carrier has its own twelve axioms.
    assert_equal(len(s.find("Q.", limit=100)), 16)
    assert_equal(len(s.find("A.", limit=100)), 13)
    assert_equal(len(s.find("B.", limit=100)), 13)
    assert_true(first.base.rational(1, 2).same_as(second.base.rational(1, 2)))
    assert_true(not first.kind.same_as(second.kind))
    assert_equal(len(first_fact.axioms()), 28)
    print("Shared base: 16 axioms; original theorem still has 28 dependencies")

    # Sharing coefficients does not make the two polynomial types interchangeable.
    x = a.indeterminate()
    var refused = False
    try:
        _ = x + y
    except error:
        refused = error.kind == LibErrorKind.KERNEL
    assert_true(refused)
    print("Mixed polynomial carriers refused")
