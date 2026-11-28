"""Inspect open and deferred goals, then the finished theorem."""

from std.testing import assert_equal
from judgment import Session, implies


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var proof = s.theorem("duplicate", implies(P, P & P))
    var premise = proof.intro("premise")
    _ = proof.split()
    print("After splitting:")
    print(proof.format())
    var captured = proof.obligations()[0]
    assert_equal(len(captured.assumptions()), 1)

    var left = proof.select("left")
    left.exact(premise)
    var right = proof.select("right")
    right.sorry()
    print("After solving left and deferring right:")
    print(proof.format())
    assert_equal(len(proof.obligations()), 1)

    # A Goal is a snapshot. Select the outstanding goal again before resuming it.
    right = proof.select(proof.obligations()[0])
    right.resume()
    right.exact(premise)
    print("Before finish:")
    print(proof.format())
    assert_equal(len(proof.obligations()), 0)
    var theorem = proof.finish()
    print("Theorem:", theorem)
    print("Axioms:", len(theorem.axioms()), "Admissions:", len(theorem.admissions()))
