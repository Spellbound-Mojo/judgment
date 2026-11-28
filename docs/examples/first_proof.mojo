"""Prove that a conjunction can be swapped without adding an axiom."""

from std.testing import assert_true
from judgment import Session, implies


def main() raises:
    var s = Session()
    var p = s.prop("P")
    var q = s.prop("Q")
    var p_and_q = p & q
    var q_and_p = q & p
    var expected = implies(p_and_q, q_and_p)

    var forward = s.proof()
    var premise = forward.assume(p_and_q)
    var swapped = forward.conjoin(forward.right(premise), forward.left(premise))
    var theorem = forward.finish(swapped)

    assert_true(theorem.statement().same_as(expected))
    assert_true(len(theorem.hypotheses()) == 0)
    assert_true(len(theorem.axioms()) == 0)
    print("Proved: (P and Q) implies (Q and P)")
    print("Remaining hypotheses: 0")
