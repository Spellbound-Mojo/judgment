"""Prove conjunction commutativity with a small session-owned API."""

from std.testing import assert_true
from judgment import Session, implies


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var target = implies(P & Q, Q & P)

    var proof = s.theorem("and_swap", target)
    var h = proof.intro("h")
    _ = proof.split()
    var left = proof.select("left")
    left.exact(proof.right(h))
    var right = proof.select("right")
    right.exact(proof.left(h))
    var theorem = proof.finish()
    assert_true(theorem.statement().same_as(target))
    assert_true(s.fact("and_swap").statement().same_as(target))
    print(theorem)

    var forward = s.proof()
    var premise = forward.assume(P & Q)
    var swapped = forward.conjoin(forward.right(premise), forward.left(premise))
    var result = forward.finish(swapped)
    assert_true(result.statement().same_as(target))
    print(result)
