"""Prove contraposition and equivalence symmetry with explicit logical steps."""

from std.testing import assert_equal, assert_true
from judgment import Session, iff, implies


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var target = implies(implies(P, Q), implies(~Q, ~P))
    var proof = s.theorem("contraposition", target)
    var pq = proof.intro("pq")
    var nq = proof.intro("nq")
    var hp = proof.intro("hp")
    proof.exact(proof.contradiction(nq, proof.use(pq, using=[hp])))
    var theorem = proof.finish()
    assert_true(theorem.statement().same_as(target))
    assert_equal(len(theorem.axioms()), 0)
    print(theorem)

    var symmetry = s.theorem("iff_symmetry", implies(iff(P, Q), iff(Q, P)))
    var equivalence = symmetry.intro("equivalence")
    _ = symmetry.split()
    var forward = symmetry.select("forward")
    var backward = symmetry.select("backward")
    forward.exact(symmetry.right(equivalence))
    backward.sorry()
    print("Deferred directions:", len(symmetry.obligations()))
    backward = symmetry.select("backward")
    backward.resume()
    backward.exact(symmetry.left(equivalence))
    theorem = symmetry.finish()
    assert_equal(len(theorem.axioms()), 0)
    print(theorem)
