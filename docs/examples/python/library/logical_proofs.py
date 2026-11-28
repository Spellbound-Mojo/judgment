"""Prove contraposition and equivalence symmetry with explicit logical steps."""

from judgment import Session, iff, implies


def main():
    s = Session()
    P = s.prop("P")
    Q = s.prop("Q")
    target = implies(implies(P, Q), implies(~Q, ~P))
    proof = s.theorem("contraposition", target)
    pq = proof.intro("pq")
    nq = proof.intro("nq")
    hp = proof.intro("hp")
    proof.exact(proof.contradiction(nq, proof.use(pq, using=[hp])))
    theorem = proof.finish()
    assert theorem.statement().same_as(target)
    assert len(theorem.axioms()) == 0
    print(theorem)

    symmetry = s.theorem("iff_symmetry", implies(iff(P, Q), iff(Q, P)))
    equivalence = symmetry.intro("equivalence")
    _ = symmetry.split()
    forward = symmetry.select("forward")
    backward = symmetry.select("backward")
    forward.exact(symmetry.right(equivalence))
    backward.sorry()
    print("Deferred directions:", len(symmetry.obligations()))
    backward = symmetry.select("backward")
    backward.resume()
    backward.exact(symmetry.left(equivalence))
    theorem = symmetry.finish()
    assert len(theorem.axioms()) == 0
    print(theorem)


if __name__ == "__main__":
    main()
