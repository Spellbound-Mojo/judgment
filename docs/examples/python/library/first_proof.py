"""Prove conjunction commutativity with a small session-owned API."""

from judgment import Session, implies


def main():
    s = Session()
    P = s.prop("P")
    Q = s.prop("Q")
    target = implies(P & Q, Q & P)

    proof = s.theorem("and_swap", target)
    h = proof.intro("h")
    _ = proof.split()
    left = proof.select("left")
    left.exact(proof.right(h))
    right = proof.select("right")
    right.exact(proof.left(h))
    theorem = proof.finish()
    assert theorem.statement().same_as(target)
    assert s.fact("and_swap").statement().same_as(target)
    print(theorem)

    forward = s.proof()
    premise = forward.assume(P & Q)
    swapped = forward.conjoin(forward.right(premise), forward.left(premise))
    result = forward.finish(swapped)
    assert result.statement().same_as(target)
    print(result)


if __name__ == "__main__":
    main()
