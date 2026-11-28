"""Inspect a deferred claim and recover it by name or exact goal identity."""

from judgment import Session, implies


def main():
    s = Session()
    P = s.prop("P")
    Q = s.prop("Q")
    proof = s.theorem("swap", implies(P & Q, Q & P))
    h = proof.intro("h")
    step = proof.have("first_component", Q)
    step.sorry()
    proof.exact(proof.conjoin(step.fact(), proof.left(h)))
    print(proof.format())

    goals = proof.obligations()
    missing = proof.select("first_component")
    missing.resume()
    missing = proof.select(goals[0])
    missing.exact(missing.right(missing.fact("h")))
    print(proof.format())
    print(proof.finish())
    print(proof.format())


if __name__ == "__main__":
    main()
