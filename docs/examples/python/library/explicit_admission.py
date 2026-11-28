"""Separate deferred work from an explicitly labeled mathematical assumption."""

from judgment import Session, implies


def main():
    s = Session()
    P = s.prop("P")
    Q = s.prop("Q")
    proof = s.theorem("conditional", implies(P, Q))
    _ = proof.intro("h")
    proof.sorry()
    print("Deferred obligations:", len(proof.obligations()))
    proof.resume()
    proof.admit("missing_lemma", "Awaiting the mathematical proof")
    theorem = proof.finish()
    print(theorem.format(details=True))


if __name__ == "__main__":
    main()
