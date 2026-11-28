"""Compose explicit tactics and inspect their outcome."""

from judgment import Session, implies


def main():
    s = Session()
    proof = s.theorem("duplicate")
    P = proof.prop("P")
    proof.goal(implies(P, P & P))
    t = proof.tactics()
    report = proof.by(t.intro().then(t.split()).then(t.assumption()).require_closed())
    print(report.status())
    print(proof.finish())


if __name__ == "__main__":
    main()
