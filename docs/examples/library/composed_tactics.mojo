"""Compose explicit tactics and inspect their outcome."""

from judgment import Session, implies


def main() raises:
    var s = Session()
    var proof = s.theorem("duplicate")
    var P = proof.prop("P")
    proof.goal(implies(P, P & P))
    var t = proof.tactics()
    var report = proof.by(t.intro().then(t.split()).then(t.assumption()).require_closed())
    print(report.status())
    print(proof.finish())
