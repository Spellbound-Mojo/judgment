"""Inspect a theorem application before selecting it."""

from judgment import Session


def main() raises:
    var s = Session()
    var identity = s.theorem("identity_refl")
    var A = identity.type_var("A")
    var x = identity.var("x", A)
    identity.goal(x == x)
    identity.rfl()
    _ = identity.finish()

    var P = s.prop("P")
    var proof = s.theorem("discovered", P == P)
    var candidates = proof.suggest("identity")
    print("Candidate:", candidates[0].name())
    print("Remaining premises:", len(candidates[0].premises()))
    _ = proof.apply(candidates[0])
    print(proof.finish())
