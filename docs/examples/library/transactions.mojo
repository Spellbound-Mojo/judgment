"""Retain replacement results and discard temporary work explicitly."""

from judgment import Session


def main() raises:
    var s = Session()
    var scope = s.transaction()
    var P = s.prop("P")
    var proof = s.theorem("reflexivity", P == P)
    proof.rfl()
    var kept = scope.commit(expressions=[P], facts=[proof.finish()])

    var live_P = kept.expressions()[0]
    var reused = s.theorem("reused", live_P == live_P)
    reused.exact(kept.facts()[0])
    print(reused.finish())

    var temporary = s.transaction()
    _ = s.prop("temporary")
    temporary.discard()
    print("Registered theorems:", len(s.find()))
