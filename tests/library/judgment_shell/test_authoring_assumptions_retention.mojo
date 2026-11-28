"""Original law text survives nested transactions and discard."""

from judgment_shell import LibErrorKind, Session
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_assumptions_retention")
    var s = Session(work=10000000)
    var P = s.prop("P")
    var Q = s.prop("Q")
    var outer = s.transaction()
    var law = s.axiom("chosen", P)
    var proof = s.theorem("derived", P)
    proof.exact(law)
    var fact = proof.finish()
    var expected = String("[assuming 1 axiom] ⊢ P\nGlobal axioms (1):\n  chosen: P")
    var nested = s.transaction()
    var missing = s.theorem("admitted", Q)
    missing.admit("gap", "Retained reason")
    var admitted = missing.finish()
    var kept = nested.commit(facts=[fact, admitted])
    var final = outer.commit(facts=kept.facts())
    c.check(final.facts()[0].format(details=True) == expected, "sealed nested retention keeps the original declaration metadata")
    c.check(final.facts()[1].format(details=True) == "[admitted] ⊢ Q\nAdmissions (1):\n  gap: Q\n    reason: Retained reason", "admission text survives both commits")
    c.check(s.fact("admitted").format(details=True) == final.facts()[1].format(details=True), "saved theorem lookup uses retained declaration metadata")
    var discarded = s.transaction()
    var stale = s.axiom("temporary", P)
    discarded.discard()
    var refused = False
    try:
        _ = stale.format(details=True)
    except error:
        refused = True
    c.check(refused, "format refuses stale evidence even when its statement predates the region")
    c.check(String(stale) == "<fact>", "non-raising printing of a stale handle degrades safely without raising")
    var replacement = s.axiom("temporary", Q)
    c.check(replacement.format(details=True) == "[axiom] ⊢ Q\nGlobal axioms (1):\n  temporary: Q", "discard restores the registry before name reuse")
    c.check(final.facts()[0].format(details=True) == expected, "discard leaves retained evidence intact")
    c.finish()
