"""Seal a base theory snapshot, then open a new Session over it and import its declarations."""

from judgment import Session, arrow, forall


def main() raises:
    # Build a base theory in one session and seal it into an immutable Snapshot.
    var base = Session()
    var nat = base.declare_type("nat")
    var zero = base.symbol("zero", nat)
    var succ = base.symbol("succ", arrow(nat, nat))
    var n = base.bound_var("n", nat)
    _ = base.axiom("succ_ne_zero", forall(n, ~(succ(n) == zero)))
    var snapshot = base.seal()

    # Open a new session over the snapshot and import the declarations it needs.
    var s = Session.open(snapshot)
    var N = s.import_type("nat")
    var z = s.import_symbol("zero")
    var S = s.import_symbol("succ")
    var axiom = s.import_fact("succ_ne_zero")
    print(axiom)
    var proof = s.theorem("one_ne_zero", ~(S(z) == z))
    proof.exact(proof.use(axiom, terms=[z]))
    var result = proof.finish()
    print(result)
    print(result.axioms()[0], N.format())
    var exported = result.step()
    print(len(exported.hypotheses()) == 0)
