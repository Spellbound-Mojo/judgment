"""Construct a subset type from a proved nonemptiness witness."""

from judgment import Session, exists, lambda_


def main() raises:
    var s = Session()
    var A = s.declare_type("A")
    var a = s.symbol("a", A)
    var witness = s.theorem("nonempty")
    var x = witness.bound_var("x", A)
    var predicate = lambda_(x, x == a)
    witness.goal(exists(x, x == a))
    witness.witness(a)
    witness.rfl()
    var singleton = s.subset("Singleton", predicate, witness.finish())

    var proof = s.theorem("round_trip")
    var value = proof.var("value", singleton.kind())
    proof.goal(singleton.abstract(singleton.represent(value)) == value)
    _ = proof.apply(singleton.abs_rep())
    print(proof.finish())
