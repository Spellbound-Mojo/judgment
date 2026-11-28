"""Construct a subset type from a proved nonemptiness witness."""

from judgment import Session, exists, lambda_


def main():
    s = Session()
    A = s.declare_type("A")
    a = s.symbol("a", A)
    witness = s.theorem("nonempty")
    x = witness.bound_var("x", A)
    predicate = lambda_(x, x == a)
    witness.goal(exists(x, x == a))
    witness.witness(a)
    witness.rfl()
    singleton = s.subset("Singleton", predicate, witness.finish())

    proof = s.theorem("round_trip")
    value = proof.var("value", singleton.kind())
    proof.goal(singleton.abstract(singleton.represent(value)) == value)
    _ = proof.apply(singleton.abs_rep())
    print(proof.finish())


if __name__ == "__main__":
    main()
