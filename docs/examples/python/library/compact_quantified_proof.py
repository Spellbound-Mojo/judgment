"""Use a theorem parameter for a leading universal quantifier."""

from judgment import Session, exists


def main():
    s = Session()
    proof = s.theorem("self_witness")
    A = proof.type_var("A")
    x = proof.var("x", A)
    y = proof.bound_var("y", A)
    proof.goal(exists(y, y == x))

    proof.witness(x)
    proof.rfl()
    theorem = proof.finish()
    print(theorem)
    print("Axiom dependencies:", len(theorem.axioms()))


if __name__ == "__main__":
    main()
