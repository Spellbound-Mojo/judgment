"""Mix direct evidence with named proof holes."""

from judgment import Session, hole, implies, recipe


def main():
    s = Session()
    proof = s.theorem("and_swap")
    parameters = proof.props("P Q")
    P, Q = parameters[0], parameters[1]
    proof.goal(implies(P & Q, Q & P))
    h = proof.intro()

    holes = proof.refine(recipe(proof.right(h)).conjoin(hole("prove_P", P)))
    missing = holes["prove_P"]
    missing.exact(proof.left(h))
    print(proof.finish())


if __name__ == "__main__":
    main()
