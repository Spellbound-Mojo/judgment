"""Mix direct evidence with named proof holes."""

from judgment import Session, hole, implies, recipe


def main() raises:
    var s = Session()
    var proof = s.theorem("and_swap")
    var parameters = proof.props("P Q")
    var P, Q = parameters[0], parameters[1]
    proof.goal(implies(P & Q, Q & P))
    var h = proof.intro()

    var holes = proof.refine(recipe(proof.right(h)).conjoin(hole("prove_P", P)))
    var missing = holes["prove_P"]
    missing.exact(proof.left(h))
    print(proof.finish())
