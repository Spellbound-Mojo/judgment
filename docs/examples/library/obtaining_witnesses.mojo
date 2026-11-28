"""Use an existential fact through its scoped witness and checked property."""

from judgment import Session, arrow, exists, implies


def main() raises:
    var s = Session()
    var proof = s.theorem("project_exists")
    var A = proof.type_var("A")
    var P = proof.var("P", arrow(A, s.prop_type()))
    var Q = proof.var("Q", arrow(A, s.prop_type()))
    var x = proof.bound_var("x", A)
    proof.goal(implies(exists(x, P(x) & Q(x)), exists(x, P(x))))

    var h = proof.intro()
    var (w, hw) = proof.obtain(h, "w")
    print("Witness:", w.format())
    print("Its property:", hw.statement().format())
    proof.witness(w)
    proof.exact(proof.left(hw))

    var theorem = proof.finish()
    print(theorem)
    print("Axiom dependencies:", len(theorem.axioms()))
