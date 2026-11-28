"""State quantified goals, introduce arbitrary variables, and supply witnesses."""

from judgment import Session, exists, forall


def main() raises:
    var s = Session()
    var proof = s.theorem("self_witness")
    var A = proof.type_var("A")
    var x = proof.bound_var("x", A)
    var y = proof.bound_var("y", A)
    proof.goal(forall(x, exists(y, y == x)))

    var a = proof.intro_var("a")
    proof.witness(a)
    print("Remaining goal:", proof.target().format())
    proof.rfl()
    var theorem = proof.finish()
    print(theorem)
    print("Axiom dependencies:", len(theorem.axioms()))

    var Point = s.declare_type("Point")
    var origin = s.symbol("origin", Point)
    var concrete = s.proof()
    print(concrete.finish(concrete.use(theorem, type_args=[Point], terms=[origin])))
