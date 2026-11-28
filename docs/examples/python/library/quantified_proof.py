"""State quantified goals, introduce arbitrary variables, and supply witnesses."""

from judgment import Session, exists, forall


def main():
    s = Session()
    proof = s.theorem("self_witness")
    A = proof.type_var("A")
    x = proof.bound_var("x", A)
    y = proof.bound_var("y", A)
    proof.goal(forall(x, exists(y, y == x)))

    a = proof.intro_var("a")
    proof.witness(a)
    print("Remaining goal:", proof.target().format())
    proof.rfl()
    theorem = proof.finish()
    print(theorem)
    print("Axiom dependencies:", len(theorem.axioms()))

    Point = s.declare_type("Point")
    origin = s.symbol("origin", Point)
    concrete = s.proof()
    print(concrete.finish(concrete.use(theorem, type_args=[Point], terms=[origin])))


if __name__ == "__main__":
    main()
