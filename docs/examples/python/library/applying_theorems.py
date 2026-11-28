"""Use a theorem backward, proving its premises as independent subgoals."""

from judgment import Session, implies


def main():
    s = Session()
    join = s.theorem("join")
    Left = join.prop("Left")
    Right = join.prop("Right")
    left = join.given("left", Left)
    right = join.given("right", Right)
    join.goal(Left & Right)
    join.exact(join.conjoin(left, right))
    conjunction = join.finish()

    P = s.prop("P")
    Q = s.prop("Q")
    proof = s.theorem("swap_by_apply", implies(P & Q, Q & P))
    h = proof.intro("pair")
    _ = proof.apply(conjunction)
    first = proof.select("premise_1")
    second = proof.select("premise_2")
    print("First premise:", first.target().format())
    print("Second premise:", second.target().format())

    # These can be proved in either order, deferred, or selected later.
    second.exact(second.left(h))
    first.exact(first.right(h))
    theorem = proof.finish()
    print(theorem)
    print("Axiom dependencies:", len(theorem.axioms()))


if __name__ == "__main__":
    main()
