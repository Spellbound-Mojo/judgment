"""Use a theorem backward, proving its premises as independent subgoals."""

from judgment import Session, implies


def main() raises:
    var s = Session()
    var join = s.theorem("join")
    var Left = join.prop("Left")
    var Right = join.prop("Right")
    var left = join.given("left", Left)
    var right = join.given("right", Right)
    join.goal(Left & Right)
    join.exact(join.conjoin(left, right))
    var conjunction = join.finish()

    var P = s.prop("P")
    var Q = s.prop("Q")
    var proof = s.theorem("swap_by_apply", implies(P & Q, Q & P))
    var h = proof.intro("pair")
    _ = proof.apply(conjunction)
    var first = proof.select("premise_1")
    var second = proof.select("premise_2")
    print("First premise:", first.target().format())
    print("Second premise:", second.target().format())

    # These can be proved in either order, deferred, or selected later.
    second.exact(second.left(h))
    first.exact(first.right(h))
    var theorem = proof.finish()
    print(theorem)
    print("Axiom dependencies:", len(theorem.axioms()))
