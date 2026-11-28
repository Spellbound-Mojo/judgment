"""Use partial inverses in nested branches with a shared deferred claim."""

from std.testing import assert_equal
from judgment_shell import Expr, LibError, Proof, Session, arrow, forall, iff, implies


def cancel_on_domain(mut proof: Proof, inverse_name: String, domain_name: String, image: Expr) raises LibError:
    """Prove the forward implication using both explicit domain conditions."""
    var same_image = proof.intro("same_image")
    var inverse = proof.fact(inverse_name)
    var domain = proof.fact(domain_name)
    var in_domain_x = proof.left(domain)
    var in_domain_y = proof.right(domain)

    _ = proof.lhs().rw(inverse, reverse=True, using=[in_domain_x])
    _ = proof.lhs().at(image).rw(same_image)
    _ = proof.lhs().rw(inverse, using=[in_domain_y])
    proof.rfl()


def main() raises:
    var s = Session()
    var proof = s.theorem("partial_inverses")
    var A = proof.type_var("A")
    var B = proof.type_var("B")
    var f = proof.var("f", arrow(A, B))
    var g = proof.var("g", arrow(B, A))
    var h = proof.var("h", arrow(B, A))
    var D = proof.var("D", arrow(A, s.prop_type()))
    var E = proof.var("E", arrow(A, s.prop_type()))
    var t = proof.bound_var("t", A)
    _ = proof.given("inverse_on_D", forall(t, implies(D(t), g(f(t)) == t)))
    _ = proof.given("inverse_on_E", forall(t, implies(E(t), h(f(t)) == t)))
    var x = proof.var("x", A)
    var y = proof.var("y", A)
    var equivalent = iff(f(x) == f(y), x == y)
    proof.goal(implies(D(x) & D(y), equivalent) & implies(E(x) & E(y), equivalent))

    # Both backward directions will use this claim. It remains an obligation.
    var reverse = proof.have("same_inputs_same_image", implies(x == y, f(x) == f(y)))
    reverse.sorry()

    _ = proof.split()
    var on_d = proof.select("left")
    var on_e = proof.select("right")
    _ = on_d.intro("in_D")
    _ = on_e.intro("in_E")
    _ = on_d.split()
    _ = on_e.split()
    assert_equal(len(proof.obligations()), 5)
    for goal in proof.obligations():
        print(goal.path(), goal.status(), ":", goal.target().format())

    # Complete the right domain first; the left paths remain unchanged.
    var forward = proof.select(["right", "forward"])
    cancel_on_domain(forward, "inverse_on_E", "in_E", f(x))
    var backward = proof.select(["right", "backward"])
    backward.exact(backward.fact("same_inputs_same_image"))

    forward = proof.select(["left", "forward"])
    var selected = forward.current_goal()
    assert_equal(selected.target().same_as(implies(f(x) == f(y), x == y)), True)
    cancel_on_domain(forward, "inverse_on_D", "in_D", f(x))
    backward = proof.select(["left", "backward"])
    backward.exact(backward.fact("same_inputs_same_image"))

    var remaining = proof.obligations()
    assert_equal(len(remaining), 1)
    assert_equal(remaining[0].status(), "deferred")
    print("Remaining:", remaining[0].name(), "[", remaining[0].status(), "]")
    var recovered = proof.select("same_inputs_same_image")
    assert_equal(recovered.current_goal().status(), "deferred")
    recovered.resume()
    var equal_inputs = recovered.intro("equal_inputs")
    _ = recovered.lhs().at(x).rw(equal_inputs)
    recovered.rfl()

    var theorem = proof.finish()
    assert_equal(len(theorem.axioms()), 0)
    assert_equal(len(theorem.admissions()), 0)
    print(theorem)
