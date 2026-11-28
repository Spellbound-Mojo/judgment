"""Prove a generic theorem once, then use it for a targeted rewrite."""

from std.testing import assert_true
from judgment import Session, arrow


def main() raises:
    var s = Session()
    var point = s.declare_type("Point")
    var map_ = s.symbol("map", arrow(point, point))

    var source = s.theorem("congruence")
    var A = source.type_var("A")
    var a = source.var("a", A)
    var b = source.var("b", A)
    var f = source.var("f", arrow(A, A))
    var h = source.given("h", a == b)
    source.goal(f(a) == f(b))
    _ = source.lhs().at(a).rw(h)
    source.rfl()
    _ = source.finish()

    var proof = s.theorem("map_twice")
    var x = proof.var("x", point)
    var y = proof.var("y", point)
    var equal = proof.given("equal", x == y)
    proof.goal(map_(map_(x)) == map_(map_(y)))

    _ = proof.lhs().at(map_(x)).rw(s.fact("congruence"), using=[equal])
    proof.rfl()
    var theorem = proof.finish()
    assert_true(theorem.statement().format() == "∀x:Point. ∀y:Point. x = y → map(map(x)) = map(map(y))")
    print(theorem)
