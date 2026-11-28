"""Rewrite beneath a quantifier through an explicit fresh-variable scope."""

from judgment import Session, forall


def main() raises:
    var s = Session()
    var A = s.declare_type("A")
    var proof = s.theorem("replace_under_forall")
    var values = proof.vars("a b", A)
    var a, b = values[0], values[1]
    var equality = proof.given("equality", a == b)
    var x = proof.bound_var("x", A)
    proof.goal(forall(x, x == a) == forall(x, x == b))

    var opened = proof.lhs().under("z")
    _ = opened.body().at(a).rw(equality)
    _ = opened.finish()
    proof.rfl()
    print(proof.finish())
