"""Name an expression inside a proof, then fold and unfold it explicitly."""

from judgment import Session, arrow


def main() raises:
    var s = Session()
    var A = s.declare_type("A")
    var f = s.symbol("f", arrow(A, A))
    var proof = s.theorem("named_expression")
    var x = proof.var("x", A)
    proof.goal(f(f(x)) == f(f(x)))

    var t = proof.define("t", f(x))
    _ = proof.lhs().at(f(x)).fold(t)
    print(proof.target().format())
    _ = proof.lhs().at(t).unfold(t)
    proof.rfl()
    print(proof.finish())
