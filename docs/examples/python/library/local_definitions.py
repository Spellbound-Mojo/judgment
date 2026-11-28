"""Name an expression inside a proof, then fold and unfold it explicitly."""

from judgment import Session, arrow


def main():
    s = Session()
    A = s.declare_type("A")
    f = s.symbol("f", arrow(A, A))
    proof = s.theorem("named_expression")
    x = proof.var("x", A)
    proof.goal(f(f(x)) == f(f(x)))

    t = proof.define("t", f(x))
    _ = proof.lhs().at(f(x)).fold(t)
    print(proof.target().format())
    _ = proof.lhs().at(t).unfold(t)
    proof.rfl()
    print(proof.finish())


if __name__ == "__main__":
    main()
