"""A rewrite below arithmetic notation is carried up through each operator's application."""

from judgment_shell import Session, arrow
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_arithmetic_rewrite")
    var s = Session()
    var S = s.declare_type("S")
    var binary = arrow(S, arrow(S, S))
    _ = s.arithmetic(
        S, zero=s.symbol("zero", S), one=s.symbol("one", S),
        add=s.symbol("add", binary), mul=s.symbol("mul", binary),
    )

    var comm = s.axiom("mul_comm")
    var xy = comm.vars("x y", S)
    var mul_comm = comm.finish(xy[0] * xy[1] == xy[1] * xy[0])

    var proof = s.theorem("swap_inside_sum")
    var abc = proof.vars("a b c", S)
    var a, b, d = abc[0], abc[1], abc[2]
    proof.goal(d * a + d * b == a * d + b * d)
    # Each occurrence sits below `+`; the rewritten sum is rebuilt as arithmetic notation.
    _ = proof.lhs().at(d * a).rw(mul_comm)
    _ = proof.lhs().at(d * b).rw(mul_comm)
    c.check(proof.lhs().expression().same_as(a * d + b * d), "a rewrite below + keeps the sum's notation")
    proof.rfl()
    var theorem = proof.finish()
    c.check(
        String(theorem) == "[assuming 1 axiom] ⊢ ∀a:S. ∀b:S. ∀c:S. c * a + c * b = a * c + b * c\n  axioms: mul_comm",
        "the rewritten statement is checked and depends only on mul_comm",
    )

    var square = s.theorem("swap_inside_square")
    var ab = square.vars("a b", S)
    a, b = ab[0], ab[1]
    square.goal((a * b)**2 == (b * a)**2)
    _ = square.lhs().at(a * b).rw(mul_comm)
    square.rfl()
    c.check(len(square.finish().axioms()) == 1, "a rewrite below a power is carried up through its application")
    c.finish()
