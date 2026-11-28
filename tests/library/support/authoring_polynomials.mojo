"""Explicit teaching axioms for formal polynomials over an exact rational base."""

from judgment_shell import Arithmetic, ArithmeticLaws, Expr, Fact, Session, TypeExpr, arrow
from library.support.authoring_numbers import numeric_setup


@fieldwise_init
struct PolynomialSetup(Copyable):
    """The polynomial carrier, exact base, and checked registration inputs."""

    var kind: TypeExpr
    var numbers: Arithmetic
    var base: Arithmetic
    var coeff: Expr
    var indet: Expr
    var laws: ArithmeticLaws


def polynomial_setup(mut s: Session) raises -> PolynomialSetup:
    """Declare the mathematical assumptions explicitly, without hiding axioms."""
    var q = numeric_setup(s, "Q", True)
    var base = q.numbers.rationals("rationals", q.lt, q.le, q.inv.value(), q.laws)
    var P = s.declare_type("Polynomial")
    var zero = s.symbol("P.zero", P)
    var one = s.symbol("P.one", P)
    var binary = arrow(P, arrow(P, P))
    var add = s.symbol("P.add", binary)
    var mul = s.symbol("P.mul", binary)
    var neg = s.symbol("P.neg", arrow(P, P))
    var coeff = s.symbol("P.coeff", arrow(q.kind, P))
    var indet = s.symbol("P.indet", arrow(q.kind, P))
    var numbers = s.arithmetic(P, zero, one, add, mul, neg)
    var names: List[String] = ["add_assoc", "add_comm", "add_zero", "mul_assoc", "mul_comm", "mul_one", "add_inverse", "left_distrib", "coeff_zero", "coeff_one", "coeff_add", "coeff_mul"]
    var arities: List[Int] = [3, 2, 1, 3, 2, 1, 1, 3, 0, 0, 2, 2]
    var entries = List[Tuple[String, Fact]]()
    for i in range(len(names)):
        var law = s.axiom("P." + names[i])
        var x = zero
        var y = zero
        var z = zero
        var carrier = P if i < 8 else q.kind
        if arities[i] > 0:
            x = law.var("x", carrier)
        if arities[i] > 1:
            y = law.var("y", carrier)
        if arities[i] > 2:
            z = law.var("z", carrier)
        var statement: Expr
        if i == 0:
            statement = (x + y) + z == x + (y + z)
        elif i == 1:
            statement = x + y == y + x
        elif i == 2:
            statement = zero + x == x
        elif i == 3:
            statement = (x * y) * z == x * (y * z)
        elif i == 4:
            statement = x * y == y * x
        elif i == 5:
            statement = one * x == x
        elif i == 6:
            statement = x + (-x) == zero
        elif i == 7:
            statement = x * (y + z) == x * y + x * z
        elif i == 8:
            statement = coeff(base.number(0)) == zero
        elif i == 9:
            statement = coeff(base.number(1)) == one
        elif i == 10:
            statement = coeff(x + y) == coeff(x) + coeff(y)
        else:
            statement = coeff(x * y) == coeff(x) * coeff(y)
        entries.append((names[i], law.finish(statement)))
    return PolynomialSetup(P, numbers, base, coeff, indet, ArithmeticLaws(entries^))
