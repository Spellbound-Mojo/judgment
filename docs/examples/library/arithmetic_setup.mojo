"""Explicit assumptions and checked helper lemmas for the algebra example."""

from judgment import Arithmetic, Fact, Session, TypeExpr, arrow
from algebra_lemmas import right_distributivity, square_lemmas


@fieldwise_init
struct Algebra(Copyable):
    """Notation and proved steps over an abstract arithmetic carrier."""

    var kind: TypeExpr
    var numbers: Arithmetic
    var expand: Fact
    var collect: Fact


def arithmetic_setup(
    mut s: Session, carrier_name: String = "S", prefix: String = "",
) raises -> Algebra:
    """Bind notation and derive helpers from four named semiring assumptions.

    This example assumes only the laws it uses. It does not construct the real
    numbers or claim that binding arithmetic notation proves any algebraic law.
    A distinct carrier_name and fact prefix let independent setups coexist.
    """
    var names = prefix
    if names.byte_length() != 0:
        names += "."
    var S = s.declare_type(carrier_name)
    var zero = s.symbol(carrier_name + ".zero", S)
    var one = s.symbol(carrier_name + ".one", S)
    var binary = arrow(S, arrow(S, S))
    var add = s.symbol(carrier_name + ".add", binary)
    var mul = s.symbol(carrier_name + ".mul", binary)
    var numbers = s.arithmetic(S, zero=zero, one=one, add=add, mul=mul)

    var law = s.axiom(names + "add_assoc")
    var abc = law.vars("a b c", S)
    var a, b, c = abc[0], abc[1], abc[2]
    var add_assoc = law.finish((a + b) + c == a + (b + c))

    var comm = s.axiom(names + "mul_comm")
    var ab = comm.vars("a b", S)
    var mul_comm = comm.finish(ab[0] * ab[1] == ab[1] * ab[0])

    var unit = s.axiom(names + "mul_one")
    var x = unit.var("x", S)
    var mul_one = unit.finish(one * x == x)

    var distrib = s.axiom(names + "left_distrib")
    abc = distrib.vars("a b c", S)
    a, b, c = abc[0], abc[1], abc[2]
    var left_distrib = distrib.finish(a * (b + c) == a * b + a * c)

    var right_distrib = right_distributivity(
        s, S, mul_comm, left_distrib, name=names + "right_distrib",
    )
    var lemmas = square_lemmas(
        s, S, one,
        add_assoc=add_assoc, mul_one=mul_one,
        left_distrib=left_distrib, right_distrib=right_distrib,
        prefix=prefix,
    )

    var collect = s.theorem(names + "collect_cross_terms")
    ab = collect.vars("a b", S)
    a, b = ab[0], ab[1]
    collect.goal(a**2 + a * b + b * a + b**2 == a**2 + 2 * a * b + b**2)
    var commute = collect.use(mul_comm, terms=[a, b])
    _ = collect.apply(lemmas.collect_of_commute, using=[commute])
    return Algebra(S, numbers, lemmas.expand, collect.finish())
