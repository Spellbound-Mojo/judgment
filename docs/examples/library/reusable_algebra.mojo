"""Reuse the same square proofs with and without global commutativity."""

from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind, Session, arrow
from algebra_lemmas import square_lemmas
from arithmetic_setup import arithmetic_setup


def main() raises:
    var s = Session()
    var C = arithmetic_setup(s, carrier_name="C", prefix="C")
    var commutative = s.theorem("C.sum_squared")
    var ab = commutative.vars("a b", C.kind)
    var a, b = ab[0], ab[1]
    commutative.goal((a + b)**2 == a**2 + 2 * a * b + b**2)
    _ = commutative.lhs().change((a + b) * (a + b)).rw(C.expand).rw(C.collect)
    commutative.rfl()
    var result = commutative.finish()
    assert_equal(len(result.axioms()), 4)
    assert_equal(len(result.admissions()), 0)
    print(result)

    # M has distinct operations and four explicit laws. Multiplication need not
    # commute. This is an abstract example, not a construction of matrices.
    var M = s.declare_type("M")
    var zero = s.symbol("M.zero", M)
    var one = s.symbol("M.one", M)
    var binary = arrow(M, arrow(M, M))
    var add = s.symbol("M.add", binary)
    var mul = s.symbol("M.mul", binary)
    _ = s.arithmetic(M, zero=zero, one=one, add=add, mul=mul)

    var assoc = s.axiom("M.add_assoc")
    var abc = assoc.vars("a b c", M)
    a, b = abc[0], abc[1]
    var c = abc[2]
    var add_assoc = assoc.finish((a + b) + c == a + (b + c))

    var unit = s.axiom("M.mul_one")
    var x = unit.var("x", M)
    var mul_one = unit.finish(one * x == x)

    var left = s.axiom("M.left_distrib")
    abc = left.vars("a b c", M)
    a, b, c = abc[0], abc[1], abc[2]
    var left_distrib = left.finish(a * (b + c) == a * b + a * c)

    var right = s.axiom("M.right_distrib")
    abc = right.vars("a b c", M)
    a, b, c = abc[0], abc[1], abc[2]
    var right_distrib = right.finish((a + b) * c == a * c + b * c)

    # The same module also accepts proved laws: C's setup derives its
    # right-distributivity law before calling this function.
    var squares = square_lemmas(
        s, M, one,
        add_assoc=add_assoc, mul_one=mul_one,
        left_distrib=left_distrib, right_distrib=right_distrib,
        prefix="M",
    )

    var expansion = s.theorem("M.expand_square")
    ab = expansion.vars("a b", M)
    a, b = ab[0], ab[1]
    expansion.goal((a + b)**2 == a**2 + a * b + b * a + b**2)
    _ = expansion.lhs().change((a + b) * (a + b)).rw(squares.expand)
    expansion.rfl()
    var expanded = expansion.finish()
    assert_equal(len(expanded.axioms()), 3)
    assert_equal(len(expanded.admissions()), 0)
    print(expanded)

    var conditional = s.theorem("M.sum_squared_of_commute")
    ab = conditional.vars("a b", M)
    a, b = ab[0], ab[1]
    var commute = conditional.given("commute", a * b == b * a)
    conditional.goal((a + b)**2 == a**2 + 2 * a * b + b**2)
    _ = conditional.lhs().rw(expanded).rw(squares.collect_of_commute, using=[commute])
    conditional.rfl()
    result = conditional.finish()
    assert_equal(len(result.axioms()), 4)
    assert_equal(len(result.admissions()), 0)
    for name in result.axioms():
        assert_true(name.startswith("M."))
    print(result)

    # Namespaces and types isolate the two independent setups.
    assert_true(not M.same_as(C.kind))
    assert_equal(len(s.find("C.", limit=100)), 10)
    assert_equal(len(s.find("M.", limit=100)), 9)
    var consumer = s.theorem("M.commutation_is_still_required")
    ab = consumer.vars("a b", M)
    a, b = ab[0], ab[1]
    consumer.goal(a * b == b * a)
    var original = consumer.target()
    var refused = False
    try:
        _ = consumer.apply(s.fact("C.mul_comm"))
    except error:
        refused = error.kind == LibErrorKind.NO_MATCH
    assert_true(refused)
    assert_true(consumer.target().same_as(original))
    assert_equal(len(consumer.obligations()), 1)
    print("Cross-carrier law refused; commutation goal remains open")
