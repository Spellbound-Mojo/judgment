"""Positional rewriting and congruence below arithmetic notation keep each operator's notation: a sum, a power and
a negation are rebuilt as the applications of their functions, never as logical connectives."""
from std.testing import TestSuite, assert_equal

from judgment_shell import Expr, Frame, Session, Step, arrow
from judgment_shell._dag_derived import _rewrite, congruence


def _expect(got: Step, want: Expr, text: String, what: String) raises:
    assert_equal(got.statement().format(), text, what)
    assert_equal(got.statement().node(), want.node(), what)


def _carrier(s: Session) raises -> Tuple[Expr, Expr, Expr, Frame]:
    var S = s.declare_type("S")
    var binary = arrow(S, arrow(S, S))
    _ = s.arithmetic(
        S, zero=s.symbol("zero", S), one=s.symbol("one", S), add=s.symbol("add", binary),
        mul=s.symbol("mul", binary), neg=s.symbol("neg", arrow(S, S)),
    )
    var a = s.symbol("a", S)
    var b = s.symbol("b", S)
    var c = s.symbol("c", S)
    return (a, b, c, s.assume(s.base(), a == b, "h"))


def test_congruence_below_arithmetic() raises:
    var s = Session()
    var abch = _carrier(s)
    var a, b, c, h = abch[0], abch[1], abch[2], s.hypothesis(abch[3])
    _expect(congruence(s, h, a + c, [0]), a + c == b + c, "a + c = b + c", "below a sum")
    _expect(congruence(s, h, -a, [0]), -a == -b, "-a = -b", "below a negation")
    # A power's canonical term is its expanded product: canonical slot 0 is an occurrence of its authored base.
    _expect(congruence(s, h, a**2, [0]), a**2 == b**2, "a**2 = b**2", "below a power")
    _expect(congruence(s, h, -(a + c) * c, [0, 0, 0]), -(a + c) * c == -(b + c) * c, "-(a + c) * c = -(b + c) * c",
            "below a product, a negation and a sum")


def test_rewrite_below_arithmetic() raises:
    var s = Session()
    var abch = _carrier(s)
    var a, b, c, h = abch[0], abch[1], abch[2], abch[3]
    var goal = s.assume(h, a + c == (-a)**2, "g")
    var both = _rewrite(s, s.hypothesis(h, goal), s.hypothesis(goal), [[1, 0], [2, 0, 0]])
    _expect(both, b + c == (-b)**2, "b + c = (-b)**2", "a sum and a negation below a power")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
