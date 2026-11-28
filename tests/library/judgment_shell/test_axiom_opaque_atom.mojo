"""An axiom's closedness reads an opaque atom's checked term: an atom over a local its statement binds is closed, an
atom over a free local is not."""
from std.testing import TestSuite, assert_equal, assert_true

from termbank import Budget
from judgment_shell import Expr, LibErrorKind, Session, arrow, forall, view


def _opaque(s: Session, term: Expr) raises -> Expr:
    # The view's argument of `term`, an application of one argument: an atom over its checked term.
    var budget = Budget(1000)
    var argument = view(s, term, budget).apply()[1][0]
    assert_equal(argument.format(), "…", "a composite view child is an opaque atom")
    return argument


def test_opaque_atom_over_a_bound_local() raises:
    var s = Session()
    var T = s.declare_type("T")
    var f = s.symbol("f", arrow(T, T))
    var g = s.symbol("g", arrow(T, T))
    var P = s.symbol("P", arrow(T, s.prop_type()))
    var x = s.bound_var("x", T)
    var atom = _opaque(s, f(g(x)))
    var fact = s.axiom("over_bound", forall(x, P(atom)))
    assert_equal(fact.statement().node(), forall(x, P(g(x))).node(), "the atom's term is the statement's")


def test_opaque_atom_over_a_free_local() raises:
    var s = Session()
    var T = s.declare_type("T")
    var f = s.symbol("f", arrow(T, T))
    var g = s.symbol("g", arrow(T, T))
    var P = s.symbol("P", arrow(T, s.prop_type()))
    var x = s.bound_var("x", T)
    var y = s.bound_var("y", T)
    var atom = _opaque(s, f(g(x)))
    var refused = False
    try:
        _ = s.axiom("over_free", forall(y, P(atom)))
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "an atom over a local the statement does not bind leaves it open")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
