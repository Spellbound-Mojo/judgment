"""Inspect terms and types, and open a binder through the session."""

from std.testing import assert_equal, assert_true
from judgment_shell import (
    HeadIndex, Session, TermView, TypeView, expr_type, lambda_, let_, let_value, open_binder, type_view, view,
)
from termbank import Budget


def main() raises:
    var s = Session()
    var prop = s.prop_type()
    var p = s.prop("p")
    var context = s.base()
    var x = s.bound_var("x", prop)
    var lam = lambda_(x, x)
    var budget = Budget(10000)
    var index = HeadIndex(s, budget)

    var term = view(s, index, lam, budget)
    assert_equal(term.kind(), TermView.LAMBDA)
    assert_true(term.lambda_()[0].same_as(prop))
    var ty = type_view(s, index, expr_type(s, lam, budget), budget)
    assert_equal(ty.kind(), TypeView.ARROW)
    assert_true(ty.arrow()[0].same_as(prop))

    var opened = open_binder(s, context, lam, "fresh", budget)
    assert_true(s.lambda_at(context, opened[1], opened[2]).same_as(lam))
    var let_expr = let_(s, x, p, x, budget)
    assert_true(let_value(s, let_expr, budget).same_as(p))
    print("term and type views: ok")
