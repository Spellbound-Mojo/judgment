"""Look up declaration heads and refresh after extending the session."""

from std.testing import assert_true
from judgment_shell import HeadIndex, Session, TermView, TypeView, type_view, view
from termbank import Budget


def main() raises:
    var s = Session()
    var budget = Budget(10000)
    var index = HeadIndex(s, budget)
    var tv = view(s, index, s.true_(), budget)
    assert_true(tv.kind() == TermView.CONSTANT)

    var scalar_ty = s.declare_type("Scalar")
    var before = budget.remaining
    var index2 = HeadIndex(s, budget)
    var tyv = type_view(s, index2, scalar_ty, budget)
    assert_true(tyv.kind() == TypeView.CONSTRUCTOR)
    assert_true(budget.remaining < before)
    print("head lookup and refresh: ok")
