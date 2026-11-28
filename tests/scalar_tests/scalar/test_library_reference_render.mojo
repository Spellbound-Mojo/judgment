"""Reference-page binders preserve local identity and guard ordering without a full library build."""
from std.testing import assert_equal
from judgment_shell import Expr, Guard, Session
from scalar_tests.support.library_reference import closed, guard_meaning
from termbank import Budget


def main() raises:
    var d = Session(work=10_000_000)
    var budget = Budget(10_000_000)
    var first = d.fix(d.base(), "left", d.prop_type())
    var second = d.fix(first[0], "right", d.prop_type())
    var frame = second[0]
    var variables: List[Expr] = [first[1], second[1]]
    assert_equal(closed(d, frame, second[1], variables, budget), "(λx0:Prop. (λx1:Prop. x1))")
    assert_equal(closed(d, frame, first[1] & second[1], variables, budget),
                 "(λx0:Prop. (λx1:Prop. (x0 ∧ x1)))")
    assert_equal(closed(d, frame, d.true_(), variables, budget), "(λx0:Prop. (λx1:Prop. True))")
    for disjunction in range(2):
        var reversed: List[Guard] = [Guard.atom(second[1]), Guard.atom(first[1])]
        var guard = Guard.any_(d, reversed^, budget) if disjunction else Guard.all_(d, reversed^, budget)
        var term = guard_meaning(d, frame, guard, variables, budget)
        var expected = "(λx0:Prop. (λx1:Prop. (x0 ∨ x1)))" if disjunction else "(λx0:Prop. (λx1:Prop. (x0 ∧ x1)))"
        assert_equal(closed(d, frame, term, variables, budget), expected)
    var empty_all = Guard.all_(d, [], budget)
    var empty_any = Guard.any_(d, [], budget)
    assert_equal(closed(d, d.base(), guard_meaning(d, d.base(), empty_all, [], budget), [], budget), "True")
    assert_equal(closed(d, d.base(), guard_meaning(d, d.base(), empty_any, [], budget), [], budget), "False")
    print("test_library_reference_render: ok")
