"""Build propositions and terms through session-bound helpers."""

from std.testing import assert_true
from judgment_shell import Props, Session, Terms
from termbank import Budget


def main() raises:
    var s = Session()
    var prop = s.prop_type()
    var p = s.bound_var("p", prop)
    var a = s.prop("a")

    var terms = Terms(s)
    var identity = terms.lam(p, p)
    assert_true(terms.app(identity, [a]).same_as(a))

    var props = Props(s)
    var implication = props.imp(p, p)
    var statement = props.forall_(p, implication)
    var budget = Budget(100)
    var conjunction = props.all_([statement, props.true_()], budget)
    assert_true(conjunction.same_as(props.and_(statement, props.true_())))
    assert_true(props.any_([], budget).same_as(props.false_()))
    assert_true(budget.remaining < 100)
    print("proposition and term builders: ok")
