"""Proposition and term builders over the bank session (`Props`, `Terms`).

Each connective and quantifier, both folds (empty, singleton, three parts)
and the term builders print their expected text and the folds charge their
expected work; a fold of a non-proposition is `SHAPE` and an exhausted fold
allowance `LIMIT`. Literal values
and their refusal cases are covered by `test_dag_builder_literals`.
"""
from std.memory import ArcPointer
from std.testing import assert_equal

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_builders import Props, Terms
from judgment_shell._ws_handles import Expr, dag_arrow
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_builders() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var r = d.symbol("r", d.prop_type())
    var props = Props(d)
    # The connectives.
    assert_equal(props.not_(p).format(), "¬p", "¬")
    assert_equal(props.and_(p, q).format(), "p ∧ q", "∧")
    assert_equal(props.or_(p, q).format(), "p ∨ q", "∨")
    assert_equal(props.imp(p, q).format(), "p → q", "→")
    assert_equal(props.iff(p, q).format(), "p ↔ q", "↔")
    assert_equal(props.eq(p, q).format(), "p = q", "=")
    assert_equal(props.true_().format(), "True", "True")
    assert_equal(props.false_().format(), "False", "False")
    var x = d.bound_var("x", d.prop_type())
    assert_equal(props.forall_(x, x | p).format(), "∀x:Prop. x ∨ p", "∀")
    assert_equal(props.exists_(x, x & p).format(), "∃x:Prop. x ∧ p", "∃")
    # Folds: right-nested, a singleton its part, none True/False.
    var budget = Budget(1000)
    assert_equal(props.all_([p, q, r], budget).format(), "p ∧ (q ∧ r)", "∧ fold")
    assert_equal(props.any_([p, q, r], budget).format(), "p ∨ (q ∨ r)", "∨ fold")
    assert_equal(props.all_([p], budget).format(), "p", "singleton")
    assert_equal(props.all_(List[Expr](), budget).format(), "True", "empty ∧")
    assert_equal(props.any_(List[Expr](), budget).format(), "False", "empty ∨")
    assert_equal(1000 - budget.remaining, 4 + 4 + 2 + 1 + 1, "the folds' charge")
    # Refusals: a non-proposition in a fold; an exhausted allowance.
    var nat = d.declare_type("nat")
    var zero = d.symbol("zero", nat)
    var mixed: List[Expr] = [p, zero]
    var three: List[Expr] = [p, q, r]
    var got = -1
    try:
        _ = props.all_(mixed, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "a non-proposition")
    var little = Budget(2)
    got = -1
    try:
        _ = props.all_(three, little)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "an exhausted fold")
    # Terms.
    var terms = Terms(d)
    var a = terms.tvar("a")
    _ = d.symbol("idf", dag_arrow(a, a))
    var idn = terms.const("idf", [nat])
    assert_equal(terms.app(idn, [zero]).format(), "idf(zero)", "an application")
    assert_equal(terms.app(idn, List[Expr]()).format(), idn.format(), "no arguments")
    var y = d.bound_var("y", nat)
    assert_equal(terms.lam(y, terms.app(idn, [y])).format(), "λy:nat. idf(y)", "λ")
    got = -1
    try:
        _ = terms.integer("int", 3)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.NO_MATCH.code), "an undeclared literal kind")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_builders()
    print("test_dag_builders: ok")


def main() raises:
    run()
