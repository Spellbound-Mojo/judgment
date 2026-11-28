"""Validated equality composition over the bank session (P5.2: `equalities`).

Reflexivity, symmetry and transitivity (a mismatched middle `SHAPE`),
substitution through a motive, lifting through an application by
congruence and, with an unchanged argument, one input at a time through a
motive over a fixed variable, abstraction under a λ, and reading an
equation's endpoints; each result proved as a theorem where it is closed.
Equations canonical as `True` need literals, which the test does not
author.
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
from judgment_shell._dag_equalities import (
    Equality, abstract_equality, apply_equalities, read_equality, reflexivity, substitute, symmetric, transitive,
)
from judgment_shell._ws_handles import Expr, dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_equalities() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var nat = d.declare_type("nat")
    var a = d.symbol("a", nat)
    var b = d.symbol("b", nat)
    var c = d.symbol("c", nat)
    var f = d.symbol("f", dag_arrow(nat, dag_arrow(nat, nat)))
    var p = d.symbol("P", dag_arrow(nat, d.prop_type()))
    var ab = read_equality(d.cite(d.axiom("ab", a == b)))
    var bc = read_equality(d.cite(d.axiom("bc", b == c)))
    var pa = d.cite(d.axiom("pa", p(a)))
    assert_equal(ab.left.format(), "a", "read: left")
    assert_equal(ab.right.format(), "b", "read: right")
    var base = d.base()
    # Reflexivity, symmetry, transitivity.
    var aa = reflexivity(d, base, a)
    assert_equal(aa.proof.statement().format(), "a = a", "reflexivity")
    var ba = symmetric(d, ab)
    assert_equal(ba.proof.statement().format(), "b = a", "symmetry")
    assert_equal(symmetric(d, aa).proof.statement().format(), "a = a", "a reflexive one keeps its proof")
    var ac = transitive(d, ab, bc)
    assert_equal(ac.proof.statement().format(), "a = c", "transitivity")
    _ = d.prove_step("a_eq_c", ac.proof)
    assert_equal(transitive(d, aa, ab).proof.statement().format(), "a = b", "a reflexive first")
    var got = -1
    try:
        _ = transitive(d, ab, ab)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "different middle terms")
    # Substitution.
    var x = d.bound_var("x", nat)
    var pb = substitute(d, dag_lambda(x, p(x)), ab, pa)
    assert_equal(pb.statement().format(), "P(b)", "substitution")
    _ = d.prove_step("p_b", pb)
    assert_equal(substitute(d, dag_lambda(x, p(x)), aa, pa).statement().format(), "P(a)", "a reflexive one")
    # Application: both arguments changed (congruence), and one unchanged (one input at a time).
    var budget = Budget(1000)
    var ff = reflexivity(d, base, f)
    var both = apply_equalities(d, base, ff, [ab, bc], budget)
    assert_equal(both.proof.statement().format(), "f(a, b) = f(b, c)", "congruence")
    _ = d.prove_step("f_ab", both.proof)
    var mixed = apply_equalities(d, base, ff, [ab, reflexivity(d, base, c)], budget)
    assert_equal(mixed.proof.statement().format(), "f(a, c) = f(b, c)", "one input at a time")
    _ = d.prove_step("f_ac", mixed.proof)
    # Abstraction: under a fixed y, f(a, y) = f(b, y), closed into the λ-terms' equality.
    var y = d.fix(base, "y", nat)
    var body = apply_equalities(d, y[0], ff, [ab, reflexivity(d, y[0], y[1])], budget)
    var lam = abstract_equality(d, y[0], body)
    assert_equal(lam.proof.statement().format(), "(λy:nat. f(a, y)) = (λy:nat. f(b, y))", "abstraction")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_equalities()
    print("test_dag_equalities: ok")


def main() raises:
    run()
