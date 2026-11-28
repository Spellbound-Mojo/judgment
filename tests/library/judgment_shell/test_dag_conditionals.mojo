"""Choice-defined conditionals over the bank session (P5.2: `conditionals`).

A conditional defined by `conditional_body` from a generic choice
operator has both branch laws at a type, proved as theorems; the body is
the expected λ-term; an exhausted allowance is a library limit.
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
from judgment_shell._dag_conditionals import conditional_body, conditional_branch
from judgment_shell._ws_handles import dag_arrow, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_conditionals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var a = d.type_var("a")
    var pa = dag_arrow(a, d.prop_type())
    _ = d.symbol("eps", dag_arrow(pa, a))
    var q = d.bound_var("Q", pa)
    var v = d.bound_var("v", a)
    var eps = d.import_symbol("eps", [a])
    var choice = d.axiom("choice", forall(q, forall(v, implies(q(v), q(eps(q))))))
    var body = conditional_body(d, eps, a)
    var bp = d.bound_var("bP", d.prop_type())
    var bx = d.bound_var("bx", a)
    var by = d.bound_var("by", a)
    var bz = d.bound_var("bz", a)
    var expected = dag_lambda(bp, dag_lambda(bx, dag_lambda(by, eps(dag_lambda(
        bz, implies(bp, bz == bx) & implies(~bp, bz == by))))))
    assert_equal(body.node(), expected.node(), "the body")
    _ = d.define("ite", body)
    var N = d.declare_type("N")
    var ite = d.import_symbol("ite", [N])
    var cp = d.bound_var("cP", d.prop_type())
    var cx = d.bound_var("cx", N)
    var cy = d.bound_var("cy", N)
    var then_law = forall(cp, forall(cx, forall(cy, implies(cp, ite(cp, cx, cy) == cx))))
    var else_law = forall(cp, forall(cx, forall(cy, implies(~cp, ite(cp, cx, cy) == cy))))
    var zero = Budget(0)
    var got = -1
    try:
        _ = conditional_branch(d, d.base(), ite, choice, N, True, zero)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "bounded")
    var budget = Budget(1000)
    var pos = conditional_branch(d, d.base(), ite, choice, N, True, budget)
    assert_equal(pos.statement().node(), then_law.node(), "the first branch")
    _ = d.prove_step("ite_then", pos)
    var neg = conditional_branch(d, d.base(), ite, choice, N, False, budget)
    assert_equal(neg.statement().node(), else_law.node(), "the second branch")
    _ = d.prove_step("ite_else", neg)
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_conditionals()
    print("test_dag_conditionals: ok")


def main() raises:
    run()
