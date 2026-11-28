"""Proof-producing traversal over the bank session (P5.2: `traversal`).

A walker replaces the constant `a` by `b` through an axiom `a = b`,
rebuilds applications by congruence and closes binders by abstraction:
`f(a, a)` walks to `f(b, b)` and `λy. f(a, y)` to `λy. f(b, y)`, each a
checked equality proved as a theorem; a term without `a` walks to itself.
"""
from std.memory import ArcPointer
from std.testing import assert_equal

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import EqualityWalker, walk_equalities
from judgment_shell.errors import LibError
from judgment_shell._dag_equalities import Equality, abstract_equality, apply_equalities, read_equality
from judgment_shell._dag_traversal import DagEqualityWalker, dag_walk_equalities
from judgment_shell._ws_handles import Expr, Frame, Step, dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


# A public-only policy: no Movable conformance. Traversal borrows it on both entry paths.
struct _Replace(EqualityWalker):
    var a: UInt32
    var equation: Step

    def __init__(out self, a: UInt32, equation: Step):
        self.a = a
        self.equation = equation

    def enter(mut self, d: Session, frame: Frame, term: Expr, mut budget: Budget) raises LibError -> Optional[
        Equality
    ]:
        if term.node() == self.a:
            return read_equality(self.equation)
        return None

    def application(mut self, d: Session, frame: Frame, original: Expr, function: Equality,
                    arguments: List[Equality], mut budget: Budget) raises LibError -> Equality:
        return apply_equalities(d, frame, function, arguments, budget)

    def abstraction(mut self, d: Session, frame: Frame, inner: Frame, body: Equality,
                    mut budget: Budget) raises LibError -> Equality:
        return abstract_equality(d, inner, body)


def test_traversal() raises:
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
    var ab = d.cite(d.axiom("ab", a == b))
    var budget = Budget(100000)
    var policy = _Replace(a.node(), ab)
    var fa = walk_equalities(d, d.base(), f(a, a), policy, budget)
    assert_equal(fa.proof.statement().format(), "f(a, a) = f(b, b)", "an application")
    _ = d.prove_step("f_aa", fa.proof)
    var y = d.bound_var("y", nat)
    var lam = dag_walk_equalities(d, d.base(), dag_lambda(y, f(a, y)), policy, budget)
    assert_equal(lam.right.node(), dag_lambda(y, f(b, y)).node(), "a λ, to λy. f(b, y)")
    _ = d.prove_step("lam", lam.proof)
    var same = dag_walk_equalities(d, d.base(), f(c, c), policy, budget)
    assert_equal(same.right.node(), f(c, c).node(), "no occurrence: itself")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_traversal()
    print("test_dag_traversal: ok")


def main() raises:
    run()
