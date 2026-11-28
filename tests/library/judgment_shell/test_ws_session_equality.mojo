"""The equational natural-deduction steps of a session over a bank snapshot.

`eq_refl` under a frame prints its expected fact. Symmetry, transitivity, congruence, substitution and ξ are checked
by their statements, accepted and refused cases, and a theorem proved from them.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_handles import Step, dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_reflexivity() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    var dnat = d.declare_type("nat")
    var dzero = d.symbol("zero", dnat)
    var a = d.assume(d.base(), dp, "h")
    var dr = d.eq_refl(a, dzero)
    assert_equal(dr.format(), "[local] ⊢ zero = zero", "reflexivity under an assumption")
    assert_equal(d.imp_intro(a, dr).format(), "⊢ p → zero = zero", "discharged")
    _ = bank.committed()


def test_steps() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var nat = d.declare_type("nat")
    var a = d.symbol("a", nat)
    var b = d.symbol("b", nat)
    var f = d.symbol("f", dag_arrow(nat, nat))
    var ab = d.cite(d.axiom("ab", a == b))
    var base = d.base()
    # Symmetry and transitivity over a sequent premise (read as its closure).
    var ba = d.eq_sym(ab)
    assert_equal(ba.statement().format(), "b = a", "symmetry")
    assert_equal(d.eq_trans(ab, ba).statement().format(), "a = a", "transitivity")
    # Congruence: f a = f b; with no argument, the function's equation itself.
    var fab = d.congruence(d.eq_refl(base, f), [ab])
    assert_equal(fab.statement().format(), (f(a) == f(b)).format(), "congruence")
    assert_equal(d.congruence(d.eq_refl(base, f), List[Step]()).statement().format(), "f = f", "no argument")
    # β: (λx. x) applied on both sides is a = b.
    var x = d.bound_var("x", nat)
    var ident = dag_lambda(x, x)
    assert_equal(d.congruence(d.eq_refl(base, ident), [ab]).statement().node(), ab.statement().node(),
                 "the applications β-reduced")
    # Substitution: P := λy. f y = f a; from a = b and P a (f a = f a), P b (f b = f a).
    var y = d.bound_var("y", nat)
    var pred = dag_lambda(y, f(y) == f(a))
    var moved = d.eq_subst(pred, ab, d.eq_refl(base, f(a)))
    assert_equal(moved.statement().node(), (f(b) == f(a)).node(), "P b")
    # A lambda motive's instance is authored as the substituted body, an equation that eq_sym reads.
    assert_equal(moved.statement().format(), (f(b) == f(a)).format(), "authored as φ[b/x]")
    assert_equal(d.eq_sym(moved).statement().node(), (f(a) == f(b)).node(), "eq_sym of a substitution")
    # ξ: (λn. f n) = (λn. f n) from f n = f n under n's fix frame; then a theorem.
    var fx = d.fix(base, "n", nat)
    var under = d.congruence(d.eq_refl(fx[0], f), [d.eq_refl(fx[0], fx[1])])
    var xi = d.eq_abstract(fx[0], under)
    assert_equal(xi.statement().node(), (dag_lambda(x, f(x)) == dag_lambda(x, f(x))).node(), "ξ")
    var thm = d.prove_step("xi", xi)
    _ = thm.declaration()
    _ = bank.committed()


def _refusal(d: Session, which: Int) -> Int:
    try:
        var nat = d.declare_type(String("t", which))
        var a = d.symbol(String("a", which), nat)
        var b = d.symbol(String("b", which), nat)
        var p = d.symbol(String("p", which), d.prop_type())
        var ab = d.cite(d.axiom(String("ab", which), a == b))
        if which == 0:
            _ = d.eq_sym(d.hypothesis(d.assume(d.base(), p)))  # not an equation
        elif which == 1:
            _ = d.eq_trans(ab, ab)  # the middle terms differ
        elif which == 2:
            _ = d.congruence(d.eq_refl(d.base(), p), [ab])  # p is not a function
        elif which == 3:
            var y = d.bound_var(String("y", which), nat)
            _ = d.eq_subst(dag_lambda(y, y == a), ab, d.eq_refl(d.base(), b))  # not P a
        else:
            _ = d.eq_abstract(d.assume(d.base(), p), ab)  # not a fix frame
    except e:
        return Int(e.kind.code)
    return -1


def test_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var shape = Int(LibErrorKind.SHAPE.code)
    var kernel = Int(LibErrorKind.KERNEL.code)
    var want: List[Int] = [shape, kernel, kernel, kernel, shape]
    for which in range(len(want)):
        assert_equal(_refusal(d, which), want[which], String("refusal ", which))
    var p = d.symbol("after", d.prop_type())
    _ = d.eq_refl(d.base(), p)
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_reflexivity()
    test_steps()
    test_refusals()
    print("test_ws_session_equality: ok")


def main() raises:
    run()
