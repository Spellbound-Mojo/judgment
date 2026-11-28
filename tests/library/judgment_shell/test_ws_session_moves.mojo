"""Lifting, conversion, export, use and transport in a session over a bank snapshot (P5.2 preparation, W3).

`discharge` (the checker's natural-deduction export) must state what →-introduction and ∀-introduction state when
applied one frame at a time, skipping the frames the step does not use; frames that are not the step's chain are
refused. `convert` unfolds a core definition (¬); `lift` keeps the statement. `use` instantiates a fact's universals
under a frame as citing and ∀-elimination do; `transport` moves a step to the base, mapping a variable and discharging
an assumption. Every accepted row is decided and
checked, and the results prove theorems.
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
from judgment_shell._ws_handles import Expr, Frame, Step, dag_arrow, forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_discharge() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var nat = d.declare_type("nat")
    var p = d.symbol("p", d.prop_type())
    # fix n; assume n = n; assume p (unused); the hypothesis n = n under all three.
    var fx = d.fix(d.base(), "n", nat)
    var a = d.assume(fx[0], fx[1] == fx[1], "h")
    var b = d.assume(a, p, "unused")
    var h = d.hypothesis(a, b)
    var whole = d.discharge(h, [b, a, fx[0]])
    var by_hand = d.forall_intro(fx[0], d.imp_intro(a, d.hypothesis(a)))
    assert_equal(whole.format(), by_hand.format(), "export states what →I and ∀I state, the unused frame skipped")
    assert_equal(whole.statement().format(), "∀n:nat. n = n → n = n", "the statement")
    # Out of the two assumption frames only: the implication under n's frame.
    var partial = d.discharge(h, [b, a])
    assert_equal(partial.statement().format(), "n = n → n = n", "partial export")
    _ = d.prove_step("exported", whole)
    # Not the step's chain: a frame skipped, or out of order.
    var shape = Int(LibErrorKind.SHAPE.code)
    for which in range(2):
        var got = -1
        try:
            if which == 0:
                _ = d.discharge(h, [a, fx[0]])
            else:
                _ = d.discharge(h, [a, b, fx[0]])
        except e:
            got = Int(e.kind.code)
        assert_equal(got, shape, String("frames that are not the chain, case ", which))
    _ = bank.committed()


def test_convert_and_lift() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var not_p = ~p
    var a = d.assume(d.base(), not_p, "h")
    var unfolded = d.convert(d.hypothesis(a), implies(p, d.false_()), [not_p])
    assert_equal(unfolded.statement().format(), "p → False", "¬ unfolded")
    var back = d.convert(unfolded, not_p, [not_p])
    assert_equal(back.statement().format(), "¬p", "and folded back")
    var thm = d.prove_step("not_unfolds", d.imp_intro(a, unfolded))
    _ = thm.declaration()
    var lifted = d.lift(d.truth(d.base()))
    assert_equal(lifted.statement().format(), "True", "lift keeps the statement")
    # A term that does not convert, and an unfolding entry that is not a defined constant.
    var refused = -1
    try:
        _ = d.convert(d.hypothesis(a), p, [not_p])
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.KERNEL.code), "¬p does not convert to p")
    _ = bank.committed()


def test_use_and_transport() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var nat = d.declare_type("nat")
    var zero = d.symbol("zero", nat)
    var f = d.symbol("f", dag_arrow(nat, nat))
    var p = d.symbol("p", d.prop_type())
    var x = d.bound_var("x", nat)
    var ax = d.axiom("fix_f", forall(x, f(x) == x))
    # use: at the base and under an assumption, the same instance as citing then ∀-elimination.
    var at_base = d.use(d.base(), ax, [zero])
    assert_equal(at_base.statement().format(), d.forall_elim(d.cite(ax), zero).statement().format(), "use at zero")
    var a = d.assume(d.base(), p, "h")
    var under = d.use(a, ax, [zero])
    assert_equal(under.statement().format(), "f(zero) = zero", "use under an assumption")
    _ = d.prove_step("used", d.imp_intro(a, under))
    assert_equal(d.use(d.base(), ax).statement().format(), "∀x:nat. f(x) = x", "no instance: the fact")
    var shape = -1
    try:
        _ = d.use(d.base(), ax, [zero, zero])
    except e:
        shape = Int(e.kind.code)
    assert_equal(shape, Int(LibErrorKind.SHAPE.code), "more instances than universals")
    # transport: n = n under fix n and its assumption, moved to the base with n ↦ zero, the assumption discharged by
    # zero = zero there.
    var fx = d.fix(d.base(), "n", nat)
    var an = d.assume(fx[0], fx[1] == fx[1], "hn")
    var moved = d.transport(d.hypothesis(an), d.base(), [(fx[0], zero)], [(an, d.eq_refl(d.base(), zero))])
    assert_equal(moved.statement().format(), "zero = zero", "transported")
    _ = d.prove_step("moved", moved)
    # An assumption used and not mapped.
    var refused = -1
    try:
        _ = d.transport(d.hypothesis(an), d.base(), [(fx[0], zero)], List[Tuple[Frame, Step]]())
    except e:
        refused = Int(e.kind.code)
    assert_equal(refused, Int(LibErrorKind.KERNEL.code), "an unmapped assumption")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_discharge()
    test_convert_and_lift()
    test_use_and_transport()
    print("test_ws_session_moves: ok")


def main() raises:
    run()
