"""The ∧, ∨ and ⊥ steps of a session over a bank snapshot.

`and_intro`, `and_left`, `and_right` and `false_elim` print their expected facts. The ∨ steps are checked by
accepted and refused cases. Refusals keep the session usable and leave no stale handle of its own.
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
from judgment_shell._ws_handles import Step, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_conjunction_and_falsity() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    var dq = d.symbol("q", d.prop_type())
    # p → q → p ∧ q: conjoined, then projected.
    var ap = d.assume(d.base(), dp, "hp")
    var aq = d.assume(ap, dq, "hq")
    var dc = d.and_intro(d.hypothesis(ap, aq), d.hypothesis(aq))
    assert_equal(dc.format(), "[local] ⊢ p ∧ q", "∧-introduction")
    assert_equal(d.and_left(dc).format(), "[local] ⊢ p", "∧-elimination, left")
    assert_equal(d.and_right(dc).format(), "[local] ⊢ q", "∧-elimination, right")
    var dconj = d.imp_intro(ap, d.imp_intro(aq, dc))
    assert_equal(dconj.format(), "⊢ p → q → p ∧ q", "the conjunction discharged")
    # F → q: ex falso.
    var af = d.assume(d.base(), d.false_(), "hf")
    var de = d.false_elim(d.hypothesis(af), dq)
    assert_equal(de.format(), "[local] ⊢ q", "⊥-elimination")
    assert_equal(d.imp_intro(af, de).format(), "⊢ False → q", "ex falso discharged")
    _ = bank.committed()


def test_disjunction() raises:
    # p → p ∨ q, q → p ∨ q, and (p ∨ q) → q ∨ p by cases; then the theorem, decided and checked.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    var dq = d.symbol("q", d.prop_type())
    var a = d.assume(d.base(), dp | dq, "h")
    var ap = d.assume(d.base(), dp, "hp")
    var aq = d.assume(d.base(), dq, "hq")
    var left = d.imp_intro(ap, d.or_right(dq, d.hypothesis(ap)))
    var right = d.imp_intro(aq, d.or_left(d.hypothesis(aq), dp))
    assert_equal(left.statement().format(), "p → q ∨ p", "∨-introduction on the right")
    assert_equal(right.statement().format(), "q → q ∨ p", "∨-introduction on the left")
    var swapped = d.or_elim(d.hypothesis(a), left, right)
    assert_equal(swapped.statement().format(), "q ∨ p", "∨-elimination concludes the cases' common consequent")
    var thm = d.prove_step("or_comm", d.imp_intro(a, swapped))
    assert_true(thm.format().endswith("p ∨ q → q ∨ p"), thm.format())
    _ = bank.committed()


def _refusal(d: Session, which: Int) -> Int:
    try:
        var dp = d.symbol(String("r", which), d.prop_type())
        var dq = d.symbol(String("s", which), d.prop_type())
        var hp = d.hypothesis(d.assume(d.base(), dp))
        if which == 0:
            _ = d.and_left(hp)  # not a conjunction
        elif which == 1:
            _ = d.false_elim(hp, dq)  # a premise that is not False
        elif which == 2:
            _ = d.or_left(hp, d.symbol(String("c", which), d.declare_type(String("t", which))))  # not a proposition
        elif which == 3:
            _ = d.or_elim(hp, hp, hp)  # not a disjunction; the left case not an implication
        else:
            var imp = d.imp_intro(d.assume(d.base(), dp), d.hypothesis(d.assume(d.base(), dp)))
            _ = d.or_elim(hp, imp, imp)  # not a disjunction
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
    var want: List[Int] = [shape, kernel, kernel, shape, kernel]
    for which in range(len(want)):
        var got = _refusal(d, which)
        assert_equal(got, want[which], String("refusal ", which))
    # The session goes on.
    var dp = d.symbol("after", d.prop_type())
    var h = d.hypothesis(d.assume(d.base(), dp))
    _ = d.and_intro(h, h)
    _ = bank.committed()


def test_fresh_base() raises:
    # A fresh session over the core alone: its base frame is the empty frame itself (a rebase onto the frame's own
    # theory is not a frame), and steps under it prove theorems.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.truth(d.base())
    assert_equal(t.statement().format(), "True", "truth at a fresh session's base")
    _ = d.prove_step("fresh", t)
    _ = d.declare_type("later")
    _ = d.truth(d.base())
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_fresh_base()
    test_conjunction_and_falsity()
    test_disjunction()
    test_refusals()
    print("test_ws_session_logic: ok")


def main() raises:
    run()
