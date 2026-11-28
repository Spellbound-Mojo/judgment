"""Sibling binders made again share their rows (P5.2, plan P5 item 5; G3).

Instantiating `∀y. (∀x. P(g(x, y))) ∧ (∀x. Q(g(x, y)))` at a fixed `z`
makes each `∀x` again on `z`'s chain. The two binders of one variable at
one frame share the fresh variable and the rows rebuilt under it: the
authored row `g(x, y)`, shared by both bodies, is rebuilt once, and the
instance is the kernel's.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell._ws_handles import dag_arrow, forall
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_shared_binders() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var g = d.symbol("g", dag_arrow(t, dag_arrow(t, t)))
    var p = d.symbol("P", dag_arrow(t, d.prop_type()))
    var q = d.symbol("Q", dag_arrow(t, d.prop_type()))
    var x = d.bound_var("x", t)
    var y = d.bound_var("y", t)
    var shared = g(x, y)
    var law = d.axiom("law", forall(y, forall(x, p(shared)) & forall(x, q(shared))))
    var z = d.fix(d.base(), "z", t)
    var step = d.forall_elim(d.use(z[0], law), z[1])
    ref st = d._state[]
    ref both = st.syntax[step._row]
    assert_equal(both.label, "∧", "a conjunction")
    ref left = st.syntax[both.args[0]]
    ref right = st.syntax[both.args[1]]
    assert_equal(left.form, 3, "a universal")
    assert_equal(right.form, 3, "a universal")
    assert_equal(left.binder, right.binder, "one fresh variable for both binders")
    ref left_g = st.syntax[st.syntax[left.args[0]].args[0]]
    ref right_g = st.syntax[st.syntax[right.args[0]].args[0]]
    assert_equal(st.syntax[left.args[0]].args[0], st.syntax[right.args[0]].args[0], "g(x, z) rebuilt once")
    assert_true(left_g.node == right_g.node, "one node")
    _ = d.forall_intro(z[0], step)
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_shared_binders()
    print("test_ws_session_shared_binders: ok")


def main() raises:
    run()
