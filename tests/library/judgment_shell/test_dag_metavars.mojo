"""Placeholders over the bank session (P5.2: `metavars`; A10).

Indirect and direct cycles are refused without changing the trail; a
variable outside the placeholder's frame is refused by the kernel;
expansion follows the assignment chain, inside a binder too; undo
restores exact partial and initial states; reassignment needs undo; a
wrong type is refused.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_metavars import MetaStore, instantiate
from judgment_shell._ws_handles import dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_metavars() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var a = d.symbol("a", t)
    var f = d.symbol("f", dag_arrow(t, t))
    var budget = Budget(10_000_000)
    var store = MetaStore(d)
    var m = store.fresh(d, t, d.base(), budget)
    var n = store.fresh(d, t, store.scope(d, m), budget)
    var mterm = store.variable(d, m)
    var nterm = store.variable(d, n)
    var start = store.mark()
    var fm = f(mterm)
    store.assign(d, n, fm, budget)
    assert_equal(store.mark(), start + 1, "trailed")
    assert_equal(store.value(d, n).value().node(), fm.node(), "the saved value")
    var middle = store.mark()
    var got = -1
    try:
        store.assign(d, m, nterm, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "an indirect cycle, expanded before the scope check")
    assert_true(store.mark() == middle and not store.value(d, m), "no change")
    got = -1
    try:
        store.assign(d, m, mterm, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "a direct cycle")
    var outside = d.fix(d.base(), "outside", t)
    got = -1
    try:
        store.assign(d, m, outside[1], budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "a sibling variable is outside the frame")
    assert_true(store.mark() == middle and not store.value(d, m), "no change")
    got = -1
    try:
        store.assign(d, m, f, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "another type")
    store.assign(d, m, a, budget)
    var fa = f(a)
    var scope = store.scope(d, n)
    assert_equal(instantiate(d, store, scope, nterm, budget).node(), fa.node(), "the whole chain")
    assert_equal(store.value(d, n).value().node(), fm.node(), "the saved value is kept")
    var x = d.fix(scope, "x", t)
    var lam = dag_lambda(x[1], f(nterm))
    var expected = dag_lambda(x[1], f(fa))
    assert_equal(instantiate(d, store, scope, lam, budget).node(), expected.node(), "inside a binder")
    store.undo_to(middle, budget)
    assert_true(not store.value(d, m) and store.value(d, n).value().node() == fm.node(), "a partial undo")
    assert_equal(instantiate(d, store, scope, nterm, budget).node(), fm.node(), "an undone placeholder stays")
    store.undo_to(start, budget)
    assert_true(not store.value(d, m) and not store.value(d, n) and store.mark() == start, "the initial state")
    store.assign(d, m, fa, budget)
    assert_equal(store.value(d, m).value().node(), fa.node(), "assigned again")
    got = -1
    try:
        store.assign(d, m, a, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "reassignment needs undo")
    got = -1
    try:
        store.undo_to(5, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "an invalid mark")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_metavars()
    print("test_dag_metavars: ok")


def main() raises:
    run()
