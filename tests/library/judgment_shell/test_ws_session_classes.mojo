"""Classes in a session over a bank snapshot (G6).

A class is built from its type variable, a superclass, an overloaded
parameter over its variable and its axiom. Its membership proposition and
the evidence `of_class` gives for a sorted type variable print as
expected; a type of no instance is refused by the kernel. `import_class` finds a class by name. The builder's
misuse is refused `SHAPE`; a class made in a discarded transaction is
stale.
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
from judgment_shell._ws_handles import Class, dag_arrow
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_classes() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dt = d.declare_type("t")
    # A class without an axiom, and its membership.
    var dcb = d.class_("C")
    _ = dcb.type_var("a")
    var dc = dcb.finish(d.true_())
    assert_equal(dc.membership(dt).format(), "class.C(TYPE[t])", "a membership proposition")
    assert_equal(d.import_class("C").name(), "C", "a class by name")
    # A sorted type variable is of the class: the kernel's evidence.
    var dsv = d.type_var("sv", [dc])
    assert_equal(d.of_class(dsv, dc).format(), "⊢ class.C(TYPE[sv])", "evidence for a sorted variable")
    # A type of no instance is not of the class: refused by the kernel.
    var n = String()
    try:
        _ = d.of_class(dt, dc)
    except e:
        n = String(e.kind) if e.kind == LibErrorKind.KERNEL else String(e.kind, ": ", e.message)
    assert_equal(n, "KERNEL", "a type of no instance")
    # A subclass with an overloaded parameter over its variable.
    var db = d.class_("D")
    var b = db.type_var("b")
    db.superclass(dc)
    var op = db._parameter("op", dag_arrow(b, b))
    assert_equal(op.format(), "op", "the parameter")
    var dd = db.finish(d.true_())
    _ = d.of_class(d.type_var("sd", [dd]), dc)
    _ = bank.committed()


def _shape(code: Int) -> Bool:
    return code == Int(LibErrorKind.SHAPE.code)


def test_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var cb = d.class_("C")
    var kinds = List[Int]()
    try:
        _ = cb.parameter("early", t)
    except e:
        kinds.append(Int(e.kind.code))
    try:
        _ = cb.finish(d.true_())
    except e:
        kinds.append(Int(e.kind.code))
    var a = cb.type_var("a")
    try:
        _ = cb.type_var("again")
    except e:
        kinds.append(Int(e.kind.code))
    try:
        _ = cb.parameter("no_alpha", t)
    except e:
        kinds.append(Int(e.kind.code))
    try:
        _ = cb.parameter("C", dag_arrow(a, a))
    except e:
        kinds.append(Int(e.kind.code))
    var c = cb.finish(d.true_())
    try:
        _ = cb.finish(d.true_())
    except e:
        kinds.append(Int(e.kind.code))
    assert_equal(len(kinds), 6, "six misuses refused")
    for k in kinds:
        assert_true(_shape(k), "a builder's misuse is SHAPE")
    var missing = -1
    try:
        _ = d.import_class("nope")
    except e:
        missing = Int(e.kind.code)
    assert_equal(missing, Int(LibErrorKind.NO_MATCH.code), "an unknown class")
    # A class made in a discarded transaction is stale; the session goes on.
    var tx = d.transaction()
    var gb = d.class_("Gone")
    _ = gb.type_var("g")
    var gone = gb.finish(d.true_())
    tx.discard()
    var stale = False
    try:
        _ = gone.name()
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "a class made in a discarded transaction is stale")
    _ = d.of_class(d.type_var("s", [c]), c)
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_classes()
    test_refusals()
    print("test_ws_session_classes: ok")


def main() raises:
    run()
