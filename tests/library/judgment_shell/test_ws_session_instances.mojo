"""Type constructors, instances and class relations in a session over a bank snapshot (G6).

A declared type is made an instance of a class from an axiom stating its
membership; the evidence `of_class` then gives prints as expected, and
an instance at `Prop` is accepted with its expected evidence. A unary
constructor's arity `lst :: (C) C` makes `lst(t)` a member once `t` is;
a class relation `D ≤ C` makes a variable of sort `{D}` a member of `C`.
Before each declaration the kernel refuses the membership. A witness of
another statement, a wrong number of sorts, a type with arguments or a
type variable in the nullary form and a constructor's misuse are
refused; a constructor made in a discarded transaction is stale.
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
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Class, implies
from judgment_shell.ws_session import Session

from library.judgment_shell.ws_session_fixture import _class
from library.support.dag_identity import checked_bank

def _member(d: Session, kind: TypeExpr, c: Class) -> Bool:
    try:
        _ = d.of_class(kind, c)
        return True
    except:
        return False


def test_instance() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dt = d.declare_type("t")
    var dc = _class(d, "C")
    var dax = d.axiom("t_in_C", dc.membership(dt))
    assert_true(not _member(d, dt, dc), "no instance yet")
    d.instance(dt, dc, dax)
    assert_equal(d.of_class(dt, dc).format(), "[assuming 1 axiom] ⊢ class.C(TYPE[t])\n  axioms: t_in_C", "evidence from a declared instance")
    # Prop is a declared type without arguments: an instance at it is accepted by the kernel.
    d.instance(d.prop_type(), dc, d.axiom("prop_in_C", dc.membership(d.prop_type())))
    assert_equal(d.of_class(d.prop_type(), dc).format(), "[assuming 1 axiom] ⊢ class.C(TYPE[Prop])\n  axioms: prop_in_C", "evidence at Prop")
    _ = bank.committed()


def test_arity_and_relation() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var c = _class(d, "C")
    d.instance(t, c, d.axiom("t_in_C", c.membership(t)))
    # A unary constructor: lst :: (C) C.
    var lst = d.type_constructor("lst", 1)
    assert_equal(lst.arity(), 1, "its arity")
    var lt = lst.apply([t])
    assert_equal(lt.format(), "lst(t)", "an applied constructor")
    assert_true(not _member(d, lt, c), "lst(t) before the arity")
    var a = d.type_var("x", [c])
    d.instance(lst, [[c]], c, d.axiom("lst_in_C", c.membership(lst.apply([a]))))
    assert_true(_member(d, lt, c), "lst(t) after the arity")
    # A class relation: D ≤ C.
    var dcls = _class(d, "D")
    var sd = d.type_var("sd", [dcls])
    assert_true(not _member(d, sd, c), "a {D} variable before the relation")
    var r = d.type_var("r")
    d.class_relation(dcls, c, d.axiom("d_le_c", implies(dcls.membership(r), c.membership(r))))
    assert_true(_member(d, sd, c), "a {D} variable after the relation")
    _ = bank.committed()


def _kind(code: Int) -> String:
    return String(code)


def test_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var c = _class(d, "C")
    var lst = d.type_constructor("lst", 1)
    var kernel = Int(LibErrorKind.KERNEL.code)
    var shape = Int(LibErrorKind.SHAPE.code)
    var kinds = List[Int]()
    var wants = List[Int]()
    # A witness of another statement.
    try:
        d.instance(t, c, d.axiom("not_membership", d.true_()))
    except e:
        kinds.append(Int(e.kind.code))
    wants.append(kernel)
    # A wrong number of sorts.
    try:
        d.instance(lst, List[List[Class]](), c, d.axiom("lst_bad", c.membership(lst.apply([d.type_var("y", [c])]))))
    except e:
        kinds.append(Int(e.kind.code))
    wants.append(kernel)
    # A type with arguments in the nullary form.
    try:
        d.instance(lst.apply([t]), c, d.axiom("lst_t", c.membership(lst.apply([t]))))
    except e:
        kinds.append(Int(e.kind.code))
    wants.append(shape)
    # A type variable in the nullary form.
    try:
        var v = d.type_var("v")
        d.instance(v, c, d.axiom("v_in_C", c.membership(v)))
    except e:
        kinds.append(Int(e.kind.code))
    wants.append(shape)
    # A constructor's misuse: a negative arity, Prop, a used name, another number of arguments.
    try:
        _ = d.type_constructor("neg", -1)
    except e:
        kinds.append(Int(e.kind.code))
    wants.append(shape)
    try:
        _ = d.type_constructor("Prop", 0)
    except e:
        kinds.append(Int(e.kind.code))
    wants.append(shape)
    try:
        _ = d.type_constructor("t", 0)
    except e:
        kinds.append(Int(e.kind.code))
    wants.append(kernel)
    try:
        _ = lst.apply([t, t])
    except e:
        kinds.append(Int(e.kind.code))
    wants.append(shape)
    assert_equal(len(kinds), len(wants), "every misuse refused")
    for i in range(len(kinds)):
        assert_equal(kinds[i], wants[i], String("refusal ", i))
    # A constructor made in a discarded transaction is stale; the session goes on.
    var tx = d.transaction()
    var gone = d.type_constructor("gone", 0)
    tx.discard()
    var stale = False
    try:
        _ = gone.apply(List[TypeExpr]())
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "a constructor made in a discarded transaction is stale")
    d.instance(t, c, d.axiom("t_in_C", c.membership(t)))
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_instance()
    test_arity_and_relation()
    test_refusals()
    print("test_ws_session_instances: ok")


def main() raises:
    run()
