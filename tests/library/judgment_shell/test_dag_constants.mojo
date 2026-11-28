"""Constant headers preserve ordered instances, checked overloading, rigid scope and declaration lifetime.

The old Constant API supplies display and refusal oracles; instance types and defining equations are constructed
independently. A discarded declaration is deliberately replaced under the same name and row id (LG5/LG6).
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind, Session, arrow
from judgment_shell._ws_handles import dag_arrow
from judgment_shell.ws_session import Session
from judgment_shell._dag_constants import dag_constant
from judgment_shell._dag_interpret_port import expr_type
from judgment_shell._dag_proof import dag_proof
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def test_constant_instances_and_overloading() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var T = s.declare_type("T")
    var dT = d.declare_type("T")
    var prop = d.prop_type()
    for form in range(2):
        var name = String("route", form)
        var old = s.overloaded(name) if form else s.symbol(name)
        var new = dag_constant(d, name, overloaded=Bool(form))
        var A = old.type_var("A")
        var B = old.type_var("B")
        var dA = new.type_var("A")
        var dB = new.type_var("B")
        var constant = old.finish(arrow(B, A))
        var current = new.finish(dag_arrow(dB, dA))
        assert_equal(current.is_overloaded(), constant.is_overloaded())
        var instance = current.symbol([dT, prop])
        var expected = constant.symbol([T, s.prop_type()])
        assert_equal(instance.format(), expected.format())
        assert_equal(instance(d.true_()).format(), expected(s.true_()).format())
        var allowance_owner = d._state.copy()
        assert_equal(expr_type(d, instance, allowance_owner[].budget).node(), dag_arrow(prop, dT).node(),
                     "the header A,B is reordered to the stored B,A scheme")
        var body = d.symbol(String("body", form), dag_arrow(prop, dT))
        if form:
            var equation = d.instance_definition(current._data[].formal, [prop, dT], body)
            assert_equal(d.cite(equation).statement().node(), (instance == body).node())
            assert_equal(len(equation.axioms()), 0, "overloading is a checked declaration, not only a metadata flag")
        else:
            var refused = False
            try:
                _ = d.instance_definition(current._data[].formal, [prop, dT], body)
            except e:
                refused = e.kind == LibErrorKind.SHAPE
            assert_true(refused)
        for operation in range(3):
            var refused = False
            try:
                if operation == 0:
                    _ = current.symbol([dT])
                elif operation == 1:
                    _ = new.type_var("Later")
                else:
                    _ = new.finish(dag_arrow(dB, dA))
            except e:
                refused = e.kind == LibErrorKind.SHAPE
            assert_true(refused, "wrong arity and completed headers refuse")
    var mono = dag_constant(d, "mono")
    var completed = mono.finish(prop)
    assert_equal(completed.symbol().format(), "mono")
    var allowance_owner = d._state.copy()
    assert_equal(expr_type(d, completed.symbol(), allowance_owner[].budget).node(), prop.node())
    _ = bank.committed()


def test_constant_header_refusals_and_retry() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var old = s.symbol("retry")
    var A = old.type_var("A")
    var B = old.type_var("B")
    var header = dag_constant(d, "retry")
    var a = header.type_var("A")
    var b = header.type_var("B")
    var rows = _rows(d)
    var refused = False
    try:
        _ = old.finish(A)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    refused = False
    try:
        _ = header.finish(a)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    assert_equal(_rows(d), rows)
    assert_true(not header._header._state[].finished)
    var completed = header.finish(dag_arrow(b, a))
    var old_completed = old.finish(arrow(B, A))
    assert_equal(completed.symbol([d.prop_type(), d.prop_type()]).format(),
                 old_completed.symbol([s.prop_type(), s.prop_type()]).format())

    var own = dag_constant(d, "exact_header")
    var parameter = own.type_var("Own")
    var plain = d.type_var("plain")
    var alien = dag_proof(d)
    var foreign_parameter = alien.type_var("Foreign")
    for supplied in [plain, foreign_parameter]:
        rows = _rows(d)
        refused = False
        try:
            _ = own.finish(supplied)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "another variable cannot replace an unused header parameter")
        assert_equal(_rows(d), rows)
        assert_true(not own._header._state[].finished)
    _ = own.finish(parameter)

    # A name occupied after opening the header cannot be overwritten by finish.
    var occupied = dag_constant(d, "occupied")
    var p = d.prop_type()
    _ = d.symbol("occupied", p)
    rows = _rows(d)
    refused = False
    try:
        _ = occupied.finish(p)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    assert_equal(_rows(d), rows)
    assert_true(not occupied._header._state[].finished)
    _ = bank.committed()


def test_constant_argument_ownership_and_rigid_scope() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var header = dag_constant(d, "pair")
    var A = header.type_var("A")
    var B = header.type_var("B")
    var constant = header.finish(dag_arrow(A, B))
    var first = dag_proof(d)
    var a = first.type_var("a")
    var b = first.type_var("b")
    var other = dag_proof(d)
    var c = other.type_var("c")
    var plain = d.type_var("plain")
    _ = constant.symbol([dag_arrow(a, b), plain])
    var mixed = dag_arrow(a, plain)
    var rows = _rows(d)
    var refused = False
    try:
        _ = constant.symbol([mixed, c])
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "nested arguments cannot mix rigid variables from different headers")
    assert_equal(_rows(d), rows)
    _ = constant.symbol([a, b])

    var another_bank = DagBank()
    var another_writer = ArcPointer(another_bank.writer())
    checked_bank(another_bank, another_writer)
    var another_view = another_writer[].view()
    var foreign = Session._over(another_bank, another_view, 0, another_view.top(), work=10000000)
    var foreign_type = foreign.prop_type()
    rows = _rows(d)
    refused = False
    try:
        _ = constant.symbol([foreign_type, plain])
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    assert_equal(_rows(d), rows)
    var fresh = dag_constant(d, "foreign_finish")
    rows = _rows(d)
    refused = False
    try:
        _ = fresh.finish(foreign_type)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    assert_equal(_rows(d), rows)
    _ = fresh.finish(d.prop_type())
    _ = another_bank.committed()
    _ = bank.committed()


def test_constant_pins_declaration_lifetime() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var prop = d.prop_type()
    var tx = d.transaction()
    var builder = dag_constant(d, "ephemeral")
    var A = builder.type_var("A")
    var expired = builder.finish(A)
    var old_id = expired._data[].pinned._constant_id()
    _ = expired.symbol([prop])
    tx.discard()
    var replacement = dag_constant(d, "ephemeral")
    var B = replacement.type_var("B")
    var live = replacement.finish(B)
    assert_equal(live._data[].pinned._constant_id(), old_id, "the discarded declaration id is deliberately reused")
    var rows = _rows(d)
    var refused = False
    try:
        _ = expired.symbol([prop])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "a stale Constant cannot resolve the replacement with its old name or id")
    assert_equal(_rows(d), rows)
    assert_equal(live.symbol([prop]).format(), "ephemeral")

    tx = d.transaction()
    var retained_builder = dag_constant(d, "committed")
    var inside = retained_builder.finish(prop)
    var retained = tx.commit(exprs=[inside._data[].formal]).expressions()[0]
    refused = False
    try:
        _ = inside.symbol()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "retaining an expression does not renew the original Constant's child-generation handle")
    assert_equal(retained.format(), "committed")
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
