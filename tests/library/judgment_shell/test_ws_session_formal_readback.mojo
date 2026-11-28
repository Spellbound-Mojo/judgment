"""Read class parameters by declaration and declaration headers within their work allowance (G3, G6, G9, Y-8)."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Declaration, dag_arrow
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core


def test_formal_parameter() raises:
    var d = Session.open(_core(), work=50000000)
    var builder = d.class_("C")
    var t = builder.type_var("A")
    var name = String("operator_β")
    var authored = builder._parameter(name, dag_arrow(t, t))
    var class_ = builder.finish(d.true_())
    var parameter = d._class_parameter_declarations(class_)[0]
    var expected = authored.node()
    assert_equal(d.parameter_formal(parameter).node(), expected)
    assert_equal(d._import_formal_overloaded(name).node(), expected)
    var other = Session.open(_core())
    var refused = False
    try:
        _ = other.parameter_formal(parameter)
    except err:
        refused = err.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    var invalid = Declaration(d._state, class_._generation, class_._decl)
    refused = False
    try:
        _ = d.parameter_formal(invalid)
    except err:
        refused = err.kind == LibErrorKind.SHAPE
    assert_true(refused)
    var before = len(d._state[].syntax)
    d.spend(d.work_remaining() - UInt64(name.byte_length()))
    refused = False
    try:
        _ = d.parameter_formal(parameter)
    except err:
        refused = err.kind == LibErrorKind.LIMIT
    assert_true(refused)
    assert_equal(len(d._state[].syntax), before)
    d.add_work(50000000)
    assert_equal(d.parameter_formal(parameter).node(), expected)
    var tx = d.transaction()
    var temporary = d.class_("Temporary")
    var a = temporary.type_var("TemporaryA")
    _ = temporary.parameter("temporary_parameter", a)
    var stale = d._class_parameter_declarations(temporary.finish(d.true_()))[0]
    tx.discard()
    refused = False
    try:
        _ = d.parameter_formal(stale)
    except err:
        refused = err.kind == LibErrorKind.KERNEL
    assert_true(refused)
    var reopened = Session.open(d.seal(), work=50000000)
    var kept = reopened._class_parameter_declarations(reopened.import_class("C"))[0]
    assert_equal(reopened.parameter_formal(kept).node(), reopened._import_formal_overloaded(name).node())


def test_header_read() raises:
    var d = Session.open(_core(), work=50000000)
    var a = d.type_var("A")
    var label = String("β_header_parameter")
    var b = d.type_var(label)
    var header: List[TypeExpr] = [a, b]
    var fact = d.axiom("header_fact", d.true_(), header_params=header^)
    # Header copy (3), two type visits (2), two display checks (2), then both names in UTF-8.
    var exact = UInt64(8 + label.byte_length())
    for _ in range(2):
        d.spend(d.work_remaining() - (exact - 1))
        var before = len(d._state[].types)
        var refused = False
        try:
            _ = fact.type_params()
        except err:
            refused = err.kind == LibErrorKind.LIMIT
        assert_true(refused)
        assert_equal(len(d._state[].types), before, "drop the first authored parameter after a later refusal")
        d.add_work(exact - d.work_remaining())
        var params = fact.type_params()
        assert_equal(d.work_remaining(), UInt64(0))
        d.add_work(50000)
        assert_equal(params[0].node(), a.node())
        assert_equal(params[1].format(), label)

    var proof = dag_theorem(d, "header_display")
    var rigid = proof.type_var(label)
    var rigid_header: List[TypeExpr] = [rigid]
    var named = d.axiom("rigid_header_fact", d.true_(), header_params=rigid_header^)
    var start = d.work_remaining()
    var got = named.type_params()
    var cost = start - d.work_remaining()
    assert_equal(got[0].format(), label)
    d.spend(d.work_remaining() - (cost - 1))
    var before = len(d._state[].types)
    var refused = False
    try:
        _ = named.type_params()
    except err:
        refused = err.kind == LibErrorKind.LIMIT
    assert_true(refused, "the last byte of the rigid display label must fit")
    assert_equal(len(d._state[].types), before)
    d.add_work(cost - d.work_remaining())
    got = named.type_params()
    assert_equal(d.work_remaining(), UInt64(0))
    d.add_work(50000)
    assert_equal(got[0].format(), label)


def run() raises:
    test_formal_parameter()
    test_header_read()
    print("PASS checked formal parameters and byte-bounded declaration headers")


def main() raises:
    run()
