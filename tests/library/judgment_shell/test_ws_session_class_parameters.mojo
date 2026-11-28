"""Own class parameters are checked ordered declarations with bounded lookup (Y-8; G3, G6, LG4)."""
from std.testing import assert_equal, assert_true
from termbank.dag import DeclId, NodeId, DECL_OVERLOADED_CONSTANT
from judgment_shell import LibErrorKind
from judgment_shell._ws_handles import Class, Expr, dag_arrow
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core


def _declaration(session: Session, symbol: Expr) raises -> UInt32:
    var view = session._state[].ws[][].verified_view()
    return view.head(view.node(NodeId(symbol.node())).head).decl


def _class(session: Session, name: String) raises -> Class:
    var builder = session.class_(name)
    _ = builder.type_var(String(name, "Type"))
    return builder.finish(session.true_())


def test_own_parameters() raises:
    var session = Session.open(_core(), work=50000000)
    var base = session.class_("Base")
    var a = base.type_var("A")
    var inherited = base._parameter("inherited", a)
    var superclass = base.finish(session.true_())
    var child = session.class_("Child")
    child.superclass(superclass)
    var b = child.type_var("B")
    var first = child._parameter("first", b)
    # An unrelated declaration between the two own parameters defeats declaration-range scanning.
    var elsewhere = session.class_("Elsewhere")
    var e = elsewhere.type_var("E")
    _ = elsewhere.parameter("unrelated", e)
    _ = elsewhere.finish(session.true_())
    var second = child._parameter("second", dag_arrow(b, b))
    var class_ = child.finish(session.true_())
    var parameters = session._class_parameter_declarations(class_)
    assert_equal(len(parameters), 2)
    assert_equal(parameters[0].declaration(), _declaration(session, first))
    assert_equal(parameters[1].declaration(), _declaration(session, second))
    assert_true(parameters[0].declaration() != _declaration(session, inherited))
    var view = session._state[].ws[][].verified_view()
    assert_equal(view.decl_kind(DeclId(parameters[0].declaration())), DECL_OVERLOADED_CONSTANT)
    _ = parameters.pop()
    assert_equal(len(session._class_parameter_declarations(class_)), 2, "independent returned lists")
    var before = session.work_remaining()
    _ = session._class_parameter_declarations(class_)
    var cost = before - session.work_remaining()
    for i in range(64):
        _ = session.declare_type(String("Unrelated", i))
    before = session.work_remaining()
    _ = session._class_parameter_declarations(class_)
    assert_equal(before - session.work_remaining(), cost, "lookup does not scan unrelated declarations")
    session.spend(session.work_remaining())
    session.add_work(cost - 1)
    var code = -1
    try:
        _ = session._class_parameter_declarations(class_)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code))
    session.add_work(50000000)
    assert_equal(len(session._class_parameter_declarations(class_)), 2)
    var foreign = Session.open(_core(), work=5000000)
    code = -1
    try:
        _ = foreign._class_parameter_declarations(class_)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.WRONG_KERNEL.code))
    var empty = _class(session, "Empty")
    assert_equal(len(session._class_parameter_declarations(empty)), 0)
    var tx = session.transaction()
    var gone_builder = session.class_("Gone")
    var gone_type = gone_builder.type_var("GoneType")
    _ = gone_builder.parameter("gone_parameter", gone_type)
    var gone = gone_builder.finish(session.true_())
    var dropped = session._class_parameter_declarations(gone)[0]
    tx.discard()
    code = -1
    try:
        _ = session._class_parameter_declarations(gone)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code))
    code = -1
    try:
        _ = dropped.declaration()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code))
    var reopened = Session.open(session.seal(), work=50000000)
    var imported = reopened.import_class("Child")
    var imported_parameters = reopened._class_parameter_declarations(imported)
    var r = reopened.type_var("R")
    assert_equal(len(imported_parameters), 2)
    assert_equal(imported_parameters[0].declaration(), _declaration(reopened, reopened.import_symbol("first", [r])))
    assert_equal(imported_parameters[1].declaration(), _declaration(reopened, reopened.import_symbol("second", [r])))


def run() raises:
    test_own_parameters()
    print("PASS ordered own class parameters, inheritance, bounded lookup, owners, lifetime and reopen")


def main() raises:
    run()
