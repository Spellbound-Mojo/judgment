"""Read a definition's checked equation through the live, typed constant occurrence."""
from std.testing import assert_equal, assert_true

from judgment_shell import LibErrorKind
from judgment_shell._dag_equalities import read_equality
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core


def _error(d: Session, symbol: Expr) -> Int:
    try:
        _ = d.definition_equation(symbol)
        return -1
    except e:
        return Int(e.kind.code)


def _erased_body_argument() raises:
    var d = Session.open(_core())
    var a = d.type_var("A")
    var header: List[TypeExpr] = [a]
    var inner = d.define("inner", d.true_(), header_params=Optional(header.copy()))
    var original = inner.symbol([a])
    var outer = d.define("outer", original, header_params=Optional(header^))
    var snapshot = d.snapshot()
    var t = d.declare_type("T")
    var rhs = read_equality(d.definition_equation(outer.symbol([t]))).right
    assert_equal(rhs.node(), inner.symbol([t]).node())
    d.checkout(snapshot)
    _ = original.node()
    var stale = False
    try:
        _ = rhs.node()
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "the nested symbol on the right keeps the actual T, even though its node erases T")


def run() raises:
    """Check exact endpoints, scope, type argument order and reopening."""
    _erased_body_argument()
    var core = _core()
    var d = Session.open(core)
    var a = d.type_var("alpha")
    var b = d.type_var("beta")
    var x = d.bound_var("x", a)
    var y = d.bound_var("y", b)
    var generic = d.define("first", dag_lambda(x, dag_lambda(y, x)))
    var mono = d.define("proposition", d.true_())
    var t = d.declare_type("T")
    var u = d.declare_type("U")
    var symbol = d.import_symbol("first", [u, t])
    var actual = read_equality(d.definition_equation(symbol))
    var expected = read_equality(d.cite(generic.equation(), [u, t]))
    assert_equal(actual.left.node(), symbol.node())
    assert_equal(actual.right.node(), expected.right.node())
    assert_equal(len(actual.proof.axioms()), 0)
    assert_equal(read_equality(d.definition_equation(mono.symbol())).right.node(), d.true_().node())
    var ordinary = d.symbol("other", u)
    assert_equal(_error(d, ordinary), Int(LibErrorKind.SHAPE.code))
    assert_equal(_error(d, symbol(ordinary)), Int(LibErrorKind.SHAPE.code))
    var other = Session.open(core)
    assert_equal(_error(other, symbol), Int(LibErrorKind.WRONG_KERNEL.code))
    var tx = d.transaction()
    var dropped = d.define("temporary", d.false_()).symbol()
    tx.discard()
    var replacement = d.define("temporary", d.true_()).symbol()
    assert_equal(_error(d, dropped), Int(LibErrorKind.KERNEL.code))
    assert_equal(read_equality(d.definition_equation(replacement)).right.node(), d.true_().node())
    var base = d.seal()
    var reopened = Session.open(base)
    var reopened_u = reopened.import_type("U")
    var reopened_t = reopened.import_type("T")
    var restored = reopened.import_symbol("first", [reopened_u, reopened_t])
    reopened.spend(reopened.work_remaining())
    assert_equal(_error(reopened, restored), Int(LibErrorKind.LIMIT.code))
    reopened.add_work(100000)
    var recovered = read_equality(reopened.definition_equation(restored))
    assert_equal(recovered.left.node(), restored.node())
    var xx = reopened.bound_var("p", reopened_u)
    var yy = reopened.bound_var("q", reopened_t)
    assert_equal(recovered.right.node(), dag_lambda(xx, dag_lambda(yy, xx)).node())
    _ = reopened.import_fact("first")
    var cached = read_equality(reopened.definition_equation(restored))
    assert_equal(cached.left.node(), recovered.left.node())
    assert_equal(cached.right.node(), recovered.right.node())
    print("PASS definition equation: instantiated endpoints, local and sealed, refusal and retry")


def main() raises:
    run()
