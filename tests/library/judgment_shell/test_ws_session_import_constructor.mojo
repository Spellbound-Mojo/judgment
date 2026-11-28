"""Retained constructor imports use checked declarations, preserve kinds and declare nothing (K1.3, LG1, G9)."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import T_NODE
from judgment_shell import LibErrorKind
from judgment_shell._dag_proof import dag_proof
from judgment_shell._dag_interpret_port import expr_type
from judgment_shell._ws_handles import dag_exists, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core, _decls_above_core


def _import_error(session: Session, name: String) -> Int:
    try:
        _ = session.import_constructor(name)
        return -1
    except error:
        return Int(error.kind.code)


def test_imports() raises:
    var source = Session.open(_core())
    var a = source.declare_type("A")
    _ = source.type_constructor("Pair", 2)
    _ = source.type_constructor("bad(label)", 1)
    var value = source.symbol("value", a)
    var x = source.bound_var("x", a)
    var witness = source.axiom("inhabited", dag_exists(x, x == value))
    _ = source.subset("Singleton", dag_lambda(x, x == value), witness)
    var base = source.seal()
    var target = Session.open(base)
    var before = _decls_above_core(target)
    assert_equal(target.import_constructor("A").arity(), 0)
    var pair = target.import_constructor("Pair")
    assert_equal(pair.name(), "Pair")
    assert_equal(pair.arity(), 2)
    var subset = target.import_constructor("Singleton")
    assert_equal(subset.apply([]).node(), target.import_type("Singleton").node())
    assert_equal(_import_error(target, "missing"), Int(LibErrorKind.NO_MATCH.code))
    assert_equal(_import_error(target, "value"), Int(LibErrorKind.SHAPE.code))
    assert_equal(_import_error(target, "inhabited"), Int(LibErrorKind.SHAPE.code))
    assert_equal(_import_error(target, "bad(label)"), Int(LibErrorKind.UNSUPPORTED.code))
    assert_equal(_import_error(target, "absent(label)"), Int(LibErrorKind.NO_MATCH.code))
    assert_equal(_decls_above_core(target), before, "imports and refusals do not declare")
    assert_equal(target.import_type_constructor("Pair").arity(), 2, "existing Store interface")
    var limited = Session.open(base)
    limited.spend(limited.work_remaining())
    assert_equal(_import_error(limited, "Pair"), Int(LibErrorKind.LIMIT.code))
    limited.add_work(10000)
    assert_equal(limited.import_constructor("Pair").arity(), 2, "exhaustion permits retry")


def run() raises:
    test_imports()
    test_calls()
    test_rigid_headers()
    test_downstream_snapshot()
    print("PASS constructor imports and calls: checked declarations, order, arity, ownership and liveness")


def test_calls() raises:
    var session = Session.open(_core())
    var a = session.declare_type("A")
    var b = session.declare_type("B")
    var empty = session.import_constructor("A")
    assert_equal(empty().node(), a.node(), "nullary call")
    var unary = session.type_constructor("List", 1)
    assert_equal(unary(a).node(), unary.apply([a]).node(), "unary call")
    var pair = session.type_constructor("Pair", 2)
    assert_equal(pair(a, b).node(), pair.apply([a, b]).node(), "two arguments")
    assert_true(pair(a, b).node() != pair(b, a).node(), "argument order is significant")
    var code = -1
    try:
        _ = pair(a)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code))
    var foreign = Session.open(_core())
    code = -1
    try:
        _ = unary(foreign.prop_type())
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.WRONG_KERNEL.code))
    var tx = session.transaction()
    var gone = session.type_constructor("Gone", 0)
    var gone_type = session.declare_type("GoneType")
    tx.discard()
    code = -1
    try:
        _ = gone()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "discarded constructor")
    code = -1
    try:
        _ = unary(gone_type)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "discarded argument")
    session.spend(session.work_remaining())
    code = -1
    try:
        _ = unary(a)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code))
    session.add_work(10000)
    assert_equal(unary(a).format(), "List(A)", "work exhaustion permits retry")


def test_downstream_snapshot() raises:
    var source = Session.open(_core())
    var a = source.declare_type("A")
    var b = source.declare_type("B")
    var unary = source.type_constructor("List", 1)
    var pair = source.type_constructor("Pair", 2)
    var cb = source.class_("C")
    _ = cb.type_var("class_a")
    var c = cb.finish(source.true_())
    source.instance(a, c, source.axiom("A_in_C", c.membership(a)))
    var parameter = source.type_var("member_a", [c])
    source.instance(unary, [[c]], c, source.axiom("List_in_C", c.membership(unary(parameter))))
    var alpha = source.type_var("witness_a")
    var value = source.bound_var("value", alpha)
    var inhabited = source.axiom("inhabited", dag_exists(value, value == value))
    var sb = source.subset("All")
    var beta = sb.type_var("subset_a")
    var x = sb.bound_var("x", beta)
    var subset = sb.finish(dag_lambda(x, x == x), inhabited)
    _ = source.symbol("list_expected", unary(a))
    _ = source.symbol("pair_expected", pair(a, b))
    _ = source.symbol("subset_expected", subset.constructor()(a))
    for name in [String("α.name"), String("ℕ"), String("1type"), String("with space"), String("True"), String("×")]:
        _ = source.type_constructor(name, 0)
    _ = source.symbol("bad symbol", a)
    var base = source.seal()
    var target = Session.open(base)
    var before = _decls_above_core(target)
    var ta = target.import_constructor("A")()
    var tb = target.import_constructor("B")()
    var lists = target.import_constructor("List")
    var pairs = target.import_constructor("Pair")
    var subsets = target.import_constructor("All")
    var work = Budget(1000000)
    # The expected types were declared independently before sealing; read their checked symbol types.
    assert_equal(lists(ta).node(), expr_type(target, target.import_symbol("list_expected"), work).node())
    assert_equal(pairs(ta, tb).node(), expr_type(target, target.import_symbol("pair_expected"), work).node())
    assert_equal(subsets(ta).node(), expr_type(target, target.import_symbol("subset_expected"), work).node())
    assert_equal(subsets.arity(), 1, "generic subset parameter count")
    assert_equal(target.import_constructor("α.name")().format(), "α.name")
    assert_equal(target.import_constructor("ℕ")().format(), "ℕ")
    for name in [String("1type"), String("with space"), String("True"), String("×")]:
        assert_equal(_import_error(target, name), Int(LibErrorKind.UNSUPPORTED.code))
    assert_equal(_import_error(target, "bad symbol"), Int(LibErrorKind.SHAPE.code), "kind precedes display")
    _ = target.of_class(lists(ta), target.import_class("C"))
    assert_equal(_decls_above_core(target), before, "imports, applications and class evidence add no declaration")
    var imported_value = target.import_symbol("subset_expected")
    var bound = target.bound_var("nested", subsets(ta))
    var nested_witness = target.axiom("nested_inhabited", dag_exists(bound, bound == imported_value))
    var nested = target.subset("Nested", dag_lambda(bound, bound == imported_value), nested_witness)
    _ = target.forall_elim(target.cite(nested.rep_abs()), imported_value)
    print("PASS reopened constructors feed checked class membership and subset laws")


def _nodes(session: Session) raises -> UInt32:
    # Include allocated rows after the verified watermark, even when a refusal never settles them.
    var view = session._state[].engine.w[].view()
    return view.counts_at(view.top())[T_NODE]


def test_rigid_headers() raises:
    var session = Session.open(_core(), work=10000000)
    var unary = session.type_constructor("Nested", 1)
    var pair = session.type_constructor("Pair", 2)
    var left = dag_proof(session)
    var a = left.type_var("A")
    var b = left.type_var("B")
    var right = dag_proof(session)
    var foreign = right.type_var("C")
    var aa = unary(unary(a))
    var bb = unary(unary(b))
    var cc = unary(unary(foreign))
    var count = _nodes(session)
    var code = -1
    try:
        _ = pair.apply([aa, cc])
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "apply refuses nested types from different headers")
    assert_equal(_nodes(session), count, "refusal constructs no node")
    count = _nodes(session)
    code = -1
    try:
        _ = pair(aa, cc)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "call refuses nested types from different headers")
    assert_equal(_nodes(session), count)
    assert_equal(pair.apply([aa, bb]).node(), pair(aa, bb).node(), "same-header retry succeeds")
    var u = session.type_var("ordinary_u")
    var v = session.type_var("ordinary_v")
    assert_equal(pair.apply([u, v]).node(), pair(u, v).node(), "ordinary session variables")
    assert_equal(pair.apply([aa, u]).node(), pair(aa, u).node(), "one header may coexist with ordinary variables")
    print("PASS constructor apply/call: nested rigid headers, unchanged node count and retry")


def main() raises:
    run()
