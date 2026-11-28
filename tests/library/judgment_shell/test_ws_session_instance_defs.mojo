"""Instance definitions in a session over a bank snapshot (K2.7; G6).

A class's overloaded parameter is defined at a type, `op[t] := f`: the
equation prints as expected, and `cite` gives it. A generic instance
definition `op[lst(g)] := append[g]` is accepted, the kernel's `use` of
it at `g := t` concludes `op[lst(t)] = append[t]`, and an overlapping one
is refused by the kernel. A constant that is not overloaded or not at its
declared type, another number of type arguments and an open body are
refused `SHAPE`; a body of another type `KERNEL`. An instance definition made in a discarded
transaction is stale, and the session goes on.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, ProofId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Fact, dag_arrow
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _op(d: Session) raises -> Expr:
    # A class C with one overloaded parameter op : a → a → a.
    var cb = d.class_("C")
    var a = cb.type_var("a")
    var op = cb._parameter("op", dag_arrow(a, dag_arrow(a, a)))
    _ = cb.finish(d.true_())
    return op


def _kind(d: Session, constant: Expr, args: List[TypeExpr], body: Expr) -> Int:
    try:
        _ = d.instance_definition(constant, args, body)
        return -1
    except e:
        return Int(e.kind.code)


def test_instance_definition() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dt = d.declare_type("t")
    var dop = _op(d)
    var df = d.symbol("f", dag_arrow(dt, dag_arrow(dt, dt)))
    var formal = d._import_formal_overloaded("op")
    assert_true(formal.same_as(dop), "lookup recovers the class builder's declared scheme")
    assert_true(not formal.same_as(d.import_symbol("op", [dt])), "an instance differs from its formal scheme")
    var dfact = d.instance_definition(formal, [dt], df)
    assert_equal(dfact.format(), "⊢ op = f", "an instance definition's equation")
    assert_equal(d.cite(dfact).format(), "⊢ op = f", "cited")
    assert_equal(d.import_symbol("op", [dt]).format(), "op", "an overloaded constant's instance")
    var refused = 0
    try:
        _ = d._import_formal_overloaded("f")
    except e:
        refused += Int(e.kind == LibErrorKind.SHAPE)
    try:
        _ = d._import_formal_overloaded("missing")
    except e:
        refused += Int(e.kind == LibErrorKind.NO_MATCH)
    assert_equal(refused, 2)
    _ = bank.committed()


def test_standalone_overload() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("point")
    var a = d.type_var("a")
    var kind = dag_arrow(a, a)
    var probe = d.transaction()
    var first = d.symbol("op", kind, overloaded=True)
    assert_true(first.same_as(d._import_formal_overloaded("op")))
    probe.discard()
    var op = d.symbol("op", kind, overloaded=True)
    var body = d.symbol("f", dag_arrow(t, t))
    var defined = d.instance_definition(op, [t], body)
    assert_equal(d.cite(defined).format(), "⊢ op = f")
    var refused = False
    try:
        _ = d.symbol("op", kind, overloaded=True)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "duplicate registration preserves the original overload")
    assert_true(d._import_formal_overloaded("op").same_as(op))


def test_generic_and_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var u = d.declare_type("u")
    var op = _op(d)
    var lst = d.type_constructor("lst", 1)
    var b = d.type_var("b")
    _ = d.symbol("append", dag_arrow(lst.apply([b]), dag_arrow(lst.apply([b]), lst.apply([b]))))
    var g = d.type_var("g")
    var generic = d.instance_definition(op, [lst.apply([g])], d.import_symbol("append", [g]))
    assert_equal(generic.format(), "[g] ⊢ op = append", "a generic instance definition")
    # The generic definition used at a concrete type: its parameter is g, the type variable of its type argument
    # (Definition S-3), so the kernel's `use` at g := t, decided and checked, concludes op[lst(t)] = append[t]
    # (the session's `use` takes no type arguments yet, so the row is the engine's).
    ref st = d._state[]
    var ops: List[UInt64] = [UInt64(d.base()._context), UInt64(generic._decl), 1, UInt64(t.node()), 0]
    var p = st.engine.nd_row(0x41, ops, st.work)
    _ = d.snapshot()
    var concl = st.engine.w[].view().proof(ProofId(p)).conclusion
    var expected = (d.import_symbol("op", [lst.apply([t])]) == d.import_symbol("append", [t])).node()
    assert_equal(concl.index, expected, "op[lst(t)] = append[t]")
    var h = d.type_var("h")
    var overlap = _kind(d, op, [lst.apply([h])], d.import_symbol("append", [h]))
    assert_equal(overlap, Int(LibErrorKind.KERNEL.code), "an overlapping instance definition")
    var f = d.symbol("f", dag_arrow(t, dag_arrow(t, t)))
    var shape = Int(LibErrorKind.SHAPE.code)
    assert_equal(_kind(d, f, [t], f), shape, "a constant that is not overloaded")
    assert_equal(_kind(d, d.import_symbol("op", [u]), [t], f), shape, "the constant at an instance, not its declared type")
    assert_equal(_kind(d, op, List[TypeExpr](), f), shape, "another number of type arguments")
    var x = d.bound_var("x", t)
    assert_equal(_kind(d, op, [t], x), shape, "an open body")
    var k = d.symbol("k", dag_arrow(u, dag_arrow(u, u)))
    assert_equal(_kind(d, op, [t], k), Int(LibErrorKind.KERNEL.code), "a body of another type")
    # An instance definition made in a discarded transaction is stale; the session goes on.
    var tx = d.transaction()
    var gone = d.instance_definition(op, [t], f)
    tx.discard()
    var stale = False
    try:
        _ = d.cite(gone)
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "an instance definition made in a discarded transaction is stale")
    _ = d.cite(d.instance_definition(op, [t], f))
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_instance_definition()
    test_generic_and_refusals()
    test_standalone_overload()
    print("test_ws_session_instance_defs: ok")


def main() raises:
    run()
