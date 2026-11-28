"""Type variables and polymorphic constants in a session over a bank snapshot (G6).

`type_var` gives a type variable (the same name, the same variable). A
constant or a definition declared at a type with a variable is
polymorphic: `import_symbol(name, type_args)` and `Definition.symbol`
give its instances `c[τ̄]`, typed by the kernel, so an instance applies to
arguments of its instance type only. Without type arguments a polymorphic
constant is refused `UNSUPPORTED`; a wrong
number of them is `SHAPE`, an unknown name `NO_MATCH`, a foreign type
`WRONG_KERNEL`. A type variable made in a discarded transaction is stale
when its node was new there.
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
from judgment_shell._ws_handles import Expr, dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _kind(d: Session, name: String, args: List[TypeExpr]) -> Int:
    try:
        _ = d.import_symbol(name, args)
    except e:
        return Int(e.kind.code)
    return -1


def test_instances() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var u = d.declare_type("u")
    var a = d.type_var("a")
    assert_equal(a.format(), "a", "a type variable prints its name")
    assert_equal(d.type_var("a").node(), a.node(), "the same name is the same variable")
    # A polymorphic constant, idf : a → a, and its instances.
    _ = d.symbol("idf", dag_arrow(a, a))
    var c = d.symbol("c", t)
    var k = d.symbol("k", u)
    var at_t = d.import_symbol("idf", [t])
    assert_equal(at_t.format(), "idf", "an instance prints its name")
    assert_equal(at_t(c).format(), "idf(c)", "an instance applies to its instance type")
    var refused = False
    try:
        _ = at_t(k)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "an instance at t does not apply to a u")
    _ = d.import_symbol("idf", [u])(k)
    # A polymorphic definition: ida := λx:a. x.
    var x = d.bound_var("x", a)
    var ida = d.define("ida", dag_lambda(x, x))
    var unsupported = False
    try:
        _ = ida.symbol()
    except e:
        unsupported = e.kind == LibErrorKind.UNSUPPORTED
    assert_true(unsupported, "a polymorphic definition's symbol needs type arguments")
    assert_equal(ida.symbol([t])(c).format(), d.import_symbol("ida", [t])(c).format(), "both routes give one instance")
    # Refusals.
    var none = List[TypeExpr]()
    assert_equal(_kind(d, "idf", none), Int(LibErrorKind.UNSUPPORTED.code), "no type arguments")
    assert_equal(_kind(d, "idf", [t, u]), Int(LibErrorKind.SHAPE.code), "too many type arguments")
    assert_equal(_kind(d, "c", [t]), Int(LibErrorKind.SHAPE.code), "type arguments for a monomorphic constant")
    assert_equal(_kind(d, "nothing", [t]), Int(LibErrorKind.NO_MATCH.code), "an unknown constant")
    var other_bank = DagBank()
    var ow = ArcPointer(other_bank.writer())
    checked_bank(other_bank, ow)
    var oview = ow[].view()
    var e2 = Session._over(other_bank, oview, 0, oview.top())
    var foreign = e2.declare_type("t")
    assert_equal(_kind(d, "idf", [foreign]), Int(LibErrorKind.WRONG_KERNEL.code), "another session's type")
    # The session goes on; a type variable new in a discarded transaction is stale.
    var tx = d.transaction()
    var b = d.type_var("b")
    tx.discard()
    var stale = False
    try:
        _ = b.node()
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "a type variable made in a discarded transaction")
    _ = d.import_symbol("idf", [d.type_var("b")])
    _ = bank.committed()
    _ = other_bank.committed()


def run() raises:
    """Run the test's checks."""
    test_instances()
    print("test_ws_session_poly: ok")


def main() raises:
    run()
