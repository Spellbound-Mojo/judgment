"""Guarded theorem records over the bank session (P5.2: `store`).

An equation fact is indexed by its left side; a guarded fact's guard is
normalized; a polymorphic fact registers and
instantiates at a type; instances and applications at a constant prove the
conclusion; a wrong number of terms, non-`True` evidence for an unguarded
fact and an invalid id are refused. A snapshot's generic fact whose authored
statement a discarded transaction dropped is authored again when registered,
at its own type parameters.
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
from judgment_shell._theorem_ids import TheoremId
from judgment_shell._dag_store import TheoremStore
from judgment_shell._ws_snapshots import _snapshot
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Step, dag_arrow, forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_store() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var a = d.symbol("a", t)
    var f = d.symbol("f", dag_arrow(t, t))
    var p = d.symbol("P", dag_arrow(t, d.prop_type()))
    var q = d.symbol("Q", dag_arrow(t, d.prop_type()))
    var r = d.symbol("R", dag_arrow(t, d.prop_type()))
    var x = d.bound_var("x", t)
    var fx = d.axiom("fx", forall(x, f(x) == x))
    var y = d.bound_var("y", t)
    var pr = d.axiom("pr", forall(y, implies(p(y), r(y))))
    var z = d.bound_var("z", t)
    var pqr = d.axiom("pqr", forall(z, implies(p(z) & q(z), r(z))))
    var pa = d.axiom("pa", p(a))
    var alpha = d.type_var("alpha")
    var g = d.bound_var("g", alpha)
    var refl = d.axiom("refl", forall(g, g == g))
    var budget = Budget(10_000_000)
    var store = TheoremStore(d)
    var none = Optional[Step](None)
    var eq_id = store.register(d, fx, none, budget)
    var pr_id = store.register(d, pr, none, budget)
    var pqr_id = store.register(d, pqr, none, budget)
    # A polymorphic fact: registered at its own type parameters, instantiated at the caller's or its own.
    var refl_id = store.register(d, refl, none, budget)
    var at_t: List[TypeExpr] = [t]
    var on_a: List[Expr] = [a]
    assert_equal(store.instantiate(d, refl_id, d.base(), at_t, on_a, budget).statement().format(), "a = a",
                 "a polymorphic instance")
    var found = store.candidates(d, f(a), budget)
    var hit = False
    for id in found:
        hit = hit or id.index == eq_id.index
    assert_true(hit, "indexed by the left side")
    var record = store.get(pqr_id, budget)
    assert_true(record.guarded and len(record.variables) == 1, "a guarded record")
    var types = List[TypeExpr]()
    var at_a: List[Expr] = [a]
    assert_equal(store.instantiate(d, eq_id, d.base(), types, at_a, budget).statement().format(), "f(a) = a",
                 "an unguarded instance")
    var applied = store.apply(d, pr_id, d.base(), types, at_a, d.cite(pa), budget)
    assert_equal(applied.statement().format(), "R(a)", "applied")
    _ = d.prove_step("ra", applied)
    var guarded = store.instantiate(d, pqr_id, d.base(), types, at_a, budget)
    assert_true(guarded.statement().node() != d.true_().node(), "a normalized guard instance")
    var got = -1
    try:
        _ = store.instantiate(d, eq_id, d.base(), types, List[Expr](), budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "every term parameter")
    got = -1
    try:
        _ = store.apply(d, eq_id, d.base(), types, at_a, d.cite(pa), budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "True evidence for an unguarded fact")
    var truth = store.apply(d, eq_id, d.base(), types, at_a, d.truth(d.base()), budget)
    assert_equal(truth.statement().format(), "f(a) = a", "with True")
    got = -1
    try:
        _ = store.get(TheoremId(9), budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "an invalid id")
    _ = bank.committed()


def test_snapshot_generic() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var core_end = UInt64(bank.committed())
    var lib = Session.open(_snapshot(bank^, w, 0, core_end))
    var alpha = lib.type_var("alpha")
    var g = lib.bound_var("g", alpha)
    _ = lib.axiom("refl", forall(g, g == g))
    var d = Session.open(lib.seal())
    var t = d.declare_type("T")
    var a = d.symbol("a", t)
    # Imported inside a transaction, so the discard drops its authored statement; the handle stays valid.
    var tx = d.transaction()
    var refl = d.import_fact("refl")
    tx.discard()
    var budget = Budget(10_000_000)
    var store = TheoremStore(d)
    var id = store.register(d, refl, Optional[Step](None), budget)
    var at_t: List[TypeExpr] = [t]
    var on_a: List[Expr] = [a]
    assert_equal(store.instantiate(d, id, d.base(), at_t, on_a, budget).statement().format(), "a = a",
                 "a snapshot's generic fact, authored again")


def run() raises:
    """Run the test's checks."""
    test_store()
    test_snapshot_generic()
    print("test_dag_store: ok")


def main() raises:
    run()
