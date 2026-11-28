"""Subset types in a session over a bank snapshot (K2.6; G6).

From `P = λx. x = a` and an axiom `∃x. x = a`, `Singleton` is defined: its
type, `Singleton_abs` and `Singleton_rep`, and its two laws print as
expected, the laws assuming the witness. A law cited is the
closure of its open row, through a `convert` row (LC-21(1)), and `∀E`
instantiates it. An empty name, an open predicate, a predicate that is
not one, a witness of another statement and a used name are refused; a
subset made in a discarded transaction is stale, and the session goes
on.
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
from judgment_shell._ws_handles import Expr, Fact, dag_exists, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _kind(d: Session, name: String, predicate: Expr, inhabited: Fact) -> Int:
    try:
        _ = d.subset(name, predicate, inhabited)
        return -1
    except e:
        return Int(e.kind.code)


def test_singleton() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dA = d.declare_type("A")
    var da = d.symbol("a", dA)
    var dx = d.bound_var("x", dA)
    var dinhabited = d.axiom("inhabited", dag_exists(dx, dx == da))
    var dsingleton = d.subset("Singleton", dag_lambda(dx, dx == da), dinhabited)
    assert_true(not dsingleton.has_symbol_adapters())
    assert_equal(dsingleton.kind().format(), "Singleton", "the type")
    assert_equal(dsingleton.abstraction().format(), "Singleton_abs")
    assert_equal(dsingleton.representation().format(), "Singleton_rep")
    assert_equal(dsingleton.abs_rep().format(), "[assuming 1 axiom] ⊢ ∀value:Singleton. Singleton_abs(Singleton_rep(value)) = value\n  axioms: inhabited", "abs(rep x) = x")
    assert_equal(dsingleton.rep_abs().format(), "[assuming 1 axiom] ⊢ ∀value:A. (λx:A. x = a)(value) = (Singleton_rep(Singleton_abs(value)) = value)\n  axioms: inhabited", "P x = (rep(abs x) = x)")
    # A law cited is the closure of its open row (LC-21(1)), through a convert row; ∀E instantiates it.
    var cited = d.cite(dsingleton.rep_abs())
    assert_equal(cited.format(), "[assuming 1 axiom] ⊢ ∀value:A. (λx:A. x = a)(value) = (Singleton_rep(Singleton_abs(value)) = value)\n  axioms: inhabited", "the cited law is the law")
    _ = d.forall_elim(cited, da)
    _ = d.forall_elim(d.cite(dsingleton.abs_rep()), dsingleton.abstraction()(da))
    _ = bank.committed()


def test_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("A")
    var a = d.symbol("a", t)
    var x = d.bound_var("x", t)
    var p = dag_lambda(x, x == a)
    var inhabited = d.axiom("inhabited", dag_exists(x, x == a))
    var other = d.axiom("other", a == a)
    var shape = Int(LibErrorKind.SHAPE.code)
    var kernel = Int(LibErrorKind.KERNEL.code)
    assert_equal(_kind(d, "", p, inhabited), shape, "an empty name")
    assert_equal(_kind(d, "Open", x == a, inhabited), shape, "an open predicate")
    assert_equal(_kind(d, "NotP", a, inhabited), shape, "not a predicate")
    assert_equal(_kind(d, "Bad", p, other), kernel, "a witness of another statement")
    _ = d.subset("S", p, inhabited)
    assert_equal(_kind(d, "S", p, inhabited), kernel, "a used name")
    # A subset made in a discarded transaction is stale; the session goes on.
    var tx = d.transaction()
    var gone = d.subset("Gone", p, inhabited)
    tx.discard()
    var stale = False
    try:
        _ = gone.kind()
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "a subset made in a discarded transaction is stale")
    _ = d.subset("Gone", p, inhabited).abs_rep().format()
    # Explicit function names; they must be two distinct names.
    var named = d.subset("Model", p, inhabited, abs_name=String("model.abs"), rep_name=String("model.rep"))
    assert_equal(named.abstraction().format(), "model.abs", "the abstraction's name")
    assert_equal(named.representation().format(), "model.rep", "the representation's name")
    assert_true("model.abs(model.rep(value)) = value" in named.abs_rep().format(), named.abs_rep().format())
    var same = -1
    try:
        _ = d.subset("Model2", p, inhabited, abs_name=String("m2"), rep_name=String("m2"))
    except e:
        same = Int(e.kind.code)
    assert_equal(same, shape, "one name for both functions")
    # A name a constant already has is refused before anything is declared, for either function.
    for clash in [(String("model.abs"), String("m3.rep")), (String("m3.abs"), String("model.rep"))]:
        var taken = -1
        try:
            _ = d.subset("Model3", p, inhabited, abs_name=clash[0], rep_name=clash[1])
        except e:
            taken = Int(e.kind.code)
        assert_equal(taken, shape, "a constant's name")
    _ = d.subset("Model3", p, inhabited, abs_name=String("m3.abs"), rep_name=String("m3.rep"))
    _ = bank.committed()


def test_retain_subset_laws() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var carrier = d.declare_type("A")
    var a = d.symbol("a", carrier)
    var x = d.bound_var("x", carrier)
    var witness = d.axiom("inhabited", dag_exists(x, x == a))
    var outer = d.transaction()
    var inner = d.transaction()
    var subset = d.subset("Singleton", dag_lambda(x, x == a), witness)
    var inside = inner.commit(subsets=[subset])
    var saved = outer.commit(subsets=inside.subsets())
    var live = saved.subsets()[0]
    assert_equal(live.constructor().apply([]).node(), live.kind().node())
    var abs_a = live.abstraction()(a)
    var rep_a = live.representation()(abs_a)
    var first = d.forall_elim(d.cite(live.abs_rep()), abs_a)
    var second = d.forall_elim(d.cite(live.rep_abs()), a)
    assert_equal(first.statement().node(), (live.abstraction()(rep_a) == abs_a).node())
    assert_equal(second.statement().node(), ((a == a) == (rep_a == a)).node())
    var stale = False
    try:
        _ = inside.subsets()[0].constructor()
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "the first replacement belongs to the closed outer transaction")


def run() raises:
    """Run the test's checks."""
    test_singleton()
    test_refusals()
    test_retain_subset_laws()
    print("test_ws_session_subsets: ok")


def main() raises:
    run()
