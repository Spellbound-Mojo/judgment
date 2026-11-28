"""Scoped binder edits agree with the old authoring API and reject escaping or stale evidence."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind, Session, exists, forall, lambda_
from judgment_shell._ws_handles import dag_arrow, dag_exists, forall, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_theorem
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def test_binder_kinds_agree() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var A = s.declare_type("A")
    var dA = d.declare_type("A")
    var a = s.symbol("a", A)
    var da = d.symbol("a", dA)
    var b = s.symbol("b", A)
    var db = d.symbol("b", dA)
    var dx = d.bound_var("x", dA)
    for form in range(3):
        var name = String("binder_", form)
        var old = s.theorem(name)
        var fresh = dag_theorem(d, name)
        var ab = old.given("ab", a == b)
        var dab = fresh.given("ab", da == db)
        var x = old.bound_var("x", A)
        var left = lambda_(x, a) if form == 0 else (forall(x, x == a) if form == 1 else exists(x, x == a))
        var right = lambda_(x, b) if form == 0 else (forall(x, x == b) if form == 1 else exists(x, x == b))
        var dl = dag_lambda(dx, da) if form == 0 else (forall(dx, dx == da) if form == 1 else dag_exists(dx, dx == da))
        var dr = dag_lambda(dx, db) if form == 0 else (forall(dx, dx == db) if form == 1 else dag_exists(dx, dx == db))
        old.goal(left == right)
        fresh.goal(dl == dr)
        var previous = fresh.format()
        var old_body = old.lhs().under("x")
        var body = fresh.lhs().under("x")
        var separate = fresh.lhs().under("x")
        assert_true(body.body()._proof[].identity != fresh._state[].identity)
        assert_true(body.body()._proof[].identity != separate.body()._proof[].identity)
        assert_equal(body.body().context().format(), old_body.body().context().format())
        _ = old_body.body().at(a).rw(ab)
        _ = body.body().at(da).rw(dab)
        assert_equal(body.body().output().format(), old_body.body().output().format())
        assert_equal(fresh.format(), previous, "opening and body edits do not change the parent")
        assert_equal(separate.body().output().format(), separate.body().input().format())
        var rows = _rows(d)
        var refused = False
        try:
            _ = fresh.refl(body.variable())
        except:
            refused = True
        assert_true(refused, "the opened local cannot escape to its parent")
        assert_equal(_rows(d), rows)
        _ = old_body.finish()
        var committed = body.finish()
        assert_equal(committed.expression().format(), old.lhs().expression().format())
        assert_equal(fresh.format(), old.format(), "checked congruence preserves the original binder kind")
        rows = _rows(d)
        refused = False
        try:
            _ = body.finish()
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "finishing twice is refused")
        assert_equal(_rows(d), rows)
        old.rfl()
        fresh.rfl()
        var theorem = fresh.finish()
        assert_equal(theorem.format(), old.finish().format())
        assert_equal(len(theorem.axioms()), 0, "the header premise is discharged and the fresh local abstracted")
    _ = bank.committed()


def test_nested_and_captured_definitions() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var A = d.declare_type("A")
    var a = d.symbol("a", A)
    var x = d.bound_var("x", A)
    var y = d.bound_var("y", A)
    var expression = forall(x, dag_exists(y, (x == a) & (y == a)))
    var parent = dag_theorem(d, "nested", expression == expression)
    var named = parent.define("named", a)
    var outer = parent.lhs().under("x")
    var inner = outer.body().focus().under("y")
    assert_equal(len(inner.body().context().variables()), 3, "definition and both binder locals remain visible")
    _ = inner.body().focus().fold(named, all=True)
    _ = inner.body().at(named, occurrence=1).unfold(named)
    _ = inner.body().at(named).unfold(named)
    _ = inner.finish()
    _ = outer.finish()
    parent.rfl()
    assert_equal(len(parent.finish().axioms()), 0)
    _ = bank.committed()


def test_pointwise_theorem_reuse_in_body() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var A = d.declare_type("A")
    var f = d.symbol("f", dag_arrow(A, A))
    var x = d.bound_var("x", A)
    var law = d.axiom("pointwise", forall(x, f(x) == x))
    var left = dag_lambda(x, f(f(x)))
    var right = dag_lambda(x, x)
    var parent = dag_theorem(d, "pointwise_body", left == right)
    var opened = parent.lhs().under("z")
    var z = opened.variable()
    var first = opened.body().use(law, terms=[f(z)])
    _ = opened.body().focus().rw(first)
    _ = opened.body().focus().to(z, using=law)
    _ = opened.finish()
    parent.rfl()
    var axioms = parent.finish().axioms()
    assert_equal(len(axioms), 1)
    assert_equal(axioms[0], "pointwise")
    _ = bank.committed()


def test_reflexive_body_retains_dependencies() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var x = d.bound_var("x", d.prop_type())
    var dependency = d.axiom("used_reflexivity", P == P)
    for form in range(3):
        var term = dag_lambda(x, P) if form == 0 else (forall(x, P) if form == 1 else dag_exists(x, P))
        var parent = dag_theorem(d, String("reflexive_", form), term == term)
        var body = parent.lhs().under("x")
        _ = body.body().focus().to(P, using=dependency)
        _ = body.finish()
        parent.rfl()
        var axioms = parent.finish().axioms()
        assert_equal(len(axioms), 1, "canonically erased equality must retain the evidence that was used")
        assert_equal(axioms[0], "used_reflexivity")
    _ = bank.committed()


def test_refusals_and_stale_parent() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var x = d.bound_var("x", d.prop_type())
    var term = forall(x, x & P)
    var parent = dag_theorem(d, "refusals", term == term)
    var original = parent.format()
    var rows = _rows(d)
    for operation in range(3):
        var refused = False
        try:
            if operation == 0:
                _ = parent.focus().under()
            elif operation == 1:
                _ = parent.lhs().under("")
            else:
                _ = parent.lhs().under("P")
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "nonbinders and invalid names are refused")
        assert_equal(_rows(d), rows)
        assert_equal(parent.format(), original)
    var opened = parent.lhs().under("x")
    var late = d.axiom("late", P == Q)
    var late_step = d.cite(late)
    rows = _rows(d)
    var refused = False
    try:
        _ = opened.body().at(P).to(Q, using=late_step)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a later cited axiom cannot enter a captured binder body")
    assert_equal(_rows(d), rows)
    assert_equal(parent.format(), original)
    parent.change(term == term)
    rows = _rows(d)
    refused = False
    try:
        _ = opened.finish()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a revised parent invalidates the binder selection")
    assert_equal(_rows(d), rows)
    assert_true(not opened._data[].finished)
    parent.rfl()
    _ = parent.finish()
    _ = bank.committed()


def test_body_fixed_variable_cannot_enter_hypotheses() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var x = d.bound_var("x", d.prop_type())
    var term = forall(x, P)
    var parent = dag_theorem(d, "no_escape", term == term)
    var opened = parent.lhs().under("x")
    var assumption = d.assume(opened._data[].frame, opened.variable() == P)
    var evidence = d.hypothesis(assumption)
    var reversed = d.eq_sym(evidence)
    var original = opened.body().output().format()
    var rows = _rows(d)
    var refused = False
    try:
        _ = opened.body().focus().to(opened.variable(), using=reversed)
    except:
        refused = True
    assert_true(refused, "a fresh condition cannot be smuggled into the captured body frame")
    assert_equal(_rows(d), rows)
    assert_equal(opened.body().output().format(), original)
    _ = opened.finish()
    parent.rfl()
    assert_equal(len(parent.finish().axioms()), 0)
    _ = bank.committed()


def test_opening_freshens_nested_authored_names() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session()
    var A = s.declare_type("A")
    var dA = d.declare_type("A")
    var dx = d.bound_var("x", dA)
    var dz = d.bound_var("z", dA)
    var old = s.theorem("fresh_names")
    var x = old.bound_var("x", A)
    var z = old.bound_var("z", A)
    var old_term = forall(x, forall(z, (x == z) & (z == z)))
    var term = forall(dx, forall(dz, (dx == dz) & (dz == dz)))
    old.goal(old_term == old_term)
    var parent = dag_theorem(d, "fresh_names", term == term)
    var expected = old.lhs().under("z")
    var opened = parent.lhs().under("z")
    assert_equal(opened.body().input().format(), expected.body().input().format(),
                 "nested binder names freshen even in authored equations the kernel erases")
    assert_true(opened.body().input().format().find("z_1") >= 0)
    _ = opened.finish()
    _ = expected.finish()
    parent.rfl()
    old.rfl()
    assert_equal(parent.finish().format(), old.finish().format())
    _ = bank.committed()


def test_truncated_binder_scope_is_stale() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var x = d.bound_var("x", d.prop_type())
    var term = forall(x, x & P)
    var parent = dag_theorem(d, "truncated", term == term)
    var tx = d.transaction()
    var opened = parent.lhs().under("x")
    tx.discard()
    var rows = _rows(d)
    var refused = False
    try:
        _ = opened.finish()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "truncation invalidates the opened fix frame and its body")
    assert_equal(_rows(d), rows)
    assert_true(not opened._data[].finished)
    parent.rfl()
    _ = parent.finish()
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
