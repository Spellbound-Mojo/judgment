"""Captured transformations: old/new behavior, checked dependencies, scope and ownership refusals.

The private Proof.transform wrapper is exercised directly. No BinderFocus or unpublished header/refinement
helpers are required. Expectations come from the old Transformation or the stated logical
premises; no new statement is trusted (LG1/LG2/LG6).
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind, Session, arrow
from judgment_shell._ws_handles import dag_arrow, forall, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_proof, dag_theorem
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def test_transformation_agrees() raises:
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
    var f = s.symbol("f", arrow(A, A))
    var df = d.symbol("f", dag_arrow(dA, dA))
    var old = s.theorem("transformed")
    var new = dag_theorem(d, "transformed")
    var ab = old.given("ab", a == b)
    var dab = new.given("ab", da == db)
    old.goal(f(a) == f(b))
    new.goal(df(da) == df(db))
    var change = old.transform(f(a))
    var fresh = new.transform(df(da))
    var independent = new.transform(df(da))
    assert_true(fresh._proof[].identity != new._state[].identity)
    assert_true(fresh._proof[].identity != independent._proof[].identity, "independent drafts have distinct identities")
    assert_equal(fresh.context().format(), change.context().format(), "captured equality and premise display")
    var target = new.target().format()
    var revision = new._state[].goals[new._goal].revision
    var old_focus = fresh.focus()
    _ = change.at(a).rw(ab)
    _ = fresh.at(da).rw(dab)
    assert_equal(fresh.input().format(), change.input().format())
    assert_equal(fresh.output().format(), change.output().format())
    assert_equal(independent.output().format(), "f(a)", "the other transformation keeps its own output")
    assert_equal(new.target().format(), target)
    assert_equal(new._state[].goals[new._goal].revision, revision, "the parent goal is untouched")
    var stale = False
    try:
        _ = old_focus.expression()
    except e:
        stale = e.kind == LibErrorKind.SHAPE
    assert_true(stale, "an edited transformation invalidates its prior focus")
    var evidence = fresh.evidence()
    assert_equal(evidence.statement().format(), change.evidence().statement().format())
    old.exact(change.evidence())
    new.exact(evidence)
    var theorem = new.finish()
    assert_equal(theorem.format(), old.finish().format())
    assert_equal(len(theorem.axioms()), 0, "the original premise is discharged by the enclosing proof")
    assert_equal(fresh.evidence().statement().format(), "f(a) = f(b)", "the captured draft survives parent finish")
    assert_equal(fresh.use(dab).statement().format(), "a = b")
    assert_equal(len(fresh.context().assumptions()), 1)
    _ = bank.committed()


def test_apply_and_specialize() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var A = d.declare_type("A")
    var a = d.symbol("a", A)
    var f = d.symbol("f", dag_arrow(A, A))
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var x = d.bound_var("x", A)
    var law = d.axiom("conditional", forall(x, implies(P, f(x) == x)))
    var pq = d.axiom("pq", P == Q)
    var hp = d.axiom("hp", P)
    var parent = dag_theorem(d, "applied", Q)
    var change = parent.transform(P)
    _ = change.focus().rw(pq)
    var local = change.apply(d.cite(hp))
    var declared = change.apply(hp)
    assert_equal(local.statement().format(), "Q")
    assert_equal(declared.statement().format(), "Q")
    parent.exact(declared)
    var result = parent.finish()
    var dependencies = result.axioms()
    assert_equal(len(dependencies), 2, "transport retains its equality and premise axioms")
    assert_equal(dependencies[0], "pq")
    assert_equal(dependencies[1], "hp")
    assert_equal(d.cite(hp).statement().format(), "P", "applying the transformation does not mutate the input fact")

    var reasoning = dag_theorem(d, "specialized", f(a) == a)
    var term = reasoning.transform(f(a))
    var before = _rows(d)
    var refused = False
    try:
        _ = term.apply(hp)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "apply requires a proposition transformation")
    assert_equal(_rows(d), before)
    var first = term.use(law, terms=[a], using=[d.cite(hp)])
    var second = term.use(d.cite(law), terms=[a], using=[d.cite(hp)])
    assert_equal(first.statement().format(), "f(a) = a")
    assert_equal(second.statement().format(), first.statement().format(), "Fact and Step use agree")
    _ = term.focus().rw(first)
    reasoning.exact(term.evidence())
    var specialized = reasoning.finish()
    dependencies = specialized.axioms()
    assert_equal(len(dependencies), 2, "conditional specialization retains both checked dependencies")
    assert_equal(dependencies[0], "conditional")
    assert_equal(dependencies[1], "hp")
    _ = bank.committed()


def test_captured_context() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var parent = dag_theorem(d, "generic")
    var A = parent.type_var("A")
    _ = parent.type_var("Unused")
    var x = d.bound_var("bound", A)
    parent.goal(forall(x, x == x))
    var fixed = parent.intro_var("value")
    var abbreviation = parent.define("alias", fixed)
    var definition = parent.defining_eq(abbreviation)
    var change = parent.transform(abbreviation)
    var context = change.context()
    assert_equal(len(context.variables()), 2, "fixed variable and local definition remain in the display chain")
    assert_equal(len(context.assumptions()), 1, "the local defining equation is retained")
    assert_true("type A" in context.format() and "type Unused" in context.format(),
                "captured type-parameter order includes an unused parameter")
    assert_equal(len(change._proof[].params), 2)
    _ = change.focus().rw(change.use(definition))
    assert_equal(change.output().format(), "value")
    parent.rfl()
    _ = parent.finish()
    assert_equal(change.context().format(), context.format().replace("alias = alias", "value = alias"))
    assert_equal(change.use(definition).statement().format(), "alias = value")
    _ = change.evidence()
    _ = bank.committed()


def test_refusals_preserve_state() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var host = dag_theorem(d, "captured", implies(P, P))
    var early = host.transform(P)
    var later = host.intro("later")
    var before = _rows(d)
    var refused = False
    try:
        _ = early.apply(later)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "later assumptions cannot enter an earlier captured frame")
    assert_equal(_rows(d), before)
    assert_equal(len(early.context().assumptions()), 0)
    host.exact(later)
    _ = host.finish()
    before = _rows(d)
    refused = False
    try:
        _ = host.transform(P)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a finished parent cannot start a new transformation")
    assert_equal(_rows(d), before)

    var proof = dag_proof(d)
    var hp = proof.assume(P)
    var wrong = proof.assume(Q)
    var change = proof.transform(P)
    before = _rows(d)
    refused = False
    try:
        _ = change.apply(wrong)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "apply cannot reinterpret evidence of another proposition")
    assert_equal(_rows(d), before)
    assert_equal(change.output().format(), "P")
    assert_equal(change.apply(hp).statement().format(), "P", "a failed apply permits checked retry")

    var late = d.axiom("late", Q)
    before = _rows(d)
    refused = False
    try:
        _ = change.use(late)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a later declared axiom is not in the captured theory")
    assert_equal(_rows(d), before)

    var other_bank = DagBank()
    var other_writer = ArcPointer(other_bank.writer())
    checked_bank(other_bank, other_writer)
    var other_view = other_writer[].view()
    var other = Session._over(other_bank, other_view, 0, other_view.top())
    var alien = other.symbol("alien", other.prop_type())
    before = _rows(d)
    refused = False
    try:
        _ = proof.transform(alien)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "capture rejects another session's expression before authoring its equality")
    assert_equal(_rows(d), before)

    var tx = d.transaction()
    var transient = d.symbol("transient", d.prop_type())
    var temporary = dag_proof(d)
    var expired = temporary.transform(transient)
    tx.discard()
    refused = False
    try:
        _ = expired.evidence()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "an expired captured frame cannot produce evidence")
    _ = other_bank.committed()
    _ = bank.committed()


def test_later_cited_step_is_not_captured() raises:
    """A citation wrapper must not bypass captured-theory visibility, including through a returned Focus.

    This regression also covers the inherited proof-state placement boundary: `_at` must not treat two distinct
    theories as one context merely because their nearest entry frame is empty.
    """
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var parent = dag_theorem(d, "old_theory", P == P)
    var change = parent.transform(P)
    var late = d.axiom("later_premise", P)
    var late_equality = d.axiom("later_equality", P == Q)
    var premise = d.cite(late)
    var equality = d.cite(late_equality)
    var closed = d.eq_refl(d.base(), P)
    var rows = _rows(d)
    var revision = change._proof[].goals[0].revision
    for operation in range(4):
        var refused = False
        try:
            if operation == 0:
                _ = change.use(premise)
            elif operation == 1:
                _ = change.apply(premise)
            elif operation == 2:
                _ = change.focus().to(Q, using=equality)
            else:
                _ = change.use(closed)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, String("a later cited step escaped captured-theory validation in operation ", operation))
        assert_equal(_rows(d), rows, "scope refusal rolls back every attempted row")
        assert_equal(change._proof[].goals[0].revision, revision)
        assert_equal(change.output().format(), "P")
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
