"""Axiom headers retain explicit ordered assumptions, scope and supported Fact lifetime (LG1–LG6).

Facts and instances print their expected statements and axiom summaries; the stored original statement and its
dependency are checked by node.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind
from judgment_shell._ws_handles import Fact, dag_arrow, forall, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_authoring_builders import dag_axiom
from judgment_shell._dag_proof import dag_proof
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def test_axiom_order_closure_and_provenance() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var new = dag_axiom(d, "generic")
    _ = new.type_var("Unused")
    var a = new.type_var("A")
    var dx = new.vars("x y", a)
    var actual = new.finish(dx[0] == dx[0])
    assert_equal(actual.format(), "[axiom] [Unused, A] ⊢ ∀x:A. ∀y:A. x = x\n  axioms: generic", "the axiom's fact")
    assert_equal(actual.statement_node(), forall(dx[0], forall(dx[1], dx[0] == dx[0])).node())
    assert_equal(len(actual.type_params()), 2)
    assert_equal(actual.type_params()[0].format(), "Unused")
    assert_equal(actual.type_params()[1].format(), "A")
    assert_equal(len(actual.axioms()), 1)
    assert_equal(actual.axioms()[0], "generic")
    var original_statement = actual.statement_node()
    var original_text = actual.format()
    var new_use = dag_proof(d)
    var instance = new_use.use(actual, type_args=[d.prop_type(), d.prop_type()], terms=[d.true_(), d.false_()])
    assert_equal(instance.statement().format(), "True = True", "the instance's statement")
    assert_equal(instance.statement().node(), (d.true_() == d.true_()).node())
    assert_equal(instance.axioms()[0], "generic")
    assert_equal(actual.statement_node(), original_statement)
    assert_equal(actual.format(), original_text, "specialization cannot replace the original axiom text")
    var proved = new_use.finish(instance)
    assert_equal(proved.axioms()[0], "generic")
    var unused = dag_axiom(d, "unrelated")
    _ = unused.finish(d.false_())
    assert_equal(len(proved.axioms()), 1, "unrelated assumptions do not contaminate a derived fact")
    assert_equal(actual.format(), original_text)
    var wrong = False
    try:
        _ = new.prop("late")
    except e:
        wrong = e.kind == LibErrorKind.SHAPE
    assert_true(wrong)
    _ = bank.committed()


def test_axiom_all_unused_sorted_and_header_batches() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var class_header = d.class_("C")
    _ = class_header.type_var("c")
    var C = class_header.finish(d.true_())
    var sorted = dag_axiom(d, "sorted")
    var A = sorted.type_var("A", [C])
    var x = sorted.var("x", A)
    var law = sorted.finish(x == x)
    var proof = dag_proof(d)
    var B = proof.type_var("B", [C])
    var b = proof.var("b", B)
    assert_equal(proof.use(law, type_args=[B], terms=[b]).statement().node(), (b == b).node())

    var all = dag_axiom(d, "all_unused")
    _ = all.type_var("First")
    _ = all.type_var("Second")
    var value = all.finish(d.true_())
    assert_equal(value.type_params()[0].format(), "First")
    assert_equal(value.type_params()[1].format(), "Second")
    var use = dag_proof(d)
    assert_equal(use.use(value, type_args=[d.prop_type(), d.prop_type()]).statement().node(), d.true_().node())
    var wrong = False
    try:
        _ = use.use(value, type_args=[d.prop_type()])
    except e:
        wrong = e.kind == LibErrorKind.SHAPE
    assert_true(wrong, "all unused arguments still occupy declared positions")
    var hidden = d.declare_type("Hidden")
    var rows = _rows(d)
    wrong = False
    try:
        _ = use.use(value, type_args=[hidden, d.prop_type()])
    except e:
        wrong = e.kind == LibErrorKind.KERNEL
    assert_true(wrong, "the consuming proof checks an unused argument's captured visibility")
    assert_equal(_rows(d), rows)

    var batch = dag_axiom(d, "batch")
    rows = _rows(d)
    wrong = False
    try:
        _ = batch.props("p p")
    except e:
        wrong = e.kind == LibErrorKind.SHAPE
    assert_true(wrong)
    assert_equal(_rows(d), rows)
    assert_equal(len(batch._header._state[].header), 0)
    var ps = batch.props("p q")
    var fact = batch.finish(ps[0])
    assert_equal(fact.statement_node(), forall(ps[0], forall(ps[1], ps[0])).node())
    _ = bank.committed()


def test_axiom_authored_scope_and_same_header_retry() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var p = d.symbol("P", d.prop_type())
    var early = dag_axiom(d, "early")
    var later = d.symbol("Later", d.prop_type())
    var ignored = d.bound_var("ignored", d.prop_type())
    var erased = dag_lambda(ignored, p)(later)
    assert_equal(erased.node(), p.node())
    for supplied in [later, erased]:
        var rows = _rows(d)
        var refused = False
        try:
            _ = early.finish(supplied)
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "a canonically erased later global is still outside the axiom header")
        assert_equal(_rows(d), rows)
        assert_true(not early._header._state[].finished)
    _ = early.finish(p)
    var local = dag_proof(d)
    var x = local.prop("local")
    var own = dag_axiom(d, "own")
    var hidden_local = dag_lambda(ignored, p)(x)
    var shared = (dag_lambda(x, x) == dag_lambda(x, x)) & x
    for supplied in [x, hidden_local, shared]:
        var rows = _rows(d)
        var refused = False
        try:
            _ = own.finish(supplied)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused)
        assert_equal(_rows(d), rows)
    _ = own.finish(p)
    var abstract = dag_proof(d)
    var A = abstract.type_var("Foreign")
    var a = d.bound_var("a", A)
    var candidate = dag_axiom(d, "rigid")
    var hidden_type = dag_lambda(d.bound_var("f", dag_arrow(A, A)), p)(dag_lambda(a, a))
    var rows = _rows(d)
    var refused = False
    try:
        _ = candidate.finish(hidden_type)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "canonical erasure cannot hide another header's rigid type")
    assert_equal(_rows(d), rows)
    _ = candidate.finish(p)
    var not_prop = dag_axiom(d, "not_prop")
    var function = dag_lambda(ignored, ignored)
    rows = _rows(d)
    refused = False
    try:
        _ = not_prop.finish(function)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    assert_equal(_rows(d), rows)
    _ = not_prop.finish(p)
    _ = bank.committed()


def test_axiom_foreign_stale_empty_header_and_collisions() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var another_bank = DagBank()
    var another_writer = ArcPointer(another_bank.writer())
    checked_bank(another_bank, another_writer)
    var another_view = another_writer[].view()
    var foreign = Session._over(another_bank, another_view, 0, another_view.top(), work=10000000)
    var header = dag_axiom(d, "candidate")
    var rows = _rows(d)
    var refused = False
    try:
        _ = header.finish(foreign.true_())
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused)
    assert_equal(_rows(d), rows)
    var tx = d.transaction()
    var stale = d.symbol("temporary", d.prop_type())
    tx.discard()
    rows = _rows(d)
    refused = False
    try:
        _ = header.finish(stale)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    assert_equal(_rows(d), rows)
    var T = d.type_var("plain")
    var x = d.bound_var("x", T)
    var unbound_type = forall(x, x == x)
    rows = _rows(d)
    refused = False
    try:
        _ = header.finish(unbound_type)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a present empty header forbids inferred undeclared type parameters")
    assert_equal(_rows(d), rows)
    _ = header.finish(d.true_())
    var first = dag_axiom(d, "collision")
    var second = dag_axiom(d, "collision")
    var original = first.finish(d.true_())
    rows = _rows(d)
    refused = False
    try:
        _ = second.finish(d.false_())
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    assert_equal(_rows(d), rows)
    assert_equal(d.fact("collision").statement_node(), original.statement_node())
    assert_true(not second._header._state[].finished)
    _ = another_bank.committed()
    _ = bank.committed()


def test_axiom_captured_canonical_signature() raises:
    """An axiom header keeps the canonical signature its proposition was authored under."""
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var t = d.declare_type("T")
    var da = d.symbol("add", dag_arrow(t, dag_arrow(t, t)))
    var dzero = d.symbol("zero", t)
    var dvalue = d.symbol("value", t)
    var dx = d.bound_var("x", t)
    var dy = d.bound_var("y", t)
    var dz = d.bound_var("z", t)
    var dassoc = d.axiom("assoc", forall(dx, forall(dy, forall(dz, da(da(dx, dy), dz) == da(dx, da(dy, dz))))))
    var dcomm = d.axiom("comm", forall(dx, forall(dy, da(dx, dy) == da(dy, dx))))
    var dunit = d.axiom("unit", forall(dx, da(dzero, dx) == dx))
    var dearly = dvalue == dvalue
    var new = dag_axiom(d, "captured")
    var dordinary = dag_axiom(d, "ordinary_control")
    _ = d.symbol("unrelated", t)
    assert_equal(dordinary.finish(dearly).format(), "[axiom] ⊢ value = value\n  axioms: ordinary_control", "an unrelated later declaration leaves the earlier-authored proposition usable")
    _ = d.acu_operator(da, dzero, dassoc, dcomm, dunit)
    var dfresh = da(dzero, dvalue) == dvalue
    assert_equal(dfresh.node(), dearly.node(), "the new signature erases the authored operator application")
    var rows = _rows(d)
    var refused = False
    try:
        _ = new.finish(dfresh)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "registered-law visibility is separate from ordinary global-head visibility")
    assert_equal(_rows(d), rows)
    assert_true(not new._header._state[].finished)
    assert_equal(new.finish(dearly).format(), "[axiom] ⊢ value = value\n  axioms: assoc, comm, unit, captured", "the same axiom header retries with the earlier-authored proposition")
    var reopened = dag_axiom(d, "fresh_signature")
    _ = reopened.finish(dfresh)
    _ = bank.committed()


def _escaped_axiom() raises -> Fact:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var session = Session._over(bank, view, 0, view.top(), work=10000000)
    var header = dag_axiom(session, "escaped")
    return header.finish(session.true_())


def test_axiom_fact_retention_and_discard() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var escaped = _escaped_axiom()
    assert_equal(escaped.axioms()[0], "escaped")
    var outer = d.transaction()
    var inner = d.transaction()
    var header = dag_axiom(d, "retained")
    _ = header.type_var("Unused")
    var A = header.type_var("A")
    var x = header.var("x", A)
    var original = header.finish(x == x)
    var middle = inner.commit(facts=[original]).facts()[0]
    var retained = outer.commit(facts=[middle]).facts()[0]
    assert_equal(retained.type_params()[0].format(), "Unused")
    assert_equal(retained.type_params()[1].format(), "A")
    var proof = dag_proof(d)
    var instance = proof.use(retained, type_args=[d.prop_type(), d.prop_type()], terms=[d.true_()])
    assert_equal(instance.statement().node(), (d.true_() == d.true_()).node())
    assert_equal(instance.axioms()[0], "retained")
    for expired in [original, middle]:
        var refused = False
        try:
            _ = expired.type_params()
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused)
    var count = d._state[].tables.header_params.size()
    var tx = d.transaction()
    var temporary = dag_axiom(d, "temporary")
    _ = temporary.type_var("Dropped")
    var gone = temporary.finish(d.false_())
    var id = gone.declaration()
    tx.discard()
    assert_equal(d._state[].tables.header_params.size(), count)
    var replacement = dag_axiom(d, "temporary")
    _ = replacement.type_var("Replacement")
    var live = replacement.finish(d.false_())
    assert_equal(live.declaration(), id)
    assert_equal(live.type_params()[0].format(), "Replacement")
    var refused = False
    try:
        _ = gone.type_params()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused)
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
