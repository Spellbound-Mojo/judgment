"""Evidence labels over the bank session (P5.2: `labels`).

A step resting on an axiom and a theorem is labelled with their classes in
code order; an open claim and an exported guard add EXTERNAL and their
attachments, a frame both open and exported once; an unchecked label is empty; an exhausted allowance is a
library limit.

An axiom declared with `profile_axiom` is `PROFILE_AXIOM` (Definition E-1),
one declared with `axiom` stays `UNCLASSIFIED`, and a theorem citing the
former is labelled with it. The class goes with the declaration: a refused
declaration records none; a discarded transaction and a checkout that drop
it leave no class on the declaration that reuses its id; a committed
transaction, a checkout that keeps it, a fork and its merge keep it; a seal
carries it into the snapshot, a session opened over that classifies it the
same, and a second seal extends the first's. A snapshot refuses a profile
axiom that is not an axiom past the core.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_DECL
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell.dependency_class import DependencyClass, EvidenceLevel
from judgment_shell._dag_claims import ClaimSnapshot, ClaimTable, export_claims
from judgment_shell._dag_labels import label, label_unchecked
from judgment_shell._ws_snapshots import Snapshot, _snapshot
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_details import _labels
from judgment_shell._ws_handles import Fact
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_labels() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var r = d.symbol("r", d.prop_type())
    var ax = d.axiom("ax_p", p)
    var thm = d.prove_step("thm_p", d.cite(ax))
    var table = ClaimTable(d)
    var budget = Budget(1_000_000)
    var plain = label(d, table, d.and_intro(d.cite(ax), d.use(d.base(), thm)), budget)
    assert_true(plain.level == EvidenceLevel.CHECKED, "checked")
    var names = List[Int]()
    for c in plain.classes:
        names.append(Int(c.code()))
    assert_true(Int(DependencyClass.THEOREM.code()) in names, "a theorem")
    assert_true(Int(DependencyClass.EXTERNAL.code()) not in names, "no claim")
    for i in range(1, len(plain.classes)):
        assert_true(plain.classes[i - 1].code() < plain.classes[i].code(), "code order")
    assert_equal(len(plain.claims), 0, "no claims")
    # An open claim, then the same exported as a guard.
    var h = d.assume(d.base(), q)
    d.register_claim(h, q, "q?", "smt", "1")
    var open = label(d, table, d.and_intro(d.hypothesis(h), d.cite(ax)), budget)
    assert_equal(len(open.claims), 1, "an open claim")
    var external = False
    for c in open.classes:
        external = external or c == DependencyClass.EXTERNAL
    assert_true(external, "EXTERNAL")
    var exported = export_claims(d, table, d.hypothesis(h), [h], budget)
    var guarded = label(d, table, exported, budget)
    assert_equal(len(guarded.claims), 1, "a guard")
    assert_equal(guarded.claims[0].query, "q?", "its metadata")
    # One frame both open and exported as a guard is listed once (L2.5): under h, r → r ∧ q rests on h, and the
    # guard restored on its implication is h's too.
    var hr = d.assume(h, r)
    var both = d.imp_intro(hr, d.and_intro(d.hypothesis(hr), d.hypothesis(h)))
    var context = table.inspect(d, both, budget).context.copy()
    assert_equal(len(context), 1, "h is open")
    var guards = table.inspect(d, exported, budget).guards.copy()
    assert_equal(len(guards), 1, "h is exported")
    table.restore(d, both, ClaimSnapshot(both.statement(), context^, guards^), budget)
    var snapshot = table.inspect(d, both, budget)
    assert_equal(len(snapshot.context) + len(snapshot.guards), 2, "h in the context and as a guard")
    var once = label(d, table, both, budget)
    assert_equal(len(once.claims), 1, "deduplicated by the original frame")
    assert_equal(once.claims[0].frame, open.claims[0].frame, "h's claim")
    var unchecked = label_unchecked()
    assert_true(unchecked.level == EvidenceLevel.UNCHECKED and len(unchecked.declarations) == 0, "unchecked")
    var zero = Budget(0)
    var got = -1
    try:
        _ = label(d, table, exported, zero)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "bounded")
    _ = bank.committed()


def test_header_inspection_limit() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var params: List[TypeExpr] = [d.type_var("A")]
    var ax = d.axiom("generic", d.true_(), header_params=Optional(params^))
    var decl = ax.declaration()
    var before = d._state[].budget.remaining
    _ = _labels(d._state[], [decl], decl)
    var label_cost = before - d._state[].budget.remaining
    for formatting in range(2):
        # Leave precisely the work for copying the header. Reading its first type must fail.
        d._state[].budget.remaining = 2 + UInt64(formatting) * label_cost
        var refused = False
        try:
            if formatting:
                _ = ax.format()
            else:
                _ = ax.type_params()
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused, "authoring the fact's type consumes the library allowance")
    d._state[].budget.remaining = 1_000_000
    assert_equal(ax.type_params()[0].format(), "A")
    assert_true("[A] ⊢ " in ax.format(), "both operations succeed on the original fact after replenishment")


def _core_snapshot() raises -> Snapshot:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var core_end = UInt64(bank.committed())
    return _snapshot(bank^, w, 0, core_end)


def _class(fact: Fact) raises -> DependencyClass:
    # The class of the fact's own declaration, as its dependencies list it (an axiom assumes itself).
    for dependency in fact.dependencies():
        if dependency.declaration == fact.declaration():
            return dependency.cls
    raise Error("the fact's declaration is not among its dependencies")


def _has(classes: List[DependencyClass], cls: DependencyClass) -> Bool:
    for c in classes:
        if c == cls:
            return True
    return False


def test_profile_axioms() raises:
    var d = Session.open(_core_snapshot())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var g = d.profile_axiom("profile.g", p)
    var u = d.axiom("user.u", q)
    assert_true(_class(g) == DependencyClass.PROFILE_AXIOM, "a profile axiom")
    assert_true(_class(u) == DependencyClass.UNCLASSIFIED, "an ordinary axiom")
    var only: List[String] = ["profile.g"]
    assert_equal(g.axioms(), only, "the row is an axiom's, as `axiom` makes it")
    # A theorem citing the profile axiom: its label has PROFILE_AXIOM and THEOREM, and nothing unclassified.
    var thm = d.prove_step("profile.thm", d.cite(g))
    var table = ClaimTable(d)
    var budget = Budget(1_000_000)
    var cited = label(d, table, d.cite(thm), budget)
    assert_true(_has(cited.classes, DependencyClass.PROFILE_AXIOM), "the theorem's label lists the profile axiom")
    assert_true(_has(cited.classes, DependencyClass.THEOREM), "and the theorem")
    assert_true(not _has(cited.classes, DependencyClass.UNCLASSIFIED), "and no ordinary axiom")
    var mixed = label(d, table, d.and_intro(d.cite(thm), d.cite(u)), budget)
    assert_true(_has(mixed.classes, DependencyClass.PROFILE_AXIOM) and _has(mixed.classes, DependencyClass.UNCLASSIFIED),
                "both classes, side by side")
    # A refused declaration (a used name) records nothing.
    var entries = len(d._state[].tables.provenance)
    var refused = False
    try:
        _ = d.profile_axiom("profile.g", q)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "refused as `axiom` refuses")
    assert_equal(len(d._state[].tables.provenance), entries, "a refused declaration records no class")
    # A discarded transaction drops the class with the declaration: the next declaration reuses its id, unclassified.
    var tx = d.transaction()
    var gone = d.profile_axiom("profile.gone", p).declaration()
    tx.discard()
    var reused = d.axiom("user.reused", p)
    assert_equal(reused.declaration(), gone, "the id is reused")
    assert_true(_class(reused) == DependencyClass.UNCLASSIFIED, "no stale class after a discard")
    # A committed transaction keeps it.
    tx = d.transaction()
    var inner = d.profile_axiom("profile.inner", p)
    var facts: List[Fact] = [inner]
    var kept = tx.commit(facts=facts)
    assert_true(_class(kept.facts()[0]) == DependencyClass.PROFILE_AXIOM, "a committed transaction keeps it")
    # A checkout keeps the profile axioms before the snapshot and drops the later one with its declaration.
    var point = d.snapshot()
    var later = d.profile_axiom("profile.later", p).declaration()
    d.checkout(point)
    assert_true(_class(d.fact("profile.g")) == DependencyClass.PROFILE_AXIOM, "a checkout keeps the earlier class")
    var again = d.axiom("user.again", p)
    assert_equal(again.declaration(), later, "the id is reused")
    assert_true(_class(again) == DependencyClass.UNCLASSIFIED, "no stale class after a checkout")
    # A fork carries the class; a profile axiom declared in it keeps its class through the merge.
    var f = d.fork(work=1_000_000)
    assert_true(_class(f.fact("profile.g")) == DependencyClass.PROFILE_AXIOM, "the fork carries the class")
    var forked = f.profile_axiom("profile.forked", f.symbol("r", f.prop_type()))
    assert_true(_class(forked) == DependencyClass.PROFILE_AXIOM, "a fork's own profile axiom")
    d.merge(f)
    assert_true(_class(d.fact("profile.forked")) == DependencyClass.PROFILE_AXIOM, "the merge keeps it")
    assert_true(_class(d.fact("profile.g")) == DependencyClass.PROFILE_AXIOM, "and the parent's")
    assert_true(_class(d.fact("user.u")) == DependencyClass.UNCLASSIFIED, "an ordinary axiom stays unclassified")
    # A seal carries the classes into the snapshot; a session opened over it classifies them the same.
    var sealed = d.seal()
    assert_equal(len(sealed._profile_axioms), 3, "the snapshot lists the session's three profile axioms")
    var e = Session.open(sealed)
    for name in ["profile.g", "profile.inner", "profile.forked"]:
        assert_true(_class(e.import_fact(name)) == DependencyClass.PROFILE_AXIOM, String(name, " after the seal"))
    for name in ["user.u", "user.reused", "user.again"]:
        assert_true(_class(e.import_fact(name)) == DependencyClass.UNCLASSIFIED, String(name, " after the seal"))
    var sealed_label = label(e, ClaimTable(e), e.cite(e.import_fact("profile.thm")), budget)
    assert_true(_has(sealed_label.classes, DependencyClass.PROFILE_AXIOM), "a sealed theorem's label lists it")
    var before = e.work_remaining()
    var cost = e.fork_cost()
    var ef = e.fork(work=1_000_000)
    assert_equal(before - e.work_remaining(), cost, "a fork charges its cost, the snapshot's profile axioms included")
    assert_true(_class(ef.import_fact("profile.g")) == DependencyClass.PROFILE_AXIOM, "a fork over the snapshot")
    _ = ef^
    # A second seal extends the first's profile axioms with the session's own.
    var second = e.profile_axiom("profile.second", e.symbol("s", e.prop_type()))
    _ = e.axiom("user.second", e.prop("t"))
    _ = second
    var resealed = e.seal()
    assert_equal(len(resealed._profile_axioms), 4, "the earlier three and the session's own")
    var r = Session.open(resealed)
    for name in ["profile.g", "profile.second"]:
        assert_true(_class(r.import_fact(name)) == DependencyClass.PROFILE_AXIOM, String(name, " after two seals"))
    assert_true(_class(r.import_fact("user.second")) == DependencyClass.UNCLASSIFIED, "user.second after two seals")
    # The earlier snapshot is unchanged.
    assert_equal(len(sealed._profile_axioms), 3, "the earlier snapshot keeps its own list")


def test_snapshot_refuses_profile_axioms() raises:
    # propext is an axiom, but the core's; an id past the bank's declarations is no declaration.
    for which in range(2):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        checked_bank(bank, w)
        var core_end = UInt64(bank.committed())
        var view = w[].view()
        var bad = view.core().propext if which == 0 else view.counts_at(view.top())[T_DECL]
        var axioms: List[UInt32] = [bad]
        var refused = False
        try:
            _ = _snapshot(bank^, w, 0, core_end, profile_axioms=axioms^)
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "a snapshot refuses a profile axiom that is not an axiom past the core")


def run() raises:
    """Run the test's checks."""
    test_labels()
    test_header_inspection_limit()
    test_profile_axioms()
    test_snapshot_refuses_profile_axioms()
    print("test_dag_labels: ok")


def main() raises:
    run()
