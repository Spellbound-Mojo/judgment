"""Transactions in a session over a bank snapshot (TD1.12; G6).

A transaction is a child workspace. A commit appends its rows to the
parent and returns replacement handles for what it retains; every other
handle made inside is stale. A discard drops the child and restores the
session's names. The retained facts print their expected text, retained
names survive, and a discarded name is refused with the expected kind
and message.
"""
from judgment_shell import LibError, LibErrorKind
from std.collections import Array
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_AXIOM, DagBank, DagWriter, TheoryId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_snapshots import ImportBase, ImportedLayer, TheoremIdentity, TheoremSource
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Fact, Step
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _id(fill: UInt8) -> TheoremIdentity:
    return TheoremIdentity(Array[UInt8, 32](fill=fill))


struct _Source(TheoremSource):
    # One theorem stating True, from a library.
    def __init__(out self):
        pass

    def resolve(self, names: List[String], mut budget: Budget) raises LibError -> List[TheoremIdentity]:
        return [_id(0x22)]

    def declare(self, wanted: List[TheoremIdentity], mut w: DagWriter, base: ImportBase, mut budget: Budget) raises LibError -> ImportedLayer:
        var seg = w.new_segment(TheoryId(base.theory))
        var name = w.intern_bytes(String("lib.t").as_bytes(), budget)
        var ops: List[UInt32] = [name.index, base.view.core().true_, 0]
        var d = w.declare(DECL_AXIOM, seg, TheoryId(base.theory), Span(ops))
        var layer = ImportedLayer(_id(0x33), "lib")
        layer.decls.append(d.index)
        layer.identities.append(_id(0x11))
        layer.standins[_id(0x11)] = d.index
        layer.providers[_id(0x22)] = d.index
        layer.segment = Optional((seg.index, UInt32(1)))
        return layer^


def _stale(f: Fact) -> Bool:
    try:
        _ = f.declaration()
    except e:
        return e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    return False


def _lookup(d: Session, name: String) -> String:
    """`found` when `d` has a fact `name`, else the refusal's kind and message."""
    try:
        _ = d.fact(name)
    except e:
        return String(e.kind, ": ", e.message)
    return String("found")


def test_commit_and_discard() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    # Commit: a theorem proved inside is retained; its original handle is stale; its name survives.
    var dt = d.transaction()
    var a = d.assume(d.base(), dp, "h")
    var inside = d.prove_step("in_tx", d.imp_intro(a, d.hypothesis(a)))
    var dkept = dt.commit(facts=[inside]).facts()[0]
    assert_equal(dkept.format(), "⊢ p → p", "a retained theorem")
    assert_equal(d.fact("in_tx").format(), "⊢ p → p", "its name survives the commit")
    assert_true(_stale(inside), "a handle made inside a committed transaction and not retained is stale")
    # The retained theorem is usable in the parent: cited, and its citation proved again.
    _ = d.prove_step("again", d.cite(dkept))
    # Discard: an axiom declared inside is gone, by name and by handle.
    var dt2 = d.transaction()
    var tmp = d.axiom("tmp", dp)
    dt2.discard()
    assert_equal(_lookup(d, "tmp"), "NO_MATCH: the snapshot's fact: NO_MATCH: no axiom, theorem or definition named tmp in the snapshot", "a discarded name")
    assert_true(_stale(tmp), "a handle made inside a discarded transaction is stale")
    # A variable's name made inside a discarded transaction is free again.
    var dt3 = d.transaction()
    _ = d.bound_var("v", d.prop_type())
    dt3.discard()
    _ = d.bound_var("v", d.prop_type())
    # The session goes on in the parent after both.
    _ = d.prove_step("after", d.refl(dp))
    _ = bank.committed()


def test_nesting() raises:
    # Scopes close innermost first; an expression made in the outer scope survives the inner one's discard, and the
    # outer commit retains it.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var outer = d.transaction()
    var t = d.declare_type("t")
    var c = d.symbol("c", t)
    var inner = d.transaction()
    var refused = False
    try:
        _ = outer.commit()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "an outer transaction does not close before an inner one")
    _ = d.symbol("e", t)
    inner.discard()
    _ = c.format()
    var kept = outer.commit(exprs=[c])
    assert_equal(kept.expressions()[0].format(), "c", "a retained expression")
    var stale = False
    try:
        _ = c.format()
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "the outer scope's expression handle is stale after its commit")
    _ = d.refl(kept.expressions()[0])
    refused = False
    try:
        inner.discard()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a closed transaction")
    _ = bank.committed()


def test_discarded_import() raises:
    # An import inside a discarded transaction leaves no entry behind: the parent's next declaration takes the id
    # the stand-in had, and must not be taken for it.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var t = d.transaction()
    var inside = d.import_theorem(_Source(), "lib.t")
    var standin = inside.declaration()
    t.discard()
    var ax = d.axiom("ax", p)
    assert_equal(ax.declaration(), standin, "the parent's axiom takes the discarded stand-in's id")
    var text = ax.format()
    assert_true(not text.startswith("[imported]"), String("the axiom is not labelled imported: ", text))
    var again = d.import_theorem(_Source(), "lib.t")
    assert_true(again.declaration() != ax.declaration(), "the re-import declares a fresh stand-in")
    assert_true(Bool(again.imported()), "the fresh stand-in is imported")
    assert_true(not Bool(ax.imported()), "the axiom is not")
    _ = bank.committed()


def test_commit_limit() raises:
    # A budget too small for the commit's adoption refuses it with LIMIT while nothing has changed: the transaction
    # stays open, its handles live, the parent without its declarations; the commit then succeeds with the budget.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var t = d.transaction()
    var ax = d.axiom("ax", p)
    var remaining = d._state[].budget.remaining
    d._state[].budget.remaining = 1
    var refused = False
    try:
        _ = t.commit(facts=[ax])
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused, "the commit is refused for its adoption's charge")
    d._state[].budget.remaining = remaining
    _ = ax.declaration()
    assert_equal(len(d._state[].scopes), 1, "the transaction is still open")
    var kept = t.commit(facts=[ax]).facts()[0]
    assert_true(kept.format().startswith("[axiom] "), "the commit then succeeds")
    _ = bank.committed()


def test_retain_definitions() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var outer = d.transaction()
    var p = d.symbol("p", d.prop_type())
    var inner = d.transaction()
    var params: List[TypeExpr] = [d.type_var("Unused")]
    var generic = d.define("generic", p, transparent=False, header_params=Optional(params^))
    var alias = d.define("alias", p)
    var discarded = d.transaction()
    var stale = d.define("discarded", p)
    discarded.discard()
    var rejected = False
    try:
        _ = inner.commit(definitions=[alias, stale])
    except e:
        rejected = e.kind == LibErrorKind.KERNEL
    assert_true(rejected, "a stale second definition leaves the transaction open")
    var remote = Session._over(bank, view, 0, view.top())
    var foreign = remote.define("remote", remote.true_())
    rejected = False
    try:
        _ = inner.commit(definitions=[generic, foreign])
    except e:
        rejected = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(rejected, "a foreign definition cannot be rebound by a coincident declaration number")
    var inner_equation = generic.equation()
    var kept = inner.commit(definitions=[generic, alias])
    assert_true(_stale(inner_equation), "commit invalidates the original inner handle")
    var live = outer.commit(exprs=[p], definitions=kept.definitions())
    var abstract = live.definitions()[0]
    assert_equal(abstract.equation().type_params()[0].format(), "Unused")
    var symbol = abstract.symbol([d.prop_type()])
    assert_equal(d.cite(abstract.equation()).statement().node(), (symbol == live.expressions()[0]).node())
    assert_equal(live.definitions()[1].symbol().format(), "alias")


def main() raises:
    test_commit_and_discard()
    test_nesting()
    test_discarded_import()
    test_commit_limit()
    test_retain_definitions()
    print("test_ws_session_transactions: ok")
