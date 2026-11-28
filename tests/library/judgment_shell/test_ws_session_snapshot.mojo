"""Snapshots, returns to them, and merging a fork back, in a session over a bank snapshot (P5.2; G6, G9).

1. `checkout` returns to a snapshot: handles of every kind made since are stale (`KERNEL`), and stay stale once
   later rows reuse their ids; earlier handles stay live; names and variable names made since are free again. A
   snapshot a later return went below is stale; one is refused with a transaction open or after a later fork
   (`SHAPE`), and another session's is foreign (`WRONG_KERNEL`). `rollback` returns as `checkout` does.
2. `merge` commits a fork into its parent: the fork's facts are found by name in the parent and cited there, its
   declarations resolve there, and the fork is closed: its handles of every kind are stale, foreign to the parent,
   and its operations refused (`SHAPE`). The parent's own handles stay live. A merge is refused (`SHAPE`) with a
   transaction open in either session, for a session that is not the parent's fork, a merged fork, a parent that
   declared or made a variable since the fork, or a variable name both made; a refused merge leaves both sessions
   usable. The fork's variables resolve in the parent's engine to their locals.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_LOCAL
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_transactions import TheorySnapshot, _merge_fork
from judgment_shell._ws_handles import Expr, Fact, Frame, Step
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


struct _Handles(Copyable):
    # One handle of each kind, made in one session.
    var expr: Expr
    var type: TypeExpr
    var fact: Fact
    var step: Step
    var frame: Frame

    def __init__(out self, d: Session, tag: String) raises:
        self.type = d.declare_type(String("t_", tag))
        self.expr = d.symbol(String("p_", tag), d.prop_type())
        self.fact = d.axiom(String("ax_", tag), d.true_())
        self.frame = d.assume(d.base(), self.expr)
        self.step = d.hypothesis(self.frame)


comptime _OK = -1
comptime _NAMES: List[StaticString] = ["expression", "type", "fact", "step", "frame"]


def _read_kinds(h: _Handles) -> List[Int]:
    # Each kind's own reader: `_OK`, or the refusal's kind code, `-3` for a KERNEL refusal that is not G6's.
    var out = List[Int]()
    for k in range(5):
        try:
            if k == 0:
                _ = h.expr.format()
            elif k == 1:
                _ = h.type.format()
            elif k == 2:
                _ = h.fact.declaration()
            elif k == 3:
                _ = h.step.proof()
            else:
                _ = h.frame.context()
            out.append(_OK)
        except e:
            var stale = e.kind != LibErrorKind.KERNEL or "stale handle (G6)" in String(e)
            out.append(Int(e.kind.code) if stale else -3)
    return out^


def _use_kinds(d: Session, h: _Handles) -> List[Int]:
    # Each kind passed to an operation of session `d`: `_OK`, or the refusal's kind code.
    var out = List[Int]()
    for k in range(5):
        try:
            if k == 0:
                _ = d.refl(h.expr)
            elif k == 1:
                _ = d.symbol(String("used_c", k), h.type)
            elif k == 2:
                _ = d.cite(h.fact)
            elif k == 3:
                _ = d.prove_step(String("used_step", k), h.step)
            else:
                _ = d.truth(h.frame)
            out.append(_OK)
        except e:
            out.append(Int(e.kind.code))
    return out^


def _expect(got: List[Int], code: Int, what: String) raises:
    var names = materialize[_NAMES]()
    for k in range(5):
        assert_equal(got[k], code, String(what, ": the ", names[k], " handle"))


def _kind(e: LibError) -> Int:
    return Int(e.kind.code)


def _refused_checkout(d: Session, snap: TheorySnapshot, rollback: Bool = False) -> Int:
    try:
        if rollback:
            d.rollback(snap)
        else:
            d.checkout(snap)
    except e:
        return _kind(e)
    return _OK


def _refused_merge(d: Session, f: Session) -> Int:
    try:
        d.merge(f)
    except e:
        return _kind(e)
    return _OK


def _fact_kind(d: Session, name: String) -> Int:
    try:
        _ = d.fact(name)
    except e:
        return _kind(e)
    return _OK


comptime _KERNEL = Int(LibErrorKind.KERNEL.code)
comptime _SHAPE = Int(LibErrorKind.SHAPE.code)
comptime _WRONG = Int(LibErrorKind.WRONG_KERNEL.code)
comptime _NO_MATCH = Int(LibErrorKind.NO_MATCH.code)


def test_checkout() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var before = _Handles(d, "before")
    var snap = d.snapshot()
    var after = _Handles(d, "after")
    _ = d.bound_var("v", d.prop_type())
    d.checkout(snap)
    _expect(_read_kinds(after), _KERNEL, "made after the snapshot, read after the checkout")
    _expect(_use_kinds(d, after), _KERNEL, "made after the snapshot, used after the checkout")
    _expect(_read_kinds(before), _OK, "made before the snapshot")
    assert_equal(_fact_kind(d, "ax_after"), _NO_MATCH, "a name made after the snapshot is gone")
    assert_equal(_fact_kind(d, "ax_before"), _OK, "a name made before it stays")
    # Names and variable names made since are free again; the dropped ids are reused, the old handles stay stale.
    var again = _Handles(d, "after")
    _ = d.bound_var("v", d.prop_type())
    _expect(_read_kinds(after), _KERNEL, "after later rows reuse their ids")
    _expect(_read_kinds(again), _OK, "remade after the checkout")
    # A snapshot a later return went below is stale; the earlier one can be returned to again.
    var later = d.snapshot()
    _ = _Handles(d, "later")
    d.rollback(snap)
    assert_equal(_refused_checkout(d, later), _KERNEL, "a snapshot a later return went below")
    assert_equal(_refused_checkout(d, snap), _OK, "the same snapshot again")
    _expect(_read_kinds(again), _KERNEL, "made after the snapshot, after a rollback")
    _expect(_read_kinds(before), _OK, "made before the snapshot, after a rollback")
    # Refused: with a transaction open, a snapshot inside one, another session's snapshot, and after a later fork.
    var tx = d.transaction()
    assert_equal(_refused_checkout(d, snap), _SHAPE, "a checkout with a transaction open")
    var inside = False
    try:
        _ = d.snapshot()
    except e:
        inside = e.kind == LibErrorKind.SHAPE
    assert_true(inside, "a snapshot with a transaction open")
    tx.discard()
    var f = d.fork()
    assert_equal(_refused_checkout(f, snap), _WRONG, "another session's snapshot")
    assert_equal(_refused_checkout(d, snap, rollback=True), _SHAPE, "a snapshot taken before a later fork")
    var after_fork = d.snapshot()
    _ = _Handles(d, "after_fork")
    assert_equal(_refused_checkout(d, after_fork), _OK, "a snapshot taken after the fork")
    _ = f.true_()
    _ = bank.committed()


def test_merge() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var mine = _Handles(d, "mine")
    var f = d.fork()
    var theirs = _Handles(f, "theirs")
    var text = theirs.fact.format()
    _ = f.bound_var("fv", f.prop_type())
    # The parent makes rows but no declaration and no variable since the fork.
    _ = d.refl(mine.expr)
    d.merge(f)
    assert_equal(d.fact("ax_theirs").format(), text, "the fork's fact, found by name in the parent")
    _ = d.prove_step("cited", d.cite(d.fact("ax_theirs")))
    assert_equal(d.import_type("t_theirs").format(), "t_theirs", "the fork's type resolves in the parent")
    _ = d.import_symbol("p_theirs")
    _expect(_read_kinds(theirs), _KERNEL, "the merged fork's handle")
    _expect(_use_kinds(d, theirs), _WRONG, "the merged fork's handle passed to the parent")
    _expect(_read_kinds(mine), _OK, "the parent's own handle after the merge")
    var closed = False
    try:
        _ = f.true_()
    except e:
        closed = e.kind == LibErrorKind.SHAPE
    assert_true(closed, "the merged fork is closed")
    assert_equal(_refused_merge(d, f), _SHAPE, "a merged fork again")
    # Variable names made in the fork are taken in the parent; the parent's own stay.
    var taken = False
    try:
        _ = d.bound_var("fv", d.prop_type())
    except e:
        taken = e.kind == LibErrorKind.SHAPE
    assert_true(taken, "the fork's variable name")
    # The engine resolves the fork's variable to its local, translated, without a second local (S2's review, D2).
    ref st = d._state[]
    var b = Budget(UInt64.MAX)
    var fv_name = UInt64(st.engine.w[].intern_bytes(String("fv").as_bytes(), b).index)
    var before = st.engine.w[].view().count[T_LOCAL]()
    _ = st.engine.variable(fv_name, UInt64(st.engine.w[].view().core().prop), b)
    assert_equal(st.engine.w[].view().count[T_LOCAL](), before, "the fork's variable is the engine's after the merge")
    _ = d.axiom("after_merge", d.true_())
    _ = bank.committed()


def test_merge_refused() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var f = d.fork()
    _ = _Handles(f, "f")
    assert_equal(_refused_merge(d, d), _SHAPE, "a session merged into itself")
    # A transaction open in either session; once closed, the merge goes ahead.
    var tx = d.transaction()
    assert_equal(_refused_merge(d, f), _SHAPE, "the parent's transaction open")
    tx.discard()
    var ftx = f.transaction()
    assert_equal(_refused_merge(d, f), _SHAPE, "the fork's transaction open")
    ftx.discard()
    # A fork of the fork is not the parent's.
    var g = f.fork()
    assert_equal(_refused_merge(d, g), _SHAPE, "a grandchild")
    # A variable the parent made since the fork: its frame is off the fork's chain (S2's review, D1).
    var h = d.fork()
    _ = _Handles(h, "h")
    var pv = d.bound_var("pv", d.prop_type())
    assert_equal(_refused_merge(d, h), _SHAPE, "the parent made a variable since the fork")
    _ = d.refl(pv)
    # A variable name both made since the fork.
    _ = f.bound_var("both", f.prop_type())
    _ = d.bound_var("both", d.prop_type())
    assert_equal(_refused_merge(d, f), _SHAPE, "a variable name both made")
    # A second fork merges; the refused merges left the first usable.
    var e2 = d.fork()
    _ = _Handles(e2, "e2")
    assert_equal(_refused_merge(d, e2), _OK, "a second fork merges")
    # The parent declared since the first fork (the second fork's merge): the first is refused, still usable.
    assert_equal(_refused_merge(d, f), _SHAPE, "the parent declared since the fork")
    _ = f.axiom("still", f.true_())
    _ = g.true_()
    _ = bank.committed()


def test_merge_then_checkout() raises:
    # A snapshot taken after the fork returns past the merge: the merged facts are gone, their handles stale.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var early = d.snapshot()
    var f = d.fork()
    var snap = d.snapshot()
    _ = _Handles(f, "theirs")
    d.merge(f)
    var merged = d.fact("ax_theirs")
    d.checkout(snap)
    assert_equal(_fact_kind(d, "ax_theirs"), _NO_MATCH, "the merged name is gone")
    var stale = False
    try:
        _ = merged.declaration()
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "a merged fact's handle after the return")
    assert_equal(_refused_checkout(d, early), _SHAPE, "a snapshot before the fork, after the merge")
    _ = _Handles(d, "afterwards")
    _ = bank.committed()


def test_adopt_branch_precondition() raises:
    # The engine checks its own precondition (S4's review): past the session's pre-checks, a parent that declared
    # since the fork is refused by adopt_branch, not silently overwritten.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    _ = d.declare_type("t")
    var f = d.fork()
    _ = f.axiom("in_fork", f.true_())
    _ = d.axiom("since", d.true_())
    var refused = False
    try:
        _merge_fork(d._state[], f._state[], 0)
    except e:
        refused = "declared since its sibling" in String(e)
    assert_true(refused, "adopt_branch refuses a parent that declared since the fork")


def run() raises:
    """Run the test's checks."""
    test_checkout()
    test_merge()
    test_merge_refused()
    test_merge_then_checkout()
    test_adopt_branch_precondition()
    print("test_ws_session_snapshot: ok")


def main() raises:
    run()
