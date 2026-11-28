"""Bound variables over bodies with fixed variables.

`forall` binds a variable in a body that holds fixed variables. The
session builds such an expression from the bound variable's copy fixed
on the fixed variables' chain, one per frame, and binding the variable
binds its copies: the statement prints as expected and is proved. A copy is made once per frame; copies of
one variable on two frames of a chain meet as one; a rollback drops a
copy, which is made again; a commit remaps the copies with the rest of the
session's tables. Fixed variables of sibling frames are still refused.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, LocalId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_state import _Marks, _rollback
from judgment_shell._ws_terms import _frame_chain, _index_copies, _on_chain
from judgment_shell._ws_handles import forall
from judgment_shell.ws_session import Session
from judgment_shell._dag_derived import fresh_name, _lies_under
from judgment_shell._ws_replay import _binding_order
from library.support.dag_identity import checked_bank


def test_bound_over_fixed() raises:
    # ∀x. (∀v. v = x) → (∀v. v = x): the inner ∀ binds v over a body holding the fixed x.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dt = d.declare_type("T")
    var fx = d.fix(d.base(), "x", dt)
    var v = d.bound_var("v2", dt)
    var body = forall(v, v == fx[1])
    assert_equal(body.format(), "∀v2:T. v2 = x", "the body binding v over the fixed x")
    var a = d.assume(fx[0], body)
    var general = d.forall_intro(fx[0], d.imp_intro(a, d.hypothesis(a)))
    assert_equal(general.format(), "⊢ ∀x:T. (∀v2:T. v2 = x) → (∀v2:T. v2 = x)", "the theorem proved over it")
    _ = d.prove("mixed", UInt64(general.proof()))
    _ = bank.committed()


def test_copies() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var fx = d.fix(d.base(), "x", t)
    var fy = d.fix(fx[0], "y", t)
    var v = d.bound_var("v", t)
    # One copy per frame: the same mixed expression twice is one node, one copy.
    var first = v == fx[1]
    var again = v == fx[1]
    assert_equal(first.node(), again.node(), "one copy per frame")
    assert_equal(len(d._state[].tables.rebound), 1, "a single copy")
    # Copies of v on two frames of one chain meet as one, under the deeper frame; binding v binds them all.
    var both = first & (v == fy[1])
    assert_equal(forall(v, both).format(), "∀v:T. v = x ∧ v = y", "v bound over x and y")
    # A body whose only fixed variables were copies binds v as itself.
    var closed = forall(v, v == v)
    assert_equal(closed.format(), "∀v:T. v = v", "no fixed variable, no copy needed")
    # Fixed variables of sibling frames still cannot meet.
    var fz = d.fix(d.base(), "z", t)
    var kind = -1
    try:
        _ = (v == fz[1]) & (v == fy[1])
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "sibling frames are refused")
    _ = bank.committed()


def test_rollback_and_commit() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var fx = d.fix(d.base(), "x", t)
    var v = d.bound_var("v", t)
    # A rollback drops a copy made after its mark; the copy is made again when next needed.
    var mark = d.snapshot()
    _ = v == fx[1]
    d.checkout(mark)
    assert_equal(len(d._state[].tables.rebound), 0, "the checkout drops the copy")
    assert_equal(forall(v, v == fx[1]).format(), "∀v:T. v = x", "made again after the checkout")
    # A commit remaps the copies with the session's tables: binding after the commit binds the copy made inside.
    var fy = d.fix(fx[0], "y", t)
    var tx = d.transaction()
    var inside = v == fy[1]
    var kept = tx.commit(exprs=[inside]).expressions().copy()
    assert_equal(forall(v, kept[0]).format(), "∀v:T. v = y", "the copy made inside binds after the commit")
    _ = bank.committed()


def test_frame_chain() raises:
    # The frames from a context to the root, innermost first, with their authored rows: an assumption's proposition,
    # a fixed variable's atom, a bound variable's copy; a rebase has none.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var fx = d.fix(d.base(), "x", t)
    var fy = d.fix(fx[0], "y", t)
    var a = d.assume(fy[0], fx[1] == fy[1])
    var chain = _frame_chain(d._state[], a._context)
    assert_equal(chain[0][0], a._context, "innermost first")
    assert_equal(chain[0][1], 2, "an assumption")
    assert_equal(chain[0][2], d._state[].tables.frame_rows[Int(a._context)], "its proposition")
    assert_equal(chain[1][0], fy[0]._context, "y's frame")
    assert_equal(chain[1][2], fy[1]._row, "y's atom")
    assert_equal(chain[2][0], fx[0]._context, "x's frame")
    assert_equal(chain[2][2], fx[1]._row, "x's atom")
    assert_equal(chain[len(chain) - 1][1], 0, "the base: a rebase, or the empty frame")
    assert_equal(chain[len(chain) - 1][2], -1, "no authored row")
    # A bound variable's copy, fixed under x: its frame's atom is the copy.
    var v = d.bound_var("v", t)
    _ = v == fx[1]
    var copy_frame = UInt32(0)
    for item in d._state[].tables.rebound.items():
        var local = d._state[].syntax[item.value].local
        copy_frame = d._state[].engine.w[].view().local_frame(LocalId(local)).value().index
    var copied = _frame_chain(d._state[], copy_frame)
    assert_equal(copied[0][1], 1, "a fix frame")
    assert_true(copied[0][2] in d._state[].tables.rebound_origin, "the copy's atom")
    assert_equal(copied[1][0], fx[0]._context, "under x's frame")
    _ = bank.committed()


def test_names_after_truncation() raises:
    # A truncation that drops a variable frees its name (G9): an operation that fixed or made a variable and is rolled
    # back to marks before it (a derivation's own `q`, `_exists_intro`'s), or a discarded transaction that did.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var kept = d.fix(d.base(), "k", t)
    _ = d.bound_var("u", t)
    ref st = d._state[]
    var marks = _Marks(st.ws[][].mark(), st.engine.mark())
    _ = d.fix(d.base(), "q", d.prop_type())
    _ = d.bound_var("b", t)
    assert_equal(fresh_name(d, "q"), "q_1", "q is taken")
    _rollback(st, marks)
    assert_equal(fresh_name(d, "q"), "q", "the rollback frees q")
    _ = d.bound_var("q", d.prop_type())
    _ = d.bound_var("b", t)
    assert_equal(fresh_name(d, "k"), "k_1", "a variable fixed before the marks keeps its name")
    assert_equal(fresh_name(d, "u"), "u_1", "and one made before them")
    _ = kept
    var tx = d.transaction()
    _ = d.fix(d.base(), "z", t)
    tx.discard()
    _ = d.fix(d.base(), "z", t)
    _ = bank.committed()


def test_copy_indexes_and_deep_scopes() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top(), work=100_000_000)
    var t = d.declare_type("deep.T")
    var first = d.fix(d.base(), "outer", t)
    var frame = first[0]
    var locals = List[UInt32]()
    for i in range(128):
        var fixed = d.fix(frame, String("level", i), t)
        frame = fixed[0]
        locals.append(d._state[].syntax[fixed[1]._row].local)
    var before = d._state[].budget.remaining
    assert_true(_on_chain(d._state[], first[0]._context, frame._context))
    assert_true(before - d._state[].budget.remaining < 32,
                "ancestry follows jump links")
    _lies_under(d, frame, first[1])
    var sibling = d.fix(first[0], "sibling", t)
    assert_true(not _on_chain(d._state[], sibling[0]._context, frame._context))
    var refused = False
    try:
        _lies_under(d, frame, sibling[1])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "a shallower sibling is outside the chain")
    var reversed = List[UInt32]()
    for i in range(len(locals) - 1, -1, -1):
        reversed.append(locals[i])
    var budget = Budget(128 * 24)
    _binding_order(d._state[].engine.w[].view(), reversed, budget)
    assert_equal(reversed, locals)
    var v = d.bound_var("bound", t)
    var marks = _Marks(d._state[].ws[][].mark(), d._state[].engine.mark())
    _ = v == first[1]
    assert_true(d._state[].tables.rebound_indexed)
    _rollback(d._state[], marks)
    assert_equal(len(d._state[].tables.rebound_copies), 0, "rollback drops stale cache storage")
    assert_equal(len(d._state[].tables.copy_original), 0)
    assert_equal(len(d._state[].tables.rebound_tip), 0)
    var body = v == first[1]
    var expected = forall(v, body).node()
    d._state[].tables._invalidate_copies()
    _index_copies(d._state[])
    assert_equal(forall(v, body).node(), expected, "rebuilding indexes preserves abstraction")
    var child = d.fork(work=1_000_000)
    d.merge(child)
    assert_equal(forall(v, body).node(), expected, "fork translation preserves abstraction")


def run() raises:
    """Run the test's checks."""
    test_bound_over_fixed()
    test_copies()
    test_rollback_and_commit()
    test_frame_chain()
    test_names_after_truncation()
    test_copy_indexes_and_deep_scopes()
    print("test_ws_session_rebound: ok")


def main() raises:
    run()
