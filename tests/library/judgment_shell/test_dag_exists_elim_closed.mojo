"""Closed existential elimination uses both premises, rejects mismatches, and rolls back a refused derivation."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._dag_derived import exists_elim_closed, fresh_name
from judgment_shell._ws_handles import Expr, Step, dag_arrow, dag_exists, forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_session_state import _EliminationState
from library.support.dag_identity import checked_bank


def test_closed_branch() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var p = d.symbol("P", dag_arrow(t, d.prop_type()))
    var q = d.symbol("Q", d.prop_type())
    var x = d.bound_var("x", t)
    var y = d.bound_var("renamed", t)
    var existence = d.axiom("exists_p", dag_exists(x, p(x)))
    var universal = d.axiom("all_p_q", forall(y, implies(p(y), q)))
    var exists_step = d.cite(existence)
    var branch = d.cite(universal)
    var result = exists_elim_closed(d, exists_step, p, t, branch, q)
    assert_equal(result.statement().node(), q.node(), "the already discharged branch concludes Q")
    var theorem = d.prove_step("closed_elimination", result)
    var axioms = theorem.axioms()
    assert_equal(len(axioms), 2, "both premises' dependencies are retained")
    assert_true("exists_p" in axioms and "all_p_q" in axioms, "the exact two axioms")
    # A surrounding fixed variable is allowed, and the branch's binder need not share the existential's identity.
    var outer = d.fix(d.base(), "outer", t)
    var z = d.fix(outer[0], "witness", t)
    var hz = d.assume(z[0], p(z[1]))
    var under = d.forall_intro(z[0], d.imp_intro(hz, d.eq_refl(hz, outer[1])))
    var scoped = exists_elim_closed(d, exists_step, p, t, under, outer[1] == outer[1])
    assert_equal(scoped.statement().format(), "outer = outer", "an enclosing local remains in scope")
    _ = d.prove_step("scoped_elimination", d.forall_intro(outer[0], scoped))
    _ = bank.committed()


def test_refusals_and_atomicity() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var p = d.symbol("P", dag_arrow(t, d.prop_type()))
    var other_p = d.symbol("Other", dag_arrow(t, d.prop_type()))
    var q = d.symbol("Q", d.prop_type())
    var r = d.symbol("R", d.prop_type())
    var x = d.bound_var("x", t)
    var ax = d.axiom("exists_p", dag_exists(x, p(x)))
    var all_q = d.axiom("all_p_q", forall(x, implies(p(x), q)))
    var all_r = d.axiom("all_p_r", forall(x, implies(p(x), r)))
    var existence = d.cite(ax)
    var branch = d.cite(all_q)
    var mismatch = d.cite(all_r)
    var escaped = d.fix(d.base(), "escaped", t)
    var escaping = escaped[1] == escaped[1]
    var bank2 = DagBank()
    var w2 = ArcPointer(bank2.writer())
    checked_bank(bank2, w2)
    var view2 = w2[].view()
    var foreign = Session._over(bank2, view2, 0, view2.top())
    var foreign_step = foreign.truth(foreign.base())
    var tx = d.transaction()
    var dropped_frame = d.assume(d.base(), q)
    var stale = d.hypothesis(dropped_frame)
    tx.discard()
    var input_nodes = [existence.proof(), branch.proof(), p.node(), q.node(), t.node()]
    for which in range(7):
        var state = _EliminationState(d)
        var got = -1
        try:
            if which == 0:
                _ = exists_elim_closed(d, existence, other_p, t, branch, q)
            elif which == 1:
                _ = exists_elim_closed(d, existence, p, d.prop_type(), branch, q)
            elif which == 2:
                _ = exists_elim_closed(d, existence, p, t, mismatch, q)
            elif which == 3:
                _ = exists_elim_closed(d, existence, p, t, branch, r)
            elif which == 4:
                _ = exists_elim_closed(d, existence, p, t, branch, escaping)
            elif which == 5:
                _ = exists_elim_closed(d, foreign_step, p, t, branch, q)
            else:
                _ = exists_elim_closed(d, stale, p, t, branch, q)
        except e:
            got = Int(e.kind.code)
        if which == 5:
            assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "foreign premise")
        else:
            assert_true(got == Int(LibErrorKind.KERNEL.code) or got == Int(LibErrorKind.SHAPE.code),
                        String("invalid closed elimination ", which))
        state.unchanged(d)
        assert_equal([existence.proof(), branch.proof(), p.node(), q.node(), t.node()], input_nodes,
                     "the original proof, expression and type handles remain usable")
    # Cited branches are sequent steps. A later declaration makes their current-theory base frame new: if a
    # mismatched elimination authors that frame, it must be inside the same rollback scope as its derivation.
    for which in range(2):
        _ = d.symbol(String("later_", which), t)
        var state = _EliminationState(d)
        var got = -1
        try:
            if which == 0:
                _ = exists_elim_closed(d, existence, other_p, t, branch, q)
            else:
                _ = exists_elim_closed(d, existence, p, t, branch, r)
        except e:
            got = Int(e.kind.code)
        assert_true(got == Int(LibErrorKind.KERNEL.code) or got == Int(LibErrorKind.SHAPE.code),
                    "the mismatched branch is refused after a later declaration")
        state.unchanged(d)
        assert_equal([existence.proof(), branch.proof(), p.node(), q.node(), t.node()], input_nodes,
                     "earlier inputs remain usable after a later-declaration refusal")
    # Exhaustion at several stages must discard the transaction, including its internal binders.
    var allowances: List[UInt64] = [0, 1, 8, 32]
    for allowance in allowances:
        var state = _EliminationState(d)
        d._state[].budget = Budget(allowance)
        var got = -1
        try:
            _ = exists_elim_closed(d, existence, p, t, branch, q)
        except e:
            got = Int(e.kind.code)
        d._state[].budget = Budget(UInt64.MAX)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "bounded closed elimination")
        state.unchanged(d)
        assert_equal([existence.proof(), branch.proof(), p.node(), q.node(), t.node()], input_nodes,
                     "LIMIT preserves the original live inputs")
    assert_equal(exists_elim_closed(d, existence, p, t, branch, q).statement().node(), q.node(),
                 "the session remains usable after refusals")
    _ = bank.committed()
    _ = bank2.committed()


def test_fresh_names_are_budgeted() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    for name in ["q", "q_1", "q_2"]:
        _ = d.bound_var(name, d.prop_type())
    var top = d._state[].ws[][].view().top()
    var names = len(d._state[].tables.bound_names)
    # Enough to inspect the first occupied name, but not to search the occupied suffixes for free.
    d._state[].budget = Budget(5)
    var got = -1
    try:
        _ = fresh_name(d, "q")
    except e:
        got = Int(e.kind.code)
    d._state[].budget = Budget(UInt64.MAX)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "each candidate search spends the session allowance")
    assert_equal(d._state[].ws[][].view().top(), top, "a refused name search authors no rows")
    assert_equal(len(d._state[].tables.bound_names), names, "a name search reserves nothing")
    assert_equal(fresh_name(d, "q"), "q_3", "the first available suffix remains deterministic")
    _ = bank.committed()


def run() raises:
    """Run closed-branch behavior and atomic refusal checks."""
    test_closed_branch()
    test_refusals_and_atomicity()
    test_fresh_names_are_budgeted()
    print("test_dag_exists_elim_closed: ok")


def main() raises:
    run()
