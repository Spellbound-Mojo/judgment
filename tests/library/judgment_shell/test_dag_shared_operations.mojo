"""Bounded binder freshening, lazy index queries, and shared recipe checking (LG2–LG6)."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank
from judgment_shell import LibErrorKind
from judgment_shell._dag_binder_congruence import _freshen_binder_names
from judgment_shell._dag_index import DiscriminationIndex
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._dag_refinement import hole, recipe
from judgment_shell._theorem_ids import TheoremId
from judgment_shell._ws_handles import Expr, dag_arrow, forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_shared_freshening() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=100000000)
    var A = d.declare_type("A")
    var a = d.symbol("a", A)
    var pair = d.symbol("pair", dag_arrow(A, dag_arrow(A, A)))
    var shared = a
    for _ in range(20):
        shared = pair(shared, shared)
    var proof = dag_theorem(d, "names", a == a)
    var before = len(d._state[].syntax)
    d._state[].budget.remaining = 5000
    var fresh = _freshen_binder_names(proof._state, proof._state[].goals[proof._goal].entry, shared, "opened")
    assert_equal(fresh._row, shared._row, "unchanged authored rows are reused")
    assert_equal(len(d._state[].syntax), before, "sharing avoids exponential display-row allocation")
    d._state[].budget.remaining = 10000000

    var x = d.bound_var("x", A)
    var y = d.bound_var("y", A)
    var body = x == a
    var under_x = forall(x, body)
    var under_y = forall(y, body)
    var combined = under_x & under_y
    fresh = _freshen_binder_names(proof._state, proof._state[].goals[proof._goal].entry, combined, "x")
    ref rows = d._state[].syntax
    var left = rows[fresh._row].args[0]
    var right = rows[fresh._row].args[1]
    var left_body = rows[left].args[0]
    var right_body = rows[right].args[0]
    assert_equal(rows[rows[left].binder].label, "x_1")
    assert_equal(rows[rows[right].binder].label, "y")
    assert_equal(rows[left_body].args[0], rows[left].binder, "bound occurrences use the fresh binder")
    assert_equal(rows[right_body].args[0], x._row, "the same body in another scope retains its free variable")
    assert_equal(fresh.node(), combined.node(), "freshening changes display only")


def test_lazy_index() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=100000000)
    var A = d.declare_type("A")
    var a = d.symbol("a", A)
    var b = d.symbol("b", A)
    var pair = d.symbol("pair", dag_arrow(A, dag_arrow(A, A)))
    var variable = d.bound_var("x", A)
    var target = a
    for _ in range(24):
        target = pair(target, target)
    var index = DiscriminationIndex(d)
    var setup = Budget(100000)
    index.add(d, TheoremId(3), variable, [variable], setup)
    index.add(d, TheoremId(1), b, [], setup)
    var query = Budget(100)
    var found = index.candidates(d, target, query)
    assert_equal(len(found), 1)
    assert_equal(found[0].index, 3, "root wildcard and head rejection do not unfold the target")

    index.add(d, TheoremId(7), pair(variable, a), [variable], setup)
    index.add(d, TheoremId(8), pair(variable, b), [variable], setup)
    var with_a = pair(target, a)
    var with_b = pair(target, b)
    query = Budget(1000)
    found = index.candidates(d, with_a, query)
    assert_equal(len(found), 2)
    assert_equal(found[0].index, 3)
    assert_equal(found[1].index, 7, "a wildcard skips only its subtree, retaining the right sibling")
    query = Budget(1000)
    found = index.candidates(d, with_b, query)
    assert_equal(found[1].index, 8)
    query = Budget(0)
    var refused = False
    try:
        _ = index.candidates(d, with_a, query)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    var foreign = Session()
    var other = foreign.prop("other")
    query = Budget(1000)
    refused = False
    try:
        _ = index.candidates(d, other, query)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "a live foreign target is never interpreted as a local node id")


def test_shared_refinement() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=100000000)
    var P = d.symbol("P", d.prop_type())
    var proof = dag_theorem(d, "shared", implies(P, P))
    var premise = proof.intro("given")
    var leaf = hole("need", P)
    var plan = leaf
    # Project after each shared conjunction, so the checked result stays P at every level.
    for _ in range(18):
        plan = plan.conjoin(plan).left()
    d._state[].budget.remaining = 100000
    var before = d._state[].ws[][].view().top()
    var holes = proof.refine(plan)
    assert_equal(holes.names(), [String("need")])
    assert_true(d._state[].ws[][].view().top() - before < 500, "one checked derivation per unique recipe node")
    d._state[].budget.remaining = 10000000
    var goal = holes["need"]
    goal.exact(premise)
    assert_equal(len(proof.finish().axioms()), 0, "shared holes still require evidence")

    var second = dag_theorem(d, "shared_evidence", implies(P, P))
    var evidence = second.intro("given")
    plan = recipe(evidence)
    for _ in range(14):
        plan = plan.conjoin(plan).right()
    d._state[].budget.remaining = 100000
    _ = second.refine(plan)
    d._state[].budget.remaining = 10000000
    assert_equal(len(second.finish().axioms()), 0)


def run() raises:
    test_shared_freshening()
    test_lazy_index()
    test_shared_refinement()


def main() raises:
    run()
