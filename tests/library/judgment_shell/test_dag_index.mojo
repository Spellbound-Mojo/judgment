"""The discrimination index over the bank session (P5.2: `index`).

Candidates are sorted and duplicate-free; pattern variables, type
variables and ACU-headed nodes are wildcards (an ACU pattern stays a
candidate for its unit); rigid heads filter other constants and
functions; repeated additions add nothing; insertion shares one budget
and a failed one publishes nothing.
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
from judgment_shell._theorem_ids import TheoremId
from judgment_shell._dag_index import DiscriminationIndex
from judgment_shell._ws_handles import Expr, dag_arrow, forall
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _ids(ids: List[TheoremId]) -> List[Int]:
    var out = List[Int]()
    for id in ids:
        out.append(id.index)
    return out^


def test_index() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var a = d.symbol("a", t)
    var b = d.symbol("b", t)
    var unit = d.symbol("unit", t)
    var plus = d.symbol("plus", dag_arrow(t, dag_arrow(t, t)))
    var f = d.symbol("f", dag_arrow(t, t))
    var g = d.symbol("g", dag_arrow(t, t))
    var u = d.bound_var("u", t)
    var v = d.bound_var("v", t)
    var w3 = d.bound_var("w", t)
    var assoc_law = plus(plus(u, v), w3) == plus(u, plus(v, w3))
    var assoc = d.axiom("assoc", forall(u, forall(v, forall(w3, assoc_law))))
    var comm = d.axiom("comm", forall(u, forall(v, plus(u, v) == plus(v, u))))
    var unit_law = d.axiom("unit_law", forall(u, plus(unit, u) == u))
    var before_acu = DiscriminationIndex(d)
    var before_budget = Budget(100_000)
    before_acu.add(d, TheoremId(99), plus(unit, unit), [], before_budget)
    _ = d.acu_operator(plus, unit, assoc, comm, unit_law)
    assert_equal(_ids(before_acu.candidates(d, unit, before_budget)), [99],
                 "registering ACU after indexing conservatively keeps old patterns")
    var alpha = d.type_var("alpha")
    var x = d.fix(d.base(), "x", t)
    var y = d.fix(x[0], "y", t)
    var p = d.fix(y[0], "p", alpha)
    var xs: List[Expr] = [x[1], y[1]]
    var patterns: List[Expr] = [a, x[1], f(x[1]), g(x[1]), plus(x[1], y[1]), f(plus(x[1], y[1]))]
    var budget = Budget(100_000_000)
    var index = DiscriminationIndex(d)
    for i in range(len(patterns) - 1, -1, -1):
        index.add(d, TheoremId(i), patterns[i], xs, budget)
    var expected: List[List[Int]] = [[0, 1, 4], [1, 4], [1, 2, 4, 5], [1, 4]]
    var targets: List[Expr] = [a, unit, f(a), plus(a, b)]
    for i in range(len(targets)):
        var found = _ids(index.candidates(d, targets[i], budget))
        assert_true(found == expected[i], String("the candidates of target ", i))
    var before = len(index.candidates(d, f(a), budget))
    index.add(d, TheoremId(2), patterns[2], xs, budget)
    assert_equal(len(index.candidates(d, f(a), budget)), before, "a repeated addition")
    index.add(d, TheoremId(30), p[1] == p[1], [p[1]], budget)
    assert_true(30 in _ids(index.candidates(d, a == a, budget)), "a type variable skips the target's type")
    var measured = Budget(1_000_000)
    var fresh = DiscriminationIndex(d)
    fresh.add(d, TheoremId(0), patterns[5], xs, measured)
    var cost = 1_000_000 - measured.remaining
    var allowances: List[UInt64] = [0, 1, cost / 2, cost - 1]
    for allowance in allowances:
        var partial = DiscriminationIndex(d)
        var short = Budget(allowance)
        var got = -1
        try:
            partial.add(d, TheoremId(0), patterns[5], xs, short)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "one budget")
        assert_equal(len(partial.candidates(d, f(plus(a, b)), budget)), 0, "nothing published")
    var negative = -1
    try:
        index.add(d, TheoremId(-1), a, xs, budget)
    except e:
        negative = Int(e.kind.code)
    assert_equal(negative, Int(LibErrorKind.FORMAT.code), "a negative id")
    _ = bank.committed()


def test_wide_trie_and_terminal_sets() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("wide.T")
    var terms = List[Expr]()
    for i in range(128):
        terms.append(d.symbol(String("wide.", i), t))
    var index = DiscriminationIndex(d)
    var declarations = UInt64(d._state[].ws[][].view().counts_at(d._state[].ws[][].view().top())[T_DECL])
    var building = Budget(128 * (declarations + 32))
    for i in range(128):
        index.add(d, TheoremId(i), terms[i], [], building)
    var query = Budget(100_000)
    assert_equal(_ids(index.candidates(d, terms[37], query)), [37])
    var x = d.fix(d.base(), "wild", t)[1]
    var wildcard = Budget(1025 * (declarations + 16))
    for i in range(1023, -1, -1):
        index.add(d, TheoremId(10000 + i), x, [x], wildcard)
    index.add(d, TheoremId(10007), x, [x], wildcard)
    var found = _ids(index.candidates(d, terms[37], query))
    assert_equal(len(found), 1025)
    assert_equal(found[0], 37)
    for i in range(1024):
        assert_equal(found[i + 1], 10000 + i)


def run() raises:
    """Run the test's checks."""
    test_index()
    test_wide_trie_and_terminal_sets()
    print("test_dag_index: ok")


def main() raises:
    run()
