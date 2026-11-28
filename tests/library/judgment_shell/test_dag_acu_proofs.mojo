"""ACU equality proofs from an operator's laws over the bank session (P5.2: `acu_proofs`).

The operator's laws are stated as axioms, but it has no `acu_operator` declaration, so the kernel does not normalize
it: reversed spines of every length to nine (from the store's ACU tests) are proved equal to one sorted chain, distinct
atoms keep distinct normal forms, a shared subtree reaches the memo twice, a sorted spine of 65 operands is its own
normal form, merge and insertion run directly, a nonunital operator and marked atoms work, and an exhausted proof is
`LIMIT` and leaves no rows (G9).
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_PROOF
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Fact, dag_arrow, compare, forall
from judgment_shell.ws_session import Session
from judgment_shell._dag_acu_proofs import (
    AcuLaws, acu_merge, acu_normalize, acu_right, acu_split,
)
from library.support.dag_identity import checked_bank


def _laws(d: Session, f: Expr, unit: Optional[Expr], kind: TypeExpr, tag: String) raises -> List[Fact]:
    var u = d.bound_var(String(tag, "_u"), kind)
    var v = d.bound_var(String(tag, "_v"), kind)
    var w = d.bound_var(String(tag, "_w"), kind)
    var law = f(f(u, v), w) == f(u, f(v, w))
    var assoc = d.axiom(String(tag, ".assoc"), forall(u, forall(v, forall(w, law))))
    var comm = d.axiom(String(tag, ".comm"), forall(u, forall(v, f(u, v) == f(v, u))))
    var out: List[Fact] = [assoc, comm]
    if unit:
        out.append(d.axiom(String(tag, ".unit_law"), forall(u, f(unit.value(), u) == u)))
    return out^


def _proofs(d: Session) raises -> Int:
    var view = d._state[].ws[][].view()
    return Int(view.counts_at(view.top())[T_PROOF])


def test_acu_proofs() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var op = d.symbol("acu.op", dag_arrow(t, dag_arrow(t, t)))
    var mul = d.symbol("acu.mul", dag_arrow(t, dag_arrow(t, t)))
    var unit = d.symbol("acu.unit", t)
    var atoms = List[Expr]()
    for i in range(9):
        atoms.append(d.symbol(String("acu.atom", i), t))
    var laws = _laws(d, op, unit, t, "acu")
    var plain = _laws(d, mul, None, t, "mul")
    var acu = AcuLaws(op, List[TypeExpr](), unit, laws[0], laws[1], laws[2])
    var base = d.base()
    var budget = Budget(1_000_000_000)
    # The kernel does not normalize the operator: two orders are two terms.
    assert_true(op(atoms[0], atoms[1]).node() != op(atoms[1], atoms[0]).node(), "the kernel keeps both orders")
    for length in range(10):
        var left = unit
        var right = unit
        for i in range(length):
            left = op(left, atoms[i])
            right = op(right, atoms[length - i - 1])
        var p = acu_normalize(d, base, acu, left, budget)
        var q = acu_normalize(d, base, acu, right, budget)
        assert_equal(acu_right(d, p).node(), acu_right(d, q).node(), String("reversed spines of ", length))
        var joined = d.eq_trans(p, d.eq_sym(q))
        assert_equal(joined.statement().node(), (left == right).node(), String("the joined equation of ", length))
    var before = acu_normalize(d, base, acu, atoms[0], budget)
    var after = acu_normalize(d, base, acu, atoms[1], budget)
    assert_true(acu_right(d, before).node() != acu_right(d, after).node(), "distinct atoms")
    # Shared subtrees exercise the memo: the same left child is reached twice.
    var shared = op(atoms[0], atoms[1])
    var twice = op(shared, shared)
    var same = acu_normalize(d, base, acu, twice, budget)
    _ = d.eq_trans(same, d.eq_sym(same))
    # A sorted right spine of one repeated atom has itself as normal form.
    var deep = atoms[0]
    for _ in range(64):
        deep = op(atoms[0], deep)
    var deep_proof = acu_normalize(d, base, acu, deep, budget)
    assert_equal(acu_right(d, deep_proof).node(), deep.node(), "a sorted spine is its own normal form")
    # Merge and insertion directly, on atoms ordered by the structural order.
    var sorted = atoms.copy()
    for i in range(len(sorted)):
        for j in range(len(sorted) - 1 - i):
            if compare(d, sorted[j], sorted[j + 1]) > 0:
                var swap = sorted[j]
                sorted[j] = sorted[j + 1]
                sorted[j + 1] = swap
    var lo = sorted[0]
    var mid = sorted[1]
    var hi = sorted[2]
    var merged = acu_merge(d, base, acu, op(lo, hi), mid, budget)
    assert_equal(merged.statement().node(), (op(op(lo, hi), mid) == op(lo, op(mid, hi))).node(), "a merge")
    var inserted = acu_merge(d, base, acu, hi, op(lo, mid), budget)
    assert_equal(inserted.statement().node(), (op(hi, op(lo, mid)) == op(lo, op(mid, hi))).node(), "an atom merges into a chain")
    var dropped = acu_merge(d, base, acu, unit, op(lo, mid), budget)
    assert_equal(acu_right(d, dropped).node(), op(lo, mid).node(), "the unit drops on the left")
    var dropped_right = acu_merge(d, base, acu, op(lo, mid), unit, budget)
    assert_equal(acu_right(d, dropped_right).node(), op(lo, mid).node(), "and on the right")
    # Marked atoms come first.
    var marked = Dict[UInt32, Bool]()
    marked[hi.node()] = True
    var first = acu_normalize(d, base, acu, op(lo, hi), budget, marked)
    assert_equal(acu_right(d, first).node(), op(hi, lo).node(), "a marked atom comes first")
    var split = acu_split(d, acu, op(lo, hi), budget, marked)
    assert_true(split and split.value()[0].node() == lo.node() and split.value()[1].node() == hi.node(), "a split")
    assert_true(not acu_split(d, acu, mul(lo, hi), budget), "another operator does not split")
    # Without a unit.
    var nonunital = AcuLaws(mul, List[TypeExpr](), None, plain[0], plain[1], None)
    var x = acu_normalize(d, base, nonunital, mul(mul(hi, lo), mid), budget)
    var y = acu_normalize(d, base, nonunital, mul(lo, mul(hi, mid)), budget)
    assert_equal(acu_right(d, x).node(), acu_right(d, y).node(), "a nonunital operator")
    assert_equal(acu_right(d, x).node(), mul(lo, mul(mid, hi)).node(), "its sorted chain")
    # Exhaustion is LIMIT and leaves no rows (G9).
    var spine = unit
    for i in range(9):
        spine = op(spine, atoms[8 - i])
    var rows = _proofs(d)
    var allowances: List[UInt64] = [0, 3, 200]
    for allowance in allowances:
        var poor = Budget(allowance)
        var got = -1
        try:
            _ = acu_normalize(d, base, acu, spine, poor)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "exhaustion is LIMIT")
        assert_equal(_proofs(d), rows, "and leaves no proof rows")
    # The session is usable afterwards.
    _ = acu_normalize(d, base, acu, spine, budget)
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_acu_proofs()
    print("test_dag_acu_proofs: ok")


def main() raises:
    run()
