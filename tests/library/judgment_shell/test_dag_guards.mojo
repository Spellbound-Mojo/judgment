"""Factored guards over the bank session (P5.2: `guards`).

Normal forms checked against independently built propositions (units,
annihilators, flattening, the structural order, deduplication, idempotence;
excluded middle left alone); both proofs closed, constructive and at the
requested frame; generated guards against an independent oracle; a deep
guard normalized iteratively; a proposition read back as a guard; and
refusals: another session's guard (`WRONG_KERNEL`), a non-proposition atom
(`SHAPE`), an invalid child (`FORMAT`), an atom outside the frame or rolled
back (`KERNEL`), and every allowance short of the measured cost (`LIMIT`).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_derived import _frame_of
from judgment_shell._dag_guards import Guard, _dag_from_term, meaning, normalize
from judgment_shell._ws_handles import Expr, Frame, dag_arrow, compare, implies
from judgment_shell.ws_session import Session
from library.support.rng import SplitMix64
from library.support.dag_identity import checked_bank


def _check(d: Session, frame: Frame, g: Guard, expected: Expr, mut budget: Budget) raises:
    var original = meaning(d, g, budget)
    var proofs = normalize(d, frame, g, budget)
    var actual = meaning(d, proofs.normalized, budget)
    assert_equal(actual.node(), expected.node(), "normal form matches the independently built proposition")
    assert_equal(proofs.forward.statement().node(), implies(original, expected).node(),
                 "the forward proof has the exact advertised implication")
    assert_equal(proofs.backward.statement().node(), implies(expected, original).node(),
                 "the backward proof has the exact advertised implication")
    for proof in [proofs.forward, proofs.backward]:
        assert_equal(_frame_of(d, proof).context(), frame.context(), "normalization keeps the requested frame")
        assert_equal(len(proof.hypotheses()), 0, "all proof-building assumptions are discharged")
        assert_equal(len(proof.axioms()), 0, "neither direction uses any axiom")
    var again = normalize(d, frame, proofs.normalized, budget)
    assert_equal(meaning(d, again.normalized, budget).node(), expected.node(), "normalization is idempotent")


def test_guards() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var a = d.symbol("guard.A", prop)
    var b = d.symbol("guard.B", prop)
    var frame = d.base()
    var truth = d.true_()
    var falsehood = d.false_()
    var budget = Budget(100_000_000)
    # The normal form orders structurally: the expectation reads the same order from compare.
    var first = a if compare(d, a, b) < 0 else b
    var second = b if compare(d, a, b) < 0 else a
    _check(d, frame, Guard.top(d), truth, budget)
    _check(d, frame, Guard.bottom(d), falsehood, budget)
    _check(d, frame, Guard.all_(d, [], budget), truth, budget)
    _check(d, frame, Guard.any_(d, [], budget), falsehood, budget)
    _check(d, frame, Guard.atom(a), a, budget)
    for variant in range(2):
        var conj = variant == 0
        var children: List[Guard] = [Guard.atom(b), Guard.atom(a), Guard.atom(b)]
        var nested = Guard.all_(d, children^, budget) if conj else Guard.any_(d, children^, budget)
        var outer: List[Guard] = [nested^, Guard.top(d) if conj else Guard.bottom(d), Guard.atom(a)]
        var g = Guard.all_(d, outer^, budget) if conj else Guard.any_(d, outer^, budget)
        _check(d, frame, g, (first & second) if conj else (first | second), budget)
        var absorbing: List[Guard] = [Guard.atom(a), Guard.bottom(d) if conj else Guard.top(d),
                                         Guard.atom(b)]
        var h = Guard.all_(d, absorbing^, budget) if conj else Guard.any_(d, absorbing^, budget)
        _check(d, frame, h, falsehood if conj else truth, budget)
    var left = Guard.any_(d, [Guard.atom(b), Guard.atom(a), Guard.bottom(d)], budget)
    var right = Guard.any_(d, [Guard.atom(a), Guard.atom(b)], budget)
    var factored = Guard.all_(d, [left^, right^], budget)
    _check(d, frame, factored, first | second, budget)
    var excluded_middle = Guard.any_(d, [Guard.atom(a), Guard.atom(~a)], budget)
    var result = normalize(d, frame, excluded_middle, budget)
    assert_true(result.normalized.kind() == Guard.ANY and result.normalized.child_count() == 2,
                "excluded middle is not simplified classically")
    # Under a fixed variable: an atom over its local normalizes there.
    var x = d.fix(frame, "X", prop)
    var local = Guard.any_(d, [Guard.atom(x[1]), Guard.bottom(d), Guard.atom(x[1])], budget)
    _check(d, x[0], local, x[1], budget)
    # Accessors.
    var copy = factored.clone(budget)
    assert_equal(copy.kind(), Guard.ALL, "a clone keeps the root")
    assert_equal(copy.child_count(), 2, "and its children")
    var child = copy.child(1, budget)
    assert_equal(child.kind(), Guard.ANY, "a child is copied out")
    assert_equal(child.child(0, budget).atom_term().node(), a.node(), "with its atoms")


def test_from_term() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var a = d.symbol("guard.A", prop)
    var b = d.symbol("guard.B", prop)
    var budget = Budget(10_000_000)
    var term = (a & b) | (d.true_() & (~a | d.false_()))
    var g = _dag_from_term(d, term, budget)
    assert_equal(g.kind(), Guard.ANY, "∨ is ANY")
    assert_equal(meaning(d, g, budget).node(), term.node(), "the guard means the term")
    var right = g.child(1, budget)
    assert_equal(right.kind(), Guard.ALL, "∧ is ALL")
    assert_equal(right.child(0, budget).kind(), Guard.TOP, "True is TOP")
    var inner = right.child(1, budget)
    assert_equal(inner.child(0, budget).kind(), Guard.ATOM, "¬ is opaque")
    assert_equal(inner.child(1, budget).kind(), Guard.BOTTOM, "False is BOTTOM")
    var shared = _dag_from_term(d, (a & b) | (a & b), budget)
    assert_equal(len(shared._nodes), 4, "a shared subterm is one node")
    var deep = a
    for _ in range(500):
        deep = b & deep
    var flat = _dag_from_term(d, deep, budget)
    assert_equal(meaning(d, flat, budget).node(), deep.node(), "a deep proposition is read iteratively")
    var refused = False
    var other = Session._over(bank, view, 0, view.top())
    try:
        _ = _dag_from_term(other, a, budget)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "another session's term is WRONG_KERNEL")


def test_failures() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var other = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var a = d.symbol("guard.A", prop)
    var f = d.symbol("guard.f", dag_arrow(prop, prop))
    var root = d.base()
    var budget = Budget(10_000_000)
    for variant in range(5):
        var got = -1
        try:
            if variant == 0:
                _ = normalize(d, root, Guard.top(other), budget)
            elif variant == 1:
                _ = Guard.all_(d, [Guard.bottom(other)], budget)
            elif variant == 2:
                _ = normalize(d, other.base(), Guard.top(d), budget)
            elif variant == 3:
                _ = normalize(d, root, Guard.atom(f), budget)
            else:
                _ = Guard.atom(a).child(0, budget)
        except e:
            got = Int(e.kind.code)
        var expected = (LibErrorKind.WRONG_KERNEL if variant < 3 else LibErrorKind.SHAPE if variant == 3
                        else LibErrorKind.FORMAT)
        assert_equal(got, Int(expected.code), "guard failures have explicit library kinds")
    var x = d.fix(root, "X", prop)
    var got = -1
    try:
        _ = normalize(d, root, Guard.atom(x[1]), budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "an atom's locals must lie under the frame (SCOPE)")
    var g = Guard.any_(d, [Guard.atom(a), Guard.bottom(d), Guard.atom(a)], budget)
    var measured = Budget(1_000_000)
    _ = normalize(d, root, g, measured)
    var cost = 1_000_000 - measured.remaining
    var allowances: List[UInt64] = [0, 1, cost / 2, cost - 1]
    for allowance in allowances:
        var short = Budget(allowance)
        got = -1
        try:
            _ = normalize(d, root, g, short)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "proof and normalization share one budget")
    var exact = Budget(cost)
    var result = normalize(d, root, g, exact)
    assert_equal(exact.remaining, 0, "the measured exact budget suffices")
    assert_equal(result.normalized.atom_term().node(), a.node(), "and gives the atom")
    var tx = d.transaction()
    var temporary = d.fix(root, "temporary", prop)
    var stale = Guard.atom(temporary[1])
    tx.discard()
    got = -1
    try:
        _ = normalize(d, root, stale, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "a rolled-back atom is stale")
    # The session stays usable after every refusal.
    _check(d, root, Guard.atom(a), a, budget)


def test_generated() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var a = d.symbol("generated.A", prop)
    var b = d.symbol("generated.B", prop)
    var root = d.base()
    var budget = Budget(200_000_000)
    var rng = SplitMix64(149)
    var guards: List[Guard] = [Guard.top(d), Guard.bottom(d), Guard.atom(a), Guard.atom(b)]
    var terms: List[Expr] = [d.true_(), d.false_(), a, b]
    for _ in range(24):
        var left = rng.below(len(guards))
        var right = rng.below(len(guards))
        var conj = rng.below(2) == 0
        var kids: List[Guard] = [guards[left].clone(budget), guards[right].clone(budget)]
        var g = Guard.all_(d, kids^, budget) if conj else Guard.any_(d, kids^, budget)
        var expected = (terms[left] & terms[right]) if conj else (terms[left] | terms[right])
        assert_equal(meaning(d, g, budget).node(), expected.node(), "the meaning agrees with the oracle")
        var result = normalize(d, root, g, budget)
        var normal = meaning(d, result.normalized, budget)
        assert_equal(result.forward.statement().node(), implies(expected, normal).node(),
                     "the forward proof certifies the independently stated source")
        assert_equal(result.backward.statement().node(), implies(normal, expected).node(),
                     "the backward proof certifies the independently stated target")
        for proof in [result.forward, result.backward]:
            assert_equal(len(proof.axioms()), 0, "generated proofs are constructive")
            assert_equal(len(proof.hypotheses()), 0, "and closed")
        guards.append(g^)
        terms.append(expected)
    var deep = Guard.atom(a)
    for _ in range(160):
        deep = Guard.all_(d, [Guard.top(d), deep^], budget)
    var result = normalize(d, root, deep, budget)
    assert_equal(result.normalized.kind(), Guard.ATOM, "a deep guard normalizes with explicit stacks")
    assert_equal(result.normalized.atom_term().node(), a.node(), "to its atom")
    assert_false(result.forward.statement().node() == result.backward.statement().node(), "two directions")


def main() raises:
    test_guards()
    test_from_term()
    test_failures()
    test_generated()
