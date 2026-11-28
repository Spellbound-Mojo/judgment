"""Support antichains and guard activation over the bank session (P5.2: `supports`).

Random insertion sequences keep an antichain of inserted sets (A14) whose
witnesses state exactly their obligations; the bucket's disjunction proof
matches an independently built statement; the bound is enforced and its
eviction independent of insertion order; refusals keep their kinds and
publish nothing: a misstated witness (`SHAPE`), a negative bound (`FORMAT`),
another session's handles (`WRONG_KERNEL`), a rolled-back witness or an
obligation outside the witness's frame (`KERNEL`), and every allowance short
of the measured cost (`LIMIT`). Activation completes conjunctions, single
disjuncts and whole evidence, at the requested frame.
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
from judgment_shell._dag_guards import Guard
from judgment_shell._dag_supports import Activation, SupportBucket, SupportEntry
from judgment_shell._ws_handles import Expr, Frame, compare, implies
from judgment_shell.ws_session import Session
from library.support.rng import SplitMix64
from library.support.dag_identity import checked_bank


def _terms(d: Session, atoms: List[Expr], mask: Int) raises -> List[Expr]:
    # The masked atoms in structural order, sorted independently of the module.
    var result = List[Expr]()
    for i in range(len(atoms)):
        if mask & (1 << i):
            result.append(atoms[i])
    for i in range(1, len(result)):
        var t = result[i]
        var j = i
        while j > 0 and compare(d, result[j - 1], t) > 0:
            result[j] = result[j - 1]
            j -= 1
        result[j] = t
    return result^


def _conjunction(d: Session, obligations: List[Expr]) raises -> Expr:
    if len(obligations) == 0:
        return d.true_()
    var result = obligations[len(obligations) - 1]
    for i in range(len(obligations) - 2, -1, -1):
        result = obligations[i] & result
    return result


def _entry(d: Session, frame: Frame, atoms: List[Expr], mask: Int) raises -> SupportEntry:
    var obligations = _terms(d, atoms, mask)
    var h = d.assume(frame, _conjunction(d, obligations))
    var witness = d.imp_intro(h, d.truth(h))
    return SupportEntry(obligations^, witness)


def _mask_of(atoms: List[Expr], obligations: List[Expr]) raises -> Int:
    var mask = 0
    for obligation in obligations:
        for i in range(len(atoms)):
            if obligation.node() == atoms[i].node():
                mask |= 1 << i
    return mask


def test_supports() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var atoms: List[Expr] = [d.symbol("support.A", prop), d.symbol("support.B", prop),
                                d.symbol("support.C", prop)]
    var root = d.base()
    var truth = d.true_()
    var budget = Budget(100_000_000)
    var rng = SplitMix64(173)
    for _ in range(8):
        var bucket = SupportBucket(truth, 20)
        var inserted = List[Int]()
        for _ in range(12):
            var mask = rng.below(7) + 1
            inserted.append(mask)
            _ = bucket.insert(d, _entry(d, root, atoms, mask), budget)
            var retained = bucket.entries(budget)
            for i in range(len(retained)):
                var m = _mask_of(atoms, retained[i].obligations)
                var was_inserted = False
                for original in inserted:
                    was_inserted = was_inserted or original == m
                assert_true(was_inserted, "A14: no retained obligation set was invented by dropping obligations")
                var stated = implies(_conjunction(d, retained[i].obligations), truth)
                assert_equal(retained[i].witness.statement().node(), stated.node(),
                             "every retained witness has exactly its obligations")
                for j in range(i):
                    var n = _mask_of(atoms, retained[j].obligations)
                    assert_true((m & n) != m and (m & n) != n, "retained sets form an antichain")
            for original in inserted:
                var covered = False
                for candidate in retained:
                    var m = _mask_of(atoms, candidate.obligations)
                    covered = covered or (m & original) == m
                assert_true(covered, "every inserted set contains a retained set without eviction")
        var retained = bucket.entries(budget)
        var disjunction = d.false_()
        for i in range(len(retained) - 1, -1, -1):
            var branch = _conjunction(d, retained[i].obligations)
            disjunction = branch if i == len(retained) - 1 else branch | disjunction
        var proof = bucket.disjunction_proof(d, root, budget)
        assert_equal(proof.statement().node(), implies(disjunction, truth).node(),
                     "the bucket proves its independently stated disjunction")
        assert_equal(len(proof.hypotheses()), 0, "the disjunction proof is closed")
        assert_equal(len(proof.axioms()), 0, "and constructive")
    var bounded = SupportBucket(truth, 2)
    var reverse = SupportBucket(truth, 2)
    for i in range(3):
        _ = bounded.insert(d, _entry(d, root, atoms, 1 << i), budget)
        _ = reverse.insert(d, _entry(d, root, atoms, 1 << (2 - i)), budget)
    var left = bounded.entries(budget)
    var right = reverse.entries(budget)
    assert_true(len(left) == 2 and len(right) == 2, "the bound is enforced")
    for i in range(2):
        assert_equal(left[i].obligations[0].node(), right[i].obligations[0].node(),
                     "eviction is independent of insertion order for incomparable supports")
    # The retained singletons are the two structurally smallest, in that order.
    assert_true(compare(d, left[0].obligations[0], left[1].obligations[0]) < 0, "entries follow structural order")
    var invalid = _entry(d, root, atoms, 1)
    invalid.obligations = []
    var got = -1
    try:
        _ = bounded.insert(d, invalid, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "a witness cannot advertise fewer obligations")
    var empty = SupportBucket(truth, 0)
    assert_false(empty.insert(d, _entry(d, root, atoms, 0), budget), "a zero bound retains no opportunities")
    assert_equal(len(empty.entries(budget)), 0, "and publishes none")
    assert_equal(empty.disjunction_proof(d, root, budget).statement().node(),
                 implies(d.false_(), truth).node(), "an empty bucket proves False implies the conclusion")
    # A support at a fixed variable's frame mentions its local; its disjunction is proved there.
    var x = d.fix(root, "X", prop)
    var local = SupportBucket(x[1], 1)
    var h = d.assume(x[0], x[1])
    assert_true(local.insert(d, SupportEntry([x[1]], d.imp_intro(h, d.hypothesis(h))), budget),
                "a support under a fixed variable is retained")
    var at = local.disjunction_proof(d, x[0], budget)
    assert_equal(at.statement().node(), implies(x[1], x[1]).node(), "and proved at its frame")
    assert_equal(_frame_of(d, at).context(), x[0].context(), "at the requested frame")


def test_activation() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var p = d.symbol("supports.P", prop)
    var q = d.symbol("supports.Q", prop)
    var root = d.base()
    var budget = Budget(10_000_000)
    var hp = d.assume(root, p)
    var hq = d.assume(hp, q)
    var pp = d.hypothesis(hp)
    var qq = d.hypothesis(hq)
    # TOP and empty ALL are active at construction.
    var top = Activation(d, Guard.top(d), root, budget)
    assert_equal(top.evidence(d, budget).value().statement().node(), d.true_().node(), "TOP is active")
    var none = Activation(d, Guard.all_(d, [], budget), root, budget)
    assert_true(Bool(none.evidence(d, budget)), "an empty conjunction is active")
    var nothing = Activation(d, Guard.any_(d, [], budget), root, budget)
    assert_false(Bool(nothing.evidence(d, budget)), "an empty disjunction is not")
    # A conjunction needs every child; evidence from an ancestor frame moves to the activation frame.
    var both = Activation(d, Guard.all_(d, [Guard.atom(p), Guard.atom(q)], budget), hq, budget)
    assert_false(Bool(both.offer(d, 0, pp, budget)), "the first child remains pending")
    var whole = both.offer(d, 1, qq, budget)
    assert_equal(whole.value().statement().node(), (p & q).node(), "both children prove the conjunction")
    assert_equal(_frame_of(d, whole.value()).context(), hq.context(), "at the activation frame")
    # A disjunction needs one child.
    var either = Activation(d, Guard.any_(d, [Guard.atom(q), Guard.atom(p)], budget), hp, budget)
    var one = either.offer(d, 1, pp, budget)
    assert_equal(one.value().statement().node(), (q | p).node(), "one disjunct proves the disjunction")
    assert_equal(either.evidence(d, budget).value().statement().node(), (q | p).node(), "and is retained")
    # Whole-disjunction evidence suffices without choosing a disjunct (A13).
    var direct = Activation(d, Guard.any_(d, [Guard.atom(p), Guard.atom(q)], budget), hq, budget)
    var hd = d.assume(hq, p | q)
    var proof = d.hypothesis(hd)
    var got = -1
    try:
        _ = direct.offer_whole(d, proof, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "evidence below the activation frame is refused")
    var outer = Activation(d, Guard.any_(d, [Guard.atom(p), Guard.atom(q)], budget), hd, budget)
    assert_equal(outer.offer_whole(d, proof, budget).value().statement().node(), (p | q).node(),
                 "whole evidence activates")
    got = -1
    try:
        _ = outer.offer(d, 0, qq, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "evidence for another child is refused")


def test_failures() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var other = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var p = d.symbol("supports.P", prop)
    var root = d.base()
    var truth = d.true_()
    var hp = d.assume(root, p)
    var pp = d.hypothesis(hp)
    var witness = d.imp_intro(hp, d.truth(hp))
    var incoming = SupportEntry([p], witness)
    var budget = Budget(10_000_000)
    var foreign_root = other.base()
    var foreign = other.truth(foreign_root)
    var bucket = SupportBucket(truth, 2)
    var got = -1
    try:
        _ = SupportBucket(truth, -1)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "negative bounds are FORMAT")
    for variant in range(3):
        got = -1
        try:
            if variant == 0:
                _ = bucket.insert(other, incoming, budget)
            elif variant == 1:
                _ = bucket.insert(d, SupportEntry([p], foreign), budget)
            else:
                _ = bucket.disjunction_proof(d, foreign_root, budget)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "support ownership is explicit")
    # An obligation outside the witness's frame is refused before its statement is compared.
    var x = d.fix(root, "X", prop)
    got = -1
    try:
        _ = bucket.insert(d, SupportEntry([x[1]], witness), budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "an obligation must lie under the witness's frame (SCOPE)")
    var measured = Budget(100_000)
    _ = bucket.insert(d, incoming, measured)
    var cost = 100_000 - measured.remaining
    var allowances: List[UInt64] = [0, 1, cost / 2, cost - 1]
    for allowance in allowances:
        var fresh = SupportBucket(truth, 2)
        var short = Budget(allowance)
        got = -1
        try:
            _ = fresh.insert(d, incoming, short)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "support insertion uses the shared budget")
        assert_equal(len(fresh.entries(budget)), 0, "failed insertion publishes no support")
    var exact = Budget(cost)
    var fresh = SupportBucket(truth, 2)
    assert_true(fresh.insert(d, incoming, exact), "the measured exact budget suffices")
    var active = Activation(d, Guard.all_(d, [Guard.atom(p), Guard.atom(p)], budget), hp, budget)
    assert_false(Bool(active.offer(d, 0, pp, budget)), "the first child remains pending")
    var short = Budget(0)
    got = -1
    try:
        _ = active.offer(d, 1, pp, short)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "activation work is budgeted")
    assert_false(Bool(active.evidence(d, budget)), "failed activation publishes no whole proof")
    assert_true(Bool(active.offer(d, 1, pp, budget)), "retry can complete the retained first child")
    for variant in range(4):
        got = -1
        try:
            if variant == 0:
                _ = active.offer(d, -1, pp, budget)
            elif variant == 1:
                _ = active.offer(d, 2, pp, budget)
            elif variant == 2:
                _ = active.offer_whole(d, foreign, budget)
            else:
                _ = Activation(d, Guard.top(other), root, budget)
        except e:
            got = Int(e.kind.code)
        var expected = LibErrorKind.FORMAT if variant < 2 else LibErrorKind.WRONG_KERNEL
        assert_equal(got, Int(expected.code), "activation failures preserve their kind")
    got = -1
    try:
        _ = Activation(d, Guard.atom(x[1]), root, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "a guard must lie under the activation frame (SCOPE)")
    var tx = d.transaction()
    var temporary = d.assume(root, p)
    var stale = d.imp_intro(temporary, d.truth(temporary))
    var stale_bucket = SupportBucket(truth, 1)
    _ = stale_bucket.insert(d, SupportEntry([p], stale), budget)
    tx.discard()
    got = -1
    try:
        _ = stale_bucket.disjunction_proof(d, root, budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "a rolled-back witness is stale")
    # The session stays usable after every refusal.
    assert_equal(fresh.disjunction_proof(d, root, budget).statement().node(), implies(p, truth).node(),
                 "the retained support still proves its disjunction")


def main() raises:
    test_supports()
    test_activation()
    test_failures()
