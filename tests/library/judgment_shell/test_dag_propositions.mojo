"""Constructive proposition decisions over the bank session (P5.2: `propositions`).

Three-valued decisions of ¬P, P ∧ Q and P ∨ Q from assumed facts, each
converted to the proposition or its negation and simplified to `True` or
`False`; neutral connectives removed without assumptions; implications
opaque; reflexive equality, `True` and `False` decided; the first
applicable fact wins and unused facts add no assumptions; ancestor
evidence moved into a descendant frame; a shared DAG traversed once per
node and a deep one iteratively; a definition unfolded at a head and a
replacement applied at a leaf; refusals (a fact or a proposition under a deeper
frame, a non-proposition, an exhausted allowance) leave the session usable.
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
from judgment_shell._dag_propositions import decide_proposition, simplify_proposition
from judgment_shell._ws_handles import Definition, Expr, Fact, Step, dag_arrow, implies, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_propositions() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var x = d.fix(d.base(), "P", prop)
    var y = d.fix(x[0], "Q", prop)
    var p = x[1]
    var q = y[1]
    var yes = d.true_()
    var no = d.false_()
    var budget = Budget(10_000_000)
    for left in range(-1, 2):
        for right in range(-1, 2):
            var frame = y[0]
            var facts = List[Step]()
            for pair in [(p, left), (q, right)]:
                if pair[1] >= 0:
                    frame = d.assume(frame, pair[0] if pair[1] else ~pair[0])
                    facts.append(d.hypothesis(frame))
            for operation in range(3):
                var target = ~p if operation == 0 else p & q if operation == 1 else p | q
                var expected: Int
                if operation == 0:
                    expected = 1 - left if left >= 0 else -1
                elif operation == 1:
                    expected = 0 if left == 0 or right == 0 else 1 if left == 1 and right == 1 else -1
                else:
                    expected = 1 if left == 1 or right == 1 else 0 if left == 0 and right == 0 else -1
                var result = decide_proposition(d, frame, target, facts, budget)
                assert_equal(Bool(result), expected >= 0, "a three-valued constructive decision")
                if result:
                    assert_equal(result.value().positive, Bool(expected), "the facts' truth value")
                    _ = d.convert(result.value().proof, target if expected else ~target)
                    var reduction = simplify_proposition(d, frame, target, facts, budget).value()
                    assert_equal(reduction.left.node(), target.node(), "the original")
                    assert_equal(reduction.right.node(), (yes if expected else no).node(), "a truth value")
                    _ = d.convert(reduction.proof, target == (yes if expected else no))
    for conjunction in [True, False]:
        for first in [True, False]:
            var neutral = yes if conjunction else no
            var a = neutral if first else p
            var b = p if first else neutral
            var target = a & b if conjunction else a | b
            var result = simplify_proposition(d, x[0], target, [], budget).value()
            assert_equal(result.right.node(), p.node(), "both sides of both neutral connectives")
            assert_equal(len(result.proof.hypotheses()), 0, "neutral laws add no assumptions")
            _ = d.convert(result.proof, target == p)
    assert_false(Bool(decide_proposition(d, y[0], implies(p, q), [], budget)), "implications stay opaque")
    assert_true(decide_proposition(d, x[0], p == p, [], budget).value().positive, "reflexive equality")
    assert_true(decide_proposition(d, d.base(), yes, [], budget).value().positive, "True")
    var refuted = decide_proposition(d, d.base(), no, [], budget).value()
    assert_false(refuted.positive, "False is refuted")
    _ = d.prove_step("not_false", refuted.proof)
    # Contradictory facts: the first applicable one decides; the other is not an assumption of the evidence.
    var hp = d.assume(y[0], p)
    var hn = d.assume(hp, ~p)
    var positive = d.hypothesis(hp)
    var negative = d.hypothesis(hn, hn)
    for positive_first in [True, False]:
        var facts: List[Step] = [positive, negative] if positive_first else [negative, positive]
        var result = decide_proposition(d, hn, p, facts, budget).value()
        assert_equal(result.positive, positive_first, "the first applicable fact decides")
        var hyps = result.proof.hypotheses()
        assert_equal(len(hyps), 1, "unused facts add no assumptions")
        assert_equal(hyps[0].node(), (p if positive_first else ~p).node(), "the used one")
    var descendant = d.fix(hp, "R", prop)
    var inherited = decide_proposition(d, descendant[0], p, [positive], budget).value()
    assert_true(inherited.positive, "ancestor evidence is moved into the frame")
    # A shared DAG once per node; a deep one iteratively.
    # Depth 48: tree sizes saturate at 2⁶⁴, which the session refuses LIMIT (ws_session's docstring; depth 60 here).
    var shared = p
    for _ in range(48):
        shared = shared & shared
    var allowance = Budget(100_000)
    assert_false(Bool(decide_proposition(d, x[0], shared, [], allowance)), "a shared DAG once per node")
    var deep = p
    for _ in range(1000):
        deep = ~deep
    assert_false(Bool(decide_proposition(d, x[0], deep, [], budget)), "a deep unknown proposition")
    # Refusals: a fact under a deeper frame, a non-proposition, an exhausted allowance.
    var got = -1
    try:
        _ = decide_proposition(d, y[0], yes, [positive], budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "a fact must not escape its frame")
    var f = d.symbol("f", dag_arrow(prop, prop))
    got = -1
    try:
        _ = decide_proposition(d, d.base(), f, [], budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "a non-proposition")
    got = -1
    try:
        _ = decide_proposition(d, y[0], descendant[1], [], budget)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "a proposition below the frame")
    var exhausted = Budget(0)
    got = -1
    try:
        _ = decide_proposition(d, d.base(), yes, [], exhausted)
    except e:
        got = Int(e.kind.code)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "bounded, before the True shortcut")
    assert_true(decide_proposition(d, d.base(), yes, [], budget).value().positive, "the session goes on")
    _ = bank.committed()


def test_transported() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    # Declared before the frames that use them (a frame sees the declarations made before it).
    var v = d.bound_var("v", prop)
    var both = d.define("both", dag_lambda(v, v & v))
    var c = d.symbol("c", prop)
    var replace = d.axiom("c_is_true", c == d.true_())
    var x = d.fix(d.base(), "P", prop)
    var p = x[1]
    var budget = Budget(10_000_000)
    # A definition unfolded at a head: both(a) := a ∧ a, decided from P.
    var hp = d.assume(x[0], p)
    var facts: List[Step] = [d.hypothesis(hp)]
    var target = both.symbol()(p)
    assert_false(Bool(decide_proposition(d, hp, target, facts, budget)), "opaque without the definition")
    var definitions: List[Definition] = [both]
    var decided = decide_proposition(d, hp, target, facts, budget, definitions).value()
    assert_true(decided.positive, "unfolded at the head")
    _ = d.convert(decided.proof, target)
    # A replacement at a leaf: c = True, so c is decided.
    var equations: List[Tuple[Expr, Fact]] = [(c, replace)]
    var leaf = decide_proposition(d, d.base(), c, [], budget, replacements=equations).value()
    assert_true(leaf.positive, "a replacement decides a leaf")
    _ = d.prove_step("c_holds", d.convert(leaf.proof, c))
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_propositions()
    test_transported()
    print("test_dag_propositions: ok")


def main() raises:
    run()
