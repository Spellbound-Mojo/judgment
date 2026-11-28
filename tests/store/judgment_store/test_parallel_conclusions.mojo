"""Independent inference work preserves row output and finite-budget failure order."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, RULE_REFL, RULE_SUBST, RULE_SYM, RULE_TRANS, RULE_TRUTH
from judgment_core import Chunk, DagCheckView, Scratch, ScratchLimits, check_dag_chunk, check_theory, core_prefix
from judgment_store._construction_dag import _DagConstruction
from judgment_store._producer_dag import _DagWriterSink


def check(workers: Int, allowance: UInt64) raises -> Tuple[List[UInt64], String, UInt64]:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(w[], budget)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget, workers)
    var sink = _DagWriterSink(w)
    var truth_operands: List[UInt64] = [UInt64(engine.engine.top)]
    var truth = engine.conclusion(RULE_TRUTH, Span(truth_operands), budget)
    var refl_operands: List[UInt64] = [truth.conclusion]
    var reflexive = engine.conclusion(RULE_REFL, Span(refl_operands), budget)
    var proof = sink.commit(RULE_REFL, Span(refl_operands), reflexive, budget)
    var rules: List[UInt8] = [RULE_REFL, RULE_SYM, RULE_TRANS, RULE_SUBST]
    var operands: List[List[UInt64]] = [[truth.conclusion], [proof], [proof, proof], [proof, 0, 0]]
    budget = Budget(allowance)
    var prepared = engine.prepare_conclusions(rules, operands, budget)
    assert_equal(budget.remaining, allowance, "later preparation cannot spend an earlier step's allowance")
    prepared.reverse()
    var rows = List[UInt64]()
    var failure = String()
    for i in range(len(rules)):
        try:
            var result = engine.finish_conclusion(prepared.pop(), budget)
            rows.append(sink.commit(rules[i], operands[i], result, budget))
            rows.extend([result.conclusion, result.hyps, result.deps, result.context, result.signature, result.home])
        except e:
            failure = String(i, ":", e)
            break
    if not failure:
        var view = w[].view()
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
        assert_true(not tv.stop)
        _ = bank.submit(tv^.take())
        var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, view.top()), Budget(UInt64.MAX), s)
        assert_equal(len(verdict.refused), 0, "parallel conclusions pass the kernel")
        assert_true(not verdict.stop)
    return (rows^, failure^, budget.remaining)


def reuse_scratch() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(w[], budget)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget, 2)
    var rules: List[UInt8] = [RULE_REFL, RULE_REFL]
    var operands: List[List[UInt64]] = [[UInt64(engine.engine.core.true_)], [UInt64(engine.engine.core.false_)]]
    var first: List[UInt64] = []
    for repeat in range(5):
        var prepared = engine.prepare_conclusions(rules, operands, budget)
        prepared.reverse()
        var conclusions: List[UInt64] = []
        for i in range(2):
            conclusions.append(engine.finish_conclusion(prepared.pop(), budget).conclusion)
        if repeat == 0:
            first = conclusions^
        else:
            assert_true(conclusions == first, "scratch reuse preserves conclusions")
        for i in range(len(engine.scratch_pool)):
            ref scratch = engine.scratch_pool[i]
            assert_true(scratch.indexed_facts <= len(scratch.facts), "cursor belongs to its fact log")
            if repeat == 1 or repeat == 4:
                assert_true(scratch.indexed_facts > 0, "reused scratch retains its indexed prefix")
            if repeat == 2:
                assert_true(scratch.indexed_facts > 0)
                var key = scratch.facts[0].key
                var mark = scratch.mark()
                mark.facts = 0
                scratch.truncate(mark)
                assert_equal(scratch.indexed_facts, 0, "truncation removes the indexed prefix")
                assert_equal(scratch.chunk.get(UInt64(key.node), UInt64(key.signature)), UInt64.MAX,
                             "truncation leaves no memo entry pointing to removed facts")
                scratch.reset()
                assert_equal(scratch.indexed_facts, 0, "reset discards the cursor with the facts")


def main() raises:
    reuse_scratch()
    for allowance in [UInt64(0), UInt64(1), UInt64(10), UInt64(100), UInt64(1000), UInt64.MAX]:
        var reference = check(1, allowance)
        for workers in [2, 4]:
            var result = check(workers, allowance)
            assert_true(result[0] == reference[0], "same committed proof prefix")
            assert_equal(result[1], reference[1], "same first error")
            assert_equal(result[2], reference[2], "same charged work")
    print("parallel conclusions: kernel agreement, ordered failures, and work at 1/2/4 workers")
