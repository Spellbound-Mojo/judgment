"""Integration (P1): S3's parallel driver, the checker's `check_chunk` and termbank.dag's `DagBank` (KC1.9, KC1.12).

A synthetic proof DAG is committed to a `DagBank`: the structural heads,
a small theory (`Prop`, the arrow, `True`, `False`, `eq`, `propext`, a type
`nat` with constants `c`, `f` and `g`), its signature answer through a
`THEORY` verdict, and a few thousand proof rows: `refl` of terms
`fⁿ(c)` and `gⁿ(c)`, `assume`s of equations between them, `sym` and
`trans` over those, and one deliberately wrong row near the end. The
driver checks the rows at 1, 2 and 4 workers; the chunk verdicts, `steps`
and refusals must be identical, the `ROWS` verdicts built from them must
advance the bank's watermark to the wrong row and stop there, and the
time per row of `check_chunk` alone is printed.
"""
from std.testing import assert_equal, assert_true, assert_false
from std.time import perf_counter_ns

from termbank import Budget
from termbank.dag import (
    AnswerRow, CoreIds as DagCoreIds, CtxId, DECL_AXIOM, DECL_CONSTANT, DECL_TYPE_CONSTRUCTOR, DSetId, DagBank, DagView, DagWriter, DeclId,
    FactRow, HSetId, HeadId, NONE, NodeId, PoolId, ProofId, TheoryId, VERDICT_THEORY, Verdict,
)
from judgment_store._check_driver import _CheckDriver, _Chunk, _ChunkCheck, _ChunkPlanner, _Decided
from judgment_core.checker_base import (
    Chunk, Refusal, RefusalKind, LOCAL_FLAG, TVAR_FLAG, K_BOUND, K_LOCAL, K_TVAR, K_APPLY, K_LAMBDA, K_LET, K_CONSTANT,
    K_TYPE_CONSTRUCTOR,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_chunk import ChunkVerdict, check_chunk
from judgment_core.checker import DagCheckView, core_prefix, rows_verdict
from store.support.dag_build import TERMS, Built, build

struct CheckerCheck(_ChunkCheck):
    """The checker's `check_chunk` as the driver's chunk check."""

    comptime View = DagCheckView
    comptime Scratch = Scratch
    comptime Outcome = ChunkVerdict

    @staticmethod
    def check(view: DagCheckView, chunk: _Chunk, allowance: UInt64, mut scratch: Scratch) -> ChunkVerdict:
        return check_chunk(view, Chunk(chunk.start, chunk.end), Budget(allowance), scratch)

    @staticmethod
    def passed(outcome: ChunkVerdict) -> UInt64:
        return outcome.passed_end

    @staticmethod
    def allowance(view: DagCheckView, chunk: _Chunk) -> UInt64:
        return UInt64.MAX

    @staticmethod
    def scratch() -> Scratch:
        return Scratch(ScratchLimits(1 << 16, 1 << 30))


struct Run(Movable):
    var passed: List[UInt64]
    var steps: List[UInt64]
    var refused: List[UInt64]
    var watermark: UInt64

    def __init__(out self):
        self.passed = List[UInt64]()
        self.steps = List[UInt64]()
        self.refused = List[UInt64]()
        self.watermark = 0


def run(workers: Int) raises -> Run:
    var built = build()
    var view = built.bank.check_view()
    var driver = _CheckDriver[CheckerCheck](DagCheckView(view), workers, 0)
    var planner = _ChunkPlanner(0, 512)
    for _ in range(built.rows):
        planner.push(1)
    planner.finish()
    var out = Run()
    while True:
        var decided = driver.step(planner)
        if len(decided) == 0:
            break
        for i in range(len(decided)):
            ref d = decided[i]
            out.passed.append(d.outcome.passed_end)
            out.steps.append(d.outcome.steps)
            for r in d.outcome.refused:
                out.refused.append(r.row)
            assert_false(Bool(d.outcome.stop), "no chunk stops")
            if d.applied:
                _ = built.bank.submit(rows_verdict(view, d.outcome))
    out.watermark = built.bank.watermark()
    assert_equal(out.watermark, built.bad, "the watermark stops at the wrong row")
    assert_equal(len(out.refused), 1, "one refused row")
    assert_equal(out.refused[0], built.bad, "the wrong row")
    return out^


def timing(terms: Int) raises:
    # `check_chunk` alone, on one scratch, over every row.
    var built = build(terms)
    var view = DagCheckView(built.bank.check_view())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 30))
    var rows = UInt64(built.rows)
    _ = check_chunk(view, Chunk(0, rows), Budget(UInt64.MAX), s)
    var t0 = perf_counter_ns()
    var r = check_chunk(view, Chunk(0, rows), Budget(UInt64.MAX), s)
    var t1 = perf_counter_ns()
    assert_equal(r.passed_end, built.bad, "one chunk passes up to the wrong row")
    print("check_chunk, n =", terms, ":", rows, "rows,", Int(t1 - t0) // Int(rows), "ns/row,", r.steps, "units")


def same(a: Run, b: Run) raises:
    assert_equal(len(b.passed), len(a.passed), "chunk count")
    for i in range(len(a.passed)):
        assert_equal(b.passed[i], a.passed[i], "passing prefixes")
        assert_equal(b.steps[i], a.steps[i], "steps")
    assert_equal(b.watermark, a.watermark, "watermark")


def core_is_fixed() raises:
    # Two banks get the same core prefix: the same rows in the same order, so the same ids.
    var a = DagBank()
    var b = DagBank()
    var wa = a.writer()
    var wb = b.writer()
    var ba = Budget(UInt64.MAX)
    var bb = Budget(UInt64.MAX)
    var ca = core_prefix(wa, ba)
    var cb = core_prefix(wb, bb)
    assert_equal(wa.sequence(), wb.sequence(), "core prefix length")
    assert_equal(ca.root, cb.root, "root theory")
    assert_equal(ca.eq_decl, cb.eq_decl, "eq")
    assert_equal(ca.propext, cb.propext, "propext")
    assert_equal(ca.true_, cb.true_, "True")


def run() raises:
    """Run the test's checks."""
    core_is_fixed()
    var one = run(1)
    same(one, run(2))
    same(one, run(4))
    timing(TERMS)
    timing(5 * TERMS)
    print("test_checker_dag_driver: ok")


def main() raises:
    run()
