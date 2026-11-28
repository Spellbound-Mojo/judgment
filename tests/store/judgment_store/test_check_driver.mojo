"""The parallel checking driver (KC1.12): source order, the dependency gate, independent failures, the watermark, pooled scratch and a queue-fed source."""
from std.testing import assert_equal, assert_true
from judgment_store._check_driver import _CheckDriver, _ChunkGate, _ChunkPlanner, _Decided
from store.support.check_driver import DummyCheck, DummyView


struct Run(Movable):
    """What a run hands back, in order: one line per chunk."""

    var starts: List[UInt64]
    var ends: List[UInt64]
    var digests: List[UInt64]
    var refused: List[UInt64]
    var applied: List[Bool]
    var watermarks: List[UInt64]
    var scratch_made: Int
    var traversals: Int

    def __init__(out self):
        self.starts = List[UInt64]()
        self.ends = List[UInt64]()
        self.digests = List[UInt64]()
        self.refused = List[UInt64]()
        self.applied = List[Bool]()
        self.watermarks = List[UInt64]()
        self.scratch_made = 0
        self.traversals = 0

    def take(mut self, var decided: List[_Decided[DummyCheck]], watermark: UInt64) raises:
        for i in range(len(decided)):
            ref d = decided[i]
            self.starts.append(d.chunk.start)
            self.ends.append(d.chunk.end)
            self.digests.append(d.outcome.digest)
            for r in d.outcome.refused:
                self.refused.append(r)
            self.applied.append(d.applied)
            var previous = self.watermarks[len(self.watermarks) - 1] if len(self.watermarks) else UInt64(100)
            self.watermarks.append(DummyCheck.passed(d.outcome) if d.applied else previous)
        if len(decided):
            assert_equal(self.watermarks[len(self.watermarks) - 1], watermark, "ordered prefix watermark")


def failing() -> List[UInt64]:
    var rows: List[UInt64] = [7000, 7001, 12345, 40000]
    return rows^


def costs(row: UInt64) -> UInt64:
    return 1 + (row * 7919) % 5


def run_all(workers: Int, rows: Int, fail: List[UInt64]) raises -> Run:
    """Plan every row first, then drain the source."""
    var view = DummyView(fail.copy(), 50)
    var driver = _CheckDriver[DummyCheck](view, workers, 100)
    var planner = _ChunkPlanner(100, 1500)
    for r in range(100, 100 + rows):
        planner.push(costs(UInt64(r)))
    planner.finish()
    var run = Run()
    while True:
        var d = driver.step(planner)
        if len(d) == 0:
            break
        run.take(d^, driver.watermark)
    run.scratch_made = driver.scratch_made
    run.traversals = driver.traversals
    return run^


def run_fed(workers: Int, rows: Int, fail: List[UInt64]) raises -> Run:
    """A producer commits rows in bursts and the driver checks whatever chunks are ready in between."""
    var view = DummyView(fail.copy(), 50)
    var driver = _CheckDriver[DummyCheck](view, workers, 100)
    var planner = _ChunkPlanner(100, 1500)
    var run = Run()
    var r = 100
    var burst = 1
    while r < 100 + rows:
        for _ in range(burst):
            if r < 100 + rows:
                planner.push(costs(UInt64(r)))
                r += 1
        burst = burst * 3 % 50007 + 1
        var d = driver.step(planner)
        if len(d) > 0:
            run.take(d^, driver.watermark)
    planner.finish()
    while True:
        var d = driver.step(planner)
        if len(d) == 0:
            break
        run.take(d^, driver.watermark)
    run.scratch_made = driver.scratch_made
    return run^


struct Gate(_ChunkGate):
    """Stands in for a published theory mark: chunks ending at or below it may start."""

    var mark: UInt64
    var refusals: Int

    def __init__(out self, mark: UInt64):
        self.mark = mark
        self.refusals = 0

    def ready(mut self, start: UInt64, end: UInt64) -> Bool:
        if end <= self.mark:
            return True
        self.refusals += 1
        return False


def run_gated(workers: Int, rows: Int, fail: List[UInt64]) raises -> Run:
    """The theory mark advances in steps; proof chunks wait for it."""
    var view = DummyView(fail.copy(), 50)
    var driver = _CheckDriver[DummyCheck](view, workers, 100)
    var planner = _ChunkPlanner(100, 1500)
    for r in range(100, 100 + rows):
        planner.push(costs(UInt64(r)))
    planner.finish()
    var gate = Gate(100)
    var run = Run()
    while True:
        var d = driver.step(planner, gate)
        if len(d) > 0:
            run.take(d^, driver.watermark)
        elif gate.mark >= UInt64(100 + rows):
            break
        else:
            gate.mark += 9000
    assert_true(gate.refusals > 0, "the gate held chunks back")
    return run^


def same_outcomes(a: Run, b: Run) raises:
    assert_equal(len(a.starts), len(b.starts), "chunk count")
    for i in range(len(a.starts)):
        assert_equal(a.starts[i], b.starts[i], "chunk starts")
        assert_equal(a.ends[i], b.ends[i], "chunk ends")
        assert_equal(a.digests[i], b.digests[i], "chunk digests")
        assert_equal(a.applied[i], b.applied[i], "applied")
    assert_equal(len(a.refused), len(b.refused), "refused rows")
    for i in range(len(a.refused)):
        assert_equal(a.refused[i], b.refused[i], "refused rows")


def run() raises:
    """Run the test's checks."""
    var rows = 60000
    var one = run_all(1, rows, failing())
    # Chunks cover the rows contiguously, in source order.
    var at: UInt64 = 100
    for i in range(len(one.starts)):
        assert_equal(one.starts[i], at, "contiguous chunks")
        assert_true(one.ends[i] > one.starts[i], "nonempty chunk")
        assert_true(one.ends[i] - one.starts[i] <= 1024, "chunk size")
        at = one.ends[i]
    assert_equal(at, UInt64(100 + rows), "every row is chunked")
    assert_true(one.traversals > 1, "several traversals")
    # Every refused row is reported: failures never cancel sibling chunks.
    var want = failing()
    assert_equal(len(one.refused), len(want), "refused rows")
    for i in range(len(want)):
        assert_equal(one.refused[i], want[i], "refused row")
    # The watermark stops at the first refused row and never moves again.
    assert_equal(one.watermarks[len(one.watermarks) - 1], 7000, "final watermark")
    var applied_after_stop = False
    var seen_stop = False
    for i in range(len(one.starts)):
        if seen_stop and one.applied[i]:
            applied_after_stop = True
        if one.applied[i] and one.starts[i] <= UInt64(7000) and UInt64(7000) < one.ends[i]:
            seen_stop = True
    assert_true(seen_stop and not applied_after_stop, "nothing is applied after the failing chunk")
    # Results are identical at 2 and 4 workers, and when the source is fed in bursts.
    var two = run_all(2, rows, failing())
    var four = run_all(4, rows, failing())
    same_outcomes(one, two)
    same_outcomes(one, four)
    for i in range(len(one.watermarks)):
        assert_equal(one.watermarks[i], four.watermarks[i], "watermark sequence")
    var fed = run_fed(4, rows, failing())
    same_outcomes(one, fed)
    # A dependency gate delays chunks but changes no outcome.
    var gated = run_gated(4, rows, failing())
    same_outcomes(one, gated)
    # Scratch is pooled: at most one per traversal slot is ever made.
    assert_true(four.scratch_made <= 4, "pooled scratch")
    # Without failures the watermark reaches the end.
    var clean = run_all(4, rows, List[UInt64]())
    assert_equal(clean.watermarks[len(clean.watermarks) - 1], UInt64(100 + rows), "clean watermark")
    assert_equal(len(clean.refused), 0, "no refusals")


def main() raises:
    run()
