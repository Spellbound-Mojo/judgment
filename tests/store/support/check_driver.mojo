"""A dummy chunk check for the parallel driver: CPU-bound work per row, refusals on chosen rows."""
from std.memory import ArcPointer
from fp.effects import ThreadTransferable
from judgment_store._check_driver import _Chunk, _ChunkCheck


struct DummyView(Copyable, Movable, ThreadTransferable):
    """The rows to refuse, sorted, and the work per row; copies share the rows, as `DagView`'s copies share its store."""

    var fail_rows: ArcPointer[List[UInt64]]
    var work: Int

    def __init__(out self, var fail_rows: List[UInt64], work: Int):
        self.fail_rows = ArcPointer(fail_rows^)
        self.work = work

    def refuses(self, row: UInt64) -> Bool:
        var lo = 0
        ref rows = self.fail_rows[]
        var hi = len(rows)
        while lo < hi:
            var mid = (lo + hi) // 2
            if rows[mid] < row:
                lo = mid + 1
            else:
                hi = mid
        return lo < len(rows) and rows[lo] == row


struct DummyScratch(Movable, ThreadTransferable):
    """A reusable buffer, as a kernel scratch would be: reset per chunk, grown only on overflow."""

    var buffer: List[UInt64]
    var chunks: Int

    def __init__(out self):
        self.buffer = List[UInt64]()
        self.chunks = 0


struct DummyOutcome(Movable, ThreadTransferable):
    """A chunk's verdict as a value: the passing prefix, every refused row, the units charged and a digest."""

    var passed: UInt64
    var refused: List[UInt64]
    var steps: UInt64
    var digest: UInt64

    def __init__(out self, passed: UInt64):
        self.passed = passed
        self.refused = List[UInt64]()
        self.steps = 0
        self.digest = 0


@always_inline
def _mix(x: UInt64) -> UInt64:
    var z = x + 0x9E3779B97F4A7C15
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
    return z ^ (z >> 31)


struct DummyCheck(_ChunkCheck):
    comptime View = DummyView
    comptime Scratch = DummyScratch
    comptime Outcome = DummyOutcome

    @staticmethod
    def check(view: DummyView, chunk: _Chunk, allowance: UInt64, mut scratch: DummyScratch) -> DummyOutcome:
        var out = DummyOutcome(chunk.end)
        scratch.buffer.clear()
        scratch.chunks += 1
        var row = chunk.start
        while row < chunk.end:
            var x = row
            for _ in range(view.work):
                x = _mix(x)
            if len(scratch.buffer) < 64:
                scratch.buffer.append(x)
            out.digest = _mix(out.digest ^ x)
            out.steps += UInt64(view.work)
            if view.refuses(row):
                if out.passed == chunk.end:
                    out.passed = row
                out.refused.append(row)
            row += 1
        return out^

    @staticmethod
    def passed(outcome: DummyOutcome) -> UInt64:
        return outcome.passed

    @staticmethod
    def allowance(view: DummyView, chunk: _Chunk) -> UInt64:
        return UInt64(view.work) * (chunk.end - chunk.start)

    @staticmethod
    def scratch() -> DummyScratch:
        return DummyScratch()
