"""Judging every proof row of a loaded library in parallel (`reference_rows --library`, `br_rows --library`).

The rows are cut into fixed chunks of sequence numbers and run on Store's
check driver (`_CheckDriver`, KC1.12) with one copy of the `DagView` per
leaf, as the loader's own checks read a spilled bank. A `RowJudge` decides
one proof row into a `RowVerdicts`; the chunks' verdicts are merged in
source order, so the result never depends on the worker count or timing:
the counts are sums, the refused lines come in sequence order (which is
proof-row order), and the unsupported reasons are counted by key and
printed sorted.
"""
from std.collections import Dict
from std.sys import stderr
from std.time import perf_counter_ns
from fp.effects import ThreadTransferable
from termbank.dag import DagView, ProofId, T_PROOF
from judgment_store._check_driver import _CheckDriver, _Chunk, _ChunkCheck, _ChunkSource


comptime CHUNK_SEQS: UInt64 = 4096
"""Sequence numbers per chunk: a traversal of 64 such chunks keeps 4 to 8 workers busy without a long tail."""
comptime PROGRESS_ROWS = 5000000
"""A progress line on stderr about every this many rows decided."""
comptime PROGRESS_NS = 60_000_000_000
"""And at least this often (a minute), so a slow start is visible."""


struct RowVerdicts(Movable, ThreadTransferable):
    """What one chunk, or the whole run, decided."""

    var rows: Int
    """Sequent and declaration rows decided."""
    var nd: Int
    """Natural-deduction rows, not judged."""
    var accepted: Int
    var steps: Int
    """Rule instances over the accepted macros (`br_rows` only)."""
    var refused: List[String]
    """One line (or block) per refused row, in sequence order."""
    var unsupported: List[String]
    """One `rule | reason` key per row that raised."""

    def __init__(out self):
        self.rows = 0
        self.nd = 0
        self.accepted = 0
        self.steps = 0
        self.refused = List[String]()
        self.unsupported = List[String]()

    def merge(mut self, other: RowVerdicts):
        self.rows += other.rows
        self.nd += other.nd
        self.accepted += other.accepted
        self.steps += other.steps
        for line in other.refused:
            self.refused.append(line)
        for key in other.unsupported:
            self.unsupported.append(key)

    def unsupported_sorted(self) -> List[Tuple[String, Int]]:
        """The unsupported keys with their counts, sorted by key."""
        var counts = Dict[String, Int]()
        for k in self.unsupported:
            counts[k] = counts.get(k, 0) + 1
        var keys = List[String]()
        for e in counts.items():
            keys.append(e.key)
        sort(keys)
        var out = List[Tuple[String, Int]]()
        for k in keys:
            out.append((k, counts.get(k, 0)))
        return out^


trait RowJudge(Movable, Deinitable):
    """Decides proof rows of a library; never raises (a raised check is recorded as unsupported).

    One judge serves every row of a chunk, so it may keep what does not depend on the row (an arena, memos, the
    bank's plainness), as long as each row's verdict is the one a fresh judge would give.
    """

    def __init__(out self, view: DagView):
        ...

    def judge(mut self, view: DagView, seq: UInt64, row: UInt32, mut out: RowVerdicts):
        ...


@fieldwise_init
struct RowsView(Copyable, Movable):
    """The view every leaf reads, and the sampling: rows whose proof index is a multiple of `every`."""

    var view: DagView
    var every: Int


struct _NoScratch(Movable, ThreadTransferable):
    def __init__(out self):
        pass


struct _RowsCheck[J: RowJudge](_ChunkCheck):
    comptime View = RowsView
    comptime Scratch = _NoScratch
    comptime Outcome = RowVerdicts

    @staticmethod
    def check(view: RowsView, chunk: _Chunk, allowance: UInt64, mut scratch: _NoScratch) -> RowVerdicts:
        var out = RowVerdicts()
        var judge = Self.J(view.view)
        for s in range(chunk.start, chunk.end):
            try:
                var where = view.view.locate(s)
                if where.table == T_PROOF and Int(where.index) % view.every == 0:
                    judge.judge(view.view, s, where.index, out)
            except e:
                out.unsupported.append(String("locate | ", e))
        return out^

    @staticmethod
    def passed(outcome: RowVerdicts) -> UInt64:
        # Every chunk is decided whole: the driver's watermark plays no part here.
        return UInt64.MAX

    @staticmethod
    def allowance(view: RowsView, chunk: _Chunk) -> UInt64:
        return 0

    @staticmethod
    def scratch() -> _NoScratch:
        return _NoScratch()


struct _Ranges(_ChunkSource, Movable):
    """Fixed chunks of `[0, end)`, in sequence order."""

    var next_start: UInt64
    var end: UInt64

    def __init__(out self, end: UInt64):
        self.next_start = 0
        self.end = end

    def next(mut self) -> Optional[Tuple[UInt64, UInt64]]:
        if self.next_start >= self.end:
            return None
        var start = self.next_start
        self.next_start = min(self.end, start + CHUNK_SEQS)
        return (start, self.next_start)


def judge_library[J: RowJudge](view: DagView, workers: Int, every: Int = 1) raises -> RowVerdicts:
    """Judge every proof row of `view` whose index is a multiple of `every`, with `workers` threads.

    The merged verdicts do not depend on `workers`. A progress line goes to stderr about every 5,000,000 rows, and at
    least once a minute.
    """
    if every < 1:
        raise Error("--every takes a positive number")
    var end = UInt64(view.top())
    var source = _Ranges(end)
    var driver = _CheckDriver[_RowsCheck[J]](RowsView(view.copy(), every), workers, 0)
    var total = RowVerdicts()
    var t0 = perf_counter_ns()
    var reported = 0
    var reported_at = t0
    while True:
        var decided = driver.step(source)
        if len(decided) == 0:
            break
        var last: UInt64 = 0
        for i in range(len(decided)):
            last = decided[i].chunk.end
            total.merge(decided[i].outcome)
        var now = perf_counter_ns()
        if total.rows - reported >= PROGRESS_ROWS or now - reported_at >= PROGRESS_NS:
            reported = total.rows
            reported_at = now
            print("progress:", total.rows, "rows,", last, "of", end, "sequence numbers,",
                  Float64(now - t0) / 1e9, "s", file=stderr)
    return total^
