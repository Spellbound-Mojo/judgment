"""Checking a `termbank.dag` bank with the parallel driver (KC1.12): the checker's chunks, the theory gate and the submit loop.

`_DagChunkCheck` is the checker's `check_chunk` over `DagCheckView` as the
driver's `_ChunkCheck`. `_check_rows` plans chunks over a range of the
bank's committed rows, checks them in traversals of the blocking pool, and
submits the verdict of every chunk the driver applies, in sequence order.
Only `judgment_core`'s `rows_verdict` builds those verdicts.

`_TheoryGate` holds a proof chunk back until the bank's theory mark has
reached its end, or until the theory pass has stopped below it (KC1.12,
item 11). A run then returns with `waiting` set, and is resumed once the
theory pass has published more; no precondition-`UNREADY` verdict is
ever submitted.
"""
from fp.callables import OnceThunk
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import IO, IORuntimeConfig
from termbank import BankError, Budget
from ._background import _Background
from termbank.dag import DagBank, DagView, T_PROOF
from judgment_core import Chunk, ChunkVerdict, DagCheckView, Scratch, ScratchLimits, check_dag_chunk, chunk_allowance, rows_verdict
from .errors import StoreError, StoreErrorKind
from ._check_driver import _CheckDriver, _Chunk, _ChunkCheck, _ChunkGate, _ChunkSource, _NoGate


comptime _SCRATCH_NODES = 1 << 16
comptime _SCRATCH_BYTES = 1 << 30
comptime _PROOF_COST: UInt64 = 4
"""A proof row's estimated cost against one for any other row: chunks are cut by these weights (KC1.12, item 9)."""
comptime _CHUNK_COST: UInt64 = 2048


struct _DagChunkCheck(_ChunkCheck):
    """The checker's `check_chunk` as the driver's chunk check."""

    comptime View = DagCheckView
    comptime Scratch = Scratch
    comptime Outcome = ChunkVerdict

    @staticmethod
    @no_inline
    def check(view: DagCheckView, chunk: _Chunk, allowance: UInt64, mut scratch: Scratch) -> ChunkVerdict:
        return check_dag_chunk(view, Chunk(chunk.start, chunk.end), Budget(allowance), scratch)

    @staticmethod
    def passed(outcome: ChunkVerdict) -> UInt64:
        return outcome.passed_end

    @staticmethod
    def allowance(view: DagCheckView, chunk: _Chunk) -> UInt64:
        return chunk_allowance(view, Chunk(chunk.start, chunk.end)).remaining

    @staticmethod
    def scratch() -> Scratch:
        return Scratch(ScratchLimits(_SCRATCH_NODES, _SCRATCH_BYTES))


struct _TheoryGate(_ChunkGate):
    """A chunk may start once the theory mark has reached its end, or the theory pass has stopped (KC1.12, item 11)."""

    var view: DagView

    def __init__(out self, view: DagView):
        self.view = view.copy()

    def ready(mut self, start: UInt64, end: UInt64) -> Bool:
        if self.view.theory_mark() >= end or self.view.theory_stopped():
            return True
        self.view = self.view.refreshed()
        return self.view.theory_mark() >= end or self.view.theory_stopped()


struct _CheckReport(Movable):
    """What a run decided: the watermark it reached, every refused row in sequence order, and whether chunks wait for the theory pass."""

    var watermark: UInt64
    var refused: List[UInt64]
    var codes: List[UInt32]
    var chunks: Int
    var traversals: Int
    var waiting: Bool

    def __init__(out self):
        self.watermark = 0
        self.refused = List[UInt64]()
        self.codes = List[UInt32]()
        self.chunks = 0
        self.traversals = 0
        self.waiting = False


def _row_cost(view: DagView, seq: UInt64) -> UInt64:
    try:
        return _PROOF_COST if view.locate(seq).table == T_PROOF else 1
    except:
        return 1


@fieldwise_init
struct _PrefetchRows(OnceThunk, Movable, ThreadTransferable):
    # The owned view keeps the bank alive. prefetch_rows enters its reader
    # epoch inside the callback, so a queued job reserves no epoch slot.
    var view: DagView
    var first: UInt64
    var end: UInt64
    comptime Out = Int
    comptime Error = Never

    def call_once(deinit self) -> Int:
        try:
            return self.view.prefetch_rows(self.first, self.end)
        except:
            # Failed speculative reads never publish a cache entry. Demand
            # access retries and reports the original storage/integrity error.
            return 0


struct _BankChunks(_ChunkSource, Movable):
    """Plan only the next chunk; resident planning state is independent of DAG size."""
    var view: DagView
    var position: UInt64
    var end: UInt64
    var prefetch: Optional[_Background[Int]]
    var prefetch_config: Optional[IORuntimeConfig]

    def __init__(out self, view: DagView, first: UInt64, end: UInt64, config: IORuntimeConfig):
        self.view = view.copy()
        self.position = first
        self.end = end
        self.prefetch = None
        self.prefetch_config = None
        if view.prefetch_capacity():
            # Reuse checking workers across prefixes; lookahead neither grows
            # the pool nor reserves a frame before its job actually starts.
            self.prefetch_config = config.copy()

    @no_inline
    def _lookahead(mut self):
        if not self.prefetch_config or self.position == self.end:
            return
        if self.prefetch:
            if not self.prefetch.value().ready():
                return
            _ = self.prefetch.take().join()
        var job = _PrefetchRows(self.view.copy(), self.position, min(self.end, self.position + 512))
        self.prefetch = _Background(IO[Int, Never].blocking(job^), self.prefetch_config.value())

    def next(mut self) -> Optional[Tuple[UInt64, UInt64]]:
        if self.position == self.end:
            return None
        var first = self.position
        var cost: UInt64 = 0
        while self.position < self.end and self.position - first < 1024 and cost < _CHUNK_COST:
            cost += _row_cost(self.view, self.position)
            self.position += 1
        self._lookahead()
        return (first, self.position)


def _check_rows[G: _ChunkGate](mut bank: DagBank, workers: Int, end: UInt64, mut gate: G) raises StoreError -> _CheckReport:
    """Check the bank's rows from its watermark to `end` and submit the verdicts.

    Chunk boundaries are a function of the rows alone: each row weighs one,
    a proof row four, and a chunk closes at 2,048 or at 1,024 rows. Every
    chunk runs to its end whatever its siblings return; the report lists
    every refused row, including those after the first, which the
    watermark never passes.

    Args:
        bank: The bank; its watermark advances through `submit`.
        workers: Blocking-pool threads, 1 to 64.
        end: One past the last row to check; at most the bank's committed rows.
        gate: Holds back chunks that wait for something, such as `_TheoryGate`; `_NoGate` holds none.

    Returns:
        The report. `waiting` is set when the gate held a chunk back and no chunk could start.

    Raises:
        StoreError: `LIMIT` for an `end` beyond the committed rows or a bad worker count; `IO` for a lost runtime;
            `LIBRARY` for a verdict the bank refused.
    """
    var driver = _CheckDriver[_DagChunkCheck](DagCheckView(bank.check_view()), workers, bank.watermark())
    return _check_rows(bank, driver, end, gate)


def _check_rows[G: _ChunkGate](mut bank: DagBank, mut driver: _CheckDriver[_DagChunkCheck],
                              end: UInt64, mut gate: G) raises StoreError -> _CheckReport:
    """Check a newly published prefix using retained worker threads and scratch."""
    var view = bank.check_view()
    if end > view.top():
        raise StoreError(StoreErrorKind.LIMIT, "checking past the bank's committed rows")
    var first = bank.watermark()
    driver.refresh(DagCheckView(view), first)
    var before = driver.traversals
    var planner = _BankChunks(view, first, end, driver.config)
    var report = _CheckReport()
    while True:
        var decided = driver.step(planner, gate)
        if len(decided) == 0:
            report.waiting = Bool(driver.held) or planner.position < planner.end
            break
        report.chunks += len(decided)
        for i in range(len(decided)):
            ref d = decided[i]
            for r in d.outcome.refused:
                report.refused.append(r.row)
                report.codes.append(UInt32(r.kind.code))
            if d.outcome.stop:
                report.refused.append(d.outcome.stop.value().row)
                report.codes.append(UInt32(d.outcome.stop.value().kind.code))
            if d.applied:
                try:
                    _ = bank.submit(rows_verdict(view, d.outcome))
                except e:
                    raise StoreError(StoreErrorKind.LIBRARY, String("the bank refused a chunk verdict: ", e.message))
    report.watermark = bank.watermark()
    report.traversals = driver.traversals - before
    return report^


def _check_all(mut bank: DagBank, workers: Int) raises StoreError -> _CheckReport:
    """Check every committed row with no gate: for banks whose theory rows are already decided."""
    var gate = _NoGate()
    return _check_rows(bank, workers, bank.committed(), gate)
