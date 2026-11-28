"""Bounded parallel checking of immutable row chunks with ordered verdict delivery.

Each owned job runs on the retained fp_mojo blocking pool. Completed jobs
return scratch immediately, and vacant workers receive the next ready chunk.
A bounded result ring preserves source order and limits speculation behind a
slow chunk. Refusals are values, so they do not cancel admitted siblings.
The watermark advances only through the longest passing prefix.
"""
from std.memory import ArcPointer
from fp.callables import OnceThunk
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile
from fp.effects.async_runtime.protocols import Signal
from ._background import _Background, _await_changed
from .errors import StoreError, StoreErrorKind
from ._worker_host import _run_owned_workers, _owned_worker_config_eligible


comptime _WIDTH = 64
"""The largest admitted result window and worker count."""
comptime _MAX_CHUNK_ROWS = 1024


@fieldwise_init
struct _Chunk(ImplicitlyCopyable, Movable, Writable):
    """Rows `[start, end)` in sequence order.

    A chunk carries no fact floor: each row is charged as if no cached or
    published fact existed (LC-18), so its outcome needs no waiting.
    """

    var start: UInt64
    var end: UInt64

    def write_to(self, mut writer: Some[Writer]):
        writer.write("Chunk[", self.start, ", ", self.end, ")")


trait _ChunkCheck:
    """A chunk check: pure in its view and chunk, so its outcome never depends on workers or timing."""

    comptime View: Copyable & Deinitable
    """The immutable snapshot every leaf reads, such as `DagView`: copying it costs a reference count, and it must be safe to read from several threads."""
    comptime Scratch: Movable & Deinitable & ThreadTransferable
    """Pooled working memory: moved into a leaf and returned with its outcome."""
    comptime Outcome: Movable & Deinitable & ThreadTransferable
    """A chunk's verdict as a value."""

    @staticmethod
    def check(view: Self.View, chunk: _Chunk, allowance: UInt64, mut scratch: Self.Scratch) -> Self.Outcome:
        """Check every row of the chunk; never raises."""
        ...

    @staticmethod
    def passed(outcome: Self.Outcome) -> UInt64:
        """The end of the chunk's longest passing prefix."""
        ...

    @staticmethod
    def allowance(view: Self.View, chunk: _Chunk) -> UInt64:
        """The chunk's budget: a function of its rows and a fixed policy."""
        ...

    @staticmethod
    def scratch() -> Self.Scratch:
        """A new, empty scratch."""
        ...


struct _CheckStorage[C: _ChunkCheck](Movable):
    # Exclusively used by the worker until its root joins. Keep the potentially
    # large scratch and verdict in stable heap storage across the IO boundary.
    var view: Self.C.View
    var chunk: _Chunk
    var allowance: UInt64
    var scratch: Optional[Self.C.Scratch]
    var outcome: Optional[Self.C.Outcome]

    def __init__(out self, view: Self.C.View, chunk: _Chunk, allowance: UInt64, var scratch: Self.C.Scratch):
        self.view = view.copy()
        self.chunk = chunk
        self.allowance = allowance
        self.scratch = scratch^
        self.outcome = None


@fieldwise_init
struct _CheckResult[C: _ChunkCheck](Movable, ThreadTransferable):
    var storage: ArcPointer[_CheckStorage[Self.C]]

    def settle(deinit self, mut pool: List[Self.C.Scratch], applied: Bool) -> _Decided[Self.C]:
        var storage = self.storage^
        pool.append(storage[].scratch.take())
        return _Decided[Self.C](storage[].chunk, storage[].outcome.take(), applied)


struct _CheckJob[C: _ChunkCheck](OnceThunk, ThreadTransferable):
    """One owned check; its immutable view and private scratch move together."""
    var storage: ArcPointer[_CheckStorage[Self.C]]
    comptime Out = _CheckResult[Self.C]
    comptime Error = Never

    def __init__(out self, view: Self.C.View, chunk: _Chunk, allowance: UInt64, var scratch: Self.C.Scratch):
        self.storage = ArcPointer(_CheckStorage[Self.C](view, chunk, allowance, scratch^))

    @no_inline
    def call_once(deinit self) -> _CheckResult[Self.C]:
        ref s = self.storage[]
        s.outcome = Self.C.check(s.view, s.chunk, s.allowance, s.scratch.value())
        return _CheckResult[Self.C](self.storage^)


struct _Decided[C: _ChunkCheck](Movable):
    """An outcome handed back in source order; `applied` when it advanced the watermark (KC1.12, item 7)."""

    var chunk: _Chunk
    var outcome: Self.C.Outcome
    var applied: Bool

    def __init__(out self, chunk: _Chunk, var outcome: Self.C.Outcome, applied: Bool):
        self.chunk = chunk
        self.outcome = outcome^
        self.applied = applied


trait _ChunkSource(Movable, Deinitable):
    """Ready chunks in sequence order: `[start, end)` once all its rows are committed and its cut is final."""

    def next(mut self) -> Optional[Tuple[UInt64, UInt64]]:
        ...


struct _ChunkPlanner(_ChunkSource, Movable):
    """A queue-fed chunk source: the producer pushes each committed row's estimated cost (KC1.12, item 9).

    A chunk closes after the row that brings its cost to `target_cost`, or
    at `max_rows` rows, or at `finish`. The cuts depend only on the rows'
    costs, never on how pushes interleave with the driver's steps, on the
    number of workers or on timing.
    """

    var target_cost: UInt64
    var max_rows: Int
    var start: UInt64
    var rows: Int
    var cost: UInt64
    var ready: List[Tuple[UInt64, UInt64]]
    var head: Int

    def __init__(out self, first: UInt64, target_cost: UInt64, max_rows: Int = _MAX_CHUNK_ROWS):
        self.target_cost = max(UInt64(1), target_cost)
        self.max_rows = max(1, min(max_rows, _MAX_CHUNK_ROWS))
        self.start = first
        self.rows = 0
        self.cost = 0
        self.ready = List[Tuple[UInt64, UInt64]]()
        self.head = 0

    @always_inline
    def push(mut self, row_cost: UInt64):
        """One more committed row, in sequence order."""
        self.rows += 1
        self.cost += max(UInt64(1), row_cost)
        if self.cost >= self.target_cost or self.rows >= self.max_rows:
            self.cut()

    def finish(mut self):
        """The producer committed its last row: close the open chunk."""
        if self.rows > 0:
            self.cut()

    def cut(mut self):
        var end = self.start + UInt64(self.rows)
        if self.head > 0 and self.head * 2 >= len(self.ready):
            # Reuse the consumed prefix instead of growing.
            var live = len(self.ready) - self.head
            for i in range(live):
                self.ready[i] = self.ready[self.head + i]
            while len(self.ready) > live:
                _ = self.ready.pop()
            self.head = 0
        self.ready.append((self.start, end))
        self.start = end
        self.rows = 0
        self.cost = 0

    def next(mut self) -> Optional[Tuple[UInt64, UInt64]]:
        if self.head >= len(self.ready):
            return None
        var c = self.ready[self.head]
        self.head += 1
        return c

    def pending(self) -> Int:
        return len(self.ready) - self.head


trait _ChunkGate(Movable, Deinitable):
    """A dependency hook: whether a chunk may start now.

    Theory rows are checked as their own chunk group; a proof chunk that
    needs a theory's snapshot waits until that theory's verdict is
    published (KC1.12, item 11). The gate answers from published state
    only, so a held chunk starts in a later step, never out of order.
    """

    def ready(mut self, start: UInt64, end: UInt64) -> Bool:
        ...


struct _NoGate(_ChunkGate):
    """Every chunk may start: no cross-chunk waits."""

    def __init__(out self):
        pass

    def ready(mut self, start: UInt64, end: UInt64) -> Bool:
        return True


def _check_config(workers: Int) -> IORuntimeConfig:
    """Store's audited blocking-pool configuration with `workers` threads (KC1.12, item 1)."""
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    config.max_blocking_threads = workers
    config.report_unhandled_fiber_errors = False
    return config^


struct _PendingCheck[C: _ChunkCheck](Movable):
    var chunk: _Chunk
    var task: Optional[_Background[_CheckResult[Self.C]]]
    var result: Optional[_Decided[Self.C]]
    var attempts: Int

    def __init__(out self, chunk: _Chunk, var task: _Background[_CheckResult[Self.C]]):
        self.chunk = chunk
        self.task = task^
        self.result = None
        self.attempts = 1


struct _CheckDriver[C: _ChunkCheck](Movable):
    """Keep workers supplied while releasing verdicts in deterministic chunk order.

    At most 64 chunks await ordered delivery and at most `workers` run. A
    completed chunk returns its scratch immediately, even while an earlier
    chunk runs. The caller must drain before replacing the immutable view.
    """

    var view: Self.C.View
    var pool: List[Self.C.Scratch]
    var config: IORuntimeConfig
    var watermark: UInt64
    var stopped: Bool
    var held: Optional[Tuple[UInt64, UInt64]]
    var traversals: Int
    var retries: Int
    var scratch_made: Int
    var workers: Int
    var active: Int
    var first: Int
    var count: Int
    var pending: List[Optional[_PendingCheck[Self.C]]]
    var signal: Signal

    def __init__(out self, view: Self.C.View, workers: Int, watermark: UInt64) raises StoreError:
        if workers < 1 or workers > _WIDTH:
            raise StoreError(StoreErrorKind.LIMIT, "checking workers must be 1 to 64")
        var config = _check_config(workers)
        if not _owned_worker_config_eligible(config):
            raise StoreError(StoreErrorKind.LIMIT, "the checking configuration is not Store's audited one")
        try:
            config.blocking_pool = BlockingPool(max_workers=workers, idle_timeout=config.blocking_idle_timeout)
        except error:
            raise StoreError(StoreErrorKind.IO, String("checking pool: ", error))
        self.config = config^
        self.view = view.copy()
        self.pool = List[Self.C.Scratch]()
        self.watermark = watermark
        self.stopped = False
        self.held = None
        self.traversals = 0
        self.retries = 0
        self.scratch_made = 0
        self.workers = workers
        self.active = 0
        self.first = 0
        self.count = 0
        self.pending = List[Optional[_PendingCheck[Self.C]]]()
        for _ in range(_WIDTH):
            self.pending.append(None)
        self.signal = Signal()

    @no_inline
    def refresh(mut self, view: Self.C.View, watermark: UInt64) raises StoreError:
        """Replace a drained prefix while retaining the pool, signal and scratch."""
        if self.count != 0:
            raise StoreError(StoreErrorKind.LIMIT, "refreshing a checker with unfinished chunks")
        self.view = view.copy()
        self.watermark = watermark
        self.stopped = False
        self.held = None

    def take_scratch(mut self) -> Self.C.Scratch:
        if len(self.pool) > 0:
            return self.pool.pop()
        self.scratch_made += 1
        return Self.C.scratch()

    @no_inline
    def launch(mut self, chunk: _Chunk) -> _Background[_CheckResult[Self.C]]:
        var allowance = Self.C.allowance(self.view, chunk)
        var scratch = self.take_scratch()
        var job = _CheckJob[Self.C](self.view, chunk, allowance, scratch^)
        self.traversals += 1
        return _Background(IO[_CheckResult[Self.C], Never].blocking(job^), self.config, self.signal)

    @no_inline
    def step[S: _ChunkSource](mut self, mut source: S) raises StoreError -> List[_Decided[Self.C]]:
        var gate = _NoGate()
        return self.step(source, gate)

    @no_inline
    def step[S: _ChunkSource, G: _ChunkGate](mut self, mut source: S, mut gate: G) raises StoreError -> List[_Decided[Self.C]]:
        """Return the next completed prefix, refilling every vacant worker first.

        A closed gate holds its first chunk. Refusals remain outcome values;
        all admitted siblings finish. The finite source and bounded chunks
        terminate each drain; fp's generation-checked signal suspends waiting.
        """
        while True:
            var revision = self.signal.revision()
            var launched = False
            for n in range(self.count):
                var i = (self.first + n) % _WIDTH
                ref pending = self.pending[i].value()
                if not pending.task or not pending.task.value().ready():
                    continue
                var result = pending.task.take().join()
                if not result:
                    if pending.attempts == 2:
                        raise StoreError(StoreErrorKind.IO, "the checking runtime lost a chunk twice")
                    var chunk = pending.chunk
                    pending.attempts += 1
                    self.retries += 1
                    var task = self.launch(chunk)
                    self.pending[i].value().task = task^
                    launched = True
                    continue
                var r = result.take()
                self.pending[i].value().result = r^.settle(self.pool, False)
                self.active -= 1
            # Release only the contiguous prefix. Later completed results retain
            # no scratch; the next chunk may already reuse it.
            var out = List[_Decided[Self.C]]()
            while self.count and self.pending[self.first].value().result:
                var item = self.pending[self.first].take()
                var decided = item.result.take()
                if not self.stopped and decided.chunk.start == self.watermark:
                    var passed = Self.C.passed(decided.outcome)
                    decided.applied = True
                    self.watermark = passed
                    if passed < decided.chunk.end:
                        self.stopped = True
                out.append(decided^)
                self.first = (self.first + 1) % _WIDTH
                self.count -= 1
            while self.active < self.workers and self.count < _WIDTH:
                var next = self.held
                self.held = None
                if not next:
                    next = source.next()
                if not next:
                    break
                var range = next.value()
                if not gate.ready(range[0], range[1]):
                    self.held = next
                    break
                var chunk = _Chunk(range[0], range[1])
                var task = self.launch(chunk)
                self.pending[(self.first + self.count) % _WIDTH] = _PendingCheck[Self.C](chunk, task^)
                self.count += 1
                self.active += 1
                launched = True
            if len(out) or self.count == 0:
                return out^
            # launch polls immediately. A call can finish during that poll,
            # when fp deliberately suppresses host notifications. Inspect all
            # new roots before parking, including a retried root.
            if launched:
                continue
            # Capture-before-poll avoids lost notifications. A wake never
            # supplies the result: the joined Driver does that on the next turn.
            _await_changed(self.signal, revision, self.config)
