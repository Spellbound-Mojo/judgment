"""P4 readiness: stream rows through termbank.dag with spill on while a checker-like driver and readers read.

`bench_dag_stream [rows] [readers] [spill_dir]` (defaults: 24M rows, 2 readers, a temporary directory).

- The writer appends lit nodes, pair nodes over recent literals and one proof per pair, about 2 nodes per
  proof like the article; it publishes every 2¹⁶ rows and spills every 2²⁰.
- The driver plays the checker's role: it walks the unverified rows in chunks of 2¹⁶ under one guarded view,
  locates each row, reads it and looks a node up again by its content, then submits a `ROWS` verdict.
- Readers read random verified rows under guarded views, as the facade would.

It reports rows per second, the driver's rows per second, peak RSS (VmHWM), spilled bytes and the bank's
resident bytes, so that the full article's needs can be read off before the production run.
"""
from std.atomic import Atomic, Ordering
from std.collections import Array as InlineArray
from std.memory import ArcPointer
from std.os import stat
from std.sys import argv
from std.tempfile import mkdtemp
from std.time import perf_counter_ns
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile
from fp.effects.async_runtime import run as run_io
from termbank import Budget
from termbank.dag import (
    AnswerRow, CtxId, DSetId, DagBank, HSetId, DagLimits, DagView, DagWriter, DeclId, FactRow, HeadId, NodeId, ProofId,
    T_NODE, T_PROOF, TheoryId, Verdict,
)

comptime CHUNK: UInt64 = 1 << 16


def _vm_hwm_kib() -> Int:
    """Peak resident set size from /proc/self/status, in KiB; 0 when unavailable."""
    try:
        var text: String
        with open("/proc/self/status", "r") as f:
            text = f.read()
        for line in text.split("\n"):
            if line.startswith("VmHWM:"):
                var digits = String()
                for c in line.as_bytes():
                    if Int(c) >= ord("0") and Int(c) <= ord("9"):
                        digits += chr(Int(c))
                return Int(digits)
    except:
        pass
    return 0


@fieldwise_init
struct _Report(ImplicitlyCopyable, ThreadTransferable):
    var errors: Int
    var rows: UInt64
    var ns: UInt64
    var spilled: UInt64
    var resident: UInt64


struct _Job(Movable, OnceThunk, ThreadTransferable):
    var role: Int
    var bank: Optional[DagBank]
    var writer: Optional[DagWriter]
    var view: DagView
    var done: ArcPointer[Atomic[Int]]
    var heads: InlineArray[UInt32, 6]
    var target: UInt64
    var seed: UInt64
    var path: String
    comptime Out = _Report
    comptime Error = Never

    def __init__(out self, role: Int, var bank: Optional[DagBank], var writer: Optional[DagWriter], view: DagView,
                 done: ArcPointer[Atomic[Int]], heads: InlineArray[UInt32, 6], target: UInt64, seed: UInt64, path: String):
        self.role = role
        self.bank = bank^
        self.writer = writer^
        self.view = view.copy()
        self.done = done.copy()
        self.heads = heads.copy()
        self.target = target
        self.seed = seed
        self.path = path

    def call_once(deinit self) -> _Report:
        if self.role == 0:
            return _write(self.writer.take(), self.done, self.heads, self.target)
        if self.role == 1:
            return _drive(self.bank.take(), self.done, self.target, self.path, Int(self.seed))
        return _read(self.view, self.done, self.seed)


def _write(var w: DagWriter, done: ArcPointer[Atomic[Int]], heads: InlineArray[UInt32, 6], target: UInt64) -> _Report:
    """lit, pair(previous lit, lit), proof(pair): three rows a step, about two nodes per proof."""
    var errors = 0
    var spilled: UInt64 = 0
    var b = Budget(UInt64.MAX)
    var lit = HeadId(heads[0])
    var pair = HeadId(heads[1])
    var t0 = perf_counter_ns()
    try:
        var previous = w.intern_node(lit, 0, Span(List[NodeId]()), b)
        var args = List[NodeId](capacity=2)
        var ops = List[UInt32](capacity=1)
        var i: UInt64 = 1
        var next_spill: UInt64 = 1 << 20
        while w.sequence() < target:
            var x = w.intern_node(lit, i, Span(List[NodeId]()), b)
            args.clear()
            args.append(previous)
            args.append(x)
            var y = w.intern_node(pair, 0, Span(args), b)
            ops.clear()
            ops.append(y.index)
            _ = w.intern_proof(0x00, Span(ops), y, HSetId(heads[2]), DSetId(heads[3]), CtxId(heads[4]), TheoryId(heads[5]),
                               TheoryId(heads[5]), b)
            previous = x
            i += 1
            if (w.sequence() & (CHUNK - 1)) < 3:
                _ = w.publish()
            if w.sequence() >= next_spill:
                spilled += w.spill()
                next_spill += 1 << 20
        _ = w.publish()
        spilled += w.spill()
    except e:
        print("writer:", e)
        errors += 1
    var t1 = perf_counter_ns()
    done[].store[ordering=Ordering.RELEASE](1)
    return _Report(errors, w.sequence(), UInt64(t1 - t0), spilled, 0)


def _drive(var bank: DagBank, done: ArcPointer[Atomic[Int]], target: UInt64, path: String, readers: Int) -> _Report:
    """The checker's role: chunks of the unverified rows, read under one guarded view each, then a verdict."""
    var errors = 0
    var rows: UInt64 = 0
    var b = Budget(UInt64.MAX)
    var children = List[NodeId](capacity=2)
    var t0 = perf_counter_ns()
    try:
        while True:
            var finished = done[].load[ordering=Ordering.ACQUIRE]() >= 1
            var view = bank.check_view().guarded()
            var first = bank.watermark()
            var top = view.top()
            if first >= top:
                if finished and bank.committed() <= bank.watermark():
                    break
                continue
            var end = min(top, first + CHUNK)
            for s in range(first, end):
                var r = view.locate(s)
                if r.table == T_NODE:
                    var id = NodeId(r.index)
                    var row = view.node(id)
                    children.clear()
                    view.children(id, children)
                    var again = view.lookup_node(row.head, row.payload, Span(children), b)
                    if not again or again.value().index != id.index:
                        errors += 1
                elif r.table == T_PROOF:
                    _ = view.proof(ProofId(r.index))
            rows += end - first
            _ = bank.submit(Verdict(view, first, end, end, 0, List[FactRow](), List[AnswerRow]()))
    except e:
        print("driver:", e)
        errors += 1
    var t1 = perf_counter_ns()
    _ = target
    # What the bank holds, by table, before and after freeing what the readers had kept retired.
    while done[].load[ordering=Ordering.ACQUIRE]() < 1 + readers:
        pass
    var before = bank.bytes_by_table()
    bank.reclaim()
    var after = bank.bytes_by_table()
    var names = ["pool", "head", "node", "local", "ctx", "hset", "dset", "seg", "decl", "theory", "proof", "fact", "answer", "log", "records", "-"]
    for t in range(32):
        if before[t] != 0 or after[t] != 0:
            var label = String(names[t % 16]) + (" index" if t >= 16 else "")
            print("  ", label, ": before reclaim", Float64(before[t]) / Float64(rows), "B/row, after", Float64(after[t]) / Float64(rows), "B/row")
    var file: UInt64 = 0
    try:
        file = UInt64(stat(path).st_size)  # before the bank, and its spill file, are dropped
    except:
        pass
    return _Report(errors, rows, UInt64(t1 - t0), file, bank.resident_bytes())


def _read(start: DagView, done: ArcPointer[Atomic[Int]], seed: UInt64) -> _Report:
    """The facade's role: random verified rows under guarded views."""
    var errors = 0
    var rows: UInt64 = 0
    var x = seed * 2654435761 + 1
    var view = start.copy()
    var t0 = perf_counter_ns()
    while done[].load[ordering=Ordering.ACQUIRE]() == 0:
        try:
            view = view.refreshed()
            var g = view.guarded()
            var n = g.citable_count[T_NODE]()
            if n == 0:
                continue
            for _ in range(4096):
                x = x * 6364136223846793005 + 1442695040888963407
                _ = g.node(NodeId(UInt32((x >> 33) % UInt64(n))))
                rows += 1
        except e:
            print("reader:", e)
            errors += 1
            break
    var t1 = perf_counter_ns()
    _ = done[].fetch_add(1)  # readers count themselves out: the driver waits for 1 + readers
    return _Report(errors, rows, UInt64(t1 - t0), 0, 0)


@fieldwise_init
struct _Spawn(Movable, Unary):
    comptime Arg = _Job
    comptime Out = IO[_Report, Never]
    comptime Error = Never

    def call(self, var job: _Job) -> IO[_Report, Never]:
        return IO[_Report, Never].blocking(job^)


def main() raises:
    var target: UInt64 = 24_000_000
    var readers = 2
    var args = argv()
    if len(args) > 1:
        target = UInt64(Int(args[1]))
    if len(args) > 2:
        readers = Int(args[2])
    var dir = String(args[3]) if len(args) > 3 else mkdtemp()
    # A spill directory of "-" runs without spilling, for comparison.
    var bank = DagBank(DagLimits(), String() if dir == "-" else dir + "/spill")
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var pair = w.register_head(String("app").as_bytes(), 2, True, 0, 0, False, 0, DeclId.none(), b)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var d0 = w.intern_dset(Span(List[UInt64]()), b)
    var frame = w.intern_context(CtxId.none(), root, d0)
    var h0 = w.intern_hset(Span(List[NodeId]()), b)
    _ = w.publish()
    var heads = InlineArray[UInt32, 6](fill=0)
    heads[0] = lit.index
    heads[1] = pair.index
    heads[2] = h0.index
    heads[3] = d0.index
    heads[4] = frame.index
    heads[5] = root.index
    var done = ArcPointer(Atomic[Int](0))
    var view = bank.check_view()
    var jobs = List[_Job]()
    var path = dir + "/spill"
    jobs.append(_Job(0, None, Optional(w^), view, done, heads, target, 0, path))
    jobs.append(_Job(1, Optional(bank^), None, view, done, heads, target, UInt64(readers), path))
    for r in range(readers):
        jobs.append(_Job(2, None, None, view, done, heads, target, UInt64(r + 7), path))
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    config.max_blocking_threads = readers + 2
    config.blocking_pool = BlockingPool(max_workers=readers + 2, idle_timeout=config.blocking_idle_timeout)
    var program = par_traverse_n(readers + 2, jobs^, _Spawn())
    var outcome = run_io(program^, config)
    var reports = outcome.take()._take_ok()
    var errors = 0
    var read_rows: UInt64 = 0
    for r in reports:
        errors += r.errors
    for k in range(2, len(reports)):
        read_rows += reports[k].rows
    var spill_file = reports[1].spilled
    print("rows appended:", reports[0].rows, "in", Float64(reports[0].ns) / 1e9, "s:", Float64(reports[0].rows) / (Float64(reports[0].ns) / 1e9), "rows/s")
    print("driver rows checked:", reports[1].rows, ":", Float64(reports[1].rows) / (Float64(reports[1].ns) / 1e9), "rows/s (one thread)")
    print("reader rows read:", read_rows, "by", readers, "readers")
    print("spilled bytes retired:", reports[0].spilled, "; spill file bytes:", spill_file)
    print("resident bytes at the end:", reports[1].resident, "(", Float64(reports[1].resident) / Float64(reports[0].rows), "B/row )")
    print("peak RSS (VmHWM):", _vm_hwm_kib() // 1024, "MiB")
    print("errors:", errors)
