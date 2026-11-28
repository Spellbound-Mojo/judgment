"""TD1.3 and TD1.4 in termbank.dag: reader threads that look up and read while the writer appends and seals index
segments never see a row above their view, never miss a row below it, and agree with the writer's ids."""
from std.atomic import Atomic, Ordering
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile
from fp.effects.async_runtime import run as run_io
from termbank import BankErrorKind, Budget
from termbank.dag import DagBank, DagLimits, DagView, DagWriter, DeclId, HeadId, NodeId, T_NODE

comptime PAIRS = 400000
"""Literal nodes the writer appends, each followed by a pair node from the second on."""
comptime READERS = 4


@always_inline
def _lit_id(i: Int) -> UInt32:
    """The id the writer gives literal `i`: literal 0 is node 0, then literals and pairs alternate."""
    return UInt32(0) if i == 0 else UInt32(2 * i - 1)


@fieldwise_init
struct _Report(ImplicitlyCopyable, ThreadTransferable):
    var errors: Int
    var rounds: Int
    var checks: Int


struct _Job(Movable, OnceThunk, ThreadTransferable):
    var writer: Optional[DagWriter]
    var view: DagView
    var done: ArcPointer[Atomic[Int]]
    var lit: HeadId
    var pair: HeadId
    var seed: Int
    comptime Out = _Report
    comptime Error = Never

    def __init__(out self, var writer: Optional[DagWriter], view: DagView, done: ArcPointer[Atomic[Int]], lit: HeadId, pair: HeadId, seed: Int):
        self.writer = writer^
        self.view = view.copy()
        self.done = done.copy()
        self.lit = lit
        self.pair = pair
        self.seed = seed

    def call_once(deinit self) -> _Report:
        if self.writer:
            return _write(self.writer.take(), self.done, self.lit, self.pair)
        return _read(self.view, self.done, self.lit, self.pair, self.seed)


def _write(var w: DagWriter, done: ArcPointer[Atomic[Int]], lit: HeadId, pair: HeadId) -> _Report:
    var errors = 0
    var b = Budget(UInt64.MAX)
    try:
        var previous = w.intern_node(lit, 0, Span(List[NodeId]()), b)
        for i in range(1, PAIRS):
            var n = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
            var args = [previous, n]
            _ = w.intern_node(pair, 0, Span(args), b)
            if n.index != _lit_id(i):
                errors += 1
            previous = n
            if i % 64 == 0:
                _ = w.publish()
        _ = w.publish()
    except:
        errors += 1
    done[].store[ordering=Ordering.RELEASE](1)
    return _Report(errors, 0, 0)


def _read(start: DagView, done: ArcPointer[Atomic[Int]], lit: HeadId, pair: HeadId, seed: Int) -> _Report:
    var errors = 0
    var rounds = 0
    var checks = 0
    var b = Budget(UInt64.MAX)
    var view = start.copy()
    var x = UInt64(seed * 2654435761 + 1)
    var finished = False
    while not finished:
        finished = done[].load[ordering=Ordering.ACQUIRE]() == 1
        view = view.refreshed()
        rounds += 1
        var count = view.count[T_NODE]()
        try:
            # Literals just below and above the view's count: found exactly when their id is below it.
            var middle = Int(count + 1) // 2
            for i in range(max(0, middle - 3), min(PAIRS, middle + 3)):
                var found = view.lookup_node(lit, UInt64(i), Span(List[NodeId]()), b)
                var expected = _lit_id(i) < count
                if Bool(found) != expected or (found and found.value().index != _lit_id(i)):
                    errors += 1
                checks += 1
            # A row at the count is not in the view.
            var above = False
            try:
                _ = view.node(NodeId(count))
            except e:
                above = e.kind == BankErrorKind.UNKNOWN_ID
            if not above:
                errors += 1
            # Random rows below the count read consistently and are found by their content.
            for _ in range(64):
                if count == 0:
                    break
                x = x * 6364136223846793005 + 1442695040888963407
                var id = NodeId(UInt32((x >> 33) % UInt64(count)))
                var row = view.node(id)
                var children = List[NodeId](capacity=2)
                view.children(id, children)
                for c in children:
                    if c.index >= id.index:
                        errors += 1
                var again = view.lookup_node(row.head, row.payload, Span(children), b)
                if not again or again.value().index != id.index:
                    errors += 1
                checks += 1
        except:
            errors += 1
    return _Report(errors, rounds, checks)


@fieldwise_init
struct _Spawn(Movable, Unary):
    comptime Arg = _Job
    comptime Out = IO[_Report, Never]
    comptime Error = Never

    def call(self, var job: _Job) -> IO[_Report, Never]:
        return IO[_Report, Never].blocking(job^)


def run() raises:
    """Run the test's checks."""
    # Small index segments: many seals, merges into runs and frees of retired memory while readers look up.
    var limits = DagLimits()
    limits.first_segment_rows = 1024
    limits.segment_rows = 8192
    var bank = DagBank(limits)
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var pair = w.register_head(String("pair").as_bytes(), 2, False, 0, 0, False, 0, DeclId.none(), b)
    _ = w.publish()
    var done = ArcPointer(Atomic[Int](0))
    var jobs = List[_Job]()
    jobs.append(_Job(Optional(w^), bank.check_view(), done, lit, pair, 0))
    for r in range(READERS):
        jobs.append(_Job(None, bank.check_view(), done, lit, pair, r + 1))
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    config.max_blocking_threads = READERS + 1
    config.blocking_pool = BlockingPool(max_workers=READERS + 1, idle_timeout=config.blocking_idle_timeout)
    var program = par_traverse_n(READERS + 1, jobs^, _Spawn())
    var outcome = run_io(program^, config)
    assert_true(Bool(outcome), "the runtime finished")
    var result = outcome.take()
    assert_true(result.is_ok(), "every job returned")
    var reports = result^._take_ok()
    assert_equal(len(reports), READERS + 1, "one report per job")
    assert_equal(reports[0].errors, 0, "the writer's ids")
    var rounds = 0
    for r in range(1, READERS + 1):
        assert_equal(reports[r].errors, 0, String("reader ", r, " saw an inconsistent view"))
        rounds += reports[r].rounds
    assert_true(rounds > READERS, "readers ran while the writer appended")
    var view = bank.check_view()
    assert_equal(Int(view.count[T_NODE]()), 2 * PAIRS - 1, "every node is published")
    print("concurrent reader rounds:", rounds)


def main() raises:
    run()
