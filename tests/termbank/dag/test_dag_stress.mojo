"""P2.4 stress for termbank.dag: concurrency and atomicity of the trusted storage, tested adversarially.

1. Readers at 1, 2, 4 and 8 threads read and look up while one writer appends, merges index runs, spills through a
   small frame cache, advances the watermark and commits workspaces. Readers hold guards and old views across
   publishes and spills. Every read below a view's top must return the value first read there, every lookup must
   be bounded by top, and a row's content must look up to the row itself.
2. Determinism: the writer's script depends only on the seed, so its final fingerprint (every row a view sees)
   and its workspace translations must be identical at every reader count.
3. Atomicity: failures injected by budget, CAPACITY and LIMIT into interning, declarations, workspace commits and
   spills leave everything a view can see unchanged, and the bank usable.

`SEED` and `ITERATIONS` set the run; the suite runs it under `weak_hash` too.
"""
from std.atomic import Atomic, Ordering
from std.memory import ArcPointer
from std.sys import get_defined_string
from std.tempfile import mkdtemp
from std.time import perf_counter_ns
from std.testing import assert_equal, assert_true
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile
from fp.effects.async_runtime import run as run_io
from termbank import BankError, BankErrorKind, Budget
from termbank.dag import (
    AnswerRow, DECL_TYPE_CONSTRUCTOR, DagBank, DagLimits, DagView, DagWriter, DeclId, FactRow, HeadId, NodeId,
    T_DECL, T_HEAD, T_NODE, T_POOL, TheoryId, VERDICT_THEORY, Verdict, Workspace,
)

comptime WEAK = get_defined_string["TEST_VARIANT", ""]() == "weak_hash"
"""Under `weak_hash` every key collides and interning is quadratic: the run is smaller."""
comptime SEED = 20261115
"""The run's seed: the writer's script and the readers' choices follow from it."""
comptime ITERATIONS = 6 if WEAK else 48
"""Writer rounds per run; each appends 400 nodes and may verify, spill or commit a workspace."""
comptime BATCH = 50 if WEAK else 200


@always_inline
def _mix(h: UInt64, v: UInt64) -> UInt64:
    var x = (h ^ v) * 0x9E37_79B9_7F4A_7C15
    return x ^ (x >> 29)


@always_inline
def _next(mut x: UInt64) -> UInt64:
    x = x * 6364136223846793005 + 1442695040888963407
    return x >> 17


def _fingerprint(v: DagView) raises BankError -> UInt64:
    """Everything a view sees of the bank: its bounds, counts, and every node's head, payload and children."""
    var view = v.guarded()
    var h = _mix(_mix(_mix(0, view.top()), view.watermark()), view.facts())
    h = _mix(_mix(_mix(h, UInt64(view.count[T_POOL]())), UInt64(view.count[T_HEAD]())), UInt64(view.count[T_DECL]()))
    var children = List[NodeId](capacity=4)
    for i in range(Int(view.count[T_NODE]())):
        var id = NodeId(UInt32(i))
        var row = view.node(id)
        h = _mix(_mix(h, UInt64(row.head.index)), row.payload)
        children.clear()
        view.children(id, children)
        for c in children:
            h = _mix(h, UInt64(c.index))
    return h


def _verify_all(mut bank: DagBank) raises BankError:
    var top = bank.committed()
    if top > bank.watermark():
        _ = bank.submit(Verdict(bank.check_view(), bank.watermark(), top, top, 0, List[FactRow](), List[AnswerRow]()))


def _verify_ws(mut ws: Workspace) raises BankError:
    var end = ws.committed()
    _ = ws.submit(Verdict(ws.view(), ws.watermark(), end, end, 0, List[FactRow](), List[AnswerRow]()))
    _ = ws.submit(Verdict(ws.view(), ws.theory_mark(), end, end, 0, List[FactRow](), List[AnswerRow](), VERDICT_THEORY))


# ===================================================================== 1 and 2: readers against one writer


@fieldwise_init
struct _Report(ImplicitlyCopyable, ThreadTransferable):
    var errors: Int
    var rounds: Int
    var checks: Int
    var fingerprint: UInt64


struct _Job(Movable, OnceThunk, ThreadTransferable):
    var bank: Optional[DagBank]
    var writer: Optional[DagWriter]
    var view: DagView
    var done: ArcPointer[Atomic[Int]]
    var lit: HeadId
    var pair: HeadId
    var seed: UInt64
    comptime Out = _Report
    comptime Error = Never

    def __init__(out self, var bank: Optional[DagBank], var writer: Optional[DagWriter], view: DagView,
                 done: ArcPointer[Atomic[Int]], lit: HeadId, pair: HeadId, seed: UInt64):
        self.bank = bank^
        self.writer = writer^
        self.view = view.copy()
        self.done = done.copy()
        self.lit = lit
        self.pair = pair
        self.seed = seed

    def call_once(deinit self) -> _Report:
        if self.writer:
            return _write(self.bank.take(), self.writer.take(), self.done, self.lit, self.pair)
        return _read(self.view, self.done, self.lit, self.pair, self.seed)


def _write(var bank: DagBank, var w: DagWriter, done: ArcPointer[Atomic[Int]], lit: HeadId, pair: HeadId) -> _Report:
    """The writer's script: a function of `SEED` alone, whatever the readers do."""
    var errors = 0
    var h: UInt64 = 0
    var b = Budget(UInt64.MAX)
    var x = UInt64(SEED)
    var payload: UInt64 = 1
    try:
        var previous = w.intern_node(lit, 0, Span(List[NodeId]()), b)
        for it in range(ITERATIONS):
            for _ in range(BATCH):
                var n = w.intern_node(lit, payload, Span(List[NodeId]()), b)
                payload += 1
                var args = [previous, n]
                _ = w.intern_node(pair, 0, Span(args), b)
                previous = n
            _ = w.publish()
            if it % 3 == 1:
                _verify_all(bank)
            if it % 5 == 2:
                h = _mix(h, w.spill())
            if it % 4 == 3:
                # A workspace that repeats some base literals and adds new ones, committed back.
                var ws = bank.workspace(bank.verified_view())
                var made = List[NodeId]()
                for _ in range(64):
                    var p = _next(x) % (payload + 64)
                    made.append(ws.writer().intern_node(lit, p + 1_000_000 * UInt64(p % 2), Span(List[NodeId]()), b))
                _ = ws.writer().publish()
                _verify_ws(ws)
                var tr = ws^.commit(w, b)
                for m in made:
                    h = _mix(h, UInt64(tr.map(m).index))
        _ = w.publish()
        _verify_all(bank)
        h = _mix(h, _fingerprint(bank.check_view()))
        if bank.full_probes() != 0:
            print("writer: full index segments probed", bank.full_probes())
            errors += 1
    except e:
        print("writer:", e)
        errors += 1
    done[].store[ordering=Ordering.RELEASE](1)
    return _Report(errors, 0, 0, h)


def _read(start: DagView, done: ArcPointer[Atomic[Int]], lit: HeadId, pair: HeadId, seed: UInt64) -> _Report:
    var errors = 0
    var rounds = 0
    var checks = 0
    var b = Budget(UInt64.MAX)
    var x = seed * 2654435761 + 1
    var samples_id = List[UInt32]()
    var samples_payload = List[UInt64]()
    var samples_head = List[UInt32]()
    var view = start.copy()
    # An old guarded view, kept across the writer's publishes and spills: it owns its epoch.
    var old = start.guarded()
    var finished = False
    while not finished:
        finished = done[].load[ordering=Ordering.ACQUIRE]() == 1
        rounds += 1
        try:
            view = view.refreshed()
            var g = view.guarded()
            var r = g.copy() if rounds % 2 == 0 else view.copy()
            var count = r.count[T_NODE]()
            # The row at the count is not in the view.
            var above = False
            try:
                _ = r.node(NodeId(count))
            except e:
                above = e.kind == BankErrorKind.UNKNOWN_ID
            if not above:
                errors += 1
            for _ in range(32):
                if count == 0:
                    break
                var id = NodeId(UInt32(_next(x) % UInt64(count)))
                var row = r.node(id)
                var children = List[NodeId](capacity=2)
                r.children(id, children)
                for c in children:
                    if c.index >= id.index:
                        errors += 1
                var again = r.lookup_node(row.head, row.payload, Span(children), b)
                if not again or again.value().index != id.index:
                    errors += 1
                if len(samples_id) < 512:
                    samples_id.append(id.index)
                    samples_payload.append(row.payload)
                    samples_head.append(row.head.index)
                checks += 1
            # Every sampled row still reads as first read, in this view and in the old one.
            for _ in range(16):
                if len(samples_id) == 0:
                    break
                var k = Int(_next(x) % UInt64(len(samples_id)))
                var id = NodeId(samples_id[k])
                var row = r.node(id)
                if row.payload != samples_payload[k] or row.head.index != samples_head[k]:
                    errors += 1
                if id.index < old.count[T_NODE]():
                    var o = old.node(id)
                    if o.payload != samples_payload[k] or o.head.index != samples_head[k]:
                        errors += 1
                checks += 1
            # Lookups are bounded by top: a literal found lies below the count and holds the payload asked for.
            for _ in range(8):
                var p = _next(x) % (UInt64(count) + 4096)
                var f = r.lookup_node(lit, p, Span(List[NodeId]()), b)
                if f:
                    if f.value().index >= count or r.node(f.value()).payload != p:
                        errors += 1
                var fo = old.lookup_node(lit, p, Span(List[NodeId]()), b)
                if fo and fo.value().index >= old.count[T_NODE]():
                    errors += 1
                checks += 1
            # Every eighth round, the old view moves on to this one; its old epoch ends with its last copy.
            if rounds % 8 == 0:
                old = view.guarded()
        except e:
            print("reader:", e)
            errors += 1
    _ = pair
    return _Report(errors, rounds, checks, 0)


@fieldwise_init
struct _Spawn(Movable, Unary):
    comptime Arg = _Job
    comptime Out = IO[_Report, Never]
    comptime Error = Never

    def call(self, var job: _Job) -> IO[_Report, Never]:
        return IO[_Report, Never].blocking(job^)


def _limits() -> DagLimits:
    """Small index segments, so runs merge and are freed while readers look up; a 1 MiB cache, so frames evict."""
    var limits = DagLimits()
    limits.first_segment_rows = 1024
    limits.segment_rows = 8192
    limits.cache_bytes = UInt64(1) << 20
    return limits^


def _run_readers(readers: Int) raises -> UInt64:
    var bank = DagBank(limits=_limits(), spill_path=mkdtemp() + "/spill")
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var pair = w.register_head(String("pair").as_bytes(), 2, False, 0, 0, False, 0, DeclId.none(), b)
    _ = w.publish()
    var done = ArcPointer(Atomic[Int](0))
    var jobs = List[_Job]()
    var view = bank.check_view()
    jobs.append(_Job(Optional(bank^), Optional(w^), view, done, lit, pair, 0))
    for r in range(readers):
        jobs.append(_Job(None, None, view, done, lit, pair, UInt64(SEED + r + 1)))
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    config.max_blocking_threads = readers + 1
    config.blocking_pool = BlockingPool(max_workers=readers + 1, idle_timeout=config.blocking_idle_timeout)
    var program = par_traverse_n(readers + 1, jobs^, _Spawn())
    var outcome = run_io(program^, config)
    assert_true(Bool(outcome), "the runtime finished")
    var result = outcome.take()
    assert_true(result.is_ok(), "every job returned")
    var reports = result^._take_ok()
    assert_equal(reports[0].errors, 0, "the writer's script")
    var rounds = 0
    var checks = 0
    for r in range(1, readers + 1):
        assert_equal(reports[r].errors, 0, String("reader ", r, " of ", readers, " saw an inconsistent view"))
        rounds += reports[r].rounds
        checks += reports[r].checks
    print("readers", readers, ": rounds", rounds, ", checks", checks, ", fingerprint", reports[0].fingerprint)
    return reports[0].fingerprint


# ===================================================================== 3: atomicity


def _base(limits: DagLimits = DagLimits(), spill_path: String = "") raises BankError -> DagBank:
    return DagBank(limits=limits, spill_path=spill_path)


def _unchanged(bank: DagBank, before: UInt64, seq: UInt64, w: DagWriter, what: String) raises:
    assert_equal(w.sequence(), seq, String(what, ": the writer's sequence"))
    assert_equal(_fingerprint(bank.check_view()), before, String(what, ": what a view sees"))


def _budget_failures() raises:
    var bank = _base()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var pair = w.register_head(String("pair").as_bytes(), 2, False, 0, 0, False, 0, DeclId.none(), b)
    var a = w.intern_node(lit, 1, Span(List[NodeId]()), b)
    var c = w.intern_node(lit, 2, Span(List[NodeId]()), b)
    _ = w.publish()
    for k in range(3):
        var before = _fingerprint(bank.check_view())
        var seq = w.sequence()
        var small = Budget(UInt64(k))
        var raised = False
        try:
            var args = [a, c]
            _ = w.intern_node(pair, 0, Span(args), small)
        except e:
            raised = e.kind == BankErrorKind.LIMIT
        assert_true(raised, "a budget too small raises LIMIT")
        _ = w.publish()
        _unchanged(bank, before, seq, w, "a failed intern_node")
        try:
            _ = w.intern_bytes(String("never").as_bytes(), small)
        except:
            pass
        try:
            var items = [a, c]
            _ = w.intern_hset(Span(items), small)
        except:
            pass
        _ = w.publish()
        _unchanged(bank, before, seq, w, "failed intern_bytes and intern_hset")
    var args = [a, c]
    assert_equal(Int(w.intern_node(pair, 0, Span(args), b).index), 2, "the next node takes the next id")


def _capacity_failures() raises:
    var limits = DagLimits()
    limits.rows[T_NODE] = 10
    limits.rows[T_DECL] = 1
    var bank = _base(limits)
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    for i in range(10):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var g = w.new_segment(root)
    var name = w.intern_bytes(String("t").as_bytes(), b)
    var ops = [name.index, UInt32(0)]
    _ = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(ops))
    _ = w.publish()
    var before = _fingerprint(bank.check_view())
    var seq = w.sequence()
    var raised = Optional[BankErrorKind]()
    try:
        _ = w.intern_node(lit, 99, Span(List[NodeId]()), b)
    except e:
        raised = e.kind
    assert_true(Bool(raised) and raised.value() == BankErrorKind.CAPACITY, "a full NODE table")
    raised = None
    try:
        _ = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(ops))
    except e:
        raised = e.kind
    assert_true(Bool(raised) and raised.value() == BankErrorKind.CAPACITY, "a full DECL table")
    _ = w.publish()
    _unchanged(bank, before, seq, w, "capacity failures")
    assert_equal(Int(w.intern_node(lit, 3, Span(List[NodeId]()), b).index), 3, "an existing node is still found")
    _ = w.intern_bytes(String("more").as_bytes(), b)
    _ = w.publish()


def _limit_failures() raises:
    """Memory shares from tight to roomy: whichever allocation fails first, nothing a view sees changes."""
    var share: UInt64 = 64 << 10
    var failures = 0
    while share < ((UInt64(2) << 20) if WEAK else (UInt64(48) << 20)):
        var limits = DagLimits()
        limits.memory_bytes = share
        limits.first_segment_rows = 512
        limits.segment_rows = 4096
        var made = Optional[DagBank]()
        try:
            made = Optional(_base(limits))
        except e:
            assert_true(e.kind == BankErrorKind.LIMIT, "only LIMIT")
            failures += 1  # the share could not hold the bank's first allocations: nothing was made
        if made:
            var bank = made.take()
            var w = bank.writer()
            var b = Budget(UInt64.MAX)
            var lit = HeadId(0)
            var wide = HeadId(0)
            var previous = NodeId(0)
            var ready = True
            try:
                _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
                lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
                wide = w.register_head(String("wide").as_bytes(), 3, True, 1, 0, False, 0, DeclId.none(), b)
                previous = w.intern_node(lit, 0, Span(List[NodeId]()), b)
            except e:
                assert_true(e.kind == BankErrorKind.LIMIT, "only LIMIT")
                failures += 1
                ready = False
            var i = 1
            while ready:
                _ = w.publish()
                var seq = w.sequence()
                var nodes = w.count[T_NODE]()
                try:
                    var n = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
                    var args = [previous, n, previous, n]
                    _ = w.intern_node(wide, UInt64(i), Span(args), b)
                    _ = w.intern_bytes(String("s", i).as_bytes(), b)
                    previous = n
                    i += 1
                except e:
                    assert_true(e.kind == BankErrorKind.LIMIT, "only LIMIT")
                    # A failed call may have appended the earlier rows of this step; those are whole rows.
                    _ = w.publish()
                    var v = bank.check_view()
                    assert_true(v.count[T_NODE]() >= nodes, "rows only grow")
                    # Nothing of the failing call itself is visible: the sequence is at a whole step's row.
                    assert_true(w.sequence() == seq or w.sequence() == seq + 1 or w.sequence() == seq + 2,
                                String("LIMIT at a share of ", share, " left only whole rows"))
                    assert_equal(v.top(), w.sequence(), "the view's top is the writer's sequence")
                    # Still usable: every node reads and looks up to itself.
                    var lb = Budget(UInt64.MAX)
                    var children = List[NodeId]()
                    for k in range(Int(v.count[T_NODE]())):
                        var id = NodeId(UInt32(k))
                        var row = v.node(id)
                        children.clear()
                        v.children(id, children)
                        var f = v.lookup_node(row.head, row.payload, Span(children), lb)
                        assert_true(Bool(f) and f.value().index == id.index, "a row looks up to itself after LIMIT")
                    failures += 1
                    break
        share = share * 3 // 2
    assert_true(failures > 0, "some shares ran out")


def _ws_bank(mut out_writer: Optional[DagWriter]) raises -> DagBank:
    """A deterministic base with a verified prefix, and its writer."""
    var limits = DagLimits()
    limits.first_segment_rows = 64
    limits.segment_rows = 512
    var bank = DagBank(limits=limits)
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    _ = w.register_head(String("pair").as_bytes(), 2, False, 0, 0, False, 0, DeclId.none(), b)
    for i in range(100):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    _ = w.publish()
    _verify_all(bank)
    var top = bank.committed()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow](), VERDICT_THEORY))
    out_writer = Optional(w^)
    return bank^


def _ws_fill(mut ws: Workspace) raises -> List[NodeId]:
    var b = Budget(UInt64.MAX)
    var lit = HeadId(0)  # the base's heads: "lit", then "pair"
    var pair = HeadId(1)
    var made = List[NodeId]()
    var previous = ws.writer().intern_node(lit, 5, Span(List[NodeId]()), b)
    for i in range(150 if WEAK else 600):
        var n = ws.writer().intern_node(lit, UInt64(i * 7 % 900), Span(List[NodeId]()), b)
        var args = [previous, n]
        made.append(ws.writer().intern_node(pair, 0, Span(args), b))
        previous = n
    _ = ws.writer().publish()
    _verify_ws(ws)
    return made^


def _commit_failures() raises:
    """A commit failing at every budget step leaves the base as it was; then an equal commit gives the reference."""
    var rwo = Optional[DagWriter]()
    var ref_bank = _ws_bank(rwo)
    var rw = rwo.take()
    var ref_ws = ref_bank.workspace(ref_bank.check_view())
    var made = _ws_fill(ref_ws)
    var b = Budget(UInt64.MAX)
    var reference = ref_ws^.commit(rw, b)
    var reference_print = _fingerprint(ref_bank.check_view())
    var step = 0
    while step < 2400:
        var wo = Optional[DagWriter]()
        var bank = _ws_bank(wo)
        var w = wo.take()
        var ws = bank.workspace(bank.check_view())
        var mine = _ws_fill(ws)
        var before = _fingerprint(bank.check_view())
        var seq = w.sequence()
        var small = Budget(UInt64(step))
        var failed = False
        try:
            _ = ws^.commit(w, small)
        except e:
            failed = True
            assert_true(e.kind == BankErrorKind.LIMIT, "the budget ran out")
        if not failed:
            break
        _unchanged(bank, before, seq, w, String("a commit failing at budget ", step))
        _ = w.publish()
        _unchanged(bank, before, seq, w, String("a commit failing at budget ", step, ", after a publish"))
        # Usable: an equal workspace commits to the reference translation and bytes.
        var again = bank.workspace(bank.check_view())
        _ = _ws_fill(again)
        var tr = again^.commit(w, b)
        for k in range(len(mine)):
            assert_equal(tr.map(mine[k]).index, reference.map(made[k]).index, "the same translation after a failed commit")
        assert_equal(_fingerprint(bank.check_view()), reference_print, "the same bytes after a failed commit")
        step += 97
    assert_true(step > 0, "some commits failed")
    _ = made^


def _spill_failures() raises:
    # A spill file that cannot be created: STORAGE, nothing changes, and the bank goes on.
    var bank = DagBank(spill_path="/nonexistent-dir-for-dag-stress/spill")
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    for i in range(300000):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    _ = w.publish()
    _verify_all(bank)
    var before = _fingerprint(bank.check_view())
    var seq = w.sequence()
    var raised = Optional[BankErrorKind]()
    try:
        _ = w.spill()
    except e:
        raised = e.kind
    assert_true(Bool(raised) and raised.value() == BankErrorKind.STORAGE, "an uncreatable spill file")
    _unchanged(bank, before, seq, w, "a failed spill")
    _ = w.intern_node(lit, 300000, Span(List[NodeId]()), b)
    _ = w.publish()
    # A share too small for the frame cache: LIMIT before anything spills.
    var limits = DagLimits()
    limits.cache_bytes = UInt64(1) << 30
    limits.memory_bytes = UInt64(512) << 20
    var bank2 = DagBank(limits=limits, spill_path=mkdtemp() + "/spill")
    var w2 = bank2.writer()
    _ = w2.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit2 = w2.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    for i in range(300000):
        _ = w2.intern_node(lit2, UInt64(i), Span(List[NodeId]()), b)
    _ = w2.publish()
    _verify_all(bank2)
    before = _fingerprint(bank2.check_view())
    seq = w2.sequence()
    var resident = bank2.resident_bytes()
    raised = None
    try:
        _ = w2.spill()
    except e:
        raised = e.kind
    assert_true(Bool(raised) and raised.value() == BankErrorKind.LIMIT, "a frame cache beyond the share")
    _unchanged(bank2, before, seq, w2, "a spill refused by the share")
    assert_equal(bank2.resident_bytes(), resident, "nothing was retired")


def run() raises:
    """Run the test's checks."""
    var t = perf_counter_ns()
    _budget_failures()
    _capacity_failures()
    _limit_failures()
    print("limit failures ms", (perf_counter_ns() - t) // 1000000)
    t = perf_counter_ns()
    _commit_failures()
    print("commit failures ms", (perf_counter_ns() - t) // 1000000)
    t = perf_counter_ns()
    comptime if not WEAK:  # spilling needs whole 1 MiB blocks of chunks: too many rows to intern under weak_hash
        _spill_failures()
    print("spill failures ms", (perf_counter_ns() - t) // 1000000)
    var first = _run_readers(1)
    for readers in [2, 4, 8]:
        assert_equal(_run_readers(readers), first, String("the writer's results at ", readers, " readers"))


def main() raises:
    run()
