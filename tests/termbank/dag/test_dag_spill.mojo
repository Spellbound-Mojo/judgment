"""TD1.10 and TD1.11 in termbank.dag: row chunks below the verified watermark spill to verified blocks and read back
equal, with and without a held reader guard; lookups still find spilled rows; cold index runs spill and every lookup,
the writer's deduplication and later merges over them give the ids they gave resident; a corrupted block raises
`STORAGE`; the frame cache stays within its charged frames."""
from std.ffi import c_int, external_call
from std.sys import CompilationTarget, get_defined_string
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import BankErrorKind, Budget
from termbank.dag import ANSWER_ENTAILS, AnswerKey, AnswerRow, FactKey, NONE, DagBank, DagLimits, DagView, DagWriter, DeclId, FactRow, HeadId, NodeId, PoolId, T_NODE, TheoryId, Verdict

comptime ROWS = 1 << 21
"""Literal nodes: 32 full chunks of every node column, so even one-byte columns fill a block."""
comptime WEAK = get_defined_string["TEST_VARIANT", ""]() == "weak_hash"
"""In the `weak_hash` build every fragment is 0, so a lookup scans every run whole: fewer lookups."""
comptime FRAMES = 8
"""Enough for one node row's columns at once (a row reads up to six column blocks)."""


def _bank(path: String, mut lit: HeadId, mut w: Optional[DagWriter], small_segments: Bool = False) raises -> DagBank:
    """A bank with a root theory, one head and `ROWS` literal nodes, published and verified; with `small_segments`,
    index segments of at most 8,192 rows, so runs of every tier form."""
    var limits = DagLimits()
    limits.cache_bytes = UInt64(FRAMES) << 16
    if small_segments:
        limits.first_segment_rows = 1024
        limits.segment_rows = 8192
    var bank = DagBank(limits=limits, spill_path=path)
    w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.value().intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    lit = w.value().register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    for i in range(ROWS):
        _ = w.value().intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var top = w.value().publish()
    var view = bank.check_view()
    _ = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    assert_equal(bank.watermark(), top, "every row is verified")
    return bank^


def _check(view: DagView, lit: HeadId, what: String) raises:
    """Runs of rows in spilled and resident chunks, and a few random rows, read and look up as interned."""
    var b = Budget(UInt64.MAX)
    var rows = List[Int]()
    for start in [0, ROWS // 2 + 77, ROWS - 300]:
        for i in range(start, start + 300):
            rows.append(i)
    var x: UInt64 = 12345
    for _ in range(24):
        x = x * 6364136223846793005 + 1442695040888963407
        rows.append(Int((x >> 33) % UInt64(ROWS)))
    for k in range(len(rows)):
        var i = rows[k]
        var row = view.node(NodeId(UInt32(i)))
        assert_equal(row.payload, UInt64(i), String(what, ": payload"))
        assert_equal(row.head.index, lit.index, String(what, ": head"))
        if k % 8 == 0:
            var found = view.lookup_node(lit, UInt64(i), Span(List[NodeId]()), b)
            assert_true(Bool(found) and found.value().index == UInt32(i), String(what, ": lookup"))


def _spill_and_read() raises:
    var path = mkdtemp() + "/spill"
    var lit = HeadId.none()
    var writer = Optional[DagWriter]()
    var bank = _bank("", lit, writer)
    bank.set_spill_path(path)
    var w = writer.take()
    var resident = bank.resident_bytes()
    var retired = w.spill()
    assert_true(retired > 0, "full chunks below the watermark spill")
    assert_true(bank.resident_bytes() < resident, "spilled chunks are freed")
    var charged = bank.charged_bytes()
    var view = bank.check_view()
    var before = bank.spill_misses()
    var probes = view.prefetch_rows(0, 1024)
    assert_true(probes > 0 and probes <= view.prefetch_capacity(), "prefetch uses its bounded page share")
    assert_true(bank.spill_misses() - before <= UInt64(probes), "prefetch uses existing frames")
    assert_equal(view.prefetch_rows(0, 1024, 0), 0, "a zero allowance does no I/O")
    var invalid = False
    try:
        _ = view.prefetch_rows(0, view.top() + 1)
    except e:
        invalid = e.kind == BankErrorKind.UNKNOWN_ID
    assert_true(invalid, "prefetch rejects ranges outside the view")
    _check(view, lit, "unguarded")
    _check(view.guarded(), lit, "guarded")
    assert_equal(bank.charged_bytes(), charged, "reads allocate nothing beyond the charged frames")
    # Spilling again moves nothing new; the tail chunk stays resident.
    assert_equal(w.spill(), 0, "nothing more to spill")
    assert_equal(Int(view.count[T_NODE]()), ROWS, "the count")


def _lookups(view: DagView, lit: HeadId, keys: List[Int], mut b: Budget) raises -> List[Int]:
    """Each key's lookup result: the node's id, or -1."""
    var out = List[Int]()
    for i in keys:
        var found = view.lookup_node(lit, UInt64(i), Span(List[NodeId]()), b)
        out.append(Int(found.value().index) if found else -1)
    return out^


def _has_hole(path: String) raises -> Bool:
    """Whether the file has a hole before its end (`lseek` with `SEEK_HOLE`)."""
    var c = List[UInt8]()
    for b in path.as_bytes():
        c.append(b)
    c.append(0)
    var fd = external_call["open", c_int, num_fixed_args=2](c.unsafe_ptr(), c_int(0), UInt32(0))
    assert_true(fd >= 0, "the spill file opens")
    var end = external_call["lseek", Int64](fd, Int64(0), c_int(2))
    var hole = external_call["lseek", Int64](fd, Int64(0), c_int(4))
    _ = external_call["close", c_int](fd)
    return hole >= 0 and hole < end


def _index_runs() raises:
    """TD1.11's cold index runs: the node index's runs spill, and every lookup, the writer's deduplication and a
    later merge over spilled runs give the ids they gave resident."""
    var path = mkdtemp() + "/spill"
    var lit = HeadId.none()
    var writer = Optional[DagWriter]()
    var bank = _bank(path, lit, writer, small_segments=True)
    var w = writer.take()
    var b = Budget(UInt64.MAX)
    var keys = List[Int]()
    var x: UInt64 = 777
    var n = 40 if WEAK else 3000
    for k in range(n):
        x = x * 6364136223846793005 + 1442695040888963407
        # Present keys, and some absent ones (payloads no row has).
        keys.append(Int((x >> 33) % UInt64(ROWS)) if k % 5 != 0 else ROWS + 100 + k)
    var before = _lookups(bank.check_view(), lit, keys, b)
    var index_before = bank.bytes_by_table()[16 + T_NODE]
    _ = w.spill()
    var index_after = bank.bytes_by_table()[16 + T_NODE]
    assert_true(index_after < index_before, String("the node index's cold runs spill: ", index_before, " -> ", index_after))
    var view = bank.check_view()
    var after = _lookups(view, lit, keys, b)
    var guarded = _lookups(view.guarded(), lit, keys, b)
    for k in range(len(keys)):
        assert_equal(after[k], before[k], "a lookup through spilled runs")
        assert_equal(guarded[k], before[k], "a guarded lookup through spilled runs")
    # The writer deduplicates through spilled runs: interning an existing node gives its id and appends nothing.
    var top = view.count[T_NODE]()
    for k in range(0, len(keys), 7):
        if keys[k] < ROWS:
            var id = w.intern_node(lit, UInt64(keys[k]), Span(List[NodeId]()), b)
            assert_equal(Int(id.index), keys[k], "the writer finds a node in a spilled run")
    _ = w.publish()
    assert_equal(bank.check_view().count[T_NODE](), top, "deduplication appends nothing")
    # More rows, verified and spilled every 32,768: each new tier-0 run spills, and the tiers cascade over spilled
    # runs, which each merge reads back and verifies.
    var more = 1 << 18 if WEAK else 1 << 20
    for i in range(more):
        _ = w.intern_node(lit, UInt64(ROWS + (1 << 24) + i), Span(List[NodeId]()), b)
        if (i + 1) % 32768 == 0:
            var end = w.publish()
            _ = bank.submit(Verdict(bank.check_view(), bank.watermark(), end, end, 0, List[FactRow](), List[AnswerRow]()))
            _ = w.spill()
    assert_true(bank.index_read_backs() > 0, "a merge read spilled runs back")
    # The blocks of runs read back are dead once their run set is retired, and no reader holds one: freed as holes.
    bank.reclaim()
    comptime if CompilationTarget.is_linux():
        assert_true(bank.spill_released_bytes() > 0, "dead index-run blocks are freed")
        assert_true(_has_hole(path), "the spill file has a hole where they were")
    var again = _lookups(bank.check_view(), lit, keys, b)
    for k in range(len(keys)):
        assert_equal(again[k], before[k], "a lookup after merges over spilled runs")
    var newer = List[Int]()
    for k in range(0, more, more // 64):
        newer.append(ROWS + (1 << 24) + k)
    var found = _lookups(bank.check_view(), lit, newer, b)
    for k in range(len(newer)):
        assert_equal(found[k], ROWS + (newer[k] - ROWS - (1 << 24)), "a later node")
    print("index runs: node index", index_before, "->", index_after, "bytes;", bank.index_read_backs(),
          "runs read back for merges; lookups equal through spilled runs")


def _corrupt() raises:
    var path = mkdtemp() + "/spill"
    var lit = HeadId.none()
    var writer = Optional[DagWriter]()
    var bank = _bank(path, lit, writer)
    var w = writer.take()
    _ = w.spill()
    var data: List[UInt8]
    with open(path, "r") as f:
        data = f.read_bytes()
    assert_true(len(data) >= 1 << 20, "blocks were written")
    for i in range(777, len(data), 4096):
        data[i] ^= 1
    with open(path, "w") as f:
        f.write_bytes(Span(data))
    var view = bank.check_view()
    var raised = Optional[BankErrorKind]()
    try:
        _ = view.node(NodeId(5))
    except e:
        raised = e.kind
    assert_true(Bool(raised) and raised.value() == BankErrorKind.STORAGE, "a flipped byte raises STORAGE")
    # The resident tail still reads.
    assert_equal(view.node(NodeId(UInt32(ROWS - 1))).payload, UInt64(ROWS - 1), "the resident tail")


def _operands() raises:
    """Operand runs and pool bytes below the verified rows spill too, and read back equal (TD1.11)."""
    var limits = DagLimits()
    limits.cache_bytes = UInt64(FRAMES) << 16
    var bank = DagBank(limits=limits, spill_path=mkdtemp() + "/spill")
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    _ = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var wide = w.register_head(String("wide").as_bytes(), 3, False, 1, 0, False, 0, DeclId.none(), b)
    var n = 140000
    var leaves = List[NodeId]()
    for i in range(64):
        leaves.append(w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b))
    var nodes = List[NodeId]()
    var names = List[UInt32]()
    for i in range(n):
        var args = [leaves[i % 64], leaves[(i * 7) % 64], leaves[(i * 13) % 64]]
        nodes.append(w.intern_node(wide, UInt64(i), Span(args), b))
        names.append(w.intern_bytes(String("name-", i, "-padding-to-make-the-pool-grow-past-a-chunk").as_bytes(), b).index)
    var top = w.publish()
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var resident = bank.resident_bytes()
    var retired = w.spill()
    assert_true(retired > 0 and bank.resident_bytes() < resident, "operands and pool bytes spill")
    var view = bank.check_view().guarded()
    var children = List[NodeId]()
    var bytes = List[UInt8]()
    for k in range(0, n, 997):
        var row = view.node(nodes[k])
        assert_equal(row.payload, UInt64(k), "a spilled run's payload")
        children.clear()
        view.children(nodes[k], children)
        assert_equal(len(children), 3, "a spilled run's arity")
        assert_equal(children[1].index, leaves[(k * 7) % 64].index, "a spilled run's child")
        bytes.clear()
        view.append_bytes(PoolId(names[k]), bytes)
        var expected = String("name-", k, "-padding-to-make-the-pool-grow-past-a-chunk")
        assert_equal(len(bytes), expected.byte_length(), "a spilled pooled string's length")
        assert_equal(Int(bytes[5]), Int(expected.as_bytes()[5]), "a spilled pooled string's byte")
    print("operands and pool: retired", retired, "bytes")


def _annotations() raises:
    """Facts and answers below the published record spill too, and still look up by key (TD1.6, TD1.11)."""
    var limits = DagLimits()
    limits.cache_bytes = UInt64(FRAMES) << 16
    var bank = DagBank(limits=limits, spill_path=mkdtemp() + "/spill")
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var n = 300000
    for i in range(n):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var empty = w.intern_dset(Span(List[UInt64]()), b)
    var top = w.publish()
    var facts = List[FactRow](capacity=n)
    var answers = List[AnswerRow](capacity=n)
    for i in range(n):
        facts.append(FactRow(UInt32(i), root.index, NONE, root.index, NONE, NONE, NONE, 1, UInt64(i)))
        answers.append(AnswerRow(ANSWER_ENTAILS, root.index, UInt32(i), UInt32(n - 1 - i), empty.index, UInt8(i & 1), UInt64(i)))
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, facts^, answers^))
    var f = FactRow(0, 0, 0, 0, 0, 0, 0, 0, 0)
    # 300k annotations cross several index segments: each is found (a segment sealed before its ids were in it
    # would hide them behind its filter).
    var v0 = bank.check_view()
    for k in [0, 65535, 65536, 200001, n - 1]:
        assert_true(v0.fact(FactKey(NodeId(UInt32(k)), root), f), "a fact across index segments is found")
    var resident = bank.resident_bytes()
    var retired = w.spill()
    assert_true(retired > 0 and bank.resident_bytes() < resident, "facts and answers spill")
    var view = bank.check_view().guarded()
    var a = AnswerRow(0, 0, 0, 0, 0, 0, 0)
    for k in range(0, n, 1009):
        assert_true(view.fact(FactKey(NodeId(UInt32(k)), root), f), "a spilled fact is found")
        assert_equal(f.weight, UInt64(k), "its value")
        assert_true(view.answer(AnswerKey(ANSWER_ENTAILS, root.index, UInt32(k), UInt32(n - 1 - k)), a), "a spilled answer is found")
        assert_equal(a.flags, UInt8(k & 1), "its value")
    print("facts and answers: retired", retired, "bytes")


def _annotation_failure() raises:
    """A verdict whose annotations fail with `STORAGE` after some were appended leaves none of them: counts, columns
    and index are as before, and the same verdict then applies whole (TD1.6's atomic failure)."""
    var bank = DagBank(spill_path=mkdtemp() + "/spill")
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    for i in range(16):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var empty = w.intern_dset(Span(List[UInt64]()), b)
    var top = w.publish()
    var facts = List[FactRow]()
    var answers = List[AnswerRow]()
    for i in range(8):
        facts.append(FactRow(UInt32(i), root.index, NONE, root.index, NONE, NONE, NONE, 1, UInt64(i)))
        answers.append(AnswerRow(ANSWER_ENTAILS, root.index, UInt32(i), UInt32(15 - i), empty.index, 0, UInt64(i)))
    var f = FactRow(0, 0, 0, 0, 0, 0, 0, 0, 0)
    var a = AnswerRow(0, 0, 0, 0, 0, 0, 0)
    # After five facts, and after all eight facts and three answers.
    for at in [5, 11]:
        bank.inject_annotation_fault(at)
        var raised = Optional[BankErrorKind]()
        try:
            _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, facts.copy(), answers.copy()))
        except e:
            raised = e.kind
        assert_true(Bool(raised) and raised.value() == BankErrorKind.STORAGE, "the injected failure is raised")
        assert_equal(bank.watermark(), 0, "the verdict is not applied")
        var view = bank.check_view()
        for i in range(8):
            assert_true(not view.fact(FactKey(NodeId(UInt32(i)), root), f), "no fact of the failed verdict stays")
            assert_true(not view.answer(AnswerKey(ANSWER_ENTAILS, root.index, UInt32(i), UInt32(15 - i)), a),
                        "no answer of the failed verdict stays")
    _ = bank.submit(Verdict(bank.check_view(), 0, top, top, 0, facts^, answers^))
    var view = bank.check_view()
    for i in range(8):
        assert_true(view.fact(FactKey(NodeId(UInt32(i)), root), f) and f.weight == UInt64(i), "the fact, once")
        assert_true(view.answer(AnswerKey(ANSWER_ENTAILS, root.index, UInt32(i), UInt32(15 - i)), a), "the answer")
    print("annotation failure: a verdict that fails mid-append leaves nothing; applied whole after")


def run() raises:
    """Run the test's checks."""
    _annotation_failure()
    _annotations()
    _operands()
    _spill_and_read()
    _index_runs()
    _corrupt()


def main() raises:
    run()
