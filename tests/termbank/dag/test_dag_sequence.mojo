"""TD1.1–TD1.3 and TD1.11 in termbank.dag: dense ids in commit order, `locate` and counts across checkpoints,
references only to smaller sequence numbers, rows that never change, capacity before writing, and verified spill blocks."""
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import BankErrorKind, Budget
from termbank.dag import (
    CtxId, DagBank, DagLimits, DagView, DagWriter, DeclId, HeadId, NodeId, PoolId, ProofId, TABLES, T_CONTEXT,
    T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF, T_THEORY, TheoryId,
)


def _budget() -> Budget:
    return Budget(UInt64.MAX)


def _head(mut w: DagWriter, name: String, arity: UInt32, at_least: Bool, payload: UInt8) raises -> HeadId:
    var b = _budget()
    return w.register_head(name.as_bytes(), arity, at_least, payload, 0, False, 0, DeclId.none(), b)


struct _Log(Movable):
    """The expected table and id of every sequence number, and each row's sequence number by table."""

    var table: List[Int]
    var id: List[UInt32]
    var seq_of: List[List[UInt64]]

    def __init__(out self):
        self.table = List[Int]()
        self.id = List[UInt32]()
        self.seq_of = List[List[UInt64]]()
        for _ in range(TABLES):
            self.seq_of.append(List[UInt64]())

    def note(mut self, table: Int, id: UInt32):
        """Record a row if it is new: ids of a new row are dense, so a new id equals the table's count."""
        if Int(id) == len(self.seq_of[table]):
            self.seq_of[table].append(UInt64(len(self.table)))
            self.table.append(table)
            self.id.append(id)


def _sequence() raises:
    """Ids are dense per table in commit order; `locate` and the counts agree with a scan at every checkpoint."""
    var bank = DagBank()
    var w = bank.writer()
    var b = _budget()
    var log = _Log()
    var lit = _head(w, "lit", 0, False, 1)
    log.note(T_POOL, 0)
    log.note(T_HEAD, lit.index)
    var pair = _head(w, "pair", 2, False, 0)
    log.note(T_POOL, 1)
    log.note(T_HEAD, pair.index)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    log.note(T_THEORY, root.index)
    var d0 = w.intern_dset(Span(List[UInt64]()), b)
    log.note(T_DSET, d0.index)
    var empty = w.intern_context(CtxId.none(), root, d0)
    log.note(T_CONTEXT, empty.index)
    var h0 = w.intern_hset(Span(List[NodeId]()), b)
    log.note(T_HSET, h0.index)
    var previous = w.intern_node(lit, 0, Span(List[NodeId]()), b)
    log.note(T_NODE, previous.index)
    for i in range(1, 70000):
        var n = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
        log.note(T_NODE, n.index)
        if i % 3 == 0:
            var args = [previous, n]
            var p = w.intern_node(pair, 0, Span(args), b)
            log.note(T_NODE, p.index)
            var ops = [p.index]
            var pr = w.intern_proof(0x00, Span(ops), p, h0, d0, empty, root, root, b)
            log.note(T_PROOF, pr.index)
        if i % 5 == 0:
            var bytes = List[UInt8]()
            bytes.append(UInt8(i & 255))
            bytes.append(UInt8((i >> 8) & 255))
            var s = w.intern_bytes(Span(bytes), b)
            log.note(T_POOL, s.index)
        previous = n
    assert_equal(Int(w.sequence()), len(log.table), "one sequence number per new row")
    _ = w.publish()
    var view = bank.check_view()
    assert_equal(Int(view.top()), len(log.table), "the view's top")
    var counts = List[UInt32](length=TABLES, fill=0)
    for s in range(len(log.table)):
        if s % 256 == 0 or s % 997 == 0:
            var got = view.counts_at(UInt64(s))
            for t in range(TABLES):
                assert_equal(got[t], counts[t], String("count of table ", t, " below ", s))
        var r = view.locate(UInt64(s))
        assert_equal(r.table, log.table[s], String("table of ", s))
        assert_equal(r.index, log.id[s], String("id of ", s))
        assert_equal(r.index, counts[log.table[s]], "ids are dense in commit order")
        assert_equal(view.sequence_of(r.table, r.index), UInt64(s), "inverse sequence lookup")
        counts[log.table[s]] += 1
    var totals = view.counts_at(view.top())
    for t in range(TABLES):
        assert_equal(Int(totals[t]), len(log.seq_of[t]), String("view count of table ", t))
    for table in [-1, TABLES, T_POOL]:
        var refused = False
        try:
            _ = view.sequence_of(table, UInt32.MAX)
        except e:
            refused = e.kind == BankErrorKind.UNKNOWN_ID
        assert_true(refused, "inverse lookup refuses invalid ids and tables")
    var later = w.intern_bytes("after snapshot".as_bytes(), b)
    _ = w.publish()
    var absent = False
    try:
        _ = view.sequence_of(T_POOL, later.index)
    except e:
        absent = e.kind == BankErrorKind.UNKNOWN_ID
    assert_true(absent, "inverse lookup respects the captured snapshot")
    # Every proof row references rows with smaller sequence numbers.
    for p in range(Int(view.count[T_PROOF]())):
        var row = view.proof(ProofId(UInt32(p)))
        var mine = log.seq_of[T_PROOF][p]
        assert_true(log.seq_of[T_NODE][Int(row.conclusion.index)] < mine, "conclusion below")
        assert_true(log.seq_of[T_HSET][Int(row.hyps.index)] < mine, "hyps below")
        assert_true(log.seq_of[T_DSET][Int(row.deps.index)] < mine, "deps below")
        assert_true(log.seq_of[T_CONTEXT][Int(row.context.index)] < mine, "context below")
        assert_true(log.seq_of[T_THEORY][Int(row.signature.index)] < mine, "signature below")
        assert_true(log.seq_of[T_NODE][Int(view.proof_operand(ProofId(UInt32(p)), 0))] < mine, "operand below")
    for n in range(Int(view.count[T_NODE]())):
        var id = NodeId(UInt32(n))
        for k in range(view.node_arity(id)):
            assert_true(log.seq_of[T_NODE][Int(view.child(id, k).index)] < log.seq_of[T_NODE][n], "child below")


def _expect(kind: BankErrorKind, raised: Optional[BankErrorKind], what: String) raises:
    assert_true(Bool(raised), String(what, ": nothing raised"))
    assert_true(raised.value() == kind, String(what, ": raised ", raised.value()))


def _references() raises:
    """A reference to a row not yet committed raises `UNKNOWN_ID` and writes nothing, in every table and operand letter."""
    var bank = DagBank()
    var w = bank.writer()
    var b = _budget()
    var lit = _head(w, "lit", 0, False, 1)
    var app = _head(w, "app", 2, True, 0)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var d0 = w.intern_dset(Span(List[UInt64]()), b)
    var empty = w.intern_context(CtxId.none(), root, d0)
    var h0 = w.intern_hset(Span(List[NodeId]()), b)
    var n0 = w.intern_node(lit, 0, Span(List[NodeId]()), b)
    var n1 = w.intern_node(lit, 1, Span(List[NodeId]()), b)
    var ops0 = [n0.index]
    var p0 = w.intern_proof(0x00, Span(ops0), n0, h0, d0, empty, root, root, b)
    var ghost = NodeId(w.count[T_NODE]())
    var raised = Optional[BankErrorKind]()
    try:
        var args = [n0, ghost]
        _ = w.intern_node(app, 0, Span(args), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "node child")
    raised = None
    try:
        _ = w.intern_node(HeadId(w.count[T_HEAD]()), 0, Span(List[NodeId]()), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "node head")
    raised = None
    try:
        var args = [n0]
        _ = w.intern_node(app, 0, Span(args), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.ARITY, raised, "node arity")
    raised = None
    var tv = _head(w, "tv", 0, False, 2)
    try:
        _ = w.intern_node(tv, 99, Span(List[NodeId]()), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "pooled payload")
    var before = w.sequence()
    _ = before
    raised = None
    try:
        var items = [n1, n0]
        _ = w.intern_hset(Span(items), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "unordered hset")
    raised = None
    try:
        var items = [ghost]
        _ = w.intern_hset(Span(items), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "hset item")
    raised = None
    try:
        var items = [(UInt64(1) << 32) | 0]
        _ = w.intern_dset(Span(items), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "dset declaration item")
    raised = None
    try:
        var items = [(UInt64(5) << 32) | 0]
        _ = w.intern_dset(Span(items), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "reserved dset tag")
    raised = None
    try:
        var entries = [UInt32(0), UInt32(1)]
        _ = w.intern_theory(Span(entries), 0, TheoryId.none(), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "theory segment")
    raised = None
    try:
        _ = w.assume(CtxId(w.count[T_CONTEXT]()), n0, d0)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "frame parent")
    # Proof operands, by letter, and the stored fields.
    var bad = List[List[UInt32]]()
    var rules = List[UInt8]()
    rules.append(0x01); bad.append([p0.index + 1])           # J
    rules.append(0x00); bad.append([ghost.index])            # R
    rules.append(0x04); bad.append([UInt32(0), p0.index])   # L: no local yet
    rules.append(0x10); bad.append([UInt32(0), UInt32(0)])  # D: no declaration yet
    rules.append(0x17); bad.append([ghost.index, UInt32(0)])  # T
    for i in range(len(rules)):
        raised = None
        try:
            _ = w.intern_proof(rules[i], Span(bad[i]), n0, h0, d0, empty, root, root, b)
        except e:
            raised = e.kind
        _expect(BankErrorKind.UNKNOWN_ID, raised, String("proof operand of kind ", rules[i]))
    raised = None
    try:
        _ = w.intern_proof(0x00, Span(ops0), ghost, h0, d0, empty, root, root, b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "proof conclusion")
    raised = None
    try:
        _ = w.intern_proof(0x00, Span(ops0), n0, h0, d0, empty, TheoryId(5), root, b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "proof signature")
    # Layouts: unassigned codes, wrong operand counts, a hypothesis that is not an assume frame.
    var layouts = List[List[UInt32]]()
    var lrules = List[UInt8]()
    lrules.append(0x0B); layouts.append([n0.index])
    lrules.append(0x80); layouts.append([n0.index])
    lrules.append(0x00); layouts.append([n0.index, n0.index])
    lrules.append(0x02); layouts.append([p0.index])
    lrules.append(0x0A); layouts.append([p0.index, UInt32(1), n0.index])
    lrules.append(0x0A); layouts.append([p0.index, UInt32(0), UInt32(1), UInt32(0)])
    for i in range(len(lrules)):
        raised = None
        try:
            _ = w.intern_proof(lrules[i], Span(layouts[i]), n0, h0, d0, empty, root, root, b)
        except e:
            raised = e.kind
        _expect(BankErrorKind.ARITY, raised, String("layout case ", i))
    assert_equal(w.sequence(), before, "failed calls write nothing")
    # A `local` node names a LOCAL row by its id (TD1.2).
    var local_head = w.register_head(String("local").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b, local=True)
    raised = None
    try:
        _ = w.register_head(String("local").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b, local=True)
    except e:
        raised = e.kind
    _expect(BankErrorKind.HEAD, raised, "a second local head")
    raised = None
    try:
        _ = w.intern_node(local_head, 5, Span(List[NodeId]()), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "a local node without its LOCAL row")
    # Frame sorts are tag-6 sets; theories state a kind.
    var wrong = [(UInt64(2) << 32) | UInt64(n0.index)]
    var dwrong = w.intern_dset(Span(wrong), b)
    raised = None
    try:
        _ = w.assume(empty, n0, dwrong)
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "frame sorts with another tag")
    raised = None
    try:
        _ = w.intern_theory(Span(List[UInt32]()), 3, TheoryId.none(), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "an unknown theory kind")
    raised = None
    try:
        _ = w.intern_theory(Span(List[UInt32]()), 0, root, b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.PAYLOAD, raised, "an ambient theory on an extension")
    # A fix appends the local and, as the next row, its fix frame (TD1.7).
    var xname = w.intern_bytes(String("x").as_bytes(), b)
    var seq = w.sequence()
    var pair = w.fix(empty, n0, xname, d0)
    var x = pair[0]
    var fx = pair[1]
    assert_equal(w.sequence(), seq + 2, "a local and its frame")
    _ = w.intern_node(local_head, UInt64(x.index), Span(List[NodeId]()), b)
    raised = None
    try:
        _ = w.intern_node(local_head, UInt64(w.count[T_LOCAL]()), Span(List[NodeId]()), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "a local node at or above the LOCAL count")
    _ = w.publish()
    var lv = bank.check_view()
    assert_equal(lv.local(x).parent.index, empty.index, "a local names the frame it extends")
    assert_equal(lv.local_depth(x), UInt32(1), "its binding depth is its fix frame's")
    var framed = lv.local_frame(x)
    assert_true(Bool(framed) and framed.value().index == fx.index, "the frame of a local is the next row")
    assert_equal(w.intern_theory(Span(List[UInt32]()), 2, root, b).index, root.index, "theories deduplicate by the vector alone")
    # A valid subst: J *TT; *LR; with one type pair and no local pair.
    var subst = [p0.index, UInt32(1), n0.index, n1.index, UInt32(0)]
    _ = w.intern_proof(0x0A, Span(subst), n1, h0, d0, empty, root, root, b)


def _immutability() raises:
    """Rows read through a view never change while the writer appends; an older view keeps its bounds."""
    var bank = DagBank()
    var w = bank.writer()
    var b = _budget()
    var lit = _head(w, "lit", 0, False, 1)
    var pair = _head(w, "pair", 2, False, 0)
    var ids = List[NodeId]()
    for i in range(1000):
        ids.append(w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b))
    for i in range(1, 1000):
        var args = [ids[i - 1], ids[i]]
        ids.append(w.intern_node(pair, 0, Span(args), b))
    _ = w.publish()
    var old = bank.check_view()
    var hashes = List[UInt64]()
    for i in range(len(ids)):
        hashes.append(old.node(ids[i]).shash)
    for i in range(100000):
        _ = w.intern_node(lit, UInt64(1000 + i), Span(List[NodeId]()), b)
    _ = w.publish()
    var new = bank.check_view()
    assert_equal(old.count[T_NODE](), UInt32(1999), "the old view's count")
    assert_equal(new.count[T_NODE](), UInt32(101999), "the new view's count")
    for i in range(len(ids)):
        assert_equal(new.node(ids[i]).shash, hashes[i], "a row never changes")
        assert_equal(old.node(ids[i]).shash, hashes[i], "a row never changes in an old view")
    var raised = Optional[BankErrorKind]()
    try:
        _ = old.node(NodeId(1999))
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "a row above the old view")
    # Nothing is verified yet: a verified view sees nothing, and outside ids are not citable.
    var verified = bank.verified_view()
    assert_equal(verified.count[T_NODE](), UInt32(0), "verified view below the watermark")
    raised = None
    try:
        _ = new.require[T_NODE](ids[0].index)
    except e:
        raised = e.kind
    _expect(BankErrorKind.UNKNOWN_ID, raised, "not citable above the watermark")


def _capacity() raises:
    """A commit that would exceed a table's limit raises `CAPACITY` before it writes anything."""
    var limits = DagLimits()
    limits.rows[T_NODE] = 3
    var bank = DagBank(limits)
    var w = bank.writer()
    var b = _budget()
    var lit = _head(w, "lit", 0, False, 1)
    for i in range(3):
        _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
    var before = w.sequence()
    var raised = Optional[BankErrorKind]()
    try:
        _ = w.intern_node(lit, 3, Span(List[NodeId]()), b)
    except e:
        raised = e.kind
    _expect(BankErrorKind.CAPACITY, raised, "node limit")
    assert_equal(w.sequence(), before, "capacity is checked before writing")
    assert_equal(w.intern_node(lit, 2, Span(List[NodeId]()), b).index, UInt32(2), "an existing row is still found")


def _memory() raises:
    """A bank whose memory share runs out raises `LIMIT` before it writes anything, and stays readable (TD1.11)."""
    var limits = DagLimits()
    limits.memory_bytes = 8 << 20
    limits.first_segment_rows = 1024
    limits.segment_rows = 4096
    var bank = DagBank(limits)
    var w = bank.writer()
    var b = _budget()
    var lit = _head(w, "lit", 0, False, 1)
    var made = 0
    var raised = Optional[BankErrorKind]()
    var before = w.sequence()
    for i in range(10_000_000):
        before = w.sequence()
        try:
            _ = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
        except e:
            raised = e.kind
            break
        made += 1
    _expect(BankErrorKind.LIMIT, raised, "the memory share")
    assert_equal(w.sequence(), before, "a refused row writes nothing")
    assert_true(bank.charged_bytes() <= UInt64(8 << 20), "the charge stays within the share")
    assert_true(made > 1000, "rows fit before the share runs out")
    _ = w.publish()
    var view = bank.check_view()
    assert_equal(Int(view.count[T_NODE]()), made, "every accepted row is there")
    var found = view.lookup_node(lit, UInt64(made - 1), Span(List[NodeId]()), b)
    assert_true(Bool(found) and found.value().index == UInt32(made - 1), "and found")


def _spill() raises:
    """A spilled block reads back equal; one flipped byte of the spill file raises `STORAGE`."""
    var dir = mkdtemp()
    var path = dir + "/spill"
    var bank = DagBank(DagLimits(), path)
    var block = List[UInt8](capacity=1 << 20)
    for i in range(1 << 20):
        block.append(UInt8((i * 131) & 255))
    var first = bank.spill_block(Span(block))
    var second = bank.spill_block(Span(block))
    var back = List[UInt8]()
    bank.read_spilled(second, back)
    assert_equal(len(back), len(block), "spilled length")
    for i in range(0, len(block), 4093):
        assert_equal(back[i], block[i], "spilled byte")
    var data: List[UInt8]
    with open(path, "r") as f:
        data = f.read_bytes()
    data[12345] ^= 1
    with open(path, "w") as f:
        f.write_bytes(Span(data))
    var raised = Optional[BankErrorKind]()
    try:
        bank.read_spilled(first, back)
    except e:
        raised = e.kind
    _expect(BankErrorKind.STORAGE, raised, "a flipped byte")
    bank.read_spilled(second, back)
    raised = None
    try:
        bank.read_spilled(7, back)
    except e:
        raised = e.kind
    _expect(BankErrorKind.STORAGE, raised, "an unknown block")


def run() raises:
    """Run the test's checks."""
    _sequence()
    _references()
    _immutability()
    _capacity()
    _memory()
    _spill()


def main() raises:
    run()
