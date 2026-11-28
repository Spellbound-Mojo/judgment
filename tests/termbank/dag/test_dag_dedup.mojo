"""TD1.10 exact deduplication and TD1.7 fresh rows in termbank.dag, with T1.5's metadata; also run in the `weak_hash` build."""
from std.sys import get_defined_string
from std.testing import assert_equal, assert_true
from support.vectors import VectorFile, parse_bytes, parse_hex
from termbank import BankErrorKind, Budget
from termbank.dag import (
    CtxId, DSetId, DagBank, DagLimits, DagWriter, DeclId, HSetId, HeadId, LocalId, NONE, NodeId, PoolId, ProofId,
    T_NODE, TheoryId,
)

comptime WEAK = get_defined_string["TEST_VARIANT", ""]() == "weak_hash"


def _budget() -> Budget:
    return Budget(UInt64.MAX)


def _head(mut w: DagWriter, name: String, arity: UInt32, at_least: Bool, payload: UInt8, binder: UInt8 = 0, bvar: Bool = False) raises -> HeadId:
    var b = _budget()
    return w.register_head(name.as_bytes(), arity, at_least, payload, binder, bvar, 0, DeclId.none(), b)


def _vectors() raises:
    """Every node of the T1.5 vector file gets the file's structural hash, loose bound and flags, and one id. Each
    `LOCAL` row is fixed at its depth, over a chain of its own, so that rows repeating a binding site stay apart."""
    var file = VectorFile()
    var bank = DagBank()
    var w = bank.writer()
    var b = _budget()
    var heads = List[HeadId]()
    for i in range(len(file.heads)):
        ref h = file.heads[i]
        heads.append(w.register_head(h.name.as_bytes(), h.arity.n, h.arity.is_at_least, h.payload.code, h.binder, h.bvar,
                                     h.flags, DeclId.none(), b, local=h.name == "local"))
    # The chains' frames: assumptions of propositions of a head of their own, one per frame.
    var step = w.register_head(String("chain").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var steps = 0
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var dnone = w.intern_dset(Span(List[UInt64]()), b)
    var empty = w.intern_context(CtxId.none(), root, dnone)
    var locals = List[LocalId]()
    var nodes = List[NodeId]()
    var payloads = List[UInt64]()
    for i in range(file.node_count()):
        var payload: UInt64 = 0
        var text = file.node_payload[i]
        if text.startswith("i:"):
            payload = parse_hex(String(text[byte = 2 :]))
        elif text.startswith("p:"):
            var data = parse_bytes(String(text[byte = 2 :]))
            payload = UInt64(w.intern_bytes(Span(data), b).index)
        if file.heads[file.node_head[i]].name == "local":
            while len(locals) <= Int(payload):
                var r = len(locals)
                var parent = empty
                for _ in range(Int(file.local_depth[r]) - 1):
                    var p = w.intern_node(step, UInt64(steps), Span(List[NodeId]()), b)
                    steps += 1
                    parent = w.assume(parent, p, dnone)
                var name = w.intern_bytes(file.local_name[r].as_bytes(), b)
                locals.append(w.fix(parent, nodes[file.local_type[r]], name, dnone)[0])
            payload = UInt64(locals[Int(payload)].index)
        payloads.append(payload)
        var args = List[NodeId]()
        for a in file.node_args[i]:
            args.append(nodes[a])
        nodes.append(w.intern_node(heads[file.node_head[i]], payload, Span(args), b))
    _ = w.publish()
    var view = bank.check_view()
    for i in range(file.node_count()):
        var row = view.node(nodes[i])
        comptime if WEAK:
            assert_equal(row.shash, 0, "weak_hash structural hash")
        else:
            assert_equal(row.shash, file.shash[i], String("shash of node ", i))
        assert_equal(row.loose, file.loose[i], String("loose bound of node ", i))
        assert_equal(row.flags, file.flags[i], String("flags of node ", i))
        # Interning again, and looking up read-only, give the same id.
        var args = List[NodeId]()
        for a in file.node_args[i]:
            args.append(nodes[a])
        assert_equal(w.intern_node(heads[file.node_head[i]], payloads[i], Span(args), b).index, nodes[i].index, "re-intern")
        var found = view.lookup_node(heads[file.node_head[i]], payloads[i], Span(args), b)
        assert_true(Bool(found) and found.value().index == nodes[i].index, "lookup_node")
    # Equal content gives one id, distinct content distinct ids.
    for i in range(file.node_count()):
        for j in range(i):
            var same = file.node_head[i] == file.node_head[j] and payloads[i] == payloads[j] and len(file.node_args[i]) == len(file.node_args[j])
            if same:
                for k in range(len(file.node_args[i])):
                    same = same and nodes[file.node_args[i][k]].index == nodes[file.node_args[j][k]].index
            assert_equal(nodes[i].index == nodes[j].index, same, String("ids of nodes ", i, " and ", j))


def _segments() raises:
    """Many index segments, sealed and open: every row is found again, and lookups in an older view stop at its count."""
    var limits = DagLimits()
    limits.first_segment_rows = 4
    limits.segment_rows = 64
    var bank = DagBank(limits)
    var w = bank.writer()
    var b = _budget()
    var lit = _head(w, "lit", 0, False, 1)
    var pair = _head(w, "pair", 2, False, 0)
    var n = 600 if WEAK else 3000
    var ids = List[NodeId]()
    for i in range(n):
        ids.append(w.intern_node(lit, UInt64(i * 7919), Span(List[NodeId]()), b))
    _ = w.publish()
    var old = bank.check_view()
    var pairs = List[NodeId]()
    for i in range(1, n):
        var args = [ids[i - 1], ids[i]]
        pairs.append(w.intern_node(pair, 0, Span(args), b))
    for i in range(n):
        assert_equal(w.intern_node(lit, UInt64(i * 7919), Span(List[NodeId]()), b).index, ids[i].index, "re-intern literal")
    for i in range(1, n):
        var args = [ids[i - 1], ids[i]]
        assert_equal(w.intern_node(pair, 0, Span(args), b).index, pairs[i - 1].index, "re-intern pair")
        assert_true(not old.lookup_node(pair, 0, Span(args), b), "a row above the view is a miss")
    _ = w.publish()
    var view = bank.check_view()
    for i in range(1, n, 7):
        var args = [ids[i - 1], ids[i]]
        var found = view.lookup_node(pair, 0, Span(args), b)
        assert_true(Bool(found) and found.value().index == pairs[i - 1].index, "lookup after seals")
    assert_equal(view.count[T_NODE](), UInt32(2 * n - 1), "node count")


def _tables() raises:
    """Every value table returns one id for equal content; heads and segments are fresh; locals are deduplicated by
    binding site, assume frames by parent and proposition (TD1.7)."""
    var bank = DagBank()
    var w = bank.writer()
    var b = _budget()
    var x = String("x").as_bytes()
    var p1 = w.intern_bytes(x, b)
    assert_equal(w.intern_bytes(x, b).index, p1.index, "pool dedup")
    assert_true(w.intern_bytes(String("y").as_bytes(), b).index != p1.index, "pool distinct")
    var empty_bytes = List[UInt8]()
    var e1 = w.intern_bytes(Span(empty_bytes), b)
    assert_equal(w.intern_bytes(Span(empty_bytes), b).index, e1.index, "empty string dedup")
    var h1 = _head(w, "c", 0, False, 0)
    var h2 = _head(w, "c", 0, False, 0)
    assert_true(h1.index != h2.index, "heads are fresh")
    var n1 = w.intern_node(h1, 0, Span(List[NodeId]()), b)
    var n2 = w.intern_node(h2, 0, Span(List[NodeId]()), b)
    assert_true(n1.index != n2.index, "nodes of different heads differ")
    var tvar = _head(w, "tvar", 0, False, 2)
    var t1 = w.intern_node(tvar, UInt64(p1.index), Span(List[NodeId]()), b)
    assert_equal(w.intern_node(tvar, UInt64(p1.index), Span(List[NodeId]()), b).index, t1.index, "pooled payload dedup")
    # Theories, segments and contexts.
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    assert_equal(w.intern_theory(Span(List[UInt32]()), 1, TheoryId.none(), b).index, root.index, "empty theory dedup")
    var dnone = w.intern_dset(Span(List[UInt64]()), b)
    var g = w.new_segment(root)
    assert_true(w.new_segment(root).index != g.index, "segments are fresh")
    var empty = w.intern_context(CtxId.none(), root, dnone)
    assert_equal(empty.index, 0, "the empty frame is row 0")
    var rebase = w.intern_context(empty, root, dnone)
    assert_equal(w.intern_context(empty, root, dnone).index, rebase.index, "rebase dedup")
    var a1 = w.assume(rebase, n1, dnone)
    assert_equal(w.assume(rebase, n1, dnone).index, a1.index, "one proposition over one frame: one assume frame")
    assert_true(w.assume(rebase, n2, dnone).index != a1.index, "another proposition: another frame")
    var raised = False
    try:
        _ = w.intern_context(rebase, root, dnone)
    except e:
        raised = e.kind == BankErrorKind.PAYLOAD
    assert_true(raised, "a rebase of a rebase is refused")
    # Locals by binding site: one parent, type and name, one local and one fix frame.
    var fixed = w.fix(rebase, n1, p1, dnone)
    var l1 = fixed[0]
    var f1 = fixed[1]
    var again = w.fix(rebase, n1, p1, dnone)
    assert_true(again[0].index == l1.index and again[1].index == f1.index, "one binding site, one local and frame")
    var other_name = w.fix(rebase, n1, w.intern_bytes(String("q").as_bytes(), b), dnone)
    var other_type = w.fix(rebase, n2, p1, dnone)
    var other_parent = w.fix(a1, n1, p1, dnone)
    assert_true(other_name[0].index != l1.index and other_type[0].index != l1.index and other_parent[0].index != l1.index,
                "another name, type or frame: another local")
    assert_true(other_parent[1].index != f1.index, "and another fix frame")
    raised = False
    try:
        _ = w.fix(rebase, n1, PoolId.none(), dnone)
    except e:
        raised = e.kind == BankErrorKind.PAYLOAD
    assert_true(raised, "a local has a name")
    var dother = w.intern_dset(Span([UInt64(6) << 32 | UInt64(t1.index)]), b)
    raised = False
    try:
        _ = w.fix(rebase, n1, p1, dother)
    except e:
        raised = e.kind == BankErrorKind.PAYLOAD
    assert_true(raised, "a present fix frame with other sorts")
    raised = False
    try:
        _ = w.assume(rebase, n1, dother)
    except e:
        raised = e.kind == BankErrorKind.PAYLOAD
    assert_true(raised, "a present assume frame with other sorts")
    # Sets.
    var items = [n1, n2, t1]
    var s1 = w.intern_hset(Span(items), b)
    assert_equal(w.intern_hset(Span(items), b).index, s1.index, "hset dedup")
    var fewer = [n1, t1]
    assert_true(w.intern_hset(Span(fewer), b).index != s1.index, "hset distinct")
    var ditems = [(UInt64(2) << 32) | UInt64(n1.index), (UInt64(3) << 32) | UInt64(l1.index), (UInt64(4) << 32) | UInt64(a1.index)]
    var d1 = w.intern_dset(Span(ditems), b)
    assert_equal(w.intern_dset(Span(ditems), b).index, d1.index, "dset dedup")
    assert_equal(w.intern_dset(Span(List[UInt64]()), b).index, dnone.index, "empty dset dedup")
    var h0 = w.intern_hset(Span(List[NodeId]()), b)
    # Proofs.
    var ops = [n1.index]
    var pr = w.intern_proof(0x00, Span(ops), t1, h0, dnone, f1, root, root, b)
    assert_equal(w.intern_proof(0x00, Span(ops), t1, h0, dnone, f1, root, root, b).index, pr.index, "proof dedup")
    assert_true(w.intern_proof(0x00, Span(ops), t1, s1, dnone, f1, root, root, b).index != pr.index, "proof distinct by hyps")
    assert_true(w.intern_proof(0x05, Span(ops), t1, h0, dnone, f1, root, root, b).index != pr.index, "proof distinct by rule")
    _ = w.publish()
    var view = bank.check_view()
    var found = view.lookup_hset(Span(items), b)
    assert_true(Bool(found) and found.value().index == s1.index, "lookup_hset")
    var dfound = view.lookup_dset(Span(ditems), b)
    assert_true(Bool(dfound) and dfound.value().index == d1.index, "lookup_dset")
    var cfound = view.lookup_context(empty, root)
    assert_true(Bool(cfound) and cfound.value().index == rebase.index, "lookup_context")
    var lfound = view.lookup_local(rebase, n1, p1)
    assert_true(Bool(lfound) and lfound.value().index == l1.index, "lookup_local")
    var pfound = view.lookup_bytes(x, b)
    assert_true(Bool(pfound) and pfound.value().index == p1.index, "lookup_bytes")
    # Lookups charge a constant, whatever they compare, in every build (TD1.10).
    var before = b.remaining
    _ = view.lookup_hset(Span(items), b)
    _ = view.lookup_hset(Span(fewer), b)
    _ = view.lookup_dset(Span(ditems), b)
    assert_equal(before - b.remaining, UInt64(3), "constant lookup charges")
    before = b.remaining
    _ = w.intern_hset(Span(items), b)
    assert_equal(before - b.remaining, UInt64(4), "an intern charges one plus its operands")


def run() raises:
    """Run the test's checks."""
    _vectors()
    _segments()
    _tables()


def main() raises:
    run()
