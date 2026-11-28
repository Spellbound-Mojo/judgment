"""Measurements of termbank.dag: resident bytes per row and heap allocations per append and per lookup.

Link `bench/heap_marker.c`'s no-op markers, and for allocation counts
preload `scripts/mojo_heap.c`, which reports each marked phase on stderr:

    cc -shared -fPIC -O2 bench/heap_marker.c -o build/libheap_marker.so
    cc -shared -fPIC -O2 scripts/mojo_heap.c -o build/mojo_heap.so -ldl -pthread
    mojo build -O3 -I build -Xlinker -Lbuild -Xlinker -lheap_marker -Xlinker -rpath -Xlinker build \\
        bench/bench_dag.mojo -o build/bench_dag
    LD_PRELOAD=$PWD/build/mojo_heap.so build/bench_dag
"""
from std.ffi import external_call
from std.sys import argv
from std.tempfile import mkdtemp
from std.time import perf_counter_ns
from termbank import Budget
from termbank.dag import AnswerRow, DagBank, DagLimits, DagView, DeclId, FactRow, Verdict, HeadId, NodeId, T_NODE, T_PROOF, CtxId, TheoryId


def _begin():
    external_call["judgment_heap_begin", NoneType]()


def _end():
    external_call["judgment_heap_end", NoneType]()


def main() raises:
    var n = 1 << 20
    if len(argv()) > 1:
        n = Int(argv()[1])
    var empty = DagBank()
    var base = empty.resident_bytes()
    var bank = DagBank(DagLimits(), mkdtemp() + "/spill")
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var lit = w.register_head(String("lit").as_bytes(), 0, False, 1, 0, False, 0, DeclId.none(), b)
    var app = w.register_head(String("app").as_bytes(), 2, True, 0, 0, False, 0, DeclId.none(), b)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId.none(), b)
    var d0 = w.intern_dset(Span(List[UInt64]()), b)
    var frame = w.intern_context(CtxId.none(), root, d0)
    var h0 = w.intern_hset(Span(List[NodeId]()), b)
    # Warm-up outside the phase: the first chunks and the first index segment.
    var previous = w.intern_node(lit, 0, Span(List[NodeId]()), b)
    var args = List[NodeId](capacity=2)
    var ops = List[UInt32](capacity=2)
    # Append: n literals, n binary nodes over consecutive literals, and n two-operand proof nodes.
    _begin()
    var t0 = perf_counter_ns()
    for i in range(1, n):
        var x = w.intern_node(lit, UInt64(i), Span(List[NodeId]()), b)
        args.clear()
        args.append(previous)
        args.append(x)
        var y = w.intern_node(app, 0, Span(args), b)
        ops.clear()
        ops.append(y.index)
        _ = w.intern_proof(0x00, Span(ops), y, h0, d0, frame, root, root, b)
        previous = x
    var t1 = perf_counter_ns()
    _end()
    _ = w.publish()
    var view = bank.check_view()
    var nodes = Int(view.count[T_NODE]())
    var proofs = Int(view.count[T_PROOF]())
    # Lookup: every binary node by content, with its children read in place.
    var children = List[NodeId](capacity=2)
    var found = 0
    _begin()
    var t2 = perf_counter_ns()
    for i in range(1, n):
        var row = view.node(NodeId(UInt32(2 * i)))
        children.clear()
        view.children(NodeId(UInt32(2 * i)), children)
        var again = view.lookup_node(row.head, row.payload, Span(children), b)
        if again and again.value().index == UInt32(2 * i):
            found += 1
    var t3 = perf_counter_ns()
    _end()
    var rows = nodes + proofs
    var bytes = bank.resident_bytes() - base
    print("dag rows:", rows, "(nodes", nodes, ", proofs", proofs, ")")
    print("resident bytes per row, chunk slack included:", Float64(bytes) / Float64(rows))
    print("append ns per row:", Float64(t1 - t0) / Float64(3 * (n - 1)))
    print("lookup ns per node (row + children + lookup):", Float64(t3 - t2) / Float64(n - 1))
    print("lookups found:", found, "of", n - 1)
    var by = bank.bytes_by_table()
    var base_by = empty.bytes_by_table()
    print("NODE bytes per node: columns", Float64(by[2] - base_by[2]) / Float64(nodes), ", index", Float64(by[18] - base_by[18]) / Float64(nodes))
    print("PROOF bytes per proof: columns", Float64(by[10] - base_by[10]) / Float64(proofs), ", index", Float64(by[26] - base_by[26]) / Float64(proofs))
    print("log and checkpoints per row:", Float64(by[13] - base_by[13]) / Float64(rows))
    print("appended rows in the append phase:", 3 * (n - 1), "; lookups in the lookup phase:", n - 1)
    # Reads: sequential node rows (six columns each) and single-column reads, resident and then spilled, without
    # and with a held reader guard. Unguarded reads enter and leave an epoch per call.
    var resident = _reads(view, nodes, "resident")
    var top = w.publish()
    _ = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), List[AnswerRow]()))
    var spilled = w.spill()
    print("spilled bytes:", spilled, "; resident bytes per row after the spill:", Float64(bank.resident_bytes() - base) / Float64(rows))
    # Cold misses first: each read below is the first in its 64 KiB sub-block of NODE heads (16,384 entries), so
    # each one reads and verifies one sub-block (TD1.11).
    var cold = bank.check_view()
    var misses = 0
    var c0 = perf_counter_ns()
    var probe: UInt64 = 0
    for i in range(0, nodes - 65536, 16384):
        probe += UInt64(cold.node_head(NodeId(UInt32(i))).index)
        misses += 1
    var c1 = perf_counter_ns()
    print("frame miss (pread + SHA-256 of one 64 KiB sub-block) us:", Float64(c1 - c0) / Float64(misses) / 1000.0, "over", misses, "misses (", probe % 7, ")")
    var spilled_ns = _reads(bank.check_view(), nodes, "spilled")
    _ = resident
    _ = spilled_ns


def _reads(view: DagView, nodes: Int, what: String) raises -> Float64:
    """Time sequential and strided reads under `view`, unguarded then guarded; returns the guarded row ns."""
    var sum: UInt64 = 0
    var t0 = perf_counter_ns()
    for i in range(nodes):
        sum += view.node(NodeId(UInt32(i))).payload
    var t1 = perf_counter_ns()
    for i in range(nodes):
        sum += UInt64(view.node_head(NodeId(UInt32(i))).index)
    var t2 = perf_counter_ns()
    var held = view.guarded()
    _begin()
    var t3 = perf_counter_ns()
    for i in range(nodes):
        sum += held.node(NodeId(UInt32(i))).payload
    var t4 = perf_counter_ns()
    for i in range(nodes):
        sum += UInt64(held.node_head(NodeId(UInt32(i))).index)
    var t5 = perf_counter_ns()
    _end()
    # Strided: every 4099th row cycling through the table, so spilled reads miss the frame cache.
    var strided = min(nodes, 1 << 16)
    var k = 0
    var t6 = perf_counter_ns()
    for _ in range(strided):
        k = (k + 4099) % nodes
        sum += UInt64(held.node_head(NodeId(UInt32(k))).index)
    var t7 = perf_counter_ns()
    var n = Float64(nodes)
    print(what, "node row ns (6 columns): unguarded", Float64(t1 - t0) / n, ", guarded", Float64(t4 - t3) / n)
    print(what, "single-column read ns: unguarded", Float64(t2 - t1) / n, ", guarded", Float64(t5 - t4) / n,
        "; guarded strided", Float64(t7 - t6) / Float64(strided), "(checksum", sum % 7, ")")
    return Float64(t4 - t3) / n
