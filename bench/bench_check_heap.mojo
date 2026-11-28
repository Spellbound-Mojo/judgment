"""Heap allocations per checked row of the DAG checker (P1.5's gate: at most 0.01).

Produces OpenTheory articles into one bank and runs the theory pass outside
the measured phase. KC1.13's three numbers, by `WORKERS`:

- `0`: `check_dag_chunk` alone over 1,024-row chunks with one scratch (the gate);
- `-1`: the same with `rows_verdict` and `submit` of each chunk;
- `1` to `64`: `_check_all`, the parallel driver, whose excess over `-1` is the
  fp runtime's heap objects per leaf and the scratches it creates.

Link
`bench/heap_marker.c`'s no-op markers and preload `scripts/mojo_heap.c`,
which prints the phase on stderr; this prints the rows checked.

    cc -shared -fPIC -O2 bench/heap_marker.c -o build/libheap_marker.so
    cc -shared -fPIC -O2 scripts/mojo_heap.c -o build/mojo_heap.so -ldl -pthread
    mojo build -O3 -I build -Xlinker -Lbuild -Xlinker -lheap_marker -Xlinker -rpath -Xlinker build \\
        bench/bench_check_heap.mojo -o build/bench_check_heap
    LD_PRELOAD=$PWD/build/mojo_heap.so build/bench_check_heap WORKERS ARTICLE...
"""
from std.ffi import external_call
from std.memory import ArcPointer
from std.sys import argv
from termbank import Budget
from termbank.dag import DagBank
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix
from judgment_core import rows_verdict
from judgment_core.checker_base import Chunk
from judgment_core.checker.theory import check_theory
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._construction_dag import _DagConstruction
from judgment_store._check_dag import _check_all


def main() raises:
    var args = argv()
    var workers = Int(args[1])
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(w[], budget)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    for i in range(2, len(args)):
        var text: String
        with open(String(args[i]), "r") as f:
            text = f.read()
        var chunk = _decode_article_chunk(text, 4096, 1 << 22, budget)
        producer.begin_article()
        _produce_chunk(producer, chunk.text, chunk.lines, budget)
    producer.finish(budget)
    _ = w[].publish()
    var dv = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
        return
    _ = bank.submit(tv^.take())
    var rows = bank.committed()
    var submit = workers < 0
    if workers <= 0:
        # The checker alone: check_dag_chunk over 1,024-row chunks with one scratch, no driver and no submit.
        var raw = bank.check_view()
        var view = DagCheckView(raw)
        var s = Scratch(ScratchLimits(1 << 16, 1 << 30))
        var refused = 0
        external_call["judgment_heap_begin", NoneType]()
        var start = UInt64(0)
        while start < rows:
            var end = min(start + 1024, rows)
            var verdict = check_dag_chunk(view, Chunk(start, end), Budget(UInt64.MAX), s)
            refused += len(verdict.refused)
            if submit:
                _ = bank.submit(rows_verdict(raw, verdict))
            start = end
        external_call["judgment_heap_end", NoneType]()
        print("rows", rows, "refused", refused, "(checker alone)" if not submit else "(checker and submit)")
        return
    external_call["judgment_heap_begin", NoneType]()
    var report = _check_all(bank, workers)
    external_call["judgment_heap_end", NoneType]()
    print("rows", rows, "watermark", report.watermark, "refused", len(report.refused), "chunks", report.chunks,
          "traversals", report.traversals)
