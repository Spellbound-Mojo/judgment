"""Speedup of the parallel checking driver (KC1.12) on a synthetic CPU-bound check at 1, 2 and 4 workers.

Build: `mojo build -O3 -j1 -I build -I src -I tests bench/bench_check_driver.mojo -o build/bench_check_driver`.
"""
from std.time import perf_counter_ns
from judgment_store._check_driver import _CheckDriver, _ChunkPlanner
from store.support.check_driver import DummyCheck, DummyView


def run(workers: Int, rows: Int, work: Int, target: UInt64) raises -> Tuple[Float64, UInt64, Int]:
    var view = DummyView(List[UInt64](), work)
    var driver = _CheckDriver[DummyCheck](view, workers, 0)
    var planner = _ChunkPlanner(0, target)
    for _ in range(rows):
        planner.push(1)
    planner.finish()
    var digest: UInt64 = 0
    var t0 = perf_counter_ns()
    while True:
        var d = driver.step(planner)
        if len(d) == 0:
            break
        for i in range(len(d)):
            digest ^= d[i].outcome.digest
    var seconds = Float64(perf_counter_ns() - t0) / 1e9
    return (seconds, digest, driver.traversals)


def main() raises:
    var rows = 2_000_000
    var works: List[Int] = [0, 50, 400]
    var targets: List[UInt64] = [256, 1024]
    for w in works:
        for t in targets:
            var base_seconds = 0.0
            var base_digest: UInt64 = 0
            var counts: List[Int] = [1, 2, 4]
            for workers in counts:
                var best = run(workers, rows, w, t)
                for _ in range(2):
                    var r = run(workers, rows, w, t)
                    if r[0] < best[0]:
                        best = r
                if workers == 1:
                    base_seconds = best[0]
                    base_digest = best[1]
                elif best[1] != base_digest:
                    print("digest differs at", workers, "workers")
                print("work", w, "| chunk rows", t, "| workers", workers, "| seconds", best[0],
                      "| ns/row", best[0] * 1e9 / Float64(rows), "| speedup", base_seconds / best[0], "| traversals", best[2])
