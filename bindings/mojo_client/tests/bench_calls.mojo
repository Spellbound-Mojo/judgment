"""Per-call cost of a few facade operations; build against the facade and the client and compare."""

from std.time import perf_counter_ns

from judgment import Session, implies


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var PQ = P & Q
    comptime N = 20000
    var t0 = perf_counter_ns()
    var total = 0
    for _ in range(N):
        total += PQ.format().byte_length()
    var t1 = perf_counter_ns()
    for _ in range(N):
        _ = P & Q
    var t2 = perf_counter_ns()
    for _ in range(N):
        var c = PQ
        _ = c
    var t3 = perf_counter_ns()
    print("format ns/call:", (t1 - t0) // N, "and ns/call:", (t2 - t1) // N, "copy ns:", (t3 - t2) // N, total)
