"""The conversion driver (P4.1) on the pinned bool-def and bool-int articles.

With small chunks the checker's thread checks while the producer's thread
builds the next chunk. One and four checking workers must write the same
partition bytes (SG6), every row verified, and so must a run whose producer
waits for the checker after every chunk (`--max-lag 1`); a corrupted
article must stop the run with exit code 1.
"""
from std.os import listdir
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from judgment_store._convert_dag import _convert_main

comptime BOOL_DEF = ".cache/opentheory/bool-def-1.11/bool-def.art"
comptime BOOL_INT = ".cache/opentheory/bool-int-1.18/bool-int.art"


def convert(out_dir: String, workers: Int, var articles: List[String], max_lag: Int = 0) -> Int:
    # The raw partition of every declaration: bool-def + bool-int is not a library yet (Rule L1).
    var args: List[String] = ["convert_dag", "--out", out_dir, "--workers", String(workers), "--chunk-bytes", "4096",
                              "--progress", "1000", "--partition-only"]
    if max_lag > 0:
        args.append("--max-lag")
        args.append(String(max_lag))
    for a in articles:
        args.append(a)
    return _convert_main(args)


def partition(out_dir: String) raises -> List[UInt8]:
    var names = listdir(out_dir + "/parts")
    assert_equal(len(names), 1, "one partition")
    var data: List[UInt8]
    with open(out_dir + "/parts/" + names[0], "r") as f:
        data = f.read_bytes()
    return data^


def main() raises:
    var dir = mkdtemp()
    assert_equal(convert(dir + "/one", 1, [BOOL_DEF, BOOL_INT]), 0, "one worker")
    assert_equal(convert(dir + "/four", 4, [BOOL_DEF, BOOL_INT]), 0, "four workers")
    var one = partition(dir + "/one")
    var four = partition(dir + "/four")
    assert_true(len(one) > 0)
    assert_equal(len(one), len(four), "the same partition size")
    for i in range(len(one)):
        assert_equal(one[i], four[i], "the same partition bytes")
    # Backpressure: with --max-lag 1 the producer waits for the checker after every chunk; the run finishes and the
    # bytes are the same.
    assert_equal(convert(dir + "/lag", 4, [BOOL_DEF, BOOL_INT], max_lag=1), 0, "a bound of one row")
    var lag = partition(dir + "/lag")
    assert_equal(len(one), len(lag), "the same partition size with --max-lag 1")
    for i in range(len(one)):
        assert_equal(one[i], lag[i], "the same partition bytes with --max-lag 1")
    # The first `trans` of bool-int turned into `eqMp`: the producer refuses that step, the run stops.
    var text: String
    with open(BOOL_INT, "r") as f:
        text = f.read()
    var at = text.find("\ntrans\n")
    assert_true(at > 0)
    var bad = dir + "/bad.art"
    with open(bad, "w") as f:
        f.write(String(text[byte=0:at], "\neqMp\n", text[byte=at + 7:]))
    assert_equal(convert(dir + "/bad", 4, [BOOL_DEF, bad]), 1, "a refusal exits 1")
    print("convert_dag: bool-def and bool-int,", len(one), "partition bytes, the same with one and four workers")
