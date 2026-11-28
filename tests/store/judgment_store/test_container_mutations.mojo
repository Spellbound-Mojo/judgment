"""Exercise 10,000 deterministic byte mutations with bounded, typed outcomes (SG4)."""
from std.testing import assert_equal, assert_true
from judgment_store import ContainerReader, ContainerWriter, StoreErrorKind, sha256
from termbank import Budget
from store.support.container import assert_bytes, read_bytes
from store.support.rng import SplitMix64


def check(data: Span[UInt8, _]) raises -> Bool:
    var budget = Budget(100000)
    var reader: ContainerReader
    try:
        reader = ContainerReader.open(data, budget)
    except error:
        assert_true(error.kind == StoreErrorKind.FORMAT or error.kind == StoreErrorKind.VERSION or error.kind == StoreErrorKind.DIGEST or error.kind == StoreErrorKind.LIMIT)
        assert_true(Bool(error.offset))
        assert_true(error.offset.value() >= 0 and error.offset.value() <= len(data))
        return False
    # An accepted input must reproduce every byte through the public writer.
    var writer = ContainerWriter(reader.kind(), reader.kernel_commit(), budget)
    var count = 0
    for tag in range(1, 10):
        if reader.has_section(UInt32(tag)):
            var payload = List[UInt8]()
            payload.extend(reader.section(UInt32(tag)))
            writer.section(UInt32(tag), payload, budget)
            count += 1
    assert_equal(count, reader.section_count())
    var encoded = writer^.finish(budget)
    assert_bytes(encoded[:], data)
    return True


def main() raises:
    var names: List[String] = ["empty_partition", "partition", "v2_partition", "v2_manifest", "other_kernel"]
    var seeds = List[List[UInt8]]()
    for name in names:
        seeds.append(read_bytes(String("tests/store/corpus/container_", name, ".bin")))
    var rng = SplitMix64(0x53543133)
    var accepted = 0
    var rejected = 0
    for trial in range(10000):
        var index = rng.below(len(seeds))
        var data = seeds[index].copy()
        var operation = trial % 4
        if operation == 0:
            var at = rng.below(len(data))
            data[at] ^= UInt8(1) << UInt8(rng.below(8))
        elif operation == 1:
            data.resize(rng.below(len(data)), 0)
        elif operation == 2:
            var at = rng.below(len(data) + 1)
            var byte = UInt8(rng.next())
            data.append(0)
            for i in range(len(data) - 1, at, -1):
                data[i] = data[i - 1]
            data[at] = byte
        else:
            var first = rng.below(len(data))
            var second = rng.below(len(data))
            var saved = data[first]
            data[first] = data[second]
            data[second] = saved
        # Half keep a valid checksum so structural paths and accepted edits are exercised.
        if trial % 8 < 4 and len(data) >= 93:
            var end = len(data) - 32
            var digest = sha256(data[:end])
            for i in range(32):
                data[end + i] = digest[i]
        try:
            if check(data[:]):
                accepted += 1
            else:
                rejected += 1
        except error:
            raise Error(String("seed 0x53543133, mutation ", trial, ": ", error))
    assert_true(accepted > 0)
    assert_true(rejected > 0)
    assert_equal(accepted + rejected, 10000)
    print("container mutations: seed 0x53543133;", accepted, "accepted and re-encoded;", rejected, "refused")
