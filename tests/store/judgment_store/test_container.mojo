"""Check independent envelopes, round trips, resource limits, and ownership (ST1.3)."""
from std.testing import assert_equal, assert_true
from judgment_store import ContainerLimits, ContainerReader, ContainerWriter, StoreErrorKind
from termbank import Budget
from store.support.container import COMMIT, assert_bytes, expect_error, read_bytes


def round_trips() raises:
    var budget = Budget(10000000)
    var payload: List[UInt8] = [0, 1, 255]
    var empty = List[UInt8]()
    var writer = ContainerWriter(6, COMMIT, budget)
    writer.section(1, payload, budget)
    writer.section(4, empty, budget)
    var encoded = writer^.finish(budget)
    var golden = read_bytes("tests/store/corpus/container_partition.bin")
    assert_bytes(encoded[:], golden[:])
    var reader = ContainerReader.open(encoded[:], budget)
    assert_equal(reader.kind(), UInt8(6))
    assert_equal(reader.format_version(), UInt32(2))
    assert_equal(reader.kernel_commit(), COMMIT)
    assert_equal(reader.section_count(), 2)
    assert_bytes(reader.section(1), payload[:])
    assert_equal(len(reader.section(4)), 0)
    assert_true(not reader.has_section(2))
    assert_true(not reader.has_section(0))
    assert_true(not reader.has_section(UInt32.MAX))
    var caught = False
    try:
        _ = reader.section(2)
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.FORMAT)
        assert_true(not error.offset)
    assert_true(caught)
    # A validated reader owns its bytes; mutating the original cannot alter its view.
    encoded[73] = 99
    encoded.clear()
    assert_bytes(reader.section(1), payload[:])
    # Appending a section likewise copies the source before it can change or grow.
    var copied = ContainerWriter(6, COMMIT, budget)
    copied.section(1, payload, budget)
    payload[0] = 42
    payload.clear()
    var copied_bytes = copied^.finish(budget)
    var copied_reader = ContainerReader.open(copied_bytes[:], budget)
    var original: List[UInt8] = [0, 1, 255]
    assert_bytes(copied_reader.section(1), original[:])

    # Every subset of the known tags, including empty sections and empty containers.
    for kind in [4, 6]:
        var tag_count = 6 if kind == 4 else 9
        for mask in range(1 << tag_count):
            var first = ContainerWriter(UInt8(kind), COMMIT, budget)
            var count = 0
            for slot in range(1, tag_count + 1):
                var tag = slot
                if mask & (1 << (slot - 1)):
                    first.section(UInt32(tag), empty, budget)
                    count += 1
            var bytes = first^.finish(budget)
            var decoded = ContainerReader.open(bytes[:], budget)
            assert_equal(decoded.kind(), UInt8(kind))
            assert_equal(decoded.section_count(), count)
            var second = ContainerWriter(decoded.kind(), decoded.kernel_commit(), budget)
            for slot in range(1, tag_count + 1):
                var tag = slot
                assert_equal(decoded.has_section(UInt32(tag)), Bool(mask & (1 << (slot - 1))))
                if decoded.has_section(UInt32(tag)):
                    assert_equal(len(decoded.section(UInt32(tag))), 0)
                    second.section(UInt32(tag), empty, budget)
            var again = second^.finish(budget)
            assert_bytes(bytes[:], again[:])

    var partition = ContainerWriter(6, COMMIT, budget)
    for tag in range(1, 10):
        var bytes: List[UInt8] = [UInt8(tag)]
        partition.section(UInt32(tag), bytes, budget)
    var partition_bytes = partition^.finish(budget)
    var partition_golden = read_bytes("tests/store/corpus/container_v2_partition.bin")
    assert_bytes(partition_bytes[:], partition_golden[:])


def reader_limits() raises:
    var data = read_bytes("tests/store/corpus/container_partition.bin")
    var limits = ContainerLimits(len(data), 3, 2)
    var budget = Budget(UInt64(2 * len(data)))
    _ = ContainerReader.open(data[:], budget, limits)
    assert_equal(budget.remaining, UInt64(0))
    expect_error(data[:], StoreErrorKind.LIMIT, 0, ContainerLimits(len(data) - 1, 3, 2))
    expect_error(data[:], StoreErrorKind.LIMIT, 65, ContainerLimits(len(data), 2, 2))
    expect_error(data[:], StoreErrorKind.LIMIT, 57, ContainerLimits(len(data), 3, 1))
    expect_error(data[:], StoreErrorKind.LIMIT, 0, limits, UInt64(len(data) - 1))
    expect_error(data[:], StoreErrorKind.LIMIT, 0, limits, UInt64(2 * len(data) - 1))
    var zero = read_bytes("tests/store/corpus/container_empty_partition.bin")
    var zero_budget = Budget(186)
    _ = ContainerReader.open(zero[:], zero_budget, ContainerLimits(93, 0, 0))
    assert_equal(zero_budget.remaining, UInt64(0))
    var bad_limits: List[ContainerLimits] = [ContainerLimits(-1), ContainerLimits(93, -1), ContainerLimits(93, 0, -1)]
    for bad in bad_limits:
        var caught = False
        try:
            _ = ContainerReader.open(zero[:], zero_budget, bad)
        except error:
            caught = True
            assert_equal(error.kind, StoreErrorKind.LIMIT)
            assert_true(not error.offset)
        assert_true(caught)


def writer_header_error(kind: UInt8, commit: String, expected: StoreErrorKind, offset: Int, limits: ContainerLimits = ContainerLimits(), steps: UInt64 = 10000) raises:
    var budget = Budget(steps)
    var caught = False
    try:
        _ = ContainerWriter(kind, commit, budget, limits)
    except error:
        caught = True
        assert_equal(error.kind, expected)
        if offset < 0:
            assert_true(not error.offset)
        else:
            assert_equal(error.offset.value(), offset)
    assert_true(caught)
    assert_equal(budget.remaining, steps)


def writer_headers() raises:
    for kind in [0, 1, 2, 3, 5, 7]:
        writer_header_error(UInt8(kind), COMMIT, StoreErrorKind.FORMAT, 56)
    writer_header_error(6, "", StoreErrorKind.FORMAT, 12)
    writer_header_error(6, String(COMMIT, "0"), StoreErrorKind.FORMAT, 12)
    writer_header_error(6, "g123456789abcdef0123456789abcdef01234567", StoreErrorKind.FORMAT, 16)
    writer_header_error(6, COMMIT, StoreErrorKind.LIMIT, 0, ContainerLimits(92))
    writer_header_error(6, COMMIT, StoreErrorKind.LIMIT, 0, ContainerLimits(), 60)
    writer_header_error(6, COMMIT, StoreErrorKind.LIMIT, -1, ContainerLimits(-1))
    writer_header_error(6, COMMIT, StoreErrorKind.LIMIT, -1, ContainerLimits(93, -1))
    writer_header_error(6, COMMIT, StoreErrorKind.LIMIT, -1, ContainerLimits(93, 0, -1))
    var budget = Budget(61)
    var writer = ContainerWriter(6, COMMIT, budget, ContainerLimits(93, 0, 0))
    assert_equal(budget.remaining, UInt64(0))
    budget.remaining = 93
    var encoded = writer^.finish(budget)
    assert_equal(budget.remaining, UInt64(0))
    var expected = read_bytes("tests/store/corpus/container_empty_partition.bin")
    assert_bytes(encoded[:], expected[:])


def writer_failures() raises:
    var budget = Budget(100000)
    var payload: List[UInt8] = [0, 1, 255]
    var empty = List[UInt8]()
    var writer = ContainerWriter(6, COMMIT, budget, ContainerLimits(120, 3, 2))
    # All refusals precede mutation, so a valid retry produces the golden bytes.
    var tiny = Budget(14)
    var caught = False
    try:
        writer.section(1, payload, tiny)
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.LIMIT)
        assert_equal(error.offset.value(), 61)
    assert_true(caught)
    assert_equal(tiny.remaining, UInt64(14))
    var invalid: List[UInt32] = [0, 11, UInt32.MAX]
    for tag in invalid:
        caught = False
        try:
            writer.section(tag, payload, budget)
        except error:
            caught = True
            assert_equal(error.kind, StoreErrorKind.FORMAT)
            assert_equal(error.offset.value(), 61)
        assert_true(caught)
    var exact_section_budget = Budget(15)
    writer.section(1, payload, exact_section_budget)
    assert_equal(exact_section_budget.remaining, UInt64(0))
    caught = False
    try:
        writer.section(1, payload, budget)
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.FORMAT)
        assert_equal(error.offset.value(), 76)
    assert_true(caught)
    var long_payload: List[UInt8] = [1, 2, 3, 4]
    caught = False
    try:
        writer.section(2, long_payload, budget)
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.LIMIT)
        assert_equal(error.offset.value(), 80)
    assert_true(caught)
    caught = False
    try:
        writer.section(2, payload, budget)
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.LIMIT)
        assert_equal(error.offset.value(), 80)
    assert_true(caught)
    writer.section(4, empty, budget)
    var finish_budget = Budget(120)
    var encoded = writer^.finish(finish_budget)
    assert_equal(finish_budget.remaining, UInt64(0))
    var expected = read_bytes("tests/store/corpus/container_partition.bin")
    assert_bytes(encoded[:], expected[:])

    var limited = ContainerWriter(6, COMMIT, budget, ContainerLimits(1000, 1000, 0))
    caught = False
    try:
        limited.section(1, empty, budget)
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.LIMIT)
        assert_equal(error.offset.value(), 57)
    assert_true(caught)
    var too_small = Budget(92)
    caught = False
    try:
        _ = limited^.finish(too_small)
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.LIMIT)
        assert_equal(error.offset.value(), 61)
    assert_true(caught)
    assert_equal(too_small.remaining, UInt64(92))

    var descending = ContainerWriter(6, COMMIT, budget)
    descending.section(4, empty, budget)
    caught = False
    try:
        descending.section(2, empty, budget)
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.FORMAT)
        assert_equal(error.offset.value(), 73)
    assert_true(caught)


def every_truncation() raises:
    var names: List[String] = ["empty_partition", "partition", "v2_partition", "v2_manifest"]
    for name in names:
        var data = read_bytes(String("tests/store/corpus/container_", name, ".bin"))
        for size in range(len(data)):
            var budget = Budget(10000)
            var caught = False
            try:
                _ = ContainerReader.open(data[:size], budget)
            except error:
                caught = True
                assert_true(error.kind == StoreErrorKind.FORMAT or error.kind == StoreErrorKind.DIGEST)
                assert_true(Bool(error.offset))
                assert_true(error.offset.value() >= 0 and error.offset.value() <= size)
                if size < 93:
                    assert_equal(error.offset.value(), size)
            assert_true(caught)


def library_kinds() raises:
    # Kind 4 (manifest) permits tags 1 to 8 (library format 2.2); kind 6 (proof-DAG partition) tags 1
    # to 10, which need a limit of ten sections.
    var budget = Budget(10000000)
    for kind in [4, 6]:
        var top = 8 if kind == 4 else 10
        var limits = ContainerLimits(max_sections=top)
        var writer = ContainerWriter(UInt8(kind), COMMIT, budget, limits)
        for tag in range(1, top + 1):
            var payload: List[UInt8] = [UInt8(tag)]
            writer.section(UInt32(tag), payload, budget)
        var refused = False
        try:
            writer.section(UInt32(top + 1), List[UInt8](), budget)
        except error:
            refused = True
            assert_equal(error.kind, StoreErrorKind.FORMAT)
        assert_true(refused)
        var bytes = writer^.finish(budget)
        var reader = ContainerReader.open(bytes[:], budget, limits)
        assert_equal(reader.kind(), UInt8(kind))
        assert_equal(reader.section_count(), top)
        for tag in range(1, top + 1):
            assert_equal(reader.section(UInt32(tag))[0], UInt8(tag))
        assert_true(not reader.has_section(UInt32(top + 1)))
        # A smaller section limit refuses the complete container at the count.
        expect_error(bytes[:], StoreErrorKind.LIMIT, 57, ContainerLimits(max_sections=top - 1))
    assert_equal(ContainerLimits().max_sections, 9)


def main() raises:
    round_trips()
    library_kinds()
    reader_limits()
    writer_headers()
    writer_failures()
    every_truncation()
    print("container: independent bytes, every tag subset of kinds 4 and 6, ownership, limits, budgets, refusals, and every truncation passed")
