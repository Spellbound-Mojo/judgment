"""ST9.1: the kind-6 partition container with ten sections, and format-2.2 manifest records with row count and Merkle root."""
from std.memory import Pointer
from std.collections import Array as InlineArray
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_store import ContainerLimits, ContainerReader, ContainerWriter, Identity, StoreErrorKind
from judgment_store.container import _KERNEL_COMMIT
from judgment_store._manifest import _Manifest, _ManifestPartition, _encode_manifest, _decode_manifest
from judgment_store._st9_codec import _St9Export, _st9_encode, _st9_decode, _st9_encode_exports, _st9_decode_exports, _Digest
from judgment_store._st9_partition import _St9Sections, _st9_write_partition, _st9_read_partition
from store.support.st9_example import assert_same, example_rows


comptime BIG: UInt64 = 1 << 40


def metadata() -> _St9Sections:
    var s = _St9Sections()
    for tag in [1, 2, 3, 4, 6, 7, 9]:
        var content = List[UInt8]()
        for i in range(tag * 37):
            content.append(UInt8((i * tag) % 251))
        s.set(tag, content^)
    return s^


def test_partition() raises:
    var budget = Budget(BIG)
    var rows = example_rows()
    var dag = _st9_encode(rows, 4, 1, budget)
    var entries = List[_St9Export]()
    entries.append(_St9Export("demo.tt", _Digest(fill=0xAB), 0, 16))
    var file = _st9_write_partition(metadata(), dag, _st9_encode_exports(entries, budget), budget)
    var again = _st9_write_partition(metadata(), dag, _st9_encode_exports(entries, budget), budget)
    assert_same(file, again, "partition bytes are a function of the contents")
    var read = _st9_read_partition(file, budget)
    var metadata_only = _st9_read_partition(file, budget, metadata_only=True)
    for tag in [5, 8, 10]:
        assert_equal(len(metadata_only.contents[tag - 1]), 0)
    assert_equal(len(metadata_only.directory), 0)
    assert_equal(len(metadata_only.blocks), 0)
    # Independently walk the ten envelope headers and verify raw payloads alias the file.
    var offset = 61
    var block_offset = 0
    for tag in range(1, 11):
        var length = 0
        for j in range(8):
            length |= Int(file[offset + 4 + j]) << (8 * j)
        if tag == 5:
            assert_equal(Int(Pointer(to=read.directory[0])), Int(Pointer(to=file[offset + 12])))
            assert_equal(len(read.directory), length)
        elif tag == 8:
            block_offset = offset + 12
            assert_equal(Int(Pointer(to=read.blocks[0])), Int(Pointer(to=file[offset + 12])))
            assert_equal(len(read.blocks), length)
        offset += 12 + length
    var want = metadata()
    for tag in [1, 2, 3, 4, 6, 7, 9]:
        assert_same(read.contents[tag - 1], want.contents[tag - 1], String("section ", tag))
        assert_same(metadata_only.contents[tag - 1], want.contents[tag - 1], String("metadata section ", tag))
    assert_same(read.directory, dag.directory, "section 5")
    assert_same(read.blocks, dag.blocks, "section 8")
    var back = _st9_decode(read.directory, read.blocks, dag.root.copy(), 4, 1, budget)
    assert_equal(back.count(), 18)
    var exports = _st9_decode_exports(read.contents[9], back, 1, budget)
    assert_equal(exports[0].proof, 16)
    var corrupted = file.copy()
    corrupted[block_offset] ^= 1
    var digest_refused = False
    try:
        _ = _st9_read_partition(corrupted, budget, metadata_only=True)
    except e:
        digest_refused = e.kind == StoreErrorKind.DIGEST
    assert_true(digest_refused, "metadata-only validation still hashes skipped raw sections")
    # A kind-6 container without all ten sections is refused, as is another kind.
    var limits = ContainerLimits(max_sections=10)
    var short = ContainerWriter(6, _KERNEL_COMMIT, budget, limits)
    for tag in range(1, 10):
        short.section(UInt32(tag), List[UInt8](), budget)
    var bytes = short^.finish(budget)
    var refused = False
    for metadata_pass in [False, True]:
        refused = False
        try:
            _ = _st9_read_partition(bytes, budget, metadata_only=metadata_pass)
        except e:
            refused = e.kind == StoreErrorKind.FORMAT and "section 10" in e.message
        assert_true(refused, "missing section 10, including the metadata pass")
    var other = ContainerWriter(4, _KERNEL_COMMIT, budget)
    bytes = other^.finish(budget)
    refused = False
    try:
        _ = _st9_read_partition(bytes, budget)
    except e:
        refused = e.kind == StoreErrorKind.FORMAT
    assert_true(refused, "kind 4")


def identity(fill: UInt8) -> Identity:
    return Identity(InlineArray[UInt8, 32](fill=fill))


def manifest() -> _Manifest:
    var parts = List[_ManifestPartition]()
    parts.append(_ManifestPartition("demo", 0, identity(7), 1234, 18, identity(9), List[Int](), 0, 0, 0, 0))
    parts.append(_ManifestPartition("demo", 1, identity(8), 99, 3, identity(10), List[Int](), 0, 0, 0, 0))
    return _Manifest(List[Identity](), None, parts^, [], [], [])


def resealed(bytes: List[UInt8], tag: Int, var section: List[UInt8], mut budget: Budget) raises -> List[UInt8]:
    """The manifest `bytes` with section `tag` replaced by `section`, resealed."""
    var reader = ContainerReader.open(bytes[:], budget)
    var writer = ContainerWriter(4, _KERNEL_COMMIT, budget)
    for t in range(1, 9):
        writer.section(UInt32(t), section.copy() if t == tag else List[UInt8](reader.section(UInt32(t))), budget)
    return writer^.finish(budget)


def section(bytes: List[UInt8], tag: Int, mut budget: Budget) raises -> List[UInt8]:
    return List[UInt8](ContainerReader.open(bytes[:], budget).section(UInt32(tag)))


def test_manifest() raises:
    var budget = Budget(BIG)
    var bytes = _encode_manifest(manifest(), budget)
    var two = _decode_manifest(bytes, budget)
    var format_header = section(bytes, 1, budget)
    for i in range(4):
        assert_equal(format_header[i], UInt8(4 if i == 0 else 0), "the writer emits header 4")
    assert_equal(two.partitions[0].rows, 18)
    assert_true(two.partitions[0].root == identity(9), "Merkle root")
    assert_equal(two.partitions[0].length, 1234)
    # Every unsupported version is refused at the header before the section grammar is read.
    var refused: Bool
    for v in [0, 1, 2, 3, 5, 255]:
        var header = section(bytes, 1, budget)
        header[0] = UInt8(v)
        var invalid = resealed(bytes, 1, header.copy(), budget)
        refused = False
        try:
            _ = _decode_manifest(invalid, budget)
        except e:
            refused = e.kind == StoreErrorKind.VERSION and e.offset.value() == 73
        assert_true(refused, String("header ", v))
        # An unsupported version cannot enter the current eight-section decoder.
        var short = ContainerWriter(4, _KERNEL_COMMIT, budget)
        short.section(1, header, budget)
        invalid = short^.finish(budget)
        refused = False
        try:
            _ = _decode_manifest(invalid, budget)
        except e:
            refused = e.kind == StoreErrorKind.VERSION and e.offset.value() == 73
        assert_true(refused, String("header-only version ", v))
    # Header 4 still requires every current section.
    for missing in range(1, 9):
        var short = ContainerWriter(4, _KERNEL_COMMIT, budget)
        for tag in range(1, 9):
            if tag != missing:
                short.section(UInt32(tag), section(bytes, tag, budget), budget)
        var invalid = short^.finish(budget)
        refused = False
        try:
            _ = _decode_manifest(invalid, budget)
        except e:
            refused = e.kind == StoreErrorKind.FORMAT and "lacks section" in e.message
        assert_true(refused, String("missing section ", missing))
    # Section 5 requires a zero count; any nonzero count is refused.
    var five: List[UInt8] = [1]
    var listed = resealed(bytes, 5, five^, budget)
    var at5 = 61
    var r5 = ContainerReader.open(listed[:], budget)
    for t in range(1, 5):
        at5 += 12 + len(r5.section(UInt32(t)))
    refused = False
    try:
        _ = _decode_manifest(listed, budget)
    except e:
        refused = e.kind == StoreErrorKind.FORMAT and e.offset.value() == at5 + 12 and "section 5" in e.message
    assert_true(refused, "a nonempty section 5")
    # So is a partition record that lists an expander: its count, the last field of the last record.
    var two_parts = section(bytes, 2, budget)
    var count_at = len(two_parts) - 1
    two_parts[count_at] = 1
    two_parts.append(0)
    var cited = resealed(bytes, 2, two_parts^, budget)
    var at2 = 61 + 12 + len(ContainerReader.open(cited[:], budget).section(1)) + 12
    refused = False
    try:
        _ = _decode_manifest(cited, budget)
    except e:
        refused = e.kind == StoreErrorKind.FORMAT and e.offset.value() == at2 + count_at and "expanders" in e.message
    assert_true(refused, "a partition record listing an expander")



def run() raises:
    """Run the test's checks."""
    test_partition()
    test_manifest()


def main() raises:
    run()
