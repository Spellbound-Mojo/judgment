"""ST9 proof-DAG payload: ST9.10's byte-level example, synthetic round trips, block-wise decoding and refusals."""
from std.collections import Array as InlineArray
from std.testing import assert_equal, assert_true
from termbank import Budget, Sha256
from fp.data import Ok, Err
from judgment_store import StoreError, StoreErrorKind
from judgment_store._effects import _BudgetResult, _SpentResult
from judgment_store._deflate import _deflate
from judgment_store._st9_rows import (
    _St9Rows, _NONE, _T_PART, _T_BVAR, _T_LOCAL_NODE, _T_LAMBDA, _T_LET, _T_APP, _T_TVAR, _T_SPINE, _T_TYPE, _T_LITERAL,
    _T_CLASS, _T_LOCAL, _T_CONTEXT, _T_HSET, _T_DSET, _T_THEORY, _T_DECL, _T_REF, _T_PROOF,
)
from judgment_store._st9_codec import (
    _St9Block, _St9Export, _st9_encode, _st9_encode_after, _st9_decode, _st9_decode_after, _st9_read_directory,
    _st9_decode_block, _st9_decode_partition,
    _st9_block_streams, _st9_encode_exports, _st9_decode_exports, _block_digest, _merkle_root, _Digest,
)
from store.support.container import read_bytes
from store.support.st9_example import assert_same, example_rows, ops
from store.support.rng import SplitMix64
from std.sys import get_defined_string


comptime BIG: UInt64 = 1 << 40
comptime _WRITE = get_defined_string["ST9_FIXTURES", ""]() == "write"
"""Compile with `-D ST9_FIXTURES=write` to rewrite the fixtures that `tests/store/reference/st9_dag.py --check` re-encodes."""
comptime CORPUS = "tests/store/corpus/"


def bytes_of(values: List[Int]) -> List[UInt8]:
    var out = List[UInt8]()
    for v in values:
        out.append(UInt8(v))
    return out^


def assert_rows_equal(a: _St9Rows, b: _St9Rows) raises:
    assert_equal(a.count(), b.count(), "row count")
    for i in range(len(a.tags)):
        assert_equal(a.tags[i], b.tags[i], String("tag of row ", i))
    assert_equal(len(a.ops), len(b.ops), "operand count")
    for i in range(len(a.starts)):
        assert_equal(a.starts[i], b.starts[i], String("operand start ", i))
    for i in range(len(a.ops)):
        assert_equal(a.ops[i], b.ops[i], String("operand ", i))
    assert_same(a.bytes, b.bytes, "pool bytes")
    for i in range(len(a.byte_starts)):
        assert_equal(a.byte_starts[i], b.byte_starts[i], String("byte start ", i))


def example_streams() -> List[List[UInt8]]:
    var s = List[List[UInt8]]()
    s.append(bytes_of([0x17, 0x17, 0x17, 0x17, 0x07, 0x06, 0x15, 0x12, 0x06, 0x13, 0x14, 0x80, 0x13, 0x86, 0x06, 0x14, 0x88, 0x16]))
    s.append(bytes_of([0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0]))
    s.append(bytes_of([3, 2, 2, 9, 5, 5]))
    s.append(List[UInt8]())
    s.append(bytes_of([0, 2, 2, 0]))
    s.append(List[UInt8]())
    s.append(bytes_of([3, 0x0B]))
    s.append(bytes_of([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))
    s.append(bytes_of([2, 4]))
    s.append(bytes_of([5, 4]))
    s.append(bytes_of([2, 4, 1]))
    s.append(bytes_of([0x12, 6, 5]))
    s.append(bytes_of([0x14, 0, 0x0A]))
    s.append(bytes_of([0x0E, 0, 0]))
    s.append(bytes_of([0x0C, 0, 0]))
    s.append(bytes_of([0x0C, 0, 0]))
    return s^


def put_varint(mut out: List[UInt8], value: Int):
    var v = UInt64(value)
    while v >= 0x80:
        out.append(UInt8(v & 0x7F) | 0x80)
        v >>= 7
    out.append(UInt8(v))


struct Assembled(Movable):
    var directory: List[UInt8]
    var blocks: List[UInt8]

    def __init__(out self):
        self.directory = List[UInt8]()
        self.blocks = List[UInt8]()


def assemble(streams: List[List[List[UInt8]]], rows: List[Int]) raises -> Assembled:
    """Section 5 and 8 from raw streams, independently of the encoder: for malformed blocks."""
    var budget = Budget(BIG)
    var out = Assembled()
    var digests = List[_Digest]()
    var lengths = List[Int]()
    var total = 0
    for b in range(len(streams)):
        var block = List[UInt8]()
        put_varint(block, rows[b])
        var packed = List[List[UInt8]]()
        for i in range(16):
            var z = List[UInt8]()
            if len(streams[b][i]) > 0:
                z = _deflate(streams[b][i], 6, budget)
            put_varint(block, len(streams[b][i]))
            put_varint(block, len(z))
            packed.append(z^)
        for i in range(16):
            block.extend(packed[i][:])
        digests.append(_block_digest(block))
        lengths.append(len(block))
        out.blocks.extend(block[:])
        total += rows[b]
    put_varint(out.directory, total)
    put_varint(out.directory, len(streams))
    for b in range(len(streams)):
        put_varint(out.directory, rows[b])
        put_varint(out.directory, lengths[b])
        out.directory.extend(Span(digests[b]))
    var root = _merkle_root(digests)
    out.directory.extend(Span(root))
    return out^


def expect_refusal(a: Assembled, kind: StoreErrorKind, what: String, block_bytes: Int = 1_048_576) raises:
    var budget = Budget(BIG)
    var outcome = String("decoded")
    var right = False
    try:
        _ = _st9_decode(a.directory, a.blocks, None, 4, 1, budget, block_bytes)
    except e:
        right = e.kind == kind
        outcome = String("raised ", e.kind, " ", e.message)
    assert_true(right, String(what, ": ", outcome))


def one_block(var streams: List[List[UInt8]], rows: Int) raises -> Assembled:
    var all = List[List[List[UInt8]]]()
    all.append(streams^)
    var counts = List[Int]()
    counts.append(rows)
    return assemble(all, counts)


def test_example() raises:
    var budget = Budget(BIG)
    var rows = example_rows()
    var enc = _st9_encode(rows, 4, 1, budget)
    assert_equal(enc.rows, 18)
    assert_equal(len(enc.digests), 1)
    var d = _st9_read_directory(enc.directory, len(enc.blocks), enc.root.copy(), budget)
    var got = _st9_block_streams(enc.blocks, d.blocks[0], budget)
    var want = example_streams()
    var raw = 0
    for i in range(16):
        assert_same(got[i], want[i], String("stream ", i + 1))
        raw += len(want[i])
    assert_equal(raw, 79)
    # The block starts with the row count and the raw lengths of ST9.10.
    assert_equal(enc.blocks[0], 0x12)
    assert_equal(enc.blocks[1], 0x12)
    assert_equal(enc.blocks[3], 0x0F)
    # The directory is `12 01 12 L D0 D0`.
    var dir = List[UInt8]()
    dir.append(0x12)
    dir.append(0x01)
    dir.append(0x12)
    put_varint(dir, len(enc.blocks))
    var d0 = _block_digest(enc.blocks)
    dir.extend(Span(d0))
    dir.extend(Span(d0))
    assert_same(enc.directory, dir, "directory")
    # It decodes to the same rows.
    var back = _st9_decode(enc.directory, enc.blocks, enc.root.copy(), 4, 1, budget)
    assert_rows_equal(back, rows)
    # The export table.
    var sid = _Digest(fill=0xAB)
    var entries = List[_St9Export]()
    entries.append(_St9Export("demo.tt", sid, 0, 16))
    var table = _st9_encode_exports(entries, budget)
    var expect = bytes_of([0x01, 0x07, 0x64, 0x65, 0x6D, 0x6F, 0x2E, 0x74, 0x74])
    for _ in range(32):
        expect.append(0xAB)
    expect.append(0x00)
    expect.append(0x10)
    expect.append(0x00)
    assert_same(table, expect, "export table")
    var read = _st9_decode_exports(table, rows, 1, budget)
    assert_equal(len(read), 1)
    assert_equal(read[0].name, "demo.tt")
    assert_equal(read[0].proof, 16)
    # The assembler agrees with the encoder.
    var a = one_block(example_streams(), 18)
    assert_same(a.blocks, enc.blocks, "assembled block")
    assert_same(a.directory, enc.directory, "assembled directory")


# A synthetic DAG: every tag, several proof layouts, back-references across blocks.

struct Pools(Movable):
    var by_kind: List[List[Int]]

    def __init__(out self):
        self.by_kind = List[List[Int]]()
        for _ in range(10):
            self.by_kind.append(List[Int]())

    def pick(self, kind: Int, mut rng: SplitMix64) -> Int:
        ref l = self.by_kind[kind]
        if len(l) > 8 and rng.below(4) != 0:
            return l[len(l) - 1 - rng.below(8)]
        return l[rng.below(len(l))]


def sorted_pick(pools: Pools, kind: Int, n: Int, mut rng: SplitMix64) -> List[Int]:
    var out = List[Int]()
    for _ in range(n):
        var r = pools.pick(kind, rng)
        var seen = False
        for x in out:
            if x == r:
                seen = True
        if not seen:
            out.append(r)
    for i in range(len(out)):
        for j in range(i + 1, len(out)):
            if out[j] < out[i]:
                var t = out[i]
                out[i] = out[j]
                out[j] = t
    return out^


def add_row(mut rows: _St9Rows, mut pools: Pools, tag: UInt8, kind: Int, o: List[UInt64]):
    var s = rows.end()
    rows.add(tag, o)
    pools.by_kind[kind].append(s)
    if kind == 1:
        pools.by_kind[0].append(s)


def add_letter(mut o: List[UInt64], letter: UInt8, pools: Pools, mut rng: SplitMix64):
    if letter == 74:  # J
        o.append(UInt64(pools.pick(9, rng)))
    elif letter == 82 or letter == 84:  # R, T
        o.append(UInt64(pools.pick(0, rng)))
    elif letter == 76:  # L
        o.append(UInt64(pools.pick(3, rng)))
    elif letter == 67 or letter == 72:  # C, H
        o.append(UInt64(pools.pick(4, rng)))
    elif letter == 68:  # D
        o.append(UInt64(pools.pick(8, rng)))
    else:
        o.append(UInt64(rng.below(5)))


def synthetic(n: Int, seed: UInt64) -> _St9Rows:
    var rng = SplitMix64(seed)
    var rows = _St9Rows()
    var pools = Pools()
    for p in range(8):
        add_row(rows, pools, _T_REF, 8, ops([(p * 5) % 8, p % 3]))
    for i in range(4):
        var name = List[UInt8]()
        for j in range(3 + i):
            name.append(UInt8(97 + (i * 7 + j) % 26))
        pools.by_kind[2].append(rows.end())
        rows.add_pool(name)
    add_row(rows, pools, _T_TYPE, 0, ops([0, 0]))
    add_row(rows, pools, _T_CLASS, 1, ops([3]))
    add_row(rows, pools, _T_LOCAL, 3, ops([12, 8]))
    add_row(rows, pools, _T_THEORY, 7, ops([0]))
    add_row(rows, pools, _T_CONTEXT, 4, ops([-1, 0, 15]))
    add_row(rows, pools, _T_HSET, 5, ops([0]))
    add_row(rows, pools, _T_DSET, 6, ops([0, 0, 0, 0]))
    add_row(rows, pools, _T_PROOF, 9, ops([12, 12, 17, 18, 16, 15, 15]))
    var layouts: List[String] = ["R", "J", "JJ", "JJ?R;", "LJ", "J*TT;*LR;", "DN", "TD", "J"]
    var codes: List[Int] = [0x00, 0x01, 0x02, 0x03, 0x04, 0x0A, 0x10, 0x17, 0x20]
    var declarations = 0
    while rows.end() < n:
        var choice = rng.below(20)
        var o = List[UInt64]()
        if choice == 0:
            o.append(UInt64(rng.below(7)))
            add_row(rows, pools, _T_BVAR, 0, o)
        elif choice == 1:
            o.append(UInt64(pools.pick(3, rng)))
            add_row(rows, pools, _T_LOCAL_NODE, 0, o)
        elif choice == 2:
            for _ in range(2):
                o.append(UInt64(pools.pick(0, rng)))
            add_row(rows, pools, _T_LAMBDA, 0, o)
        elif choice == 3:
            for _ in range(3):
                o.append(UInt64(pools.pick(0, rng)))
            add_row(rows, pools, _T_LET, 0, o)
        elif choice == 4:
            var k = 2 + rng.below(3)
            o.append(UInt64(k))
            for _ in range(k):
                o.append(UInt64(pools.pick(0, rng)))
            add_row(rows, pools, _T_APP, 0, o)
        elif choice == 5:
            o.append(UInt64(pools.pick(2, rng)))
            var k = rng.below(3)
            o.append(UInt64(k))
            for _ in range(k):
                o.append(UInt64(pools.pick(1, rng)))
            add_row(rows, pools, _T_TVAR, 0, o)
        elif choice == 6 or choice == 7:
            o.append(UInt64(pools.pick(8, rng)))
            var k = rng.below(4)
            o.append(UInt64(k))
            for _ in range(k):
                o.append(UInt64(pools.pick(0, rng)))
            add_row(rows, pools, _T_SPINE if choice == 6 else _T_TYPE, 0, o)
        elif choice == 8:
            o.append(UInt64(pools.pick(8, rng)))
            o.append(UInt64(pools.pick(2, rng)))
            add_row(rows, pools, _T_LITERAL, 0, o)
        elif choice == 9:
            o.append(UInt64(pools.pick(8, rng)))
            add_row(rows, pools, _T_CLASS, 1, o)
        elif choice == 10:
            var name = List[UInt8]()
            for _ in range(rng.below(20)):
                name.append(UInt8(rng.below(256)))
            pools.by_kind[2].append(rows.end())
            rows.add_pool(name)
        elif choice == 11:
            # The grammar alone: a LOCAL row's type and name. The loader requires its fix frame after it.
            o.append(UInt64(pools.pick(0, rng)))
            o.append(UInt64(pools.pick(2, rng)))
            add_row(rows, pools, _T_LOCAL, 3, o)
        elif choice == 12:
            var entry = rng.below(3)
            if entry == 1:
                # A fix frame follows its LOCAL row.
                var local = List[UInt64]()
                local.append(UInt64(pools.pick(0, rng)))
                local.append(UInt64(pools.pick(2, rng)))
                add_row(rows, pools, _T_LOCAL, 3, local)
            o.append(_NONE if rng.below(3) == 0 else UInt64(pools.pick(4, rng)))
            o.append(UInt64(entry))
            o.append(UInt64(pools.pick(7, rng)))
            if entry == 1:
                o.append(UInt64(rows.end() - 1))
            elif entry == 2:
                o.append(UInt64(pools.pick(0, rng)))
            add_row(rows, pools, _T_CONTEXT, 4, o)
        elif choice == 13:
            var items = sorted_pick(pools, 0, rng.below(4), rng)
            o.append(UInt64(len(items)))
            for x in items:
                o.append(UInt64(x))
            add_row(rows, pools, _T_HSET, 5, o)
        elif choice == 14:
            var groups = List[List[Int]]()
            groups.append(sorted_pick(pools, 8, rng.below(3), rng))
            groups.append(sorted_pick(pools, 0, rng.below(3), rng))
            groups.append(sorted_pick(pools, 3, rng.below(3), rng))
            groups.append(sorted_pick(pools, 4, rng.below(3), rng))
            for g in groups:
                o.append(UInt64(len(g)))
            for g in groups:
                for x in g:
                    o.append(UInt64(x))
            add_row(rows, pools, _T_DSET, 6, o)
        elif choice == 15:
            var items = sorted_pick(pools, 8, rng.below(4), rng)
            o.append(UInt64(len(items)))
            for x in items:
                o.append(UInt64(x))
            if len(items) >= 2:
                var kind = 1 + rng.below(2)
                o.append(UInt64(kind))
                if kind == 2:
                    o.append(UInt64(pools.pick(7, rng)))
            add_row(rows, pools, _T_THEORY, 7, o)
        elif choice == 16:
            o.append(UInt64(declarations % 5))
            declarations += 1
            add_row(rows, pools, _T_DECL, 8, o)
        else:
            var k = rng.below(len(layouts))
            var layout = layouts[k]
            var bytes = layout.as_bytes()
            var i = 0
            while i < len(bytes):
                if bytes[i] == 42 or bytes[i] == 63:
                    var end = i + 1
                    while bytes[end] != 59:
                        end += 1
                    var m = rng.below(3) if bytes[i] == 42 else rng.below(2)
                    o.append(UInt64(m))
                    for _ in range(m):
                        for j in range(i + 1, end):
                            add_letter(o, bytes[j], pools, rng)
                    i = end + 1
                else:
                    add_letter(o, bytes[i], pools, rng)
                    i += 1
            o.append(UInt64(pools.pick(0, rng)))
            o.append(UInt64(pools.pick(5, rng)))
            o.append(UInt64(pools.pick(6, rng)))
            o.append(UInt64(pools.pick(4, rng)))
            o.append(UInt64(pools.pick(7, rng)))
            o.append(UInt64(pools.pick(7, rng)))
            add_row(rows, pools, _T_PROOF + UInt8(codes[k]), 9, o)
    return rows^


def test_round_trip() raises:
    for seed in range(3):
        var rows = synthetic(3000, UInt64(seed + 1))
        var sizes: List[Int] = [64, 4096, 1_048_576]
        for size in sizes:
            var budget = Budget(BIG)
            var enc = _st9_encode(rows, 8, 5, budget, size)
            var back = _st9_decode(enc.directory, enc.blocks, enc.root.copy(), 8, 5, budget, size)
            assert_rows_equal(back, rows)
            if size == 64:
                assert_true(len(enc.digests) > 10, "small blocks make many blocks")
                # Blocks decode on their own into separate tables, given the earlier rows' tags.
                var d = _st9_read_directory(enc.directory, len(enc.blocks), None, budget)
                for i in range(len(d.blocks)):
                    var part = _St9Rows(d.blocks[i].first)
                    _st9_decode_block(enc.blocks, d.blocks[i], i + 1 == len(d.blocks), Span(rows.tags)[:d.blocks[i].first],
                                      8, 5, part, budget, size)
                    for j in range(part.count()):
                        assert_equal(part.tags[j], rows.tags[part.base + j])
                        assert_equal(part.op_count(part.base + j), rows.op_count(part.base + j))
                        for k in range(part.op_count(part.base + j)):
                            assert_equal(part.op(part.base + j, k), rows.op(part.base + j, k))
            # The encoding is a function of the rows.
            var again = _st9_encode(rows, 8, 5, budget, size)
            assert_same(again.blocks, enc.blocks, "blocks are deterministic")
    # The empty partition: no blocks, and the root of no leaves.
    var budget = Budget(BIG)
    var empty = _St9Rows()
    var enc = _st9_encode(empty, 0, 0, budget)
    assert_equal(len(enc.blocks), 0)
    var back = _st9_decode(enc.directory, enc.blocks, enc.root.copy(), 0, 0, budget)
    assert_equal(back.count(), 0)


def test_parallel_blocks() raises:
    var rows = synthetic(6000, 19)
    var sequential_budget = Budget(BIG)
    var expected = _st9_encode(rows, 8, 5, sequential_budget, 4096, workers=1)
    var encoding_cost = BIG - sequential_budget.remaining
    var decode_cost: UInt64 = 0
    for workers in [1, 2, 4]:
        var budget = Budget(BIG)
        var encoded = _st9_encode(rows, 8, 5, budget, 4096, workers=workers)
        assert_same(encoded.blocks, expected.blocks, "worker count preserves compressed bytes")
        assert_same(encoded.directory, expected.directory, "worker count preserves the directory")
        assert_equal(BIG - budget.remaining, encoding_cost, "worker count preserves encoding charges")
        budget = Budget(BIG)
        var prefix = List[UInt8]()
        var decoded = _st9_decode_partition(encoded.directory, encoded.blocks, None, prefix,
                                            8, 5, budget, 4096, workers=workers)
        assert_rows_equal(decoded, rows)
        assert_equal(len(prefix), 0, "decoding returns the caller's prefix unchanged")
        if workers == 1:
            decode_cost = BIG - budget.remaining
        assert_equal(BIG - budget.remaining, decode_cost, "worker count preserves decoding charges")
        encoded.blocks[len(encoded.blocks) - 1] ^= 1
        var refused = False
        try:
            _ = _st9_decode_partition(encoded.directory, encoded.blocks, None, prefix,
                                      8, 5, budget, 4096, workers=workers)
        except e:
            refused = e.kind == StoreErrorKind.DIGEST
        assert_true(refused, "corruption is refused at every worker count")
        assert_equal(len(prefix), 0, "failure restores the tag prefix")
    var malformed = example_streams()
    malformed[0][0] = 0x7F
    var inputs = List[List[List[UInt8]]]()
    inputs.append(malformed^)
    inputs.append(example_streams())
    var mixed = assemble(inputs, [18, 18])
    mixed.blocks[len(mixed.blocks) - 1] ^= 1
    var expected_error = String()
    for workers in [1, 2, 4]:
        var budget = Budget(BIG)
        var error = String()
        try:
            _ = _st9_decode(mixed.directory, mixed.blocks, None, 4, 1, budget, workers=workers)
        except e:
            error = String(e)
        assert_true(error.find("unknown tag") >= 0, "earlier row error precedes later digest error")
        if workers == 1:
            expected_error = error
        assert_equal(error, expected_error, "mixed failures retain the earliest block's diagnostic")


def inner(a: _Digest, b: _Digest) -> _Digest:
    var h = Sha256()
    var p = InlineArray[UInt8, 1](fill=1)
    h.update(p)
    h.update(a)
    h.update(b)
    return h^.finish()


def test_merkle() raises:
    # RFC 6962's split at the largest power of two equals the bottom-up pairing.
    var leaves = List[_Digest]()
    for i in range(7):
        leaves.append(_Digest(fill=UInt8(i)))
    var h01 = inner(leaves[0], leaves[1])
    var h23 = inner(leaves[2], leaves[3])
    var h45 = inner(leaves[4], leaves[5])
    var want = inner(inner(h01, h23), inner(h45, leaves[6]))
    var got = _merkle_root(leaves)
    for i in range(32):
        assert_equal(got[i], want[i])


def refused_with(kind: StoreErrorKind, outcome: Optional[StoreErrorKind], what: String) raises:
    assert_true(outcome and outcome.value() == kind, String(what, ": not refused with ", kind))


def test_refusals() raises:
    var budget = Budget(BIG)
    var enc = _st9_encode(example_rows(), 4, 1, budget)
    # A changed block byte: DIGEST.
    var a = Assembled()
    a.directory = enc.directory.copy()
    a.blocks = enc.blocks.copy()
    a.blocks[len(a.blocks) - 1] ^= 1
    expect_refusal(a, StoreErrorKind.DIGEST, "changed block")
    # A changed Merkle root: DIGEST.
    a.blocks = enc.blocks.copy()
    a.directory[len(a.directory) - 1] ^= 1
    expect_refusal(a, StoreErrorKind.DIGEST, "changed root")
    # A manifest root that differs.
    var outcome: Optional[StoreErrorKind] = None
    try:
        _ = _st9_read_directory(enc.directory, len(enc.blocks), _Digest(fill=0), budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.DIGEST, outcome, "manifest root")
    # An unknown tag.
    var s = example_streams()
    s[0][15] = 0x0A
    expect_refusal(one_block(s^, 18), StoreErrorKind.FORMAT, "unknown tag")
    # A reference of the wrong kind: row 11's conclusion names the CONTEXT row 7.
    s = example_streams()
    s[10][0] = 3
    expect_refusal(one_block(s^, 18), StoreErrorKind.FORMAT, "wrong kind")
    # A back-distance before row 0.
    s = example_streams()
    s[2][0] = 30
    expect_refusal(one_block(s^, 18), StoreErrorKind.FORMAT, "before row 0")
    # A non-minimal varint.
    s = example_streams()
    s[1][0] = 0x80
    s[1].insert(1, 0x00)
    expect_refusal(one_block(s^, 18), StoreErrorKind.FORMAT, "non-minimal varint")
    # A count that exceeds its stream: HSET row 12 claims 9 items.
    s = example_streams()
    s[1][9] = 9
    expect_refusal(one_block(s^, 18), StoreErrorKind.FORMAT, "count beyond its stream")
    # Bytes left unread.
    s = example_streams()
    s[15].append(0)
    expect_refusal(one_block(s^, 18), StoreErrorKind.FORMAT, "unread bytes")
    # A TAG stream whose length is not the row count.
    s = example_streams()
    expect_refusal(one_block(s^, 17), StoreErrorKind.FORMAT, "TAG length")
    # A section-1 position out of range: four imports, REF row 3 names position 4.
    s = example_streams()
    s[7][6] = 2
    expect_refusal(one_block(s^, 18), StoreErrorKind.FORMAT, "position out of range")
    # A block that should have ended earlier, and a short block that is not the last.
    var big = synthetic(400, 9)
    var e2 = _st9_encode(big, 8, 5, budget, 64)
    var d = _st9_read_directory(e2.directory, len(e2.blocks), None, budget)
    var rows = _St9Rows()
    var none = List[UInt8]()
    var message = String()
    outcome = None
    try:
        _st9_decode_block(e2.blocks, d.blocks[0], False, none, 8, 5, rows, budget, 32)
    except e:
        outcome = e.kind
        message = e.message
    refused_with(StoreErrorKind.FORMAT, outcome, "should have ended")
    assert_true("ended" in message, message)
    assert_equal(rows.count(), 0, "a refused block leaves the table unchanged")
    outcome = None
    try:
        _st9_decode_block(e2.blocks, d.blocks[0], False, none, 8, 5, rows, budget, 1 << 20)
    except e:
        outcome = e.kind
        message = e.message
    refused_with(StoreErrorKind.FORMAT, outcome, "short block")
    assert_true("shorter" in message, message)
    # The encoder refuses rows that break the grammar.
    var bad = example_rows()
    bad.ops[bad.starts[11] + 1] = 7
    outcome = None
    try:
        _ = _st9_encode(bad, 4, 1, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.LIBRARY, outcome, "encoder kind check")
    # A fix frame that does not follow its LOCAL row, and a theory kind other than extension, merge or join.
    var frames = example_rows()
    var x: List[UInt8] = [120]
    frames.add_pool(x)  # 18 "x"
    frames.add(_T_LOCAL, ops([4, 18]))  # 19
    frames.add(_T_HSET, ops([0]))  # 20
    frames.add(_T_CONTEXT, ops([7, 1, 6, 19]))  # 21: names row 19, not row 20
    outcome = None
    try:
        _ = _st9_encode(frames, 4, 1, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.LIBRARY, outcome, "fix frame after its local")
    # A LOCAL row without a name: the name is a required reference (ST9.3).
    var nameless = example_rows()
    nameless.add(_T_LOCAL, ops([4, -1]))  # 18
    nameless.add(_T_CONTEXT, ops([7, 1, 6, 18]))  # 19
    outcome = None
    try:
        _ = _st9_encode(nameless, 4, 1, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.LIBRARY, outcome, "a LOCAL row without a name")
    # Two or more generators may be an extension (kind 0), as a library over a profile's theories are (ST9.2).
    var extension = example_rows()
    extension.add(_T_THEORY, ops([2, 0, 1, 0]))
    var ext = _st9_encode(extension, 4, 1, budget)
    assert_rows_equal(_st9_decode(ext.directory, ext.blocks, ext.root.copy(), 4, 1, budget), extension)
    var theories = example_rows()
    theories.add(_T_THEORY, ops([2, 0, 1, 3]))
    outcome = None
    try:
        _ = _st9_encode(theories, 4, 1, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.LIBRARY, outcome, "theory kind 3")
    # Section 5's bounds: a block count above the bytes left / 34, and rows above 1032 x length.
    var directory = List[UInt8]()
    put_varint(directory, 1)
    put_varint(directory, 100)
    for _ in range(64):
        directory.append(0)
    outcome = None
    try:
        _ = _st9_read_directory(directory, 1, None, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.FORMAT, outcome, "block count bound")
    directory = List[UInt8]()
    put_varint(directory, 5000)
    put_varint(directory, 1)
    put_varint(directory, 5000)
    put_varint(directory, 1)
    for _ in range(64):
        directory.append(0)
    outcome = None
    try:
        _ = _st9_read_directory(directory, 1, None, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.FORMAT, outcome, "block row bound")
    # PART rows: part p >= 1 of an own declaration, as a node's head; not part 0, not a REF row's part.
    var parted = example_rows()
    parted.add(_T_PART, ops([17, 1]))  # 18: part 1 of the DECL row 17
    parted.add(_T_SPINE, ops([18, 1, 5]))  # 19: a spine whose head is that part, applied to True
    var pe = _st9_encode(parted, 4, 1, budget)
    assert_rows_equal(_st9_decode(pe.directory, pe.blocks, pe.root.copy(), 4, 1, budget), parted)
    var zero = example_rows()
    zero.add(_T_PART, ops([17, 0]))
    outcome = None
    try:
        _ = _st9_encode(zero, 4, 1, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.LIBRARY, outcome, "part 0")
    var of_ref = example_rows()
    of_ref.add(_T_PART, ops([3, 1]))
    outcome = None
    try:
        _ = _st9_encode(of_ref, 4, 1, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.LIBRARY, outcome, "a PART row of a REF row")
    # Export tables: unsorted names, a proof that is not a PROOF row.
    var entries = List[_St9Export]()
    entries.append(_St9Export("b", _Digest(fill=1), 0, 16))
    entries.append(_St9Export("a", _Digest(fill=1), 0, 16))
    outcome = None
    try:
        _ = _st9_encode_exports(entries, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.LIBRARY, outcome, "unsorted exports")
    var one = List[_St9Export]()
    one.append(_St9Export("a", _Digest(fill=1), 0, 14, "article", "cmd 7"))
    var table = _st9_encode_exports(one, budget)
    outcome = None
    try:
        _ = _st9_decode_exports(table, example_rows(), 1, budget)
    except e:
        outcome = e.kind
    refused_with(StoreErrorKind.FORMAT, outcome, "export proof row")
    one[0].proof = 16
    var read = _st9_decode_exports(_st9_encode_exports(one, budget), example_rows(), 1, budget)
    assert_equal(read[0].source, "cmd 7")


def serialize_rows(rows: _St9Rows, imports: Int, declarations: Int, block_bytes: Int) -> List[UInt8]:
    """The fixture form of rows: varints imports, declarations, block size and N; then each row's tag, operand count, operands, and for a POOL its bytes."""
    var out = List[UInt8]()
    put_varint(out, imports)
    put_varint(out, declarations)
    put_varint(out, block_bytes)
    put_varint(out, rows.count())
    for r in range(rows.count()):
        out.append(rows.tag(r))
        put_varint(out, rows.op_count(r))
        for i in range(rows.op_count(r)):
            var v = rows.op(r, i)
            while v >= 0x80:
                out.append(UInt8(v & 0x7F) | 0x80)
                v >>= 7
            out.append(UInt8(v))
        if rows.byte_count(r) > 0:
            var start = rows.byte_start(r)
            out.extend(Span(rows.bytes)[start:start + rows.byte_count(r)])
    return out^


def check_fixture(name: String, data: List[UInt8]) raises:
    var path = String(CORPUS, "st9_", name)
    comptime if _WRITE:
        with open(path, "w") as file:
            file.write_bytes(data[:])
    else:
        assert_same(data, read_bytes(path), path)


def test_fixtures() raises:
    """Inputs and outputs that the independent Python encoder must reproduce byte for byte."""
    var budget = Budget(BIG)
    var example = example_rows()
    var enc = _st9_encode(example, 4, 1, budget)
    check_fixture("example.rows", serialize_rows(example, 4, 1, 1_048_576))
    check_fixture("example.directory", enc.directory)
    check_fixture("example.blocks", enc.blocks)
    var entries = List[_St9Export]()
    entries.append(_St9Export("demo.tt", _Digest(fill=0xAB), 0, 16))
    entries.append(_St9Export("demo.uu", _Digest(fill=0xCD), 0, 13, "article", "cmd 7"))
    check_fixture("example.exports", _st9_encode_exports(entries, budget))
    var synth = synthetic(3000, 1)
    enc = _st9_encode(synth, 8, 5, budget, 4096)
    check_fixture("synthetic.rows", serialize_rows(synth, 8, 5, 4096))
    check_fixture("synthetic.directory", enc.directory)
    check_fixture("synthetic.blocks", enc.blocks)


def decode_error(enc_directory: List[UInt8], enc_blocks: List[UInt8], prior: List[UInt8], imports: Int,
                 declarations: Int) -> String:
    var budget = Budget(BIG)
    try:
        _ = _st9_decode_after(enc_directory, enc_blocks, None, Span(prior), imports, declarations, budget)
    except e:
        return String(e)
    return String()


def test_chained() raises:
    """A sub-partition numbered after an earlier one's rows references them by number (ST9.1): it round-trips with
    their tags, and is refused without them, with a reference to one of their DECL, PART or REF rows, or with a
    reference of the wrong kind."""
    var budget = Budget(BIG)
    var first = example_rows()
    var prior = first.tags.copy()
    # Rows 18 to 20: its own REF row for core.eq, then eq[Prop](Prop-typed rows of the first partition) and a set.
    var second = _St9Rows(18)
    second.add(_T_REF, ops([2, 0]))  # 18 core.eq, imported again: declarations are never referenced across
    second.add(_T_SPINE, ops([18, 3, 4, 5, 8]))  # 19 eq[Prop](True, eq[Prop](True, True)): rows 4, 5, 8 are the first's
    second.add(_T_HSET, ops([2, 8, 19]))  # 20 a set of an earlier partition's row and its own
    var enc = _st9_encode_after(second, Span(prior), 4, 0, budget)
    var back = _st9_decode_after(enc.directory, enc.blocks, enc.root.copy(), Span(prior), 4, 0, budget)
    assert_equal(back.base, 18, "numbered after the first partition's rows")
    assert_rows_equal(back, second)
    # Without the first partition's rows, its references lie before row 0.
    var none = List[UInt8]()
    var outside = decode_error(enc.directory, enc.blocks, none, 4, 0)
    assert_true(outside.startswith("FORMAT") and outside.find("outside the rows loaded before it") >= 0,
                String("a reference outside the loaded rows: ", outside))
    # A reference of the wrong kind into the earlier rows.
    var wrong = prior.copy()
    wrong[4] = _T_LOCAL
    var kind = decode_error(enc.directory, enc.blocks, wrong, 4, 0)
    assert_true(kind.startswith("FORMAT") and kind.find("of the wrong kind") >= 0, String("a wrong kind: ", kind))
    # The writer refuses to reference an earlier partition's declaration row.
    var cited = _St9Rows(18)
    cited.add(_T_SPINE, ops([17, 0]))  # 18 a constant whose head is the first partition's DECL row 17
    var refused = String()
    try:
        _ = _st9_encode_after(cited, Span(prior), 4, 0, budget)
    except e:
        refused = String(e)
    assert_true(refused.startswith("LIBRARY") and refused.find("earlier sub-partition") >= 0,
                String("the writer refuses an earlier DECL row: ", refused))
    # A forged partition whose head names an earlier partition's DECL row: rows 18 (REF) and 19 (its spine), read
    # one row later, so that the head names row 18, given the tag of a DECL row.
    var own = _St9Rows(18)
    own.add(_T_REF, ops([2, 0]))
    own.add(_T_SPINE, ops([18, 0]))
    var forged_enc = _st9_encode_after(own, Span(prior), 4, 0, budget)
    var forged = prior.copy()
    forged.append(_T_DECL)
    var declared = decode_error(forged_enc.directory, forged_enc.blocks, forged, 4, 0)
    assert_true(declared.startswith("FORMAT") and declared.find("DECL, PART or REF") >= 0,
                String("a reference to an earlier DECL row: ", declared))
    print("st9 codec: a sub-partition references the earlier rows by number; refused:", outside, "|", kind, "|", refused,
          "|", declared)


def test_worker_outcome_accounting() raises:
    var budget = Budget(10)
    var success = _SpentResult[Int](Ok(7), 3)
    assert_equal(success^.take(budget), 7)
    assert_equal(budget.remaining, UInt64(7))
    # Work performed by the caller while the worker ran must not be replenished at join.
    budget.charge(2)
    var failed = _SpentResult[Int](Err(StoreError(StoreErrorKind.FORMAT, "bad block", 19)), 3)
    var refused = False
    try:
        _ = failed^.take(budget)
    except error:
        assert_equal(error.kind, StoreErrorKind.FORMAT)
        assert_equal(error.offset.value(), 19)
        refused = True
    assert_true(refused)
    assert_equal(budget.remaining, UInt64(2), "charge failed work before raising its typed error")
    var excess = _SpentResult[Int](Err(StoreError(StoreErrorKind.FORMAT, "bad block")), 3)
    refused = False
    try:
        _ = excess^.take(budget)
    except error:
        assert_equal(error.kind, StoreErrorKind.LIMIT, "joining over budget takes precedence over the worker error")
        refused = True
    assert_true(refused)
    assert_equal(budget.remaining, UInt64(2), "an unaffordable join never wraps the allowance")
    var serial = _BudgetResult[Int](Err(StoreError(StoreErrorKind.IO, "read failed")), 1)
    refused = False
    try:
        _ = serial^.take(budget)
    except error:
        assert_equal(error.kind, StoreErrorKind.IO)
        refused = True
    assert_true(refused)
    assert_equal(budget.remaining, UInt64(1), "sequential IO returns its remaining balance on failure")


def run() raises:
    """Run the test's checks."""
    test_example()
    test_merkle()
    test_round_trip()
    test_parallel_blocks()
    test_worker_outcome_accounting()
    test_refusals()
    test_fixtures()
    test_chained()


def main() raises:
    run()
