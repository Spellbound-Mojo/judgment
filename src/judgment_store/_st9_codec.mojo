"""The ST9 proof-DAG payload: blocks, streams, directory, Merkle root and export table (ST9.3 to ST9.6).

`_st9_encode` turns plain rows (`_St9Rows`) into section 8's blocks and
section 5's directory. `_st9_read_directory` and `_st9_decode_block` read
them back, each block on its own, with every refusal of ST9.4 and ST9.5.
`_st9_encode_exports` and `_st9_decode_exports` are section 10's content
before the container compresses it.

Allocation is per block, not per row: the sixteen streams and the
decoder's concatenated raw buffer keep their capacity from block to block,
and the row table grows by doubling.
"""
from .errors import _charge

from std.collections import Array as InlineArray
from std.memory import ArcPointer, Pointer
from fp.callables import OnceThunk
from fp.data import Ok, Err
from fp.effects import ThreadTransferable
from ._codec_workers import _CodecPool, _CODEC_WINDOW_BYTES
from ._effects import _SpentResult
from termbank import Budget, Sha256
from .errors import StoreError, StoreErrorKind
from ._deflate import _deflate
from ._inflate import _inflate
from ._manifest import _check_utf8
from ._order import _bytes_less
from .codec import _Varint, _decode_varint, _put_varint
from ._st9_rows import (
    _St9Rows, _St9Visitor, _walk_row, _tag_is, _known_tag, _NONE, _STREAMS, _S_TAG, _S_COUNT, _S_BYTES,
    _S_SETITEM, _S_AUX, _P_DECL, _P_REF, _T_PROOF, _T_DECL, _T_REF, _T_PART, _U32,
)


comptime _BLOCK_BYTES = 1_048_576
"""A block ends after the first row at which its raw streams reach this total."""
comptime _LEVEL = 6
comptime _MAX_RATIO = 1032
"""DEFLATE writes at least 2 bits per 258 bytes, so no stream inflates beyond 1032 bytes per byte."""

comptime _Digest = InlineArray[UInt8, 32]


@always_inline
def _chained(tag: UInt8) -> Bool:
    """Whether a row of an earlier sub-partition may be referenced by number (ST9.1): every kind but a partition's
    own `DECL`, `PART` and `REF` rows; a declaration of an earlier sub-partition is imported through a `REF` row."""
    return tag != _T_DECL and tag != _T_REF and tag != _T_PART


@always_inline
def _zigzag(x: Int64) -> UInt64:
    """ST8.2's zigzag map on a signed 64-bit value."""
    return ((x << 1) ^ (x >> 63)).cast[DType.uint64]()


@always_inline
def _unzigzag(v: UInt64) -> Int64:
    return ((v >> 1) ^ (UInt64(0) - (v & 1))).cast[DType.int64]()


def _block_digest(block: Span[mut=False, UInt8, _]) -> _Digest:
    """SHA-256(0x00 ‖ block): a Merkle leaf."""
    var h = Sha256()
    var prefix = InlineArray[UInt8, 1](fill=0)
    h.update(prefix)
    h.update(block)
    return h^.finish()


def _merkle_root(digests: List[_Digest]) -> _Digest:
    """RFC 6962's Merkle tree hash of the leaf digests, bottom-up without recursion.

    Pairing neighbours level by level and carrying an odd last node up
    unchanged builds the same left-balanced tree as RFC 6962's split at the
    largest power of two below the count.
    """
    if len(digests) == 0:
        return Sha256().finish()
    var level = digests.copy()
    var prefix = InlineArray[UInt8, 1](fill=1)
    while len(level) > 1:
        var n = len(level)
        var w = 0
        var i = 0
        while i + 1 < n:
            var h = Sha256()
            h.update(prefix)
            h.update(level[i])
            h.update(level[i + 1])
            level[w] = h^.finish()
            w += 1
            i += 2
        if i < n:
            level[w] = level[i].copy()
            w += 1
        while len(level) > w:
            _ = level.pop()
    return level[0].copy()


# ---------------------------------------------------------------------------
# Writing (ST9.9, step 3).


struct _St9Encoded(Movable):
    """A partition's DAG sections: section 5's directory and section 8's blocks."""

    var directory: List[UInt8]
    var blocks: List[UInt8]
    var root: _Digest
    var rows: Int
    var digests: List[_Digest]
    var block_rows: List[Int]
    var block_lengths: List[Int]

    def __init__(out self):
        self.directory = List[UInt8]()
        self.blocks = List[UInt8]()
        self.root = _Digest(fill=0)
        self.rows = 0
        self.digests = List[_Digest]()
        self.block_rows = List[Int]()
        self.block_lengths = List[Int]()


struct _Writer[o: Origin[mut=False], q: Origin[mut=False]](_St9Visitor):
    """The writing visitor: reads a row's operands and writes its fields to the open block's streams."""

    var rows: Pointer[_St9Rows, Self.o]
    var prior: Span[UInt8, Self.q]
    """The tags of the earlier sub-partitions' rows, `0` to `rows.base - 1`."""
    var streams: List[List[UInt8]]
    var prev: InlineArray[Int, _STREAMS]
    var positions: InlineArray[Int, 2]
    var s: Int
    var at: Int
    var end: Int
    var imports: Int
    var declarations: Int

    def __init__(out self, rows: Pointer[_St9Rows, Self.o], prior: Span[UInt8, Self.q], imports: Int, declarations: Int):
        self.rows = rows
        self.prior = prior
        self.streams = List[List[UInt8]](capacity=_STREAMS)
        for _ in range(_STREAMS):
            self.streams.append(List[UInt8]())
        self.prev = InlineArray[Int, _STREAMS](fill=0)
        self.positions = InlineArray[Int, 2](fill=-1)
        self.s = 0
        self.at = 0
        self.end = 0
        self.imports = imports
        self.declarations = declarations

    def reset(mut self):
        """Start a block: empty streams, fresh delta state."""
        for i in range(_STREAMS):
            self.streams[i].clear()
        self.prev = InlineArray[Int, _STREAMS](fill=0)
        self.positions = InlineArray[Int, 2](fill=-1)

    def raw_total(self) -> Int:
        var n = 0
        for i in range(_STREAMS):
            n += len(self.streams[i])
        return n

    def fail(self, message: String) -> StoreError:
        return StoreError(StoreErrorKind.LIBRARY, String("ST9 row ", self.s, ": ", message))

    @always_inline
    def next(mut self) raises StoreError -> UInt64:
        if self.at >= self.end:
            raise self.fail("too few operands")
        var v = self.rows[].ops[self.at]
        self.at += 1
        return v

    @always_inline
    def checked(self, r: UInt64, kind: Int) raises StoreError -> Int:
        if r >= UInt64(self.s):
            raise self.fail(String("operand ", r, " is not an earlier row"))
        if Int(r) < self.rows[].base:
            # An earlier sub-partition's row (ST9.1).
            if not _chained(self.prior[Int(r)]) or not _tag_is(self.prior[Int(r)], kind):
                raise self.fail(String("operand ", r, " is not an earlier sub-partition's row of the field's kind"))
            return Int(r)
        if not _tag_is(self.rows[].tag(Int(r)), kind):
            raise self.fail(String("operand ", r, " is not an earlier row of the field's kind"))
        return Int(r)

    @always_inline
    def put(mut self, stream: Int, value: UInt64):
        _put_varint(self.streams[stream], value)

    def write_row(mut self, s: Int) raises StoreError:
        self.s = s
        self.at = self.rows[].op_start(s)
        self.end = self.at + self.rows[].op_count(s)
        var tag = self.rows[].tag(s)
        if not _known_tag(tag):
            raise self.fail(String("unknown tag ", tag))
        self.streams[_S_TAG].append(tag)
        _walk_row(self, tag)
        if self.at != self.end:
            raise self.fail("too many operands")

    def back(mut self, stream: Int, kind: Int) raises StoreError:
        var r = self.checked(self.next(), kind)
        self.put(stream, UInt64(self.s - r - 1))

    def opt_back(mut self, stream: Int, kind: Int) raises StoreError:
        var v = self.next()
        if v == _NONE:
            self.put(stream, 0)
        else:
            self.put(stream, UInt64(self.s - self.checked(v, kind)))

    def delta(mut self, stream: Int, kind: Int) raises StoreError:
        var r = self.checked(self.next(), kind)
        self.put(stream, _zigzag(Int64(r - self.prev[stream])))
        self.prev[stream] = r

    def value(mut self, stream: Int, low: UInt64, limit: UInt64) raises StoreError -> Int:
        var v = self.next()
        if v < low or v > limit:
            raise self.fail(String("value ", v, " is outside ", low, " to ", limit))
        self.put(stream, v)
        return Int(v)

    def adjacent(mut self, stream: Int, kind: Int) raises StoreError:
        var r = self.checked(self.next(), kind)
        if r != self.s - 1:
            raise self.fail("a fix frame must follow its LOCAL row")
        self.put(stream, 0)

    def count(mut self, target: Int, minimum: Int) raises StoreError -> Int:
        var v = self.next()
        if v < UInt64(minimum) or v > _U32:
            raise self.fail(String("count ", v, " is out of range"))
        self.put(_S_COUNT, v)
        return Int(v)

    def set(mut self, n: Int, kind: Int) raises StoreError:
        var last = -1
        for i in range(n):
            var r = self.checked(self.next(), kind)
            if i == 0:
                self.put(_S_SETITEM, UInt64(self.s - r - 1))
            else:
                if r <= last:
                    raise self.fail("set items are not strictly increasing")
                self.put(_S_SETITEM, UInt64(r - last - 1))
            last = r

    def position(mut self, which: Int) raises StoreError:
        var p = self.next()
        var bound = self.declarations if which == _P_DECL else self.imports
        if p >= UInt64(bound):
            raise self.fail(String("position ", p, " is out of range"))
        self.put(_S_AUX, _zigzag(Int64(Int(p) - self.positions[which] - 1)))
        self.positions[which] = Int(p)

    def raw_bytes(mut self, n: Int) raises StoreError:
        if n != self.rows[].byte_count(self.s):
            raise self.fail("pool length differs from its bytes")
        var start = self.rows[].byte_start(self.s)
        self.streams[_S_BYTES].extend(self.rows[].bytes[start:start + n])


@fieldwise_init
struct _EncodedBlock(Movable):
    var bytes: List[UInt8]
    var digest: _Digest
    var rows: Int


def _encode_streams(streams: List[List[UInt8]], rows: Int, mut budget: Budget) raises StoreError -> _EncodedBlock:
    var block = List[UInt8]()
    _put_varint(block, UInt64(rows))
    var compressed = List[List[UInt8]](capacity=_STREAMS)
    for stream in streams:
        compressed.append(List[UInt8]() if len(stream) == 0 else _deflate(stream, _LEVEL, budget))
        _put_varint(block, UInt64(len(stream)))
        _put_varint(block, UInt64(len(compressed[len(compressed) - 1])))
    for stream in compressed:
        block.extend(stream[:])
    _charge(budget, len(block))
    var digest = _block_digest(block)
    return _EncodedBlock(block^, digest^, rows)


@fieldwise_init
struct _EncodeBlockJob(OnceThunk, Movable, ThreadTransferable):
    var streams: List[List[UInt8]]
    var rows: Int
    var steps: UInt64
    comptime Out = _SpentResult[_EncodedBlock]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var budget = Budget(self.steps)
        try:
            var block = _encode_streams(self.streams, self.rows, budget)
            return Self.Out(Ok(block^), self.steps - budget.remaining)
        except e:
            return Self.Out(Err(e^), self.steps - budget.remaining)


def _finish_encoded(mut pool: _CodecPool, mut jobs: List[_EncodeBlockJob], mut out: _St9Encoded,
                    mut budget: Budget) raises StoreError:
    var batch = List[_EncodeBlockJob]()
    swap(batch, jobs)
    var results = pool.run[_EncodeBlockJob, _EncodedBlock](batch^)
    results.reverse()
    while len(results):
        var block = results.pop().take(budget)
        out.block_rows.append(block.rows)
        out.block_lengths.append(len(block.bytes))
        out.digests.append(block.digest.copy())
        out.blocks.extend(block.bytes[:])


def _st9_encode(rows: _St9Rows, imports: Int, declarations: Int, mut budget: Budget,
                block_bytes: Int = _BLOCK_BYTES, workers: Int = 0) raises StoreError -> _St9Encoded:
    """`_st9_encode_after` for a first partition: rows numbered from 0, with no earlier sub-partition."""
    var none = List[UInt8]()
    return _st9_encode_after(rows, Span(none), imports, declarations, budget, block_bytes, workers)


def _st9_encode_after(rows: _St9Rows, prior: Span[mut=False, UInt8, _], imports: Int, declarations: Int,
                      mut budget: Budget, block_bytes: Int = _BLOCK_BYTES, workers: Int = 0) raises StoreError -> _St9Encoded:
    """Encode a partition's rows as section 8's blocks and section 5's directory (ST9.3 to ST9.5).

    Args:
        rows: Every published row, numbered from `rows.base` in library order: 0, or for sub-partition k the
            rows sub-partitions 0 to k − 1 stored (ST9.1).
        prior: The tags of rows `0` to `rows.base - 1`, the earlier sub-partitions'.
        imports: Section 1's length: `REF` positions are below it.
        declarations: Section 2's length: `DECL` positions are below it.
        budget: Charged for every row, every byte written and compression.
        block_bytes: The block threshold; ST9.4 fixes 1 MiB. Tests lower it to make several blocks.
        workers: Compression workers; zero selects the available logical cores, up to 64.

    Returns:
        The two sections, the Merkle root and the block digests.

    Raises:
        StoreError: `LIBRARY` for a row that does not follow ST9.3's grammar
            (an unknown tag, a reference that is not an earlier row of its
            field's kind, unsorted set items, a value out of range), `LIMIT`
            for exhausted budget.
    """
    if len(prior) != rows.base:
        raise StoreError(StoreErrorKind.LIBRARY, "an ST9 partition's rows are numbered from the rows before it")
    var out = _St9Encoded()
    var w = _Writer(Pointer(to=rows), prior, imports, declarations)
    var n = rows.count()
    var first = rows.base
    var pool = _CodecPool(workers)
    var jobs = List[_EncodeBlockJob]()
    var pending_bytes = 0
    var failure: Optional[StoreError] = None
    for s in range(rows.base, rows.end()):
        try:
            _charge(budget, 1 + rows.op_count(s) + rows.byte_count(s))
            w.write_row(s)
        except e:
            failure = Optional(e^)
            break
        if w.raw_total() >= block_bytes or s == rows.end() - 1:
            pending_bytes += w.raw_total()
            var streams = List[List[UInt8]]()
            swap(streams, w.streams)
            for _ in range(_STREAMS):
                w.streams.append(List[UInt8]())
            w.reset()
            jobs.append(_EncodeBlockJob(streams^, s + 1 - first, budget.remaining))
            first = s + 1
            if len(jobs) >= pool.width or pending_bytes >= _CODEC_WINDOW_BYTES:
                _finish_encoded(pool, jobs, out, budget)
                pending_bytes = 0
    _finish_encoded(pool, jobs, out, budget)
    if failure:
        raise failure.take()
    out.rows = n
    out.root = _merkle_root(out.digests)
    _put_varint(out.directory, UInt64(n))
    _put_varint(out.directory, UInt64(len(out.digests)))
    for i in range(len(out.digests)):
        _put_varint(out.directory, UInt64(out.block_rows[i]))
        _put_varint(out.directory, UInt64(out.block_lengths[i]))
        out.directory.extend(Span(out.digests[i]))
    out.directory.extend(Span(out.root))
    return out^


# ---------------------------------------------------------------------------
# Reading (ST9.8, steps 3 and 5).


struct _ByteCursor[o: Origin[mut=False]](Movable):
    var data: Span[UInt8, Self.o]
    var at: Int
    var base: Int

    def __init__(out self, data: Span[UInt8, Self.o], base: Int = 0):
        self.data = data
        self.at = 0
        self.base = base

    def fail(self, message: String, at: Int) -> StoreError:
        return StoreError(StoreErrorKind.FORMAT, message, self.base + at)

    def varint(mut self, what: StaticString) raises StoreError -> UInt64:
        var start = self.at
        var v = _decode_varint[64](self.data, start, len(self.data))
        if v.status == _Varint.TRUNCATED:
            raise self.fail(String("truncated varint: ", what), start)
        if v.status == _Varint.WIDE:
            raise self.fail(String("varint exceeds 64 bits: ", what), start)
        if v.status == _Varint.NON_MINIMAL:
            raise self.fail(String("non-minimal varint: ", what), start)
        self.at = v.end
        return v.value

    def bounded(mut self, bound: Int, what: StaticString) raises StoreError -> Int:
        var start = self.at
        var v = self.varint(what)
        if v > UInt64(bound):
            raise self.fail(String(what, " is out of range"), start)
        return Int(v)

    def digest(mut self, what: StaticString) raises StoreError -> _Digest:
        if len(self.data) - self.at < 32:
            raise self.fail(String("truncated digest: ", what), self.at)
        var d = _Digest(fill=0)
        for i in range(32):
            d[i] = self.data[self.at + i]
        self.at += 32
        return d^


@fieldwise_init
struct _St9Block(Copyable, Movable):
    """One directory entry, with the block's first row and its offset in section 8."""

    var first: Int
    var rows: Int
    var offset: Int
    var length: Int
    var digest: _Digest


struct _St9Directory(Movable):
    """Section 5, checked: the partition's row count, its blocks and its Merkle root."""

    var rows: Int
    var blocks: List[_St9Block]
    var root: _Digest

    def __init__(out self):
        self.rows = 0
        self.blocks = List[_St9Block]()
        self.root = _Digest(fill=0)


def _digests_equal(a: _Digest, b: _Digest) -> Bool:
    for i in range(32):
        if a[i] != b[i]:
            return False
    return True


def _st9_read_directory(section: Span[mut=False, UInt8, _], blocks_length: Int, manifest_root: Optional[_Digest],
                        mut budget: Budget, base: Int = 0) raises StoreError -> _St9Directory:
    """Read section 5 against section 8's length and the manifest's root (ST9.5, ST9.8 step 3).

    The blocks' first rows count from `base`, the rows the earlier sub-partitions of the chain stored (ST9.1).

    Raises:
        StoreError: `FORMAT` for a malformed directory, rows or lengths that
            do not sum, or trailing bytes; `DIGEST` when the recomputed
            Merkle root differs from the directory's or the manifest's;
            `LIMIT` for exhausted budget.
    """
    _charge(budget, len(section))
    var c = _ByteCursor(section)
    var d = _St9Directory()
    var n = c.bounded(Int.MAX, "row count")
    # An entry takes at least 34 bytes, and the root 32 more.
    var b = c.bounded(max(0, (len(section) - c.at - 32) // 34), "block count")
    if (b == 0) != (n == 0):
        raise c.fail("block count is 0 exactly when the row count is", 0)
    var digests = List[_Digest](capacity=b)
    var rows = 0
    var offset = 0
    if n > Int(UInt32.MAX) - base:
        raise c.fail("row count takes the chain past 2³² rows", 0)
    for _ in range(b):
        var at = c.at
        # A row takes at least one raw TAG byte, so a block cannot hold more rows than its bytes inflate to.
        var r = c.bounded(Int(UInt32.MAX) * _MAX_RATIO, "block rows")
        var length = c.bounded(blocks_length - offset, "block length")
        if r == 0 or r > _MAX_RATIO * length:
            raise c.fail("block row count is out of range", at)
        var digest = c.digest("block digest")
        d.blocks.append(_St9Block(base + rows, r, offset, length, digest.copy()))
        digests.append(digest^)
        rows += r
        offset += length
    d.root = c.digest("Merkle root")
    if c.at != len(section):
        raise c.fail("trailing bytes after the directory", c.at)
    if rows != n:
        raise c.fail("block rows do not sum to the row count", 0)
    if offset != blocks_length:
        raise c.fail("block lengths do not sum to section 8's length", 0)
    d.rows = n
    var root = _merkle_root(digests)
    if not _digests_equal(root, d.root):
        raise StoreError(StoreErrorKind.DIGEST, "Merkle root differs from the block digests", len(section) - 32)
    if manifest_root and not _digests_equal(root, manifest_root.value()):
        raise StoreError(StoreErrorKind.DIGEST, "Merkle root differs from the manifest's", len(section) - 32)
    return d^


struct _Reader[o: Origin[mut=False]](_St9Visitor):
    """The reading visitor: one block's inflated streams, decoded into rows with absolute numbers."""

    var prior: Span[UInt8, Self.o]
    """The tags of rows below `out.base`, for kind checks of references into earlier blocks and earlier sub-partitions."""
    var first: Int
    """The partition's first row: rows below it are the earlier sub-partitions'."""
    var out: _St9Rows
    var raw: List[UInt8]
    var begin: InlineArray[Int, _STREAMS]
    var at: InlineArray[Int, _STREAMS]
    var end: InlineArray[Int, _STREAMS]
    var offset: InlineArray[Int, _STREAMS]
    var prev: InlineArray[Int, _STREAMS]
    var positions: InlineArray[Int, 2]
    var s: Int
    var imports: Int
    var declarations: Int

    def __init__(out self, prior: Span[UInt8, Self.o], var out: _St9Rows, imports: Int, declarations: Int, first: Int = 0):
        self.prior = prior
        self.first = first
        self.out = out^
        self.raw = List[UInt8]()
        self.begin = InlineArray[Int, _STREAMS](fill=0)
        self.at = InlineArray[Int, _STREAMS](fill=0)
        self.end = InlineArray[Int, _STREAMS](fill=0)
        self.offset = InlineArray[Int, _STREAMS](fill=0)
        self.prev = InlineArray[Int, _STREAMS](fill=0)
        self.positions = InlineArray[Int, 2](fill=-1)
        self.s = 0
        self.imports = imports
        self.declarations = declarations

    def take(mut self) -> _St9Rows:
        var rows = _St9Rows()
        swap(rows, self.out)
        return rows^

    def fail(self, stream: Int, message: String) -> StoreError:
        return StoreError(StoreErrorKind.FORMAT, String("ST9 row ", self.s, ", stream ", stream + 1, " byte ",
            self.at[stream] - self.begin[stream], ": ", message), self.offset[stream])

    @always_inline
    def remaining(self, stream: Int) -> Int:
        return self.end[stream] - self.at[stream]

    def consumed(self) -> Int:
        var n = 0
        for i in range(_STREAMS):
            n += self.at[i] - self.begin[i]
        return n

    def byte(mut self, stream: Int) raises StoreError -> UInt8:
        if self.at[stream] >= self.end[stream]:
            raise self.fail(stream, "truncated stream")
        var b = self.raw[self.at[stream]]
        self.at[stream] += 1
        return b

    def varint(mut self, stream: Int) raises StoreError -> UInt64:
        # A refusal names the varint's first byte.
        var v = _decode_varint[64](Span(self.raw), self.at[stream], self.end[stream])
        if v.status == _Varint.TRUNCATED:
            raise self.fail(stream, "truncated varint")
        if v.status == _Varint.WIDE:
            raise self.fail(stream, "varint exceeds 64 bits")
        if v.status == _Varint.NON_MINIMAL:
            raise self.fail(stream, "non-minimal varint")
        self.at[stream] = v.end
        return v.value

    @always_inline
    def tag_of(self, r: Int) -> UInt8:
        if r >= self.out.base:
            return self.out.tag(r)
        return self.prior[r]

    def refer(mut self, stream: Int, r: Int, kind: Int) raises StoreError:
        if r < self.out.base and r >= len(self.prior):
            raise self.fail(stream, String("reference to row ", r, ", outside the rows loaded before it"))
        if r < self.first and not _chained(self.prior[r]):
            raise self.fail(stream, String("reference to row ", r, ", an earlier sub-partition's DECL, PART or REF row"))
        if not _tag_is(self.tag_of(r), kind):
            raise self.fail(stream, String("reference to row ", r, " of the wrong kind"))
        self.out.push(UInt64(r))

    def back(mut self, stream: Int, kind: Int) raises StoreError:
        var v = self.varint(stream)
        if v >= UInt64(self.s):
            raise self.fail(stream, "back-distance reaches before row 0, outside the rows loaded before it")
        self.refer(stream, self.s - 1 - Int(v), kind)

    def opt_back(mut self, stream: Int, kind: Int) raises StoreError:
        var v = self.varint(stream)
        if v == 0:
            self.out.push(_NONE)
            return
        if v > UInt64(self.s):
            raise self.fail(stream, "back-distance reaches before row 0, outside the rows loaded before it")
        self.refer(stream, self.s - Int(v), kind)

    def delta(mut self, stream: Int, kind: Int) raises StoreError:
        var d = Int(_unzigzag(self.varint(stream)))
        var p = self.prev[stream]
        if d >= 0 and d >= self.s - p:
            raise self.fail(stream, "reference delta names no earlier row: a forward reference, or one outside the rows loaded before it")
        if d < 0 and d < -p:
            raise self.fail(stream, "reference delta reaches before row 0, outside the rows loaded before it")
        self.prev[stream] = p + d
        self.refer(stream, p + d, kind)

    def value(mut self, stream: Int, low: UInt64, limit: UInt64) raises StoreError -> Int:
        var v = self.varint(stream)
        if v < low or v > limit:
            raise self.fail(stream, "value is out of range")
        self.out.push(v)
        return Int(v)

    def adjacent(mut self, stream: Int, kind: Int) raises StoreError:
        var v = self.varint(stream)
        if v != 0 or self.s == 0:
            raise self.fail(stream, "a fix frame must follow its LOCAL row")
        self.refer(stream, self.s - 1, kind)

    def count(mut self, target: Int, minimum: Int) raises StoreError -> Int:
        var v = self.varint(_S_COUNT)
        if v < UInt64(minimum):
            raise self.fail(_S_COUNT, "count is below its minimum")
        # Every counted item takes at least one byte of its stream (SG4).
        if v > UInt64(self.remaining(target)):
            raise self.fail(_S_COUNT, "count exceeds the bytes that remain in its stream")
        self.out.push(v)
        return Int(v)

    def set(mut self, n: Int, kind: Int) raises StoreError:
        var last = -1
        for i in range(n):
            var v = self.varint(_S_SETITEM)
            var r: Int
            if i == 0:
                if v >= UInt64(self.s):
                    raise self.fail(_S_SETITEM, "back-distance reaches before row 0, outside the rows loaded before it")
                r = self.s - 1 - Int(v)
            else:
                if v >= UInt64(self.s - last - 1):
                    raise self.fail(_S_SETITEM, "set item is not an earlier row")
                r = last + 1 + Int(v)
            self.refer(_S_SETITEM, r, kind)
            last = r

    def position(mut self, which: Int) raises StoreError:
        var d = Int(_unzigzag(self.varint(_S_AUX)))
        var p = self.positions[which] + 1
        var bound = self.declarations if which == _P_DECL else self.imports
        if (d >= 0 and d >= bound - p) or (d < 0 and d < -p):
            raise self.fail(_S_AUX, "position is out of range")
        self.positions[which] = p + d
        self.out.push(UInt64(p + d))

    def raw_bytes(mut self, n: Int) raises StoreError:
        # `count` checked that `n` bytes remain.
        var start = self.at[_S_BYTES]
        for i in range(n):
            self.out.push_byte(self.raw[start + i])
        self.at[_S_BYTES] = start + n


def _inflate_stream(data: Span[mut=False, UInt8, _], raw: Int, offset: Int, mut out: List[UInt8], mut budget: Budget) raises StoreError:
    var bytes: List[UInt8]
    try:
        bytes = _inflate(data, raw, budget)
    except error:
        var kind = error.kind
        # More output than the raw length is malformed input, not a resource limit.
        if kind == StoreErrorKind.LIMIT and error.message.startswith("deflate: output exceeds the limit"):
            kind = StoreErrorKind.FORMAT
        var at = offset
        if error.offset:
            at += error.offset.value()
        raise StoreError(kind, error.message, at)
    if len(bytes) != raw:
        raise StoreError(StoreErrorKind.FORMAT, "stream inflates to fewer bytes than its raw length", offset)
    out.extend(bytes[:])


@fieldwise_init
struct _PreparedBlock(Movable):
    var block: _St9Block
    var data: List[UInt8]
    var tags: List[UInt8]
    var raw: InlineArray[Int, _STREAMS]
    var stored: InlineArray[Int, _STREAMS]
    var header: Int
    var total: Int


def _prepare_block(var data: List[UInt8], block: _St9Block, mut budget: Budget, block_bytes: Int) raises StoreError -> _PreparedBlock:
    _charge(budget, block.length + block.rows, block.offset)
    if not _digests_equal(_block_digest(data), block.digest):
        raise StoreError(StoreErrorKind.DIGEST, "block differs from its digest", block.offset)
    var c = _ByteCursor(data, block.offset)
    var r = c.bounded(Int.MAX, "block row count")
    if r != block.rows:
        raise c.fail("block row count differs from the directory's", 0)
    var raw = InlineArray[Int, _STREAMS](fill=0)
    var stored = InlineArray[Int, _STREAMS](fill=0)
    var total = 0
    for i in range(_STREAMS):
        var at = c.at
        raw[i] = c.bounded(_MAX_RATIO * block.length, "stream raw length")
        stored[i] = c.bounded(block.length, "stream compressed length")
        if (raw[i] == 0) != (stored[i] == 0):
            raise c.fail("an empty stream has both lengths 0", at)
        if raw[i] > _MAX_RATIO * stored[i]:
            raise c.fail("stream raw length exceeds what its compressed length can hold", at)
        total += raw[i]
    if raw[_S_TAG] != r:
        raise c.fail("TAG stream's raw length differs from the row count", 0)
    var count = 0
    for i in range(_STREAMS):
        count += stored[i]
    if count != len(data) - c.at:
        raise c.fail("stream lengths do not fill the block", c.at)
    _charge(budget, total, block.offset)
    if r > block_bytes:
        raise StoreError(StoreErrorKind.FORMAT, "block row count exceeds its raw-byte threshold", block.offset)
    var tags = List[UInt8]()
    _inflate_stream(data[c.at:c.at + stored[_S_TAG]], raw[_S_TAG], block.offset + c.at, tags, budget)
    return _PreparedBlock(block.copy(), data^, tags^, raw^, stored^, c.at, total)


def _decode_prepared(var prepared: _PreparedBlock, last: Bool, prior: Span[mut=False, UInt8, _],
                     imports: Int, declarations: Int, mut out: _St9Rows, mut budget: Budget,
                     block_bytes: Int, first: Int) raises StoreError:
    var block = prepared.block.copy()
    if out.end() != block.first:
        raise StoreError(StoreErrorKind.LIBRARY, "the row table does not end at the block's first row")
    var base = out.count()
    var reader = _Reader(prior, out^, imports, declarations, first)
    swap(reader.raw, prepared.tags)
    reader.raw.reserve(prepared.total)
    reader.end[_S_TAG] = len(reader.raw)
    reader.offset[_S_TAG] = block.offset + prepared.header
    var at = prepared.header + prepared.stored[_S_TAG]
    try:
        for i in range(1, _STREAMS):
            reader.begin[i] = len(reader.raw)
            reader.at[i] = len(reader.raw)
            reader.offset[i] = block.offset + at
            if prepared.raw[i] > 0:
                _inflate_stream(prepared.data[at:at + prepared.stored[i]], prepared.raw[i],
                                block.offset + at, reader.raw, budget)
            reader.end[i] = len(reader.raw)
            at += prepared.stored[i]
        for i in range(block.rows):
            reader.s = block.first + i
            var tag = reader.byte(_S_TAG)
            if not _known_tag(tag):
                reader.at[_S_TAG] -= 1
                raise reader.fail(_S_TAG, String("unknown tag ", tag))
            _walk_row(reader, tag)
            reader.out.close(tag)
            if i + 1 < block.rows and reader.consumed() >= block_bytes:
                raise reader.fail(_S_TAG, "the block should have ended after this row")
        for i in range(_STREAMS):
            if reader.remaining(i) != 0:
                raise reader.fail(i, "bytes left unread in the stream")
        if not last and prepared.total < block_bytes:
            raise StoreError(StoreErrorKind.FORMAT, "a block other than the last is shorter than the block size", block.offset)
    except error:
        out = reader.take()
        out.truncate(base)
        raise error^
    out = reader.take()


def _st9_decode_block(section: Span[mut=False, UInt8, _], block: _St9Block, last: Bool, prior: Span[mut=False, UInt8, _],
                      imports: Int, declarations: Int, mut out: _St9Rows, mut budget: Budget,
                      block_bytes: Int = _BLOCK_BYTES, first: Int = 0) raises StoreError:
    """Validate and decode one block, preserving `out` on failure."""
    if out.end() != block.first:
        raise StoreError(StoreErrorKind.LIBRARY, "the row table does not end at the block's first row")
    var prepared = _prepare_block(List(section[block.offset:block.offset + block.length]), block, budget, block_bytes)
    _decode_prepared(prepared^, last, prior, imports, declarations, out, budget, block_bytes, first)


@fieldwise_init
struct _PrepareBlockJob(OnceThunk, Movable, ThreadTransferable):
    var data: List[UInt8]
    var block: _St9Block
    var steps: UInt64
    var block_bytes: Int
    comptime Out = _SpentResult[_PreparedBlock]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var budget = Budget(self.steps)
        try:
            var prepared = _prepare_block(self.data^, self.block, budget, self.block_bytes)
            return Self.Out(Ok(prepared^), self.steps - budget.remaining)
        except e:
            return Self.Out(Err(e^), self.steps - budget.remaining)


@fieldwise_init
struct _DecodePrefix(Movable):
    var tags: List[UInt8]


@fieldwise_init
struct _DecodeBlockJob(OnceThunk, Movable, ThreadTransferable):
    # The owner only changes tags between joined batches. Each job reads its
    # immutable prefix; it never keeps a pointer into another job's output.
    var prefix: ArcPointer[_DecodePrefix]
    var prepared: _PreparedBlock
    var last: Bool
    var first: Int
    var imports: Int
    var declarations: Int
    var block_bytes: Int
    var steps: UInt64
    comptime Out = _SpentResult[_St9Rows]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var budget = Budget(self.steps)
        var rows = _St9Rows(self.prepared.block.first)
        try:
            _decode_prepared(self.prepared^, self.last, Span(self.prefix[].tags)[:rows.base],
                self.imports, self.declarations, rows, budget, self.block_bytes, self.first)
            return Self.Out(Ok(rows^), self.steps - budget.remaining)
        except e:
            return Self.Out(Err(e^), self.steps - budget.remaining)


def _append_decoded(mut out: _St9Rows, rows: _St9Rows) raises StoreError:
    if out.end() != rows.base:
        raise StoreError(StoreErrorKind.FORMAT, "decoded blocks are not contiguous")
    var ops = len(out.ops)
    var bytes = len(out.bytes)
    out.tags.extend(rows.tags[:])
    out.ops.extend(rows.ops[:])
    out.bytes.extend(rows.bytes[:])
    for i in range(1, len(rows.starts)):
        out.starts.append(ops + rows.starts[i])
        out.byte_starts.append(bytes + rows.byte_starts[i])


def _finish_decoded(mut pool: _CodecPool, mut jobs: List[_DecodeBlockJob], mut out: _St9Rows,
                    mut budget: Budget) raises StoreError:
    var batch = List[_DecodeBlockJob]()
    swap(batch, jobs)
    var results = pool.run[_DecodeBlockJob, _St9Rows](batch^)
    results.reverse()
    while len(results):
        var rows = results.pop().take(budget)
        _append_decoded(out, rows)


def _st9_decode_partition(directory: Span[mut=False, UInt8, _], blocks: Span[mut=False, UInt8, _],
                          manifest_root: Optional[_Digest], mut prior: List[UInt8], imports: Int, declarations: Int,
                          mut budget: Budget, block_bytes: Int = _BLOCK_BYTES, workers: Int = 0) raises StoreError -> _St9Rows:
    """Decode independent blocks through fp workers, temporarily owning the tag prefix.

    Jobs retain compressed bytes and at most one bounded window of decoded
    blocks. The prefix is restored on success and failure, without copying
    the earlier library's tags. Only the caller commits the returned rows.
    """
    var base = len(prior)
    var directory_rows = _st9_read_directory(directory, len(blocks), manifest_root, budget, base)
    var pool = _CodecPool(workers)
    var owned = List[UInt8]()
    swap(owned, prior)
    var prefix = ArcPointer(_DecodePrefix(owned^))
    var out = _St9Rows(base)
    try:
        var start = 0
        while start < len(directory_rows.blocks):
            var preparations = List[_PrepareBlockJob]()
            var compressed = 0
            var tag_bytes = 0
            while start < len(directory_rows.blocks) and len(preparations) < pool.width:
                var block = directory_rows.blocks[start].copy()
                if len(preparations) and (compressed + block.length > _CODEC_WINDOW_BYTES
                                          or tag_bytes + block.rows > _CODEC_WINDOW_BYTES):
                    break
                preparations.append(_PrepareBlockJob(List(blocks[block.offset:block.offset + block.length]),
                                                      block.copy(), budget.remaining, block_bytes))
                tag_bytes += block.rows
                compressed += block.length
                start += 1
            var prepared = pool.run[_PrepareBlockJob, _PreparedBlock](preparations^)
            var jobs = List[_DecodeBlockJob]()
            var raw_bytes = 0
            var failure: Optional[StoreError] = None
            prepared.reverse()
            while len(prepared):
                var part: _PreparedBlock
                try:
                    part = prepared.pop().take(budget)
                except e:
                    failure = Optional(e^)
                    break
                if len(jobs) and raw_bytes + part.total > _CODEC_WINDOW_BYTES:
                    _finish_decoded(pool, jobs, out, budget)
                    raw_bytes = 0
                raw_bytes += part.total
                prefix[].tags.extend(part.tags[:])
                var last = part.block.first + part.block.rows == base + directory_rows.rows
                jobs.append(_DecodeBlockJob(prefix.copy(), part^, last, base, imports, declarations,
                                            block_bytes, budget.remaining))
            _finish_decoded(pool, jobs, out, budget)
            if failure:
                raise failure.take()
    except e:
        prefix[].tags.resize(base, 0)
        swap(prior, prefix[].tags)
        raise e^
    prefix[].tags.resize(base, 0)
    swap(prior, prefix[].tags)
    return out^


def _st9_decode(directory: Span[mut=False, UInt8, _], blocks: Span[mut=False, UInt8, _], manifest_root: Optional[_Digest],
                imports: Int, declarations: Int, mut budget: Budget,
                block_bytes: Int = _BLOCK_BYTES, workers: Int = 0) raises StoreError -> _St9Rows:
    """`_st9_decode_after` for a first partition: rows numbered from 0."""
    var none = List[UInt8]()
    return _st9_decode_partition(directory, blocks, manifest_root, none, imports, declarations, budget, block_bytes, workers)


def _st9_decode_after(directory: Span[mut=False, UInt8, _], blocks: Span[mut=False, UInt8, _],
                      manifest_root: Optional[_Digest], prior: Span[mut=False, UInt8, _], imports: Int, declarations: Int,
                      mut budget: Budget, block_bytes: Int = _BLOCK_BYTES, workers: Int = 0) raises StoreError -> _St9Rows:
    """Decode independent blocks concurrently and assemble their rows in order.

    Its rows are numbered from `len(prior)`: `prior` holds the tags of the
    rows the earlier sub-partitions of its chain stored, which it may
    reference (ST9.1); empty for a first partition.
    """
    var owned = List(prior)
    return _st9_decode_partition(directory, blocks, manifest_root, owned, imports, declarations, budget, block_bytes, workers)


def _st9_block_streams(section: Span[mut=False, UInt8, _], block: _St9Block, mut budget: Budget) raises StoreError -> List[List[UInt8]]:
    """The sixteen raw streams of one block, for inspection and tests; no row is decoded."""
    var data = section[block.offset:block.offset + block.length]
    var c = _ByteCursor(data, block.offset)
    _ = c.varint("block row count")
    var raw = List[Int]()
    var stored = List[Int]()
    for _ in range(_STREAMS):
        raw.append(Int(c.varint("stream raw length")))
        stored.append(Int(c.varint("stream compressed length")))
    var out = List[List[UInt8]]()
    var at = c.at
    for i in range(_STREAMS):
        var bytes = List[UInt8]()
        if raw[i] > 0:
            _inflate_stream(data[at:at + stored[i]], raw[i], block.offset + at, bytes, budget)
        out.append(bytes^)
        at += stored[i]
    return out^


# ---------------------------------------------------------------------------
# The export table (ST9.6).


struct _St9Export(Copyable, Movable):
    """One export-table entry."""

    var name: String
    var statement: _Digest
    var declaration: Int
    """Its section-2 position."""
    var proof: Int
    """The row number of the `PROOF` row that concludes it."""
    var provenance: Bool
    var source_class: String
    var source: String

    def __init__(out self, name: String, statement: _Digest, declaration: Int, proof: Int):
        self.name = name
        self.statement = statement.copy()
        self.declaration = declaration
        self.proof = proof
        self.provenance = False
        self.source_class = String()
        self.source = String()

    def __init__(out self, name: String, statement: _Digest, declaration: Int, proof: Int,
                 source_class: String, source: String):
        self.name = name
        self.statement = statement.copy()
        self.declaration = declaration
        self.proof = proof
        self.provenance = True
        self.source_class = source_class
        self.source = source


def _put_text(mut out: List[UInt8], text: String):
    _put_varint(out, UInt64(text.byte_length()))
    out.extend(text.as_bytes())


def _st9_encode_exports(entries: List[_St9Export], mut budget: Budget) raises StoreError -> List[UInt8]:
    """Section 10's content before compression; entries must be strictly increasing by name."""
    var out = List[UInt8]()
    _put_varint(out, UInt64(len(entries)))
    for i in range(len(entries)):
        ref e = entries[i]
        if i > 0 and not _bytes_less(entries[i - 1].name.as_bytes(), e.name.as_bytes()):
            raise StoreError(StoreErrorKind.LIBRARY, "export entries are not strictly increasing by name")
        _put_text(out, e.name)
        out.extend(Span(e.statement))
        _put_varint(out, UInt64(e.declaration))
        _put_varint(out, UInt64(e.proof))
        if e.provenance:
            out.append(1)
            _put_text(out, e.source_class)
            _put_text(out, e.source)
        else:
            out.append(0)
    _charge(budget, len(out))
    return out^


def _read_text(mut c: _ByteCursor, what: StaticString) raises StoreError -> String:
    var length = c.bounded(len(c.data) - c.at, what)
    var bytes = c.data[c.at:c.at + length]
    _check_utf8(bytes, c.at)
    c.at += length
    return String(unsafe_from_utf8=bytes)


def _st9_decode_exports(content: Span[mut=False, UInt8, _], rows: _St9Rows, declarations: Int,
                        mut budget: Budget) raises StoreError -> List[_St9Export]:
    """`_st9_decode_exports_after` for a first partition."""
    var none = List[UInt8]()
    return _st9_decode_exports_after(content, rows, Span(none), declarations, budget)


def _st9_decode_exports_after(content: Span[mut=False, UInt8, _], rows: _St9Rows, prior: Span[mut=False, UInt8, _],
                              declarations: Int, mut budget: Budget) raises StoreError -> List[_St9Export]:
    """Read section 10's inflated content against the partition's rows.

    Checks the grammar, strictly increasing names, the declaration's range
    and that each proof is a `PROOF` row: the partition's, or an earlier
    sub-partition's, whose tags are `prior` (ST9.1). Matching the name and
    statement to sections 2 and 7 is the loader's.
    """
    _charge(budget, len(content))
    var c = _ByteCursor(content)
    # An entry takes at least 1 + 32 + 1 + 1 + 1 bytes.
    var n = c.bounded((len(content) - c.at) // 36, "export count")
    var out = List[_St9Export](capacity=n)
    for i in range(n):
        var at = c.at
        var name = _read_text(c, "export name")
        if i > 0 and not _bytes_less(out[i - 1].name.as_bytes(), name.as_bytes()):
            raise c.fail("export names are not strictly increasing", at)
        var statement = c.digest("statement identity")
        var declaration = c.bounded(max(0, declarations - 1), "export declaration position")
        if declarations == 0:
            raise c.fail("export declaration position is out of range", c.at - 1)
        var proof_at = c.at
        var proof = c.bounded(max(0, rows.end() - 1), "export proof row")
        var tag: UInt8
        if proof >= rows.base and proof < rows.end():
            tag = rows.tag(proof)
        elif proof < rows.base and proof < len(prior):
            tag = prior[proof]
        else:
            raise c.fail("export proof is not a loaded row", proof_at)
        if tag < _T_PROOF:
            raise c.fail("export proof is not a PROOF row", proof_at)
        if c.at >= len(content):
            raise c.fail("truncated provenance", c.at)
        var flag = content[c.at]
        c.at += 1
        if flag == 0:
            out.append(_St9Export(name, statement, declaration, proof))
        elif flag == 1:
            var source_class = _read_text(c, "provenance class")
            var source = _read_text(c, "provenance source")
            out.append(_St9Export(name, statement, declaration, proof, source_class, source))
        else:
            raise c.fail("provenance flag is neither 0 nor 1", c.at - 1)
    if c.at != len(content):
        raise c.fail("trailing bytes after the export table", c.at)
    return out^
