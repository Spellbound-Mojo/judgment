"""Internal bounded raw DEFLATE (RFC 1951) decoding.

`_inflate` decodes one complete raw DEFLATE stream held in memory. It
validates every block before using it, charges a `Budget` before each unit of
work, and returns the output only when the whole stream is valid. See
`docs/content/store/spec/compression.md` for the accepted subset, the
trailing-data policy, and error offsets.
"""
from std.collections import Array as InlineArray
from termbank import Budget
from .errors import StoreError, StoreErrorKind
from ._deflate_tables import (
    _MAX_BITS, _LITERALS, _DISTANCES, _END_OF_BLOCK,
    _length_base, _length_extra, _distance_base, _distance_extra, _code_length_order,
    _fixed_literal_length, _reverse_bits, _charge,
)


comptime _FAST_BITS = 9
"""Codes up to this length decode with one table lookup."""
comptime _FAST_SIZE = 1 << _FAST_BITS
comptime _TABLE_WORK = _FAST_SIZE + 320
"""The steps charged for building one decoding table."""

comptime _COMPLETE = 0
comptime _EMPTY = 1
comptime _SINGLE = 2
comptime _INCOMPLETE = 3
comptime _OVERSUBSCRIBED = 4


def _format(message: String, offset: Int) -> StoreError:
    return StoreError(StoreErrorKind.FORMAT, String("deflate: ", message), offset)


struct _Huffman(Movable):
    """A canonical Huffman decoding table: a direct table for short codes and canonical counts for long ones."""

    var count: InlineArray[Int, 16]
    var symbol: List[Int]
    var fast: List[UInt16]

    def __init__(out self):
        self.count = InlineArray[Int, 16](fill=0)
        self.symbol = List[Int]()
        self.fast = List[UInt16](length=_FAST_SIZE, fill=0)

    def build(mut self, lengths: List[Int], start: Int, n: Int) -> Int:
        """Build the table for `lengths[start:start + n]` and classify the code (RFC 1951 section 3.2.2)."""
        for i in range(16):
            self.count[i] = 0
        for i in range(n):
            self.count[lengths[start + i]] += 1
        for i in range(_FAST_SIZE):
            self.fast[i] = 0
        self.symbol.clear()
        if self.count[0] == n:
            return _EMPTY
        var left = 1
        for length in range(1, _MAX_BITS + 1):
            left <<= 1
            left -= self.count[length]
            if left < 0:
                return _OVERSUBSCRIBED
        var offsets = InlineArray[Int, 16](fill=0)
        for length in range(1, _MAX_BITS):
            offsets[length + 1] = offsets[length] + self.count[length]
        var used = n - self.count[0]
        self.symbol.resize(used, 0)
        for s in range(n):
            var length = lengths[start + s]
            if length != 0:
                self.symbol[offsets[length]] = s
                offsets[length] += 1
        var code = 0
        var index = 0
        for length in range(1, _FAST_BITS + 1):
            for _ in range(self.count[length]):
                var reversed = _reverse_bits(code, length)
                var entry = UInt16((self.symbol[index] << 4) | length)
                var step = 1 << length
                var slot = reversed
                while slot < _FAST_SIZE:
                    self.fast[slot] = entry
                    slot += step
                code += 1
                index += 1
            code <<= 1
        if left == 0:
            return _COMPLETE
        if used == 1 and self.count[1] == 1:
            return _SINGLE
        return _INCOMPLETE


struct _Inflater[origin: Origin[mut=False]](Movable):
    """The input cursor, a little-endian bit buffer, and the output of one decoding."""

    var data: Span[UInt8, Self.origin]
    var pos: Int
    var buffer: UInt64
    var bits: Int
    var out: List[UInt8]
    var max_output: Int

    def __init__(out self, data: Span[UInt8, Self.origin], max_output: Int):
        self.data = data
        self.pos = 0
        self.buffer = 0
        self.bits = 0
        self.out = List[UInt8]()
        self.max_output = max_output

    @always_inline
    def refill(mut self):
        while self.bits <= 56 and self.pos < len(self.data):
            self.buffer |= UInt64(self.data[self.pos]) << UInt64(self.bits)
            self.pos += 1
            self.bits += 8

    @always_inline
    def offset(self) -> Int:
        """The input byte holding the next unconsumed bit."""
        return (self.pos * 8 - self.bits) >> 3

    def truncated(self) -> StoreError:
        return _format("truncated stream", len(self.data))

    @always_inline
    def take(mut self, n: Int) raises StoreError -> Int:
        if self.bits < n:
            self.refill()
            if self.bits < n:
                raise self.truncated()
        var value = Int(self.buffer & ((UInt64(1) << UInt64(n)) - 1))
        self.buffer >>= UInt64(n)
        self.bits -= n
        return value

    @always_inline
    def decode(mut self, table: _Huffman) raises StoreError -> Int:
        if self.bits < _MAX_BITS:
            self.refill()
        var entry = Int(table.fast.unsafe_ptr()[unsafe_offset=Int(self.buffer & UInt64(_FAST_SIZE - 1))])
        var length = entry & 15
        if length != 0:
            if length > self.bits:
                raise self.truncated()
            self.buffer >>= UInt64(length)
            self.bits -= length
            return entry >> 4
        return self.decode_slow(table)

    def decode_slow(mut self, table: _Huffman) raises StoreError -> Int:
        # Canonical decoding one bit at a time (RFC 1951 section 3.2.2).
        var code = 0
        var first = 0
        var index = 0
        for length in range(1, _MAX_BITS + 1):
            if length > self.bits:
                # The input ends inside this code: truncation only if some code still has this prefix.
                var next_first = first
                var end = 0
                for deeper in range(length, _MAX_BITS + 1):
                    end = next_first + table.count[deeper]
                    next_first = end << 1
                var shift = _MAX_BITS - length
                if code >= (end + (1 << shift) - 1) >> shift:
                    raise _format("invalid Huffman code", self.offset())
                raise self.truncated()
            code |= Int((self.buffer >> UInt64(length - 1)) & 1)
            var count = table.count[length]
            if code - count < first:
                self.buffer >>= UInt64(length)
                self.bits -= length
                return table.symbol[index + (code - first)]
            index += count
            first += count
            first <<= 1
            code <<= 1
        raise _format("invalid Huffman code", self.offset())

    def reserve(self, n: Int, at: Int) raises StoreError:
        if n > self.max_output - len(self.out):
            raise StoreError(StoreErrorKind.LIMIT, String("deflate: output exceeds the limit of ", self.max_output, " bytes"), at)

    def stored(mut self, mut budget: Budget) raises StoreError:
        # Discard the rest of the current byte, then return whole buffered bytes to the input.
        _ = self.take(self.bits & 7)
        self.pos -= self.bits >> 3
        self.buffer = 0
        self.bits = 0
        var at = self.pos
        if len(self.data) - at < 4:
            raise self.truncated()
        var length = Int(self.data[at]) | (Int(self.data[at + 1]) << 8)
        var complement = Int(self.data[at + 2]) | (Int(self.data[at + 3]) << 8)
        if length != (complement ^ 0xFFFF):
            raise _format("stored block length does not match its complement", at)
        self.pos = at + 4
        if len(self.data) - self.pos < length:
            raise self.truncated()
        self.reserve(length, at)
        _charge(budget, length + 1, at)
        var start = len(self.out)
        self.out.resize(start + length, 0)
        var target = self.out.unsafe_ptr().unsafe_offset(start)
        var source = self.data.unsafe_ptr().unsafe_offset(self.pos)
        for i in range(length):
            target[unsafe_offset=i] = source[unsafe_offset=i]
        self.pos += length

    def codes(mut self, literal: _Huffman, distance: _Huffman, mut budget: Budget) raises StoreError:
        var length_base = _length_base()
        var length_extra = _length_extra()
        var distance_base = _distance_base()
        var distance_extra = _distance_extra()
        while True:
            var at = self.offset()
            _charge(budget, 1, at)
            var symbol = self.decode(literal)
            if symbol < 256:
                if len(self.out) >= self.max_output:
                    self.reserve(1, at)
                self.out.append(UInt8(symbol))
                continue
            if symbol == _END_OF_BLOCK:
                return
            if symbol >= _LITERALS:
                raise _format("invalid literal/length symbol", at)
            var index = symbol - 257
            var length = length_base[index] + self.take(length_extra[index])
            var distance_at = self.offset()
            var code = self.decode(distance)
            if code >= _DISTANCES:
                raise _format("invalid distance symbol", distance_at)
            var dist = distance_base[code] + self.take(distance_extra[code])
            if dist > len(self.out):
                raise _format("distance exceeds the output produced", distance_at)
            self.reserve(length, at)
            _charge(budget, length, at)
            # Forward byte order makes overlapping copies repeat the most recent bytes.
            var start = len(self.out)
            self.out.resize(start + length, 0)
            var target = self.out.unsafe_ptr().unsafe_offset(start)
            var source = target.unsafe_offset(-dist)
            for i in range(length):
                target[unsafe_offset=i] = source[unsafe_offset=i]

    def dynamic(mut self, mut literal: _Huffman, mut distance: _Huffman, mut budget: Budget) raises StoreError:
        var header = self.offset()
        var literals = self.take(5) + 257
        var distances = self.take(5) + 1
        var code_lengths = self.take(4) + 4
        if literals > _LITERALS or distances > _DISTANCES:
            raise _format("too many literal/length or distance codes", header)
        _charge(budget, 3 * _TABLE_WORK + literals + distances, header)
        var order = _code_length_order()
        var lengths = List[Int](length=19, fill=0)
        var lengths_at = self.offset()
        for i in range(code_lengths):
            lengths[order[i]] = self.take(3)
        var lengths_code = _Huffman()
        if lengths_code.build(lengths, 0, 19) != _COMPLETE:
            raise _format("incomplete or oversubscribed code-length code", lengths_at)
        var total = literals + distances
        var combined = List[Int](length=total, fill=0)
        var sequence_at = self.offset()
        var i = 0
        while i < total:
            var at = self.offset()
            var symbol = self.decode(lengths_code)
            if symbol < 16:
                combined[i] = symbol
                i += 1
                continue
            var value = 0
            var repeat: Int
            if symbol == 16:
                if i == 0:
                    raise _format("code-length repeat with no previous length", at)
                value = combined[i - 1]
                repeat = 3 + self.take(2)
            elif symbol == 17:
                repeat = 3 + self.take(3)
            else:
                repeat = 11 + self.take(7)
            if repeat > total - i:
                raise _format("code-length repeat overruns the code lengths", at)
            for _ in range(repeat):
                combined[i] = value
                i += 1
        if combined[_END_OF_BLOCK] == 0:
            raise _format("missing end-of-block code", sequence_at)
        if literal.build(combined, 0, literals) != _COMPLETE:
            raise _format("incomplete or oversubscribed literal/length code", sequence_at)
        var status = distance.build(combined, literals, distances)
        if status == _OVERSUBSCRIBED or status == _INCOMPLETE:
            raise _format("incomplete or oversubscribed distance code", sequence_at)


def _inflate(data: Span[UInt8, _], max_output: Int, mut budget: Budget) raises StoreError -> List[UInt8]:
    """Decode one complete raw DEFLATE stream of at most `max_output` bytes.

    Raises `FORMAT` for malformed or trailing input and `LIMIT` when the
    output limit or the budget is exceeded; no output survives a failure.
    """
    if max_output < 0:
        raise StoreError(StoreErrorKind.LIMIT, "deflate: negative output limit")
    var state = _Inflater(data, max_output)
    state.out.reserve(min(max_output, 4 * len(data) + 64))
    var literal = _Huffman()
    var distance = _Huffman()
    var fixed_literal = _Huffman()
    var fixed_distance = _Huffman()
    var fixed_ready = False
    while True:
        var at = state.offset()
        _charge(budget, 1, at)
        var final = state.take(1)
        var kind = state.take(2)
        if kind == 0:
            state.stored(budget)
        elif kind == 1:
            if not fixed_ready:
                _charge(budget, 2 * _TABLE_WORK, at)
                var lengths = List[Int](length=288 + 32, fill=5)
                for s in range(288):
                    lengths[s] = _fixed_literal_length(s)
                _ = fixed_literal.build(lengths, 0, 288)
                _ = fixed_distance.build(lengths, 288, 32)
                fixed_ready = True
            state.codes(fixed_literal, fixed_distance, budget)
        elif kind == 2:
            state.dynamic(literal, distance, budget)
            state.codes(literal, distance, budget)
        else:
            raise _format("reserved block type", at)
        if final == 1:
            break
    # Padding bits of the final byte are ignored (RFC 1951 section 3.2.3); later bytes are not.
    var end = (state.pos * 8 - state.bits + 7) >> 3
    if end != len(data):
        raise _format("trailing bytes after the final block", end)
    var out = List[UInt8]()
    swap(out, state.out)
    return out^
