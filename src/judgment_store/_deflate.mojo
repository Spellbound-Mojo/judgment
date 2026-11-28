"""Internal deterministic raw DEFLATE (RFC 1951) compression.

`_deflate` is a pure function of its input bytes and level. LZ77 matching
uses a 32 KiB window with bounded hash chains and lazy evaluation; every block
is emitted as whichever of stored, fixed-Huffman and dynamic-Huffman encoding
is smallest, with length-limited codes built by package-merge. Only integer
arithmetic is used, and every tie has a fixed resolution, so the output is the
same on every platform. See `docs/content/store/spec/compression.md`.
"""
from std.collections import Array as InlineArray
from termbank import Budget
from .errors import StoreError, StoreErrorKind
from ._deflate_tables import (
    _MAX_BITS, _MAX_CODE_LENGTH_BITS, _LITERALS, _DISTANCES, _END_OF_BLOCK,
    _WINDOW, _MAX_MATCH, _MIN_MATCH, _STORED_MAX,
    _length_base, _length_extra, _distance_base, _distance_extra, _code_length_order,
    _fixed_literal_length, _reverse_bits, _charge,
)


comptime _HASH_BITS = 15
comptime _HASH_SIZE = 1 << _HASH_BITS
comptime _WINDOW_MASK = _WINDOW - 1
comptime _MAX_DISTANCE = _WINDOW - 1
"""Chains hold the newest `_WINDOW` positions, so the farthest usable candidate is one byte closer."""
comptime _TOO_FAR = 4096
"""A three-byte match farther than this is emitted as literals."""
comptime _BLOCK_SYMBOLS = 16383
"""Symbols collected before a block is emitted."""
comptime _BLOCK_WORK = 16384
"""The steps charged for constructing and comparing one block's codes."""


struct _Level(ImplicitlyCopyable):
    """Matcher parameters: chain reduction threshold, lazy limit, sufficient length, and chain bound."""

    var good: Int
    var lazy: Int
    var nice: Int
    var chain: Int

    def __init__(out self, level: Int):
        # The parameter table of zlib's deflate.c configuration_table, with levels 1-3 greedy.
        var good: InlineArray[Int, 10] = [0, 4, 4, 4, 4, 8, 8, 8, 32, 32]
        var lazy: InlineArray[Int, 10] = [0, 0, 0, 0, 4, 16, 16, 32, 128, 258]
        var nice: InlineArray[Int, 10] = [0, 8, 16, 32, 16, 32, 128, 128, 258, 258]
        var chain: InlineArray[Int, 10] = [0, 4, 8, 32, 16, 32, 128, 256, 1024, 4096]
        self.good = good[level]
        self.lazy = lazy[level]
        self.nice = nice[level]
        self.chain = chain[level]


struct _BitWriter(Movable):
    """Least-significant-bit-first output (RFC 1951 section 3.1.1)."""

    var out: List[UInt8]
    var buffer: UInt64
    var bits: Int

    def __init__(out self, capacity: Int):
        self.out = List[UInt8](capacity=capacity)
        self.buffer = 0
        self.bits = 0

    @always_inline
    def put(mut self, value: Int, n: Int):
        self.buffer |= UInt64(value) << UInt64(self.bits)
        self.bits += n
        while self.bits >= 8:
            self.out.append(UInt8(self.buffer & 0xFF))
            self.buffer >>= 8
            self.bits -= 8

    def align(mut self):
        if self.bits > 0:
            self.out.append(UInt8(self.buffer & 0xFF))
        self.buffer = 0
        self.bits = 0


def _merge_pass(source: List[Int], mut target: List[Int], width: Int):
    var n = len(source)
    var start = 0
    while start < n:
        var middle = min(start + width, n)
        var end = min(start + 2 * width, n)
        var i = start
        var j = middle
        for k in range(start, end):
            if j == end or (i < middle and source[i] <= source[j]):
                target[k] = source[i]
                i += 1
            else:
                target[k] = source[j]
                j += 1
        start = end


def _sort_keys(mut keys: List[Int]):
    """Sort integers ascending with a bottom-up merge sort."""
    var other = List[Int](length=len(keys), fill=0)
    var width = 1
    while width < len(keys):
        _merge_pass(keys, other, width)
        _merge_pass(other, keys, 2 * width)
        width *= 4


def _code_lengths(frequency: List[Int], limit: Int, mut lengths: List[Int]):
    """Optimal code lengths of at most `limit` bits by package-merge.

    Symbols are ordered by frequency, then by symbol number, and a leaf
    precedes a package of equal weight, so the lengths are unique. At least
    two symbols receive codes, so every code is complete: when fewer than two
    are used, the smallest unused symbols are given one-bit codes.
    """
    var n = len(frequency)
    var keys = List[Int](capacity=n)
    for s in range(n):
        lengths[s] = 0
        if frequency[s] > 0:
            keys.append((frequency[s] << 9) | s)
    var used = len(keys)
    if used < 2:
        var given = 0
        if used == 1:
            lengths[keys[0] & 511] = 1
            given = 1
        for s in range(n):
            if given == 2:
                break
            if lengths[s] == 0:
                lengths[s] = 1
                given += 1
        return
    _sort_keys(keys)
    # Level l (0 = longest codes) is the merge of the leaves with packages of adjacent item pairs of level l - 1.
    # Each item records a leaf index (>= 0) or -1 for a package; only the previous level's weights are kept.
    var width = 2 * used
    var kinds = List[Int](length=limit * width, fill=0)
    var sizes = List[Int](length=limit, fill=0)
    var previous = List[Int](length=width, fill=0)
    var current = List[Int](length=width, fill=0)
    var leaf_weight = List[Int](length=used, fill=0)
    for i in range(used):
        leaf_weight[i] = keys[i] >> 9
    var previous_size = 0
    for level in range(limit):
        var row = kinds.unsafe_ptr().unsafe_offset(level * width)
        var below = previous.unsafe_ptr()
        var weights = current.unsafe_ptr()
        var leaves = leaf_weight.unsafe_ptr()
        var packages = previous_size // 2
        var leaf = 0
        var package = 0
        var size = 0
        while leaf < used or package < packages:
            var package_weight = below[unsafe_offset=2 * package] + below[unsafe_offset=2 * package + 1] if package < packages else 0
            if package == packages or (leaf < used and leaves[unsafe_offset=leaf] <= package_weight):
                row[unsafe_offset=size] = leaf
                weights[unsafe_offset=size] = leaves[unsafe_offset=leaf]
                leaf += 1
            else:
                row[unsafe_offset=size] = -1
                weights[unsafe_offset=size] = package_weight
                package += 1
            size += 1
        sizes[level] = size
        previous_size = size
        swap(previous, current)
    var selected = 2 * used - 2
    var level = limit - 1
    while level >= 0 and selected > 0:
        var row = kinds.unsafe_ptr().unsafe_offset(level * width)
        var packages = 0
        for i in range(selected):
            var kind = row[unsafe_offset=i]
            if kind >= 0:
                lengths[keys[kind] & 511] += 1
            else:
                packages += 1
        selected = 2 * packages
        level -= 1


def _canonical_codes(lengths: List[Int], mut codes: List[Int]):
    """Assign canonical codes (RFC 1951 section 3.2.2), stored bit-reversed for output."""
    var count = InlineArray[Int, 16](fill=0)
    for s in range(len(lengths)):
        count[lengths[s]] += 1
    count[0] = 0
    var next = InlineArray[Int, 16](fill=0)
    var code = 0
    for bits in range(1, 16):
        code = (code + count[bits - 1]) << 1
        next[bits] = code
    for s in range(len(lengths)):
        var length = lengths[s]
        if length != 0:
            codes[s] = _reverse_bits(next[length], length)
            next[length] += 1


def _table_list[n: Int](table: InlineArray[Int, n]) -> List[Int]:
    """Copy a fixed code table to the heap, keeping the encoder's layout small."""
    var result = List[Int](capacity=n)
    for i in range(n): result.append(table[i])
    return result^


struct _Encoder(Movable):
    """Per-stream encoding state: output bits, code tables, and the current block's symbols."""

    var writer: _BitWriter
    var symbols: List[UInt32]
    var length_code: List[Int]
    var distance_low: List[Int]
    var distance_high: List[Int]
    var length_base: List[Int]
    var length_extra: List[Int]
    var distance_base: List[Int]
    var distance_extra: List[Int]
    var literal_frequency: List[Int]
    var distance_frequency: List[Int]
    var literal_lengths: List[Int]
    var distance_lengths: List[Int]
    var literal_codes: List[Int]
    var distance_codes: List[Int]
    var fixed_lengths: List[Int]
    var fixed_codes: List[Int]
    var fixed_distance_lengths: List[Int]
    var fixed_distance_codes: List[Int]

    def __init__(out self, capacity: Int):
        self.writer = _BitWriter(capacity)
        self.symbols = List[UInt32](capacity=_BLOCK_SYMBOLS)
        self.length_base = _table_list(_length_base())
        self.length_extra = _table_list(_length_extra())
        self.distance_base = _table_list(_distance_base())
        self.distance_extra = _table_list(_distance_extra())
        self.length_code = List[Int](length=_MAX_MATCH + 1, fill=0)
        for code in range(29):
            var top = self.length_base[code + 1] if code < 28 else _MAX_MATCH + 1
            if code == 27:
                top = _MAX_MATCH
            for length in range(self.length_base[code], top):
                self.length_code[length] = code
        self.length_code[_MAX_MATCH] = 28
        # Distances 1..256 index directly; larger ones by (distance - 1) >> 7.
        self.distance_low = List[Int](length=256, fill=0)
        self.distance_high = List[Int](length=256, fill=0)
        for code in range(_DISTANCES):
            var first = self.distance_base[code] - 1
            var last = first + (1 << self.distance_extra[code])
            for d in range(first, last):
                if d < 256:
                    self.distance_low[d] = code
                if (d >> 7) < 256:
                    self.distance_high[d >> 7] = code
        self.literal_frequency = List[Int](length=_LITERALS, fill=0)
        self.distance_frequency = List[Int](length=_DISTANCES, fill=0)
        self.literal_lengths = List[Int](length=_LITERALS, fill=0)
        self.distance_lengths = List[Int](length=_DISTANCES, fill=0)
        self.literal_codes = List[Int](length=_LITERALS, fill=0)
        self.distance_codes = List[Int](length=_DISTANCES, fill=0)
        self.fixed_lengths = List[Int](length=288, fill=0)
        for s in range(288):
            self.fixed_lengths[s] = _fixed_literal_length(s)
        self.fixed_codes = List[Int](length=288, fill=0)
        _canonical_codes(self.fixed_lengths, self.fixed_codes)
        self.fixed_distance_lengths = List[Int](length=_DISTANCES, fill=5)
        self.fixed_distance_codes = List[Int](length=_DISTANCES, fill=0)
        _canonical_codes(self.fixed_distance_lengths, self.fixed_distance_codes)

    def finish(mut self) -> List[UInt8]:
        """Pad the final byte with zero bits and release the output."""
        self.writer.align()
        var out = List[UInt8]()
        swap(out, self.writer.out)
        return out^

    @always_inline
    def distance_symbol(self, distance: Int) -> Int:
        var d = distance - 1
        return self.distance_low[d] if d < 256 else self.distance_high[d >> 7]

    def stored_bits(self, length: Int) -> Int:
        """The exact size of `length` input bytes as stored blocks from the current bit position."""
        var chunks = max(1, (length + _STORED_MAX - 1) // _STORED_MAX)
        var first_pad = (8 - (self.writer.bits + 3) % 8) % 8
        return chunks * (3 + 32) + first_pad + (chunks - 1) * 5 + 8 * length

    def emit_stored(mut self, data: Span[UInt8, _], start: Int, end: Int, final: Bool):
        var at = start
        while True:
            var length = min(_STORED_MAX, end - at)
            var last = at + length == end
            self.writer.put(1 if (final and last) else 0, 1)
            self.writer.put(0, 2)
            self.writer.align()
            self.writer.out.append(UInt8(length & 0xFF))
            self.writer.out.append(UInt8(length >> 8))
            self.writer.out.append(UInt8((length ^ 0xFFFF) & 0xFF))
            self.writer.out.append(UInt8((length ^ 0xFFFF) >> 8))
            var base = len(self.writer.out)
            self.writer.out.resize(base + length, 0)
            var target = self.writer.out.unsafe_ptr().unsafe_offset(base)
            var source = data.unsafe_ptr().unsafe_offset(at)
            for i in range(length):
                target[unsafe_offset=i] = source[unsafe_offset=i]
            at += length
            if last:
                return

    def emit_symbols(mut self, literal_lengths: List[Int], literal_codes: List[Int], distance_lengths: List[Int], distance_codes: List[Int]):
        var symbols = self.symbols.unsafe_ptr()
        var codes = literal_codes.unsafe_ptr()
        var lengths = literal_lengths.unsafe_ptr()
        for i in range(len(self.symbols)):
            var entry = Int(symbols[unsafe_offset=i])
            var distance = entry >> 9
            var value = entry & 0x1FF
            if distance == 0:
                self.writer.put(codes[unsafe_offset=value], lengths[unsafe_offset=value])
                continue
            var code = self.length_code[value]
            self.writer.put(literal_codes[257 + code], literal_lengths[257 + code])
            if self.length_extra[code] > 0:
                self.writer.put(value - self.length_base[code], self.length_extra[code])
            var dcode = self.distance_symbol(distance)
            self.writer.put(distance_codes[dcode], distance_lengths[dcode])
            if self.distance_extra[dcode] > 0:
                self.writer.put(distance - self.distance_base[dcode], self.distance_extra[dcode])
        self.writer.put(literal_codes[_END_OF_BLOCK], literal_lengths[_END_OF_BLOCK])

    def flush(mut self, data: Span[UInt8, _], start: Int, end: Int, final: Bool, stored_only: Bool, mut budget: Budget) raises StoreError:
        """Emit the collected symbols covering `data[start:end]` as the smallest block encoding."""
        _charge(budget, _BLOCK_WORK + 4 * len(self.symbols) + (end - start), start)
        if stored_only:
            self.emit_stored(data, start, end, final)
            self.symbols.clear()
            return
        for s in range(_LITERALS):
            self.literal_frequency[s] = 0
        for s in range(_DISTANCES):
            self.distance_frequency[s] = 0
        var extra = 0
        var symbols = self.symbols.unsafe_ptr()
        var literal_frequency = self.literal_frequency.unsafe_ptr()
        for i in range(len(self.symbols)):
            var entry = Int(symbols[unsafe_offset=i])
            var distance = entry >> 9
            var value = entry & 0x1FF
            if distance == 0:
                literal_frequency[unsafe_offset=value] += 1
            else:
                var code = self.length_code[value]
                self.literal_frequency[257 + code] += 1
                var dcode = self.distance_symbol(distance)
                self.distance_frequency[dcode] += 1
                extra += self.length_extra[code] + self.distance_extra[dcode]
        self.literal_frequency[_END_OF_BLOCK] = 1
        _code_lengths(self.literal_frequency, _MAX_BITS, self.literal_lengths)
        _code_lengths(self.distance_frequency, _MAX_BITS, self.distance_lengths)

        # The code lengths, run-length encoded as one sequence (RFC 1951 section 3.2.7).
        var literals = _LITERALS
        while literals > 257 and self.literal_lengths[literals - 1] == 0:
            literals -= 1
        var distances = _DISTANCES
        while distances > 1 and self.distance_lengths[distances - 1] == 0:
            distances -= 1
        var sequence = List[Int](capacity=literals + distances)
        for s in range(literals):
            sequence.append(self.literal_lengths[s])
        for s in range(distances):
            sequence.append(self.distance_lengths[s])
        var runs = List[Int]()
        _run_lengths(sequence, runs)
        var cl_frequency = List[Int](length=19, fill=0)
        for i in range(len(runs)):
            cl_frequency[runs[i] & 31] += 1
        var cl_lengths = List[Int](length=19, fill=0)
        _code_lengths(cl_frequency, _MAX_CODE_LENGTH_BITS, cl_lengths)
        var order = _code_length_order()
        var cl_count = 19
        while cl_count > 4 and cl_lengths[order[cl_count - 1]] == 0:
            cl_count -= 1

        var dynamic_bits = 3 + 14 + 3 * cl_count + extra
        for i in range(len(runs)):
            var symbol = runs[i] & 31
            dynamic_bits += cl_lengths[symbol] + (2 if symbol == 16 else (3 if symbol == 17 else (7 if symbol == 18 else 0)))
        var fixed_bits = 3 + extra
        for s in range(_LITERALS):
            dynamic_bits += self.literal_frequency[s] * self.literal_lengths[s]
            fixed_bits += self.literal_frequency[s] * self.fixed_lengths[s]
        for s in range(_DISTANCES):
            dynamic_bits += self.distance_frequency[s] * self.distance_lengths[s]
            fixed_bits += self.distance_frequency[s] * 5
        var stored_bits = self.stored_bits(end - start)

        # Ties prefer stored, then fixed, then dynamic.
        if stored_bits <= fixed_bits and stored_bits <= dynamic_bits:
            self.emit_stored(data, start, end, final)
        elif fixed_bits <= dynamic_bits:
            self.writer.put(1 if final else 0, 1)
            self.writer.put(1, 2)
            var fl = self.fixed_lengths.copy()
            var fc = self.fixed_codes.copy()
            var dl = self.fixed_distance_lengths.copy()
            var dc = self.fixed_distance_codes.copy()
            self.emit_symbols(fl, fc, dl, dc)
        else:
            self.writer.put(1 if final else 0, 1)
            self.writer.put(2, 2)
            self.writer.put(literals - 257, 5)
            self.writer.put(distances - 1, 5)
            self.writer.put(cl_count - 4, 4)
            for i in range(cl_count):
                self.writer.put(cl_lengths[order[i]], 3)
            var cl_codes = List[Int](length=19, fill=0)
            _canonical_codes(cl_lengths, cl_codes)
            for i in range(len(runs)):
                var symbol = runs[i] & 31
                var argument = runs[i] >> 5
                self.writer.put(cl_codes[symbol], cl_lengths[symbol])
                if symbol == 16:
                    self.writer.put(argument, 2)
                elif symbol == 17:
                    self.writer.put(argument, 3)
                elif symbol == 18:
                    self.writer.put(argument, 7)
            _canonical_codes(self.literal_lengths, self.literal_codes)
            _canonical_codes(self.distance_lengths, self.distance_codes)
            var ll = self.literal_lengths.copy()
            var lc = self.literal_codes.copy()
            var dl = self.distance_lengths.copy()
            var dc = self.distance_codes.copy()
            self.emit_symbols(ll, lc, dl, dc)
        self.symbols.clear()


def _run_lengths(sequence: List[Int], mut runs: List[Int]):
    """Encode code lengths with symbols 16-18; each item is `symbol | argument << 5`."""
    var i = 0
    var n = len(sequence)
    while i < n:
        var value = sequence[i]
        var run = 1
        while i + run < n and sequence[i + run] == value:
            run += 1
        i += run
        if value == 0:
            while run >= 11:
                var r = min(run, 138)
                runs.append(18 | ((r - 11) << 5))
                run -= r
            if run >= 3:
                runs.append(17 | ((run - 3) << 5))
                run = 0
            while run > 0:
                runs.append(0)
                run -= 1
        else:
            runs.append(value)
            run -= 1
            while run >= 3:
                var r = min(run, 6)
                runs.append(16 | ((r - 3) << 5))
                run -= r
            while run > 0:
                runs.append(value)
                run -= 1


struct _Matcher(Movable):
    """Hash chains over the newest `_WINDOW` positions: `head` per hash, `previous` per position."""

    var head: List[Int]
    var previous: List[Int]

    def __init__(out self):
        self.head = List[Int](length=_HASH_SIZE, fill=-1)
        self.previous = List[Int](length=_WINDOW, fill=-1)

    @always_inline
    def insert(mut self, data: Span[UInt8, _], at: Int) -> Int:
        """Insert position `at`, which must have three bytes, and return the previous chain head."""
        var bytes = data.unsafe_ptr().unsafe_offset(at)
        var h = ((Int(bytes[unsafe_offset=0]) << 10) ^ (Int(bytes[unsafe_offset=1]) << 5) ^ Int(bytes[unsafe_offset=2])) & (_HASH_SIZE - 1)
        var head = self.head.unsafe_ptr()
        var candidate = head[unsafe_offset=h]
        self.previous.unsafe_ptr()[unsafe_offset=at & _WINDOW_MASK] = candidate
        head[unsafe_offset=h] = at
        return candidate

    def longest(self, data: Span[UInt8, _], at: Int, first: Int, best_length: Int, level: _Level, mut budget: Budget) raises StoreError -> Tuple[Int, Int]:
        """The longest match longer than `best_length` along the chain from `first`, nearest first on ties."""
        var limit = at - _MAX_DISTANCE
        var available = min(_MAX_MATCH, len(data) - at)
        var best = best_length
        var best_distance = 0
        if available < _MIN_MATCH or best >= available:
            return (best, 0)
        var chain = level.chain
        if best >= level.good:
            chain >>= 2
        # Every index below is less than `at + available <= len(data)`, checked above.
        var bytes = data.unsafe_ptr()
        var previous = self.previous.unsafe_ptr()
        var here = bytes.unsafe_offset(at)
        var candidate = first
        while candidate >= 0 and candidate >= limit and chain > 0:
            _charge(budget, 1, at)
            var there = bytes.unsafe_offset(candidate)
            if there[unsafe_offset=best] == here[unsafe_offset=best] and there[unsafe_offset=0] == here[unsafe_offset=0]:
                var length = 0
                while length < available and there[unsafe_offset=length] == here[unsafe_offset=length]:
                    length += 1
                if length > best:
                    best = length
                    best_distance = at - candidate
                    if length >= level.nice or length == available:
                        break
            candidate = previous[unsafe_offset=candidate & _WINDOW_MASK]
            chain -= 1
        if best == _MIN_MATCH and best_distance > _TOO_FAR:
            return (best_length, 0)
        return (best, best_distance)


def _deflate_bound(n: Int) -> Int:
    """The largest output `_deflate` produces for `n` input bytes at any level.

    A block is never larger than its stored form: 8 bits per byte, 40 bits per
    stored chunk and at most 2 more bits of alignment. There are at most
    `n // _BLOCK_SYMBOLS + 1` blocks, each at least `_BLOCK_SYMBOLS` bytes but the
    last, and at most `n // _STORED_MAX` more chunks; the final byte adds 7 bits.
    """
    return n + 6 * (n // _BLOCK_SYMBOLS + 1) + 5 * (n // _STORED_MAX) + 1


def _deflate(data: Span[UInt8, _], level: Int, mut budget: Budget) raises StoreError -> List[UInt8]:
    """Compress `data` as one raw DEFLATE stream; level 0 stores, 1-3 match greedily, 4-9 lazily.

    Raises `LIMIT` when the budget is exhausted and `FORMAT` for a level
    outside 0..9; no output survives a failure.
    """
    if level < 0 or level > 9:
        raise StoreError(StoreErrorKind.FORMAT, String("deflate: unsupported compression level ", level))
    var n = len(data)
    _charge(budget, n + 1, 0)
    var encoder = _Encoder(_deflate_bound(n))
    if level == 0:
        var at = 0
        while True:
            var end = min(n, at + _STORED_MAX)
            encoder.flush(data, at, end, end == n, True, budget)
            at = end
            if at == n:
                break
        return encoder.finish()
    var parameters = _Level(level)
    var matcher = _Matcher()
    var block_start = 0
    var i = 0
    var have = False
    var current = 0
    var current_distance = 0
    while i < n:
        if not have:
            current = _MIN_MATCH - 1
            current_distance = 0
            if n - i >= _MIN_MATCH:
                var first = matcher.insert(data, i)
                var found = matcher.longest(data, i, first, _MIN_MATCH - 1, parameters, budget)
                current = found[0]
                current_distance = found[1]
        have = False
        if current < _MIN_MATCH:
            encoder.symbols.append(UInt32(data[i]))
            i += 1
        elif current < parameters.lazy and n - (i + 1) >= _MIN_MATCH:
            var first = matcher.insert(data, i + 1)
            var found = matcher.longest(data, i + 1, first, current, parameters, budget)
            if found[0] > current:
                encoder.symbols.append(UInt32(data[i]))
                i += 1
                current = found[0]
                current_distance = found[1]
                have = True
            else:
                encoder.symbols.append(UInt32((current_distance << 9) | current))
                for p in range(i + 2, min(i + current, n - _MIN_MATCH + 1)):
                    _ = matcher.insert(data, p)
                i += current
        else:
            encoder.symbols.append(UInt32((current_distance << 9) | current))
            for p in range(i + 1, min(i + current, n - _MIN_MATCH + 1)):
                _ = matcher.insert(data, p)
            i += current
        if len(encoder.symbols) >= _BLOCK_SYMBOLS and not have:
            encoder.flush(data, block_start, i, i == n, False, budget)
            block_start = i
    if len(encoder.symbols) > 0 or block_start < n or n == 0:
        encoder.flush(data, block_start, n, True, False, budget)
    return encoder.finish()
