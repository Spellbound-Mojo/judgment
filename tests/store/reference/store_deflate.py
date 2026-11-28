"""Reference implementation of the judgment_store raw DEFLATE encoder.

This module reproduces, byte for byte, the output of ``_deflate`` in
``src/judgment_store/_deflate.mojo``, following the rules written in
``docs/content/store/spec/compression.md`` ("Determinism" and the level
table). It uses only the Python standard library; ``zlib`` is used only by
the self-check in ``__main__`` to show that the output inflates.

Budget accounting is not modelled: this module computes only the bytes.

It was written from compression.md alone and reproduces every pinned encoder
fixture (``deflate_*.mojo-<level>.deflate``, the pairs ``MOJO_FIXTURES`` of
``deflate_vectors.py`` lists): every level, streams of several blocks with a
stored block between dynamic ones, the 15-bit length limit, and ties between
the three block encodings, as well as every compressed stream of the ST9
proof-DAG fixtures (``st9_dag.py``).

Usage::

    python3 store_deflate.py [CORPUS_DIR]

checks every ``deflate_<name>.mojo-<level>.deflate`` fixture in CORPUS_DIR
(default: ``tests/store/corpus`` beside this directory) against ``deflate(<plaintext>, level)``.
"""
import sys
import time
import zlib
from pathlib import Path


# ---------------------------------------------------------------------------
# RFC 1951 tables
# ---------------------------------------------------------------------------

# Length codes 257..285: (base length, extra bits).
LENGTH_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
               35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]
LENGTH_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
                3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

# Distance codes 0..29: (base distance, extra bits).
DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
             257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
             8193, 12289, 16385, 24577]
DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
              7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

# Order in which code-length code lengths are written (RFC 1951 3.2.7).
CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

# Fixed literal/length and distance code lengths (RFC 1951 3.2.6).
FIXED_LIT_LENGTHS = [8] * 144 + [9] * 112 + [7] * 24 + [8] * 8
FIXED_DIST_LENGTHS = [5] * 30

END_OF_BLOCK = 256


def length_code(length):
    """Return (symbol, extra bits, extra value) for a match length 3..258."""
    for i in range(len(LENGTH_BASE) - 1, -1, -1):
        if length >= LENGTH_BASE[i]:
            return 257 + i, LENGTH_EXTRA[i], length - LENGTH_BASE[i]
    raise ValueError(length)


def distance_code(distance):
    """Return (symbol, extra bits, extra value) for a distance 1..32768."""
    for i in range(len(DIST_BASE) - 1, -1, -1):
        if distance >= DIST_BASE[i]:
            return i, DIST_EXTRA[i], distance - DIST_BASE[i]
    raise ValueError(distance)


# ---------------------------------------------------------------------------
# Level parameters (compression.md, level table)
# ---------------------------------------------------------------------------

# level: (reduce chain at length, lazy below length, sufficient length,
#         chain bound). Lazy length None means greedy matching (levels 1-3).
LEVELS = {
    1: (4, None, 8, 4),
    2: (4, None, 16, 8),
    3: (4, None, 32, 32),
    4: (4, 4, 16, 16),
    5: (8, 16, 32, 32),
    6: (8, 16, 128, 128),
    7: (8, 32, 128, 256),
    8: (32, 128, 258, 1024),
    9: (32, 258, 258, 4096),
}

MIN_MATCH = 3
MAX_MATCH = 258
WINDOW = 32768          # chain table size
MAX_DISTANCE = 32767    # "Candidates more than 32,767 bytes back are not used."
TOO_FAR = 4096          # "A three-byte match more than 4,096 bytes back is
                        #  emitted as literals."
BLOCK_SYMBOLS = 16383   # "A block ends after 16,383 symbols ..."
STORED_MAX = 65535      # "Stored blocks hold at most 65,535 bytes"


# ---------------------------------------------------------------------------
# Bit writer (RFC 1951 3.1.1: bits are packed least significant first)
# ---------------------------------------------------------------------------

class BitWriter:
    def __init__(self):
        self.out = bytearray()
        self.acc = 0      # pending bits, least significant first
        self.nbits = 0    # number of pending bits

    def bit_position(self):
        return 8 * len(self.out) + self.nbits

    def write(self, value, count):
        """Write the low `count` bits of `value`, least significant first."""
        self.acc |= value << self.nbits
        self.nbits += count
        while self.nbits >= 8:
            self.out.append(self.acc & 0xFF)
            self.acc >>= 8
            self.nbits -= 8

    def write_code(self, code, length):
        """Write a Huffman code, which is defined most significant bit first."""
        reversed_code = 0
        for _ in range(length):
            reversed_code = (reversed_code << 1) | (code & 1)
            code >>= 1
        self.write(reversed_code, length)

    def align(self):
        """Pad with zero bits to the next byte boundary."""
        if self.nbits > 0:
            self.write(0, 8 - self.nbits)

    def finish(self):
        # "The last byte is padded with zero bits."
        self.align()
        return bytes(self.out)


# ---------------------------------------------------------------------------
# Huffman code lengths: package-merge (compression.md, block step 2)
# ---------------------------------------------------------------------------

def package_merge_lengths(freqs, limit):
    """Length-limited code lengths for `freqs` by package-merge.

    "Symbols are ordered by frequency, then by number, and a symbol precedes
    a package of equal weight. When fewer than two symbols are used, the used
    symbol and the smallest unused ones receive one-bit codes, so every code
    is complete."
    """
    n = len(freqs)
    lengths = [0] * n
    used = [s for s in range(n) if freqs[s] > 0]
    if len(used) < 2:
        chosen = list(used)
        for s in range(n):
            if len(chosen) == 2:
                break
            if freqs[s] == 0:
                chosen.append(s)
        for s in chosen:
            lengths[s] = 1
        return lengths

    # Leaves sorted by (frequency, symbol). An item is (weight, symbols),
    # where `symbols` lists every leaf it contains (with repetition).
    leaves = sorted(used, key=lambda s: (freqs[s], s))
    leaf_items = [(freqs[s], [s]) for s in leaves]

    current = list(leaf_items)
    for _ in range(limit - 1):
        # Package adjacent pairs of the current list; an odd last item drops.
        packages = []
        for i in range(0, len(current) - 1, 2):
            a, b = current[i], current[i + 1]
            packages.append((a[0] + b[0], a[1] + b[1]))
        # Merge leaves and packages by weight; a leaf precedes a package of
        # equal weight.
        merged = []
        i = j = 0
        while i < len(leaf_items) or j < len(packages):
            if j == len(packages) or (i < len(leaf_items)
                                      and leaf_items[i][0] <= packages[j][0]):
                merged.append(leaf_items[i])
                i += 1
            else:
                merged.append(packages[j])
                j += 1
        current = merged

    # The first 2n - 2 items of the final list determine the lengths: each
    # leaf's code length is the number of selected items that contain it.
    for weight, symbols in current[:2 * len(used) - 2]:
        for s in symbols:
            lengths[s] += 1
    return lengths


def canonical_codes(lengths):
    """Canonical Huffman codes for `lengths` (RFC 1951 3.2.2)."""
    max_len = max(lengths)
    bl_count = [0] * (max_len + 1)    # bl_count[0] stays 0, as in the RFC
    for length in lengths:
        if length:
            bl_count[length] += 1
    next_code = [0] * (max_len + 1)
    code = 0
    for bits in range(1, max_len + 1):
        code = (code + bl_count[bits - 1]) << 1
        next_code[bits] = code
    codes = [0] * len(lengths)
    for s, length in enumerate(lengths):
        if length:
            codes[s] = next_code[length]
            next_code[length] += 1
    return codes


# ---------------------------------------------------------------------------
# Dynamic header (compression.md, block step 3)
# ---------------------------------------------------------------------------

def trimmed_count(lengths, minimum):
    """Drop trailing zero lengths, keeping at least `minimum` entries."""
    count = len(lengths)
    while count > minimum and lengths[count - 1] == 0:
        count -= 1
    return count


def run_length_code(sequence):
    """Run-length code a sequence of code lengths.

    "zero runs of 11-138 use symbol 18, then 3-10 use 17; a nonzero length is
    written once and repeated in runs of 3-6 with 16; shorter remainders are
    written literally."

    Returns a list of (symbol, extra bits, extra value).
    """
    out = []
    i = 0
    n = len(sequence)
    while i < n:
        value = sequence[i]
        run = 1
        while i + run < n and sequence[i + run] == value:
            run += 1
        i += run
        if value == 0:
            while run >= 11:
                r = min(run, 138)
                out.append((18, 7, r - 11))
                run -= r
            if run >= 3:
                out.append((17, 3, run - 3))
                run = 0
            for _ in range(run):
                out.append((0, 0, 0))
        else:
            out.append((value, 0, 0))
            run -= 1
            while run >= 3:
                r = min(run, 6)
                out.append((16, 2, r - 3))
                run -= r
            for _ in range(run):
                out.append((value, 0, 0))
    return out


class DynamicHeader:
    def __init__(self, lit_lengths, dist_lengths):
        self.hlit = trimmed_count(lit_lengths, 257)
        self.hdist = trimmed_count(dist_lengths, 1)
        sequence = lit_lengths[:self.hlit] + dist_lengths[:self.hdist]
        self.rle = run_length_code(sequence)
        cl_freqs = [0] * 19
        for symbol, _, _ in self.rle:
            cl_freqs[symbol] += 1
        self.cl_lengths = package_merge_lengths(cl_freqs, 7)
        self.cl_codes = canonical_codes(self.cl_lengths)
        permuted = [self.cl_lengths[s] for s in CL_ORDER]
        self.hclen = trimmed_count(permuted, 4)

    def bit_size(self):
        bits = 5 + 5 + 4 + 3 * self.hclen
        for symbol, extra_bits, _ in self.rle:
            bits += self.cl_lengths[symbol] + extra_bits
        return bits

    def write(self, writer):
        writer.write(self.hlit - 257, 5)
        writer.write(self.hdist - 1, 5)
        writer.write(self.hclen - 4, 4)
        for k in range(self.hclen):
            writer.write(self.cl_lengths[CL_ORDER[k]], 3)
        for symbol, extra_bits, extra_value in self.rle:
            writer.write_code(self.cl_codes[symbol], self.cl_lengths[symbol])
            if extra_bits:
                writer.write(extra_value, extra_bits)


# ---------------------------------------------------------------------------
# Blocks (compression.md, block steps 1 and 4)
# ---------------------------------------------------------------------------

# A symbol is ('lit', byte) or ('match', length, distance).

def symbol_frequencies(symbols):
    """Step 1: count literal/length and distance symbols, with one end-of-block."""
    lit_freqs = [0] * 286
    dist_freqs = [0] * 30
    for sym in symbols:
        if sym[0] == 'lit':
            lit_freqs[sym[1]] += 1
        else:
            lit_freqs[length_code(sym[1])[0]] += 1
            dist_freqs[distance_code(sym[2])[0]] += 1
    lit_freqs[END_OF_BLOCK] += 1
    return lit_freqs, dist_freqs


def data_bit_size(symbols, lit_lengths, dist_lengths):
    """Bits of the symbols and end-of-block under the given code lengths."""
    bits = lit_lengths[END_OF_BLOCK]
    for sym in symbols:
        if sym[0] == 'lit':
            bits += lit_lengths[sym[1]]
        else:
            lsym, lextra, _ = length_code(sym[1])
            dsym, dextra, _ = distance_code(sym[2])
            bits += lit_lengths[lsym] + lextra + dist_lengths[dsym] + dextra
    return bits


def stored_bit_size(bit_position, length):
    """Exact bits of `length` bytes written as stored blocks from `bit_position`."""
    bits = 0
    position = bit_position
    remaining = length
    while True:
        chunk = min(remaining, STORED_MAX)
        position += 3                       # block header
        pad = (-position) % 8               # unused bits to the byte boundary
        block = 3 + pad + 32 + 8 * chunk    # header, padding, LEN, NLEN, bytes
        bits += block
        position += pad + 32 + 8 * chunk
        remaining -= chunk
        if remaining == 0:
            return bits


def write_stored(writer, data, start, length, final):
    """Write `length` bytes from `start` as stored blocks of at most 65,535.

    "only the last of the stream's final block has BFINAL set."
    """
    remaining = length
    position = start
    while True:
        chunk = min(remaining, STORED_MAX)
        last = (remaining - chunk == 0)
        writer.write(1 if (final and last) else 0, 1)
        writer.write(0, 2)                  # BTYPE 00
        writer.align()
        writer.write(chunk, 16)
        writer.write(chunk ^ 0xFFFF, 16)
        writer.out += data[position:position + chunk]
        position += chunk
        remaining -= chunk
        if remaining == 0:
            return


def write_symbols(writer, symbols, lit_lengths, lit_codes, dist_lengths, dist_codes):
    for sym in symbols:
        if sym[0] == 'lit':
            writer.write_code(lit_codes[sym[1]], lit_lengths[sym[1]])
        else:
            lsym, lextra, lvalue = length_code(sym[1])
            dsym, dextra, dvalue = distance_code(sym[2])
            writer.write_code(lit_codes[lsym], lit_lengths[lsym])
            if lextra:
                writer.write(lvalue, lextra)
            writer.write_code(dist_codes[dsym], dist_lengths[dsym])
            if dextra:
                writer.write(dvalue, dextra)
    writer.write_code(lit_codes[END_OF_BLOCK], lit_lengths[END_OF_BLOCK])


def write_block(writer, data, start, length, symbols, final):
    """Write one block covering data[start:start+length] as its symbols.

    Step 4: "The exact sizes of the stored, fixed and dynamic encodings are
    compared, and the smallest is written; ties prefer stored, then fixed."
    """
    lit_freqs, dist_freqs = symbol_frequencies(symbols)
    lit_lengths = package_merge_lengths(lit_freqs, 15)
    dist_lengths = package_merge_lengths(dist_freqs, 15)
    header = DynamicHeader(lit_lengths, dist_lengths)

    stored_bits = stored_bit_size(writer.bit_position(), length)
    fixed_bits = 3 + data_bit_size(symbols, FIXED_LIT_LENGTHS, FIXED_DIST_LENGTHS)
    dynamic_bits = 3 + header.bit_size() + data_bit_size(symbols, lit_lengths, dist_lengths)

    if stored_bits <= fixed_bits and stored_bits <= dynamic_bits:
        write_stored(writer, data, start, length, final)
    elif fixed_bits <= dynamic_bits:
        writer.write(1 if final else 0, 1)
        writer.write(1, 2)                  # BTYPE 01
        write_symbols(writer, symbols,
                      FIXED_LIT_LENGTHS, canonical_codes(FIXED_LIT_LENGTHS),
                      FIXED_DIST_LENGTHS, canonical_codes(FIXED_DIST_LENGTHS))
    else:
        writer.write(1 if final else 0, 1)
        writer.write(2, 2)                  # BTYPE 10
        header.write(writer)
        write_symbols(writer, symbols,
                      lit_lengths, canonical_codes(lit_lengths),
                      dist_lengths, canonical_codes(dist_lengths))


# ---------------------------------------------------------------------------
# Matching (compression.md, "Determinism")
# ---------------------------------------------------------------------------

def hash3(data, p):
    """"((b0 << 10) ^ (b1 << 5) ^ b2) mod 32768" of the next three bytes."""
    return ((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) % 32768


class Chains:
    """Hash chains of earlier positions, newest first.

    `head[h]` is the newest position with hash h; `prev[p % 32768]` is the
    next older position with the same hash as p. -1 means none.
    """

    def __init__(self, data):
        self.data = data
        self.head = [-1] * WINDOW
        self.prev = [-1] * WINDOW
        self.inserted = 0    # every position below this has been considered

    def insert_below(self, end):
        """Enter each position below `end` that has three bytes left."""
        n = len(self.data)
        while self.inserted < end:
            p = self.inserted
            if p + MIN_MATCH <= n:
                h = hash3(self.data, p)
                self.prev[p % WINDOW] = self.head[h]
                self.head[h] = p
            self.inserted += 1

    def longest_match(self, p, best_len, chain_bound, sufficient):
        """Search the chain at p for a match strictly longer than best_len.

        "Along a chain, the first longest match wins, and the search stops at
        the level's chain bound, at its sufficient length, or at the end of
        the input." Returns (length, distance); length is best_len and
        distance 0 if nothing longer is found.
        """
        data = self.data
        n = len(data)
        max_len = min(MAX_MATCH, n - p)
        best_dist = 0
        if best_len >= max_len:
            return best_len, best_dist
        candidate = self.head[hash3(data, p)]
        examined = 0
        while candidate >= 0 and examined < chain_bound:
            if p - candidate > MAX_DISTANCE:
                break
            examined += 1
            length = 0
            while length < max_len and data[candidate + length] == data[p + length]:
                length += 1
            if length > best_len:
                best_len = length
                best_dist = p - candidate
                if best_len >= sufficient or best_len >= max_len:
                    break
            candidate = self.prev[candidate % WINDOW]
        return best_len, best_dist


def find_match(chains, p, chain_bound, sufficient):
    """First search at p: a match of at least three bytes, or (0, 0)."""
    n = len(chains.data)
    if p + MIN_MATCH > n:
        return 0, 0
    chains.insert_below(p)
    length, distance = chains.longest_match(p, MIN_MATCH - 1, chain_bound, sufficient)
    if length < MIN_MATCH:
        return 0, 0
    # "A three-byte match more than 4,096 bytes back is emitted as literals."
    if length == MIN_MATCH and distance > TOO_FAR:
        return 0, 0
    return length, distance


# ---------------------------------------------------------------------------
# Encoder
# ---------------------------------------------------------------------------

class BlockBuffer:
    """Symbols of the current block and the input range they cover."""

    def __init__(self, data, writer):
        self.data = data
        self.writer = writer
        self.symbols = []
        self.start = 0
        self.end = 0

    def literal(self, p):
        self.symbols.append(('lit', self.data[p]))
        self.end = p + 1

    def match(self, p, length, distance):
        self.symbols.append(('match', length, distance))
        self.end = p + length

    def full(self):
        return len(self.symbols) >= BLOCK_SYMBOLS

    def flush(self, final):
        write_block(self.writer, self.data, self.start, self.end - self.start,
                    self.symbols, final)
        self.symbols = []
        self.start = self.end


def deflate_stored_only(data):
    """Level 0: "Level 0 emits stored blocks only"."""
    writer = BitWriter()
    write_stored(writer, data, 0, len(data), True)
    return writer.finish()


def deflate(data, level):
    """Compress `data` at `level` 0..9 exactly as judgment_store's _deflate."""
    data = bytes(data)
    if not isinstance(level, int) or level < 0 or level > 9:
        raise ValueError("level outside 0-9")
    if level == 0:
        return deflate_stored_only(data)

    reduce_at, lazy_below, sufficient, chain_bound = LEVELS[level]
    n = len(data)
    writer = BitWriter()
    chains = Chains(data)
    block = BlockBuffer(data, writer)

    p = 0
    while p < n:
        length, distance = find_match(chains, p, chain_bound, sufficient)
        if length == 0:
            block.literal(p)
            p += 1
        elif lazy_below is None:
            # Levels 1-3 match greedily.
            block.match(p, length, distance)
            p += length
        else:
            # Levels 4-9: "a match shorter than the lazy length is deferred
            # while the next position has a strictly longer match; the
            # deferred byte becomes a literal. The second search starts from
            # the first match's length and examines a quarter of the chain
            # bound when that length reaches the reduction length."
            while length < lazy_below and p + 1 + MIN_MATCH <= n:
                bound = chain_bound // 4 if length >= reduce_at else chain_bound
                chains.insert_below(p + 1)
                next_length, next_distance = chains.longest_match(
                    p + 1, length, bound, sufficient)
                if next_length <= length:
                    break
                block.literal(p)          # deferred byte; a match is pending
                p += 1
                length, distance = next_length, next_distance
            block.match(p, length, distance)
            p += length
        # "A block ends after 16,383 symbols, unless a deferred match is
        # pending, or at the end of the input."
        if block.full() and p < n:
            block.flush(final=False)

    block.flush(final=True)
    return writer.finish()


# ---------------------------------------------------------------------------
# Fixture check
# ---------------------------------------------------------------------------

def check_fixtures(corpus):
    corpus = Path(corpus)
    fixtures = sorted(corpus.glob("deflate_*.mojo-*.deflate"))
    passed = 0
    failed = []
    for path in fixtures:
        stem, level_part = path.name[:-len(".deflate")].rsplit(".mojo-", 1)
        level = int(level_part)
        plain = (corpus / (stem + ".bin")).read_bytes()
        expected = path.read_bytes()
        actual = deflate(plain, level)
        inflater = zlib.decompressobj(-15)
        inflated = inflater.decompress(actual) + inflater.flush()
        ok_inflate = (inflated == plain and inflater.eof
                      and inflater.unused_data == b"")
        if actual == expected and ok_inflate:
            passed += 1
        else:
            failed.append((path.name, len(expected), len(actual), ok_inflate))
    return passed, len(fixtures), failed


def main(argv):
    corpus = argv[1] if len(argv) > 1 else Path(__file__).resolve().parents[1] / "corpus"
    began = time.perf_counter()
    passed, total, failed = check_fixtures(corpus)
    elapsed = time.perf_counter() - began
    for name, want, got, ok_inflate in failed:
        print(f"FAIL {name}: expected {want} bytes, got {got} bytes, "
              f"inflates {'ok' if ok_inflate else 'WRONG'}")
    print(f"{passed}/{total} encoder fixtures pass ({elapsed:.2f} s)")
    return 0 if total > 0 and passed == total else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
