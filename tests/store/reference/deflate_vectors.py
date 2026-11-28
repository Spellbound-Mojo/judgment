"""Independent raw DEFLATE (RFC 1951) fixtures for the Store codec (zlib and a separate bit writer).

The corpus files share the prefix ``deflate_``:

- ``deflate_<name>.bin``: a plaintext, generated here from SplitMix64.
- ``deflate_<name>.zlib-<variant>.deflate``: Python ``zlib`` raw output
  (``wbits=-15``) at a fixed level and strategy.
- ``deflate_<name>.hand.deflate``: a valid stream written by the bit writer
  below, using block shapes zlib never emits (distance 32768, a single
  one-bit distance code, no distance codes, many small blocks).
- ``deflate_bad_<case>.deflate`` with ``.expect``: a malformed stream and its
  exact ``StoreErrorKind`` and byte offset.
- ``deflate_<name>.mojo-<level>.deflate``: outputs of the Store encoder,
  written by ``test_deflate.mojo`` compiled with ``-D DEFLATE_FIXTURES=write``.

Without ``--check`` the script writes every fixture except the encoder outputs.
With ``--check`` it requires the plaintexts and hand-written streams to be
byte-identical, and requires zlib to decode every zlib and encoder stream to
exactly its plaintext with no unused input. Recompression is not compared:
other zlib versions may choose different, equally valid encodings.
"""
import argparse
import zlib
from pathlib import Path

MASK = (1 << 64) - 1


class SplitMix64:
    def __init__(self, seed):
        self.state = seed

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n

    def bytes(self, n):
        return bytes(self.next() & 0xFF for _ in range(n))


def plaintexts():
    words = [b"theorem", b"proof", b"term", b"type", b"lambda", b"forall", b"exists", b"bool", b"nat", b"eq",
             b"refl", b"trans", b"beta", b"abs", b"comb", b"inst", b"assume", b"deduct", b"mp", b"const"]
    rng = SplitMix64(1)
    text = bytearray()
    while len(text) < 16000:
        text += words[rng.below(len(words))] + (b"\n" if rng.below(9) == 0 else b" ")
    rng = SplitMix64(2)
    records = bytearray()
    for i in range(1500):
        tag = rng.below(6)
        name = words[rng.below(len(words))]
        records += bytes([tag]) + i.to_bytes(4, "little") + rng.below(1 << 12).to_bytes(4, "little")
        records += len(name).to_bytes(2, "little") + name
    window = SplitMix64(4).bytes(33000)
    far = SplitMix64(5).bytes(258)
    return {**{
        "empty": b"",
        "byte": b"\x5a",
        "text": bytes(text),
        "records": bytes(records),
        "random": SplitMix64(3).bytes(4096),
        "runs": b"\x00" * 40000 + b"\x01\x02" * 13000,
        "window": window + window[1000:1600],
        "far": far + b"\x00" * (32768 - 258) + far,
    }, **encoder_plaintexts(bytes(text))}


# Distance code bases (RFC 1951, section 3.2.5), for `deep`.
DISTANCE_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769,
                 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
DISTANCE_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]


def deep():
    """A block whose distance code needs more than 15 bits without the limit.

    32,768 random bytes, then 4-byte copies of earlier chunks at distances in
    codes 12-29 with frequencies 1, 1, 3, 5, 9, ... (each the sum of the two
    before plus one, so the optimal code is a chain 17 deep), in an order drawn
    from SplitMix64(11). A copy's source is the newest occurrence of its bytes
    and never follows the previous copy's source, so the matcher finds exactly
    that distance; all copies fall in one block.
    """
    rng = SplitMix64(11)
    codes = range(12, 30)
    weights = [1, 1]
    while len(weights) < len(codes):
        weights.append(weights[-1] + weights[-2] + 1)
    schedule = [c for c, w in zip(codes, weights) for _ in range(w)]
    for i in range(len(schedule) - 1, 0, -1):
        j = rng.below(i + 1)
        schedule[i], schedule[j] = schedule[j], schedule[i]
    out = bytearray(SplitMix64(12).bytes(32768))
    newest = [True] * (len(out) // 4)
    last = -9
    for c in schedule:
        low = DISTANCE_BASE[c]
        high = min(low + (1 << DISTANCE_EXTRA[c]) - 1, 32767)
        k = (len(out) - high + 3) // 4
        while not newest[k] or k == last + 1:
            k += 1
        assert len(out) - 4 * k >= low
        newest[k] = False
        newest.append(True)
        last = k
        out += out[4 * k:4 * k + 4]
    return bytes(out)


def encoder_plaintexts(text):
    """Inputs for the encoder's paths that the first six miss (compression.md, Fixtures)."""
    return {
        # Text, 50,000 random bytes, and text again: three or more blocks with a
        # stored one between dynamic ones, and two stored blocks at level 0.
        "mixed": text + SplitMix64(6).bytes(50000) + text[:9000],
        # The 15-bit limit binds on the distance code at levels 2-9.
        "deep": deep(),
        # 30 literals of 9 fixed bits and no match: stored, fixed and dynamic
        # are each 280 bits, so the block is stored.
        "tie_three": bytes(range(144, 174)),
        # Fixed and dynamic tie, both below stored: the block is fixed.
        "tie_fixed": bytes.fromhex("06050805020004050606070a0a000008040809020704060a"),
        # Stored and dynamic tie, below fixed: the block is stored.
        "tie_stored": bytes.fromhex(
            "aab4a8a6ada9b3aebbb16cb8a2b739b7ac38ad9fdeb1a9d7b69bb1a4a8afadaba993acb7a29d14a8aa9da6a1aea39fac"
            "b4b1b4b433aaa337aab7a9a4abacc09f6e389ea1ab3cb7a5b8049db0ab6ce5aa4bc9b7b5a8b7b1b7b5b0aea5aab6aea5"
            "b43929b80bfeaad0c9a1b3a7058db7b3b89caab1b8adaaa3ffbaad9faca7a1a5a92c9db79f35b7b1753e41aca34340aa"
            "af46aa1bb39e9da570a7aaa2a4b2aca054ade1afafa453bef4afb59d9eaa22b0b1a8d9a39d94b0b628a9a5aeb9d7a8a6"
            "b4b666b4b0ab"),
    }


ZLIB = {
    "stored": (0, zlib.Z_DEFAULT_STRATEGY),
    "fast": (1, zlib.Z_DEFAULT_STRATEGY),
    "default": (zlib.Z_DEFAULT_COMPRESSION, zlib.Z_DEFAULT_STRATEGY),
    "best": (9, zlib.Z_DEFAULT_STRATEGY),
    "fixed": (6, zlib.Z_FIXED),
    "huffman": (6, zlib.Z_HUFFMAN_ONLY),
    "rle": (6, zlib.Z_RLE),
}

# Large incompressible plaintexts are encoded only where they exercise something new.
VARIANTS = {"window": ("default",), "far": (), "runs": ("stored", "default", "fixed", "rle"),
            "mixed": ("default",), "deep": ("default",), "tie_three": ("default",), "tie_fixed": ("default",),
            "tie_stored": ("default",)}

# The pinned outputs of the Store encoder, `deflate_<name>.mojo-<level>.deflate`
# (test_deflate.mojo writes them with -D DEFLATE_FIXTURES=write).
MOJO_FIXTURES = (
    *((name, level) for name in ("empty", "byte", "text", "records", "random", "runs") for level in (0, 1, 6, 9)),
    *((name, level) for name in ("text", "records") for level in (2, 3, 4, 5, 7, 8)),
    *(("mixed", level) for level in range(10)),
    *(("deep", level) for level in (1, 2, 5, 9)),
    *((name, level) for name in ("tie_three", "tie_fixed", "tie_stored") for level in (1, 6, 9)),
)


def zlib_raw(data, level, strategy):
    c = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy)
    return c.compress(data) + c.flush()


def zlib_inflate(stream):
    d = zlib.decompressobj(-15)
    out = d.decompress(stream)
    assert d.eof and not d.unused_data, "stream is incomplete or has trailing input"
    return out


class Bits:
    """A least-significant-bit-first writer (RFC 1951 section 3.1.1)."""

    def __init__(self):
        self.bits = []

    def put(self, value, n):
        self.bits += [(value >> i) & 1 for i in range(n)]

    def code(self, code, n):
        # Huffman codes are packed starting with their most significant bit.
        self.bits += [(code >> (n - 1 - i)) & 1 for i in range(n)]

    def offset(self):
        return len(self.bits) // 8

    def align(self):
        while len(self.bits) % 8:
            self.bits.append(0)

    def raw(self, data):
        self.align()
        for byte in data:
            self.put(byte, 8)

    def data(self):
        padded = self.bits + [0] * (-len(self.bits) % 8)
        return bytes(sum(padded[i + j] << j for j in range(8)) for i in range(0, len(padded), 8))


def canonical(lengths):
    """RFC 1951 section 3.2.2 canonical codes for a list of code lengths."""
    count = [0] * 16
    for n in lengths:
        count[n] += 1
    count[0] = 0
    code, following = 0, [0] * 16
    for bits in range(1, 16):
        code = (code + count[bits - 1]) << 1
        following[bits] = code
    codes = []
    for n in lengths:
        codes.append(following[n] if n else None)
        if n:
            following[n] += 1
    return codes


def fixed_literal(w, symbol):
    if symbol < 144:
        w.code(0x30 + symbol, 8)
    elif symbol < 256:
        w.code(0x190 + symbol - 144, 9)
    elif symbol < 280:
        w.code(symbol - 256, 7)
    else:
        w.code(0xC0 + symbol - 280, 8)


LENGTH_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]
LENGTH_EXTRA = [0] * 8 + [1] * 4 + [2] * 4 + [3] * 4 + [4] * 4 + [5] * 4 + [0]
DISTANCE_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049,
                 3073, 4097, 6145, 8193, 12289, 16385, 24577]
DISTANCE_EXTRA = [0, 0, 0, 0] + [i // 2 for i in range(2, 28)]
ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]
# A complete code-length code: symbols 0-12 have four bits, 13-18 five (13/16 + 6/32 = 1).
CL_LENGTHS = [4] * 13 + [5] * 6
CL_CODES = canonical(CL_LENGTHS)


def fixed_match(w, length, distance):
    index = max(i for i in range(29) if LENGTH_BASE[i] <= length)
    fixed_literal(w, 257 + index)
    w.put(length - LENGTH_BASE[index], LENGTH_EXTRA[index])
    code = max(i for i in range(30) if DISTANCE_BASE[i] <= distance)
    w.code(code, 5)
    w.put(distance - DISTANCE_BASE[code], DISTANCE_EXTRA[code])


def dynamic_header(w, final, literal, distance, sequence=None):
    """Write a dynamic block header; `sequence` overrides the plain code-length symbols.

    Returns the byte offsets of the HLIT field, the code-length code lengths and the code-length sequence.
    """
    w.put(final, 1)
    w.put(2, 2)
    header = w.offset()
    w.put(len(literal) - 257, 5)
    w.put(len(distance) - 1, 5)
    w.put(19 - 4, 4)
    lengths_at = w.offset()
    for symbol in ORDER:
        w.put(CL_LENGTHS[symbol], 3)
    sequence_at = w.offset()
    for symbol, extra, n in sequence if sequence is not None else [(v, 0, 0) for v in literal + distance]:
        w.code(CL_CODES[symbol], CL_LENGTHS[symbol])
        w.put(extra, n)
    return header, lengths_at, sequence_at


def hand_streams(texts):
    """Valid streams outside zlib's output repertoire, each with its plaintext name."""
    # A stored block, then zeros copied from distance one, then a match reaching exactly 32768 bytes back.
    far = texts["far"]
    w = Bits()
    w.put(0, 1)
    w.put(0, 2)
    w.raw((259).to_bytes(2, "little") + (259 ^ 0xFFFF).to_bytes(2, "little") + far[:259])
    w.put(1, 1)
    w.put(1, 2)
    zeros = 32768 - 259
    while zeros > 0:
        length = min(258, zeros) if zeros - min(258, zeros) not in (1, 2) else zeros - 3
        fixed_match(w, length, 1)
        zeros -= length
    fixed_match(w, 258, 32768)
    fixed_literal(w, 256)
    far = w.data()

    # Literals only, with a single one-bit distance code that is never used, then with no distance codes.
    text = texts["byte"]
    w = Bits()
    literal = [0] * 257
    literal[text[0]] = 1
    literal[256] = 1
    dynamic_header(w, 0, literal, [1])
    w.code(canonical(literal)[text[0]], 1)
    w.code(canonical(literal)[256], 1)
    dynamic_header(w, 1, literal, [0])
    w.code(canonical(literal)[256], 1)
    single = w.data()

    # Many small fixed and stored blocks, with overlapping matches across block boundaries.
    runs = texts["runs"]
    w = Bits()
    position = 0
    block = 0
    while position < len(runs):
        size = min(len(runs) - position, 997 + 13 * block)
        if block % 3 == 2:
            w.put(0, 1)
            w.put(0, 2)
            part = runs[position:position + size]
            w.raw(len(part).to_bytes(2, "little") + (len(part) ^ 0xFFFF).to_bytes(2, "little") + part)
        else:
            w.put(0, 1)
            w.put(1, 2)
            at = position
            while at < position + size:
                if at >= 2 and at + 3 <= position + size:
                    length = min(258, position + size - at)
                    distance = 1 if runs[at] == 0 and runs[at - 1] == 0 else 2
                    if runs[at:at + length] == (runs[at - distance:at] * 258)[:length]:
                        fixed_match(w, length, distance)
                        at += length
                        continue
                fixed_literal(w, runs[at])
                at += 1
            fixed_literal(w, 256)
        position += size
        block += 1
    w.put(1, 1)
    w.put(1, 2)
    fixed_literal(w, 256)
    blocks = w.data()
    return {"far": far, "byte": single, "runs": blocks}


def bad_streams():
    """Malformed streams with the exact error each must produce."""
    def fixed(final=1):
        w = Bits()
        w.put(final, 1)
        w.put(1, 2)
        return w

    yield "empty", b"", "FORMAT 0"
    yield "reserved", bytes([0x07]), "FORMAT 0"
    w = Bits()
    w.put(1, 1)
    w.put(0, 2)
    w.raw(b"\x05\x00\x00\x00hello")
    yield "stored_complement", w.data(), "FORMAT 1"
    w = Bits()
    w.put(1, 1)
    w.put(0, 2)
    w.raw(b"\x05\x00\xfa\xffhel")
    yield "stored_truncated", w.data(), f"FORMAT {len(w.data())}"
    w = Bits()
    w.put(1, 1)
    w.put(0, 2)
    w.raw(b"\x05\x00")
    yield "stored_header_truncated", w.data(), f"FORMAT {len(w.data())}"

    def header_only(literals, distances):
        w = Bits()
        w.put(1, 1)
        w.put(2, 2)
        w.put(literals - 257, 5)
        w.put(distances - 1, 5)
        w.put(15, 4)
        for _ in range(19):
            w.put(4, 3)
        return w.data()

    yield "too_many_literals", header_only(287, 1), "FORMAT 0"
    yield "too_many_distances", header_only(257, 31), "FORMAT 0"

    def code_lengths(lengths):
        w = Bits()
        w.put(1, 1)
        w.put(2, 2)
        w.put(0, 5)
        w.put(0, 5)
        w.put(15, 4)
        at = w.offset()
        for symbol in ORDER:
            w.put(lengths[symbol], 3)
        w.put(0, 64)
        return w.data(), at

    data, at = code_lengths([1] * 19)
    yield "lengths_oversubscribed", data, f"FORMAT {at}"
    data, at = code_lengths([1] + [0] * 18)
    yield "lengths_incomplete", data, f"FORMAT {at}"

    def dynamic(literal, distance, sequence=None, tail=b""):
        w = Bits()
        offsets = dynamic_header(w, 1, literal, distance, sequence)
        w.put(0, 32)
        return w.data() + tail, offsets[2]

    eob = [8] * 256 + [8]
    data, at = dynamic(eob, [1])
    yield "literal_oversubscribed", data, f"FORMAT {at}"
    data, at = dynamic([9] * 257, [1])
    yield "literal_incomplete", data, f"FORMAT {at}"
    data, at = dynamic([8] * 256 + [0], [1])
    yield "missing_end_of_block", data, f"FORMAT {at}"
    data, at = dynamic([1] + [0] * 255 + [1], [2, 2])
    yield "distance_incomplete", data, f"FORMAT {at}"
    data, at = dynamic([1] + [0] * 255 + [1], [1, 1, 1])
    yield "distance_oversubscribed", data, f"FORMAT {at}"
    data, at = dynamic([1] + [0] * 255 + [1], [1], [(16, 0, 2)])
    yield "repeat_at_start", data, f"FORMAT {at}"
    # A zero run of 138, then 120 more, overruns the 258 lengths by two.
    w = Bits()
    _, _, sequence_at = dynamic_header(w, 1, [0] * 257, [1], [])
    w.code(CL_CODES[18], CL_LENGTHS[18])
    w.put(127, 7)
    repeat_at = w.offset()
    w.code(CL_CODES[18], CL_LENGTHS[18])
    w.put(111, 7)
    w.put(0, 32)
    yield "repeat_overrun", w.data(), f"FORMAT {repeat_at}"

    # A single one-bit distance code is permitted, but the unassigned code 1 is not a distance.
    w = Bits()
    literal = [0] * 258
    literal[ord("a")] = 2
    literal[256] = 2
    literal[257] = 1
    dynamic_header(w, 1, literal, [1])
    codes = canonical(literal)
    w.code(codes[ord("a")], 2)
    w.code(codes[257], 1)
    at = w.offset()
    w.code(1, 1)
    yield "distance_unassigned_end", w.data(), f"FORMAT {at}"
    w.put(0, 16)
    yield "distance_unassigned", w.data(), f"FORMAT {at}"
    # With no distance codes, the first distance bit already identifies no code.
    w = Bits()
    dynamic_header(w, 1, literal, [0])
    w.code(codes[ord("a")], 2)
    w.code(codes[257], 1)
    at = w.offset()
    w.code(0, 1)
    yield "distance_empty_end", w.data(), f"FORMAT {at}"

    w = fixed()
    fixed_literal(w, ord("a"))
    at = w.offset()
    fixed_literal(w, 257)
    distance_at = w.offset()
    w.code(1, 5)
    fixed_literal(w, 256)
    yield "distance_too_far", w.data(), f"FORMAT {distance_at}"
    assert at <= distance_at
    w = fixed()
    fixed_literal(w, ord("a"))
    at = w.offset()
    fixed_literal(w, 286)
    fixed_literal(w, 256)
    yield "literal_286", w.data(), f"FORMAT {at}"
    w = fixed()
    fixed_literal(w, ord("a"))
    at = w.offset()
    fixed_literal(w, 287)
    fixed_literal(w, 256)
    yield "literal_287", w.data(), f"FORMAT {at}"
    for code in (30, 31):
        w = fixed()
        fixed_literal(w, ord("a"))
        fixed_literal(w, 257)
        at = w.offset()
        w.code(code, 5)
        fixed_literal(w, 256)
        yield f"distance_{code}", w.data(), f"FORMAT {at}"
    w = fixed(final=0)
    fixed_literal(w, ord("a"))
    fixed_literal(w, 256)
    yield "no_final_block", w.data(), f"FORMAT {len(w.data())}"
    w = fixed()
    for byte in b"truncated":
        fixed_literal(w, byte)
    yield "huffman_truncated", w.data(), f"FORMAT {len(w.data())}"
    w = fixed()
    fixed_literal(w, ord("a"))
    fixed_literal(w, 256)
    valid = w.data()
    yield "trailing_byte", valid + b"\x00", f"FORMAT {len(valid)}"
    yield "trailing_stream", valid + valid, f"FORMAT {len(valid)}"


def fixtures():
    """Every generated corpus file: (file name, bytes)."""
    texts = plaintexts()
    for name, data in texts.items():
        yield f"deflate_{name}.bin", data
        for variant, (level, strategy) in ZLIB.items():
            if variant not in VARIANTS.get(name, ZLIB):
                continue
            yield f"deflate_{name}.zlib-{variant}.deflate", zlib_raw(data, level, strategy)
    for name, stream in hand_streams(texts).items():
        yield f"deflate_{name}.hand.deflate", stream
    for name, data, expected in bad_streams():
        yield f"deflate_bad_{name}.deflate", data
        yield f"deflate_bad_{name}.expect", (expected + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1] / "corpus"
    texts = plaintexts()
    count = 0
    for name, content in fixtures():
        path = root / name
        if ".zlib-" in name:
            assert zlib_inflate(content) == texts[name[len("deflate_"):name.index(".")]], name
            if args.check:
                assert zlib_inflate(path.read_bytes()) == texts[name[len("deflate_"):name.index(".")]], path
            else:
                path.write_bytes(content)
        elif args.check:
            assert path.read_bytes() == content, path
        else:
            path.write_bytes(content)
        if ".hand." in name:
            assert zlib_inflate(content) == texts[name[len("deflate_"):name.index(".")]], name
        if name.startswith("deflate_bad_") and name.endswith(".deflate"):
            try:
                zlib_inflate(content)
            except (zlib.error, AssertionError):
                pass
            else:
                raise AssertionError(f"zlib accepts the malformed {name}")
        count += 1
    encoded = 0
    if args.check:
        for name, level in MOJO_FIXTURES:
            path = root / f"deflate_{name}.mojo-{level}.deflate"
            assert zlib_inflate(path.read_bytes()) == texts[name], path
            encoded += 1
    print(f"{count} deflate fixtures and {encoded} encoder outputs verified")


if __name__ == "__main__":
    main()
