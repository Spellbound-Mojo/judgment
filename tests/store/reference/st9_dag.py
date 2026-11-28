"""Independent ST9 proof-DAG encoder: blocks, directory, Merkle root and export table (ST9.3 to ST9.6).

Written from ``docs/content/store/spec/st9-dag.md`` and TD1.8's layout table,
using only the standard library and ``store_deflate`` (the reference of the
Store's level-6 DEFLATE), so its bytes can be compared exactly.

The fixtures share the prefix ``st9_`` in ``tests/store/corpus``.
``test_st9_codec.mojo`` writes them when compiled with ``-D ST9_FIXTURES=write``:

- ``<name>.rows``: the input rows. It holds the varints imports, declarations,
  block size and N. Then each row has its tag byte, a varint operand count
  and its operands as varints, in ST9.3's field order: absolute row numbers,
  explicit counts, and 2**64 - 1 for an absent optional reference. A POOL
  row's bytes follow its operands;
- ``<name>.directory`` and ``<name>.blocks``: sections 5 and 8;
- ``example.exports``: section 10's content for two fixed entries.

``test_st9_library.mojo`` writes ``chain_<k>.jlp`` with the same define: the
partition files of the core article written in sub-partitions of 128 bytes,
a chain whose later sub-partitions reference the earlier ones' rows by
number (ST9.1).

``--check`` encodes every input here and requires sections 5, 8 and 10 to
be byte-identical. It then inflates the streams with zlib and decodes them
back to the exact input rows. It decodes the chain's sub-partitions in
order, each after the rows of the ones before it, and requires sections 5
and 8 of each to encode again byte for byte.
"""
import argparse
import hashlib
import sys
import zlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from store_deflate import deflate  # noqa: E402

NONE = (1 << 64) - 1
STREAMS = 16
(TAG, COUNT, CHILD, ATOM, DECLREF, BYTES, SETITEM, AUX,
 PREMISE, ARG, CONC, HYPS, DEPS, CTX, SIG, HOME) = range(STREAMS)

# Kinds a reference field may require (TD1.7).
NODE, CLASS, POOL, LOCAL, CONTEXT, HSET, DSET, THEORY, DECL, PROOF, HEAD, OWN = range(12)

# TD1.8: sequent and declaration kinds; authoring kinds are 0x40 + RuleTag code.
CORE_LAYOUTS = {
    0x00: "R", 0x01: "J", 0x02: "JJ", 0x03: "JJ?R;", 0x04: "LJ", 0x05: "R", 0x06: "R",
    0x07: "JJ", 0x08: "JJ", 0x09: "JJ", 0x0A: "J*TT;*LR;",
    0x10: "DN", 0x11: "JD", 0x12: "DN", 0x13: "DN", 0x14: "DN", 0x15: "DN", 0x16: "DN",
    0x17: "TD", 0x18: "DN", 0x19: "DN", 0x20: "J",
}
AUTHORING = [
    "CH", "CD*T;*R;", "C", "HJ", "JJ", "JJ", "J", "J", "JR", "RJ", "JJJ", "JR", "LJ", "JR",
    "CR", "J", "JJ", "J*J;", "LJ", "RJJ", "JR*D;", "JC*LR;*HJ;", None, "JC", "J", None, "CTD", "JT",
]


def layout(code):
    if code in CORE_LAYOUTS:
        return CORE_LAYOUTS[code]
    if 0x40 <= code < 0x40 + len(AUTHORING):
        return AUTHORING[code - 0x40]
    return None


def kind_ok(tag, kind):
    if kind == NODE:
        return tag <= 0x09
    if kind == CLASS:
        return tag == 0x09
    if kind == DECL:
        return tag in (0x16, 0x17)
    if kind == HEAD:
        return tag in (0x16, 0x17, 0x18)
    if kind == OWN:
        return tag == 0x16
    if kind == PROOF:
        return tag >= 0x80
    return tag == {POOL: 0x10, LOCAL: 0x11, CONTEXT: 0x12, HSET: 0x13, DSET: 0x14, THEORY: 0x15}[kind]


def varint(value):
    out = bytearray()
    while value >= 0x80:
        out.append((value & 0x7F) | 0x80)
        value >>= 7
    out.append(value)
    return bytes(out)


def zigzag(x):
    """ST8.2's map on a signed 64-bit value."""
    x = ((x + (1 << 63)) % (1 << 64)) - (1 << 63)
    return (2 * x) if x >= 0 else (-2 * x - 1)


def unzigzag(v):
    return (v >> 1) if v % 2 == 0 else -(v >> 1) - 1


class Rows:
    def __init__(self):
        self.tags, self.ops, self.data = [], [], []


def read_rows(blob):
    at = 0

    def take():
        nonlocal at
        value, shift = 0, 0
        while True:
            b = blob[at]
            at += 1
            value |= (b & 0x7F) << shift
            if b < 0x80:
                return value
            shift += 7

    imports, declarations, block_bytes, n = take(), take(), take(), take()
    rows = Rows()
    for _ in range(n):
        tag = blob[at]
        at += 1
        ops = [take() for _ in range(take())]
        data = b""
        if tag == 0x10:
            data = bytes(blob[at:at + ops[0]])
            at += ops[0]
        rows.tags.append(tag)
        rows.ops.append(ops)
        rows.data.append(data)
    assert at == len(blob)
    return rows, imports, declarations, block_bytes


# ---------------------------------------------------------------------------
# Encoding.


class Writer:
    """One block's streams and its delta state; reads operands of row `s` in order."""

    def __init__(self, rows, imports, declarations):
        self.rows, self.imports, self.declarations = rows, imports, declarations
        self.reset()

    def reset(self):
        self.streams = [bytearray() for _ in range(STREAMS)]
        self.prev = [0] * STREAMS
        self.positions = [-1, -1]

    def next(self):
        v = self.ops[self.at]
        self.at += 1
        return v

    def ref(self, r, kind):
        assert r < self.s and kind_ok(self.rows.tags[r], kind), (self.s, r, kind)
        return r

    def put(self, stream, value):
        self.streams[stream] += varint(value)

    def back(self, stream, kind):
        self.put(stream, self.s - self.ref(self.next(), kind) - 1)

    def opt_back(self, stream, kind):
        v = self.next()
        self.put(stream, 0 if v == NONE else self.s - self.ref(v, kind))

    def delta(self, stream, kind):
        r = self.ref(self.next(), kind)
        self.put(stream, zigzag(r - self.prev[stream]))
        self.prev[stream] = r

    def value(self, stream, limit):
        v = self.next()
        assert v <= limit
        self.put(stream, v)
        return v

    def count(self, minimum):
        v = self.next()
        assert minimum <= v < 1 << 32
        self.put(COUNT, v)
        return v

    def set(self, n, kind):
        last = None
        for _ in range(n):
            r = self.ref(self.next(), kind)
            self.put(SETITEM, self.s - r - 1 if last is None else r - last - 1)
            assert last is None or r > last
            last = r

    def position(self, which):
        p = self.next()
        assert p < (self.declarations if which == 0 else self.imports)
        self.put(AUX, zigzag(p - self.positions[which] - 1))
        self.positions[which] = p

    def letter(self, c):
        if c == "J":
            self.back(PREMISE, PROOF)
        elif c in "RT":
            self.back(ARG, NODE)
        elif c == "L":
            self.back(ARG, LOCAL)
        elif c in "CH":
            self.back(ARG, CONTEXT)
        elif c == "D":
            self.delta(DECLREF, DECL)
        else:
            self.value(COUNT, (1 << 32) - 1)

    def row(self, s):
        self.s, self.ops, self.at = s, self.rows.ops[s], 0
        tag = self.rows.tags[s]
        self.streams[TAG].append(tag)
        if tag == 0x00:
            self.value(ATOM, (1 << 32) - 1)
        elif tag == 0x01:
            self.back(ATOM, LOCAL)
        elif tag in (0x02, 0x03):
            for _ in range(tag):
                self.back(CHILD, NODE)
        elif tag == 0x04:
            for _ in range(self.count(2)):
                self.back(CHILD, NODE)
        elif tag == 0x05:
            self.back(ATOM, POOL)
            for _ in range(self.count(0)):
                self.back(CHILD, CLASS)
        elif tag in (0x06, 0x07):
            self.delta(DECLREF, HEAD)
            for _ in range(self.count(0)):
                self.back(CHILD, NODE)
        elif tag == 0x08:
            self.delta(DECLREF, HEAD)
            self.back(ATOM, POOL)
        elif tag == 0x09:
            self.delta(DECLREF, HEAD)
        elif tag == 0x10:
            n = self.count(0)
            assert len(self.rows.data[s]) == n
            self.streams[BYTES] += self.rows.data[s]
        elif tag == 0x11:
            # Its type and its name, both required; its parent is the next row's, its fix frame's (ST9.3).
            self.back(AUX, NODE)
            self.back(AUX, POOL)
        elif tag == 0x12:
            self.opt_back(AUX, CONTEXT)
            entry = self.value(AUX, 2)
            self.back(AUX, THEORY)
            if entry == 1:
                # A fix frame follows its LOCAL row (ST9.2): back-distance 0.
                assert self.ops[self.at] == s - 1
                self.back(AUX, LOCAL)
            elif entry == 2:
                self.back(AUX, NODE)
        elif tag == 0x13:
            self.set(self.count(0), NODE)
        elif tag == 0x14:
            counts = [self.count(0) for _ in range(4)]
            for n, kind in zip(counts, (DECL, NODE, LOCAL, CONTEXT)):
                self.set(n, kind)
        elif tag == 0x15:
            n = self.count(0)
            self.set(n, DECL)
            if n >= 2:
                # An extension (0), a merge (1) or a join (2), and a join's ambient theory (ST9.2).
                kind = self.value(AUX, 2)
                if kind == 2:
                    self.back(AUX, THEORY)
        elif tag == 0x16:
            self.position(0)
        elif tag == 0x17:
            self.position(1)
            self.value(AUX, (1 << 32) - 1)
        elif tag == 0x18:
            self.back(AUX, OWN)
            assert self.value(AUX, (1 << 32) - 1) >= 1
        else:
            grammar = layout(tag - 0x80)
            assert tag >= 0x80 and grammar is not None, tag
            i = 0
            while i < len(grammar):
                if grammar[i] in "*?":
                    end = grammar.index(";", i)
                    n = self.count(0) if grammar[i] == "*" else self.value(COUNT, 1)
                    for _ in range(n):
                        for c in grammar[i + 1:end]:
                            self.letter(c)
                    i = end + 1
                else:
                    self.letter(grammar[i])
                    i += 1
            self.back(CONC, NODE)
            for stream, kind in ((HYPS, HSET), (DEPS, DSET), (CTX, CONTEXT), (SIG, THEORY), (HOME, THEORY)):
                self.delta(stream, kind)
        assert self.at == len(self.ops), (s, self.at, len(self.ops))

    def close(self, rows):
        out = bytearray(varint(rows))
        packed = []
        for raw in self.streams:
            z = deflate(bytes(raw), 6) if raw else b""
            out += varint(len(raw)) + varint(len(z))
            packed.append(z)
        for z in packed:
            out += z
        self.reset()
        return bytes(out)


def merkle(digests):
    """RFC 6962, section 2.1, by its recursive definition."""
    if not digests:
        return hashlib.sha256(b"").digest()
    if len(digests) == 1:
        return digests[0]
    k = 1
    while k * 2 < len(digests):
        k *= 2
    return hashlib.sha256(b"\x01" + merkle(digests[:k]) + merkle(digests[k:])).digest()


def encode(rows, imports, declarations, block_bytes, base=0):
    """Sections 8 and 5 of rows `base` to the last. A sub-partition of a chain (ST9.1) passes the chain's earlier
    rows as rows 0 to `base` - 1, which its references may name."""
    w = Writer(rows, imports, declarations)
    blocks, entries, first = [], [], base
    n = len(rows.tags)
    for s in range(base, n):
        w.row(s)
        if sum(len(x) for x in w.streams) >= block_bytes or s == n - 1:
            block = w.close(s + 1 - first)
            blocks.append(block)
            entries.append((s + 1 - first, block))
            first = s + 1
    digests = [hashlib.sha256(b"\x00" + b).digest() for b in blocks]
    directory = bytearray(varint(n - base) + varint(len(blocks)))
    for (count, block), digest in zip(entries, digests):
        directory += varint(count) + varint(len(block)) + digest
    directory += merkle(digests)
    return bytes(directory), b"".join(blocks)


def encode_exports(entries):
    out = bytearray(varint(len(entries)))
    for name, sid, declaration, proof, provenance in entries:
        out += varint(len(name.encode())) + name.encode() + sid + varint(declaration) + varint(proof)
        if provenance is None:
            out.append(0)
        else:
            out.append(1)
            for text in provenance:
                out += varint(len(text.encode())) + text.encode()
    return bytes(out)


EXAMPLE_EXPORTS = [
    ("demo.tt", b"\xab" * 32, 0, 16, None),
    ("demo.uu", b"\xcd" * 32, 0, 13, ("article", "cmd 7")),
]


# ---------------------------------------------------------------------------
# Decoding this encoder's own streams back to rows (the round trip of --check).


def decode(directory, blocks, imports, declarations, prior=None):
    """The rows of sections 5 and 8; for a sub-partition, after the chain's earlier rows `prior` (ST9.1)."""
    at = 0

    def take(data):
        nonlocal at
        value, shift = 0, 0
        while True:
            b = data[at]
            at += 1
            value |= (b & 0x7F) << shift
            if b < 0x80:
                return value
            shift += 7

    n, count = take(directory), take(directory)
    sizes = []
    for _ in range(count):
        sizes.append((take(directory), take(directory)))
        at += 32
    rows, offset = Rows(), 0
    if prior is not None:
        rows.tags, rows.ops, rows.data = list(prior.tags), list(prior.ops), list(prior.data)
    base = len(rows.tags)
    for block_rows, length in sizes:
        block = blocks[offset:offset + length]
        offset += length
        at = 0
        _ = take(block)
        lengths = [(take(block), take(block)) for _ in range(STREAMS)]
        streams = []
        for raw, z in lengths:
            data = zlib.decompress(block[at:at + z], -15) if z else b""
            assert len(data) == raw
            streams.append(data)
            at += z
        decode_block(streams, block_rows, rows, imports, declarations)
    assert len(rows.tags) == base + n
    return rows


def decode_block(streams, count, rows, imports, declarations):
    pos = [0] * STREAMS
    prev = [0] * STREAMS
    positions = [-1, -1]

    def take(stream):
        value, shift = 0, 0
        while True:
            b = streams[stream][pos[stream]]
            pos[stream] += 1
            value |= (b & 0x7F) << shift
            if b < 0x80:
                return value
            shift += 7

    for _ in range(count):
        s = len(rows.tags)
        tag = streams[TAG][pos[TAG]]
        pos[TAG] += 1
        ops, data = [], b""

        def back(stream):
            ops.append(s - 1 - take(stream))

        def opt_back(stream):
            v = take(stream)
            ops.append(NONE if v == 0 else s - v)

        def delta(stream):
            prev[stream] += unzigzag(take(stream))
            ops.append(prev[stream])

        def value(stream):
            ops.append(take(stream))
            return ops[-1]

        def sorted_set(n):
            last = None
            for _ in range(n):
                v = take(SETITEM)
                last = s - 1 - v if last is None else last + 1 + v
                ops.append(last)

        def letter(c):
            if c == "J":
                back(PREMISE)
            elif c in "RTLCH":
                back(ARG)
            elif c == "D":
                delta(DECLREF)
            else:
                value(COUNT)

        if tag == 0x00:
            value(ATOM)
        elif tag == 0x01:
            back(ATOM)
        elif tag in (0x02, 0x03):
            for _ in range(tag):
                back(CHILD)
        elif tag == 0x04:
            for _ in range(value(COUNT)):
                back(CHILD)
        elif tag == 0x05:
            back(ATOM)
            for _ in range(value(COUNT)):
                back(CHILD)
        elif tag in (0x06, 0x07):
            delta(DECLREF)
            for _ in range(value(COUNT)):
                back(CHILD)
        elif tag == 0x08:
            delta(DECLREF)
            back(ATOM)
        elif tag == 0x09:
            delta(DECLREF)
        elif tag == 0x10:
            n = value(COUNT)
            data = streams[BYTES][pos[BYTES]:pos[BYTES] + n]
            pos[BYTES] += n
        elif tag == 0x11:
            back(AUX)
            back(AUX)
        elif tag == 0x12:
            opt_back(AUX)
            entry = value(AUX)
            back(AUX)
            if entry:
                back(AUX)
        elif tag == 0x13:
            sorted_set(value(COUNT))
        elif tag == 0x15:
            n = value(COUNT)
            sorted_set(n)
            if n >= 2 and value(AUX) == 2:
                back(AUX)
        elif tag == 0x14:
            counts = [value(COUNT) for _ in range(4)]
            for n in counts:
                sorted_set(n)
        elif tag in (0x16, 0x17):
            which = 0 if tag == 0x16 else 1
            positions[which] += 1 + unzigzag(take(AUX))
            ops.append(positions[which])
            if tag == 0x17:
                value(AUX)
        elif tag == 0x18:
            back(AUX)
            value(AUX)
        else:
            grammar = layout(tag - 0x80)
            i = 0
            while i < len(grammar):
                if grammar[i] in "*?":
                    end = grammar.index(";", i)
                    for _ in range(value(COUNT)):
                        for c in grammar[i + 1:end]:
                            letter(c)
                    i = end + 1
                else:
                    letter(grammar[i])
                    i += 1
            back(CONC)
            for stream in (HYPS, DEPS, CTX, SIG, HOME):
                delta(stream)
        rows.tags.append(tag)
        rows.ops.append(ops)
        rows.data.append(bytes(data))
    assert all(pos[i] == len(streams[i]) for i in range(STREAMS))


def check(corpus):
    failures = 0
    for name in ("example", "synthetic"):
        rows, imports, declarations, block_bytes = read_rows((corpus / f"st9_{name}.rows").read_bytes())
        directory, blocks = encode(rows, imports, declarations, block_bytes)
        for suffix, mine in (("directory", directory), ("blocks", blocks)):
            theirs = (corpus / f"st9_{name}.{suffix}").read_bytes()
            if mine != theirs:
                failures += 1
                print(f"st9_{name}.{suffix}: differs ({len(mine)} vs {len(theirs)} bytes)")
        back = decode(directory, blocks, imports, declarations)
        if back.tags != rows.tags or back.ops != rows.ops or back.data != rows.data:
            failures += 1
            print(f"st9_{name}: own streams do not decode to the input rows")
        print(f"st9_{name}: {len(rows.tags)} rows, {len(directory)} + {len(blocks)} section bytes")
    exports = encode_exports(EXAMPLE_EXPORTS)
    if exports != (corpus / "st9_example.exports").read_bytes():
        failures += 1
        print("st9_example.exports: differs")
    failures += check_chain(corpus)
    return failures


def container_sections(data):
    """An ST1.3 container's sections by tag: the magic, the version, the termbank format, the commit's length and
    bytes, the kind and the count, then each section's tag (u32), length (u64) and payload."""
    assert data[:4] == b"JDGB"
    commit = int.from_bytes(data[12:16], "little")
    at = 16 + commit + 1
    count = int.from_bytes(data[at:at + 4], "little")
    at += 4
    out = {}
    for _ in range(count):
        tag = int.from_bytes(data[at:at + 4], "little")
        n = int.from_bytes(data[at + 4:at + 12], "little")
        out[tag] = data[at + 12:at + 12 + n]
        at += 12 + n
    return out


def check_chain(corpus):
    """Sections 5 and 8 of each ``st9_chain_<k>.jlp``, decoded after the earlier sub-partitions' rows and encoded
    again (ST9.1). Positions are not range-checked here: sections 1 and 2 are not decoded."""
    failures, prior, k = 0, Rows(), 0
    while (corpus / f"st9_chain_{k}.jlp").exists():
        sections = container_sections((corpus / f"st9_chain_{k}.jlp").read_bytes())
        base = len(prior.tags)
        rows = decode(sections[5], sections[8], 1 << 32, 1 << 32, prior)
        directory, blocks = encode(rows, 1 << 32, 1 << 32, 1 << 20, base)
        if directory != sections[5] or blocks != sections[8]:
            failures += 1
            print(f"st9_chain_{k}: sections 5 and 8 differ when encoded again")
        prior, k = rows, k + 1
    if k == 0:
        failures += 1
        print("st9_chain: no fixture")
    else:
        print(f"st9_chain: {k} sub-partitions, {len(prior.tags)} rows, each encoded again after the ones before it")
    return failures


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--check", action="store_true", help="compare with the fixtures and round-trip")
    parser.add_argument("--corpus", default=str(Path(__file__).resolve().parents[1] / "corpus"))
    args = parser.parse_args(argv)
    corpus = Path(args.corpus)
    if not args.check:
        rows, imports, declarations, block_bytes = read_rows((corpus / "st9_example.rows").read_bytes())
        directory, blocks = encode(rows, imports, declarations, block_bytes)
        print(directory.hex(), blocks.hex())
        return 0
    failures = check(corpus)
    print("st9 reference:", "FAILED" if failures else "ok")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
