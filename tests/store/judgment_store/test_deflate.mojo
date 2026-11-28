"""Check the private raw DEFLATE codec against independent zlib fixtures, its refusals, limits and determinism.

Compile with `-D DEFLATE_FIXTURES=write` to rewrite the encoder fixtures
`tests/store/corpus/deflate_*.mojo-<level>.deflate` after a deliberate
encoder change; `tests/store/reference/deflate_vectors.py --check` then
verifies them with Python's zlib.
"""
from std.os import listdir
from std.sys import get_defined_string
from std.testing import assert_equal, assert_true
from judgment_store import StoreErrorKind
from judgment_store._deflate import _deflate, _deflate_bound
from judgment_store._inflate import _inflate
from termbank import Budget
from store.support.container import read_bytes, assert_bytes
from store.support.rng import SplitMix64


comptime _WRITE = get_defined_string["DEFLATE_FIXTURES", ""]() == "write"
comptime CORPUS = "tests/store/corpus/"
comptime STEPS: UInt64 = 1 << 40


def mojo_fixtures() -> List[Tuple[String, Int]]:
    """The pinned encoder outputs, as `MOJO_FIXTURES` of deflate_vectors.py lists them."""
    var out = List[Tuple[String, Int]]()
    for name in ["empty", "byte", "text", "records", "random", "runs"]:
        for level in [0, 1, 6, 9]:
            out.append((String(name), level))
    for name in ["text", "records"]:
        for level in [2, 3, 4, 5, 7, 8]:
            out.append((String(name), level))
    for level in range(10):
        out.append((String("mixed"), level))
    for level in [1, 2, 5, 9]:
        out.append((String("deep"), level))
    for name in ["tie_three", "tie_fixed", "tie_stored"]:
        for level in [1, 6, 9]:
            out.append((String(name), level))
    return out^


def expect_inflate_error(data: Span[UInt8, _], kind: StoreErrorKind, offset: Int, max_output: Int = 1 << 24, steps: UInt64 = STEPS, label: String = "") raises:
    """Require an exact refusal and that the caller's previous value survives it."""
    var budget = Budget(steps)
    var out: List[UInt8] = [7]
    var caught = False
    try:
        out = _inflate(data, max_output, budget)
    except error:
        caught = True
        assert_equal(error.kind, kind, label)
        assert_true(Bool(error.offset), label)
        assert_equal(error.offset.value(), offset, label)
    assert_true(caught, label)
    assert_equal(len(out), 1, label)
    assert_equal(out[0], 7, label)


def inflate_all(data: Span[UInt8, _], max_output: Int) raises -> List[UInt8]:
    var budget = Budget(STEPS)
    return _inflate(data, max_output, budget)


def round_trip(data: Span[UInt8, _], level: Int, label: String) raises -> Int:
    """Compress twice, compare, bound, and decode at exactly the plaintext size; return the compressed size."""
    var budget = Budget(STEPS)
    var first = _deflate(data, level, budget)
    var again = Budget(STEPS)
    var second = _deflate(data, level, again)
    assert_bytes(first, second)
    assert_equal(budget.remaining, again.remaining, label)
    assert_true(len(first) <= _deflate_bound(len(data)), label)
    var plain = inflate_all(first, len(data))
    assert_bytes(plain, data)
    if len(data) > 0:
        var limited = Budget(STEPS)
        var caught = False
        try:
            _ = _inflate(first, len(data) - 1, limited)
        except error:
            caught = True
            assert_equal(error.kind, StoreErrorKind.LIMIT, label)
        assert_true(caught, label)
    return len(first)


def sorted_names() raises -> List[String]:
    var names = List[String]()
    for name in listdir(CORPUS):
        if name.startswith("deflate_"):
            names.append(name)
    for i in range(1, len(names)):
        var j = i
        while j > 0 and names[j] < names[j - 1]:
            var saved = names[j].copy()
            names[j] = names[j - 1].copy()
            names[j - 1] = saved^
            j -= 1
    return names^


def contains(names: List[String], name: String) -> Bool:
    for n in names:
        if n == name:
            return True
    return False


def write_fixtures() raises:
    for item in mojo_fixtures():
        var plain = read_bytes(String(CORPUS, "deflate_", item[0], ".bin"))
        var budget = Budget(STEPS)
        var stream = _deflate(plain, item[1], budget)
        with open(String(CORPUS, "deflate_", item[0], ".mojo-", item[1], ".deflate"), "w") as file:
            file.write_bytes(stream)
    print("wrote", len(mojo_fixtures()), "encoder fixtures")


def check_fixtures() raises:
    """Decode every independent stream exactly, refuse every malformed one, and reproduce the encoder fixtures."""
    var names = sorted_names()
    var zlib = 0
    var hand = 0
    var bad = 0
    var encoder = 0
    for name in names:
        if not name.endswith(".deflate"):
            continue
        var path = String(CORPUS, name)
        var stream = read_bytes(path)
        var stem = String(name[byte=0:name.byte_length() - 8])
        var expectation = String(stem, ".expect")
        if contains(names, expectation):
            var expected: String
            with open(String(CORPUS, expectation), "r") as file:
                expected = String(file.read().strip())
            var budget = Budget(STEPS)
            var outcome = String("ok")
            try:
                _ = _inflate(stream, 1 << 24, budget)
            except error:
                assert_true(Bool(error.offset), path)
                assert_true(error.offset.value() <= len(stream), path)
                outcome = String(error.kind, " ", error.offset.value())
            assert_equal(outcome, expected, path)
            bad += 1
            continue
        var dot = name.find(".")
        var plain = read_bytes(String(CORPUS, String(name[byte=0:dot]), ".bin"))
        assert_bytes(inflate_all(stream, len(plain)), plain)
        if len(plain) > 0:
            var budget = Budget(STEPS)
            var caught = False
            try:
                _ = _inflate(stream, len(plain) - 1, budget)
            except error:
                caught = True
                assert_equal(error.kind, StoreErrorKind.LIMIT, path)
            assert_true(caught, path)
        if ".zlib-" in name:
            zlib += 1
        elif ".hand." in name:
            hand += 1
        elif ".mojo-" in name:
            var level = Int(String(name[byte=name.byte_length() - 9:name.byte_length() - 8]))
            var budget = Budget(STEPS)
            assert_bytes(_deflate(plain, level, budget), stream)
            encoder += 1
    assert_true(zlib >= 40)
    assert_equal(hand, 3)
    assert_true(bad >= 20)
    assert_equal(encoder, len(mojo_fixtures()))


def check_round_trips() raises:
    var empty = List[UInt8]()
    var one: List[UInt8] = [0x5A]
    for level in range(10):
        _ = round_trip(empty, level, "empty")
        _ = round_trip(one, level, "one byte")
    # The smallest encodings: an empty fixed block, a stored block at level zero.
    var budget = Budget(STEPS)
    assert_bytes(_deflate(empty, 6, budget), [UInt8(0x03), 0x00])
    assert_bytes(_deflate(empty, 0, budget), [UInt8(0x01), 0x00, 0x00, 0xFF, 0xFF])

    var repetitive = List[UInt8]()
    for i in range(300000):
        repetitive.append(UInt8(97 + i % 3))
    for level in range(10):
        var size = round_trip(repetitive, level, "repetitive")
        if level > 0:
            assert_true(size < 2000)

    var rng = SplitMix64(0x44454631)
    var random = List[UInt8]()
    for _ in range(200000):
        random.append(UInt8(rng.next() & 0xFF))
    for level in [0, 1, 6, 9]:
        var size = round_trip(random, level, "random")
        assert_true(size <= len(random) + 100)

    # Repeats at distances 32767 and 32768 (just inside the window) and 40000 (outside it).
    var window = List[UInt8]()
    for _ in range(32767):
        window.append(UInt8(rng.next() & 0xFF))
    for i in range(2 * 32767 + 1000):
        window.append(window[i])
    for i in range(40000):
        window.append(window[i])
    for level in [1, 4, 6, 9]:
        var size = round_trip(window, level, "window")
        assert_true(size < 32767 + 40000 + 1000)

    # Existing binary corpus files, singly and concatenated.
    var joined = List[UInt8]()
    var files = 0
    for name in listdir(CORPUS):
        if (name.startswith("container_") and name.endswith(".bin")) or (name.startswith("st9_chain_") and name.endswith(".jlp")):
            var data = read_bytes(String(CORPUS, name))
            for level in [1, 6]:
                _ = round_trip(data, level, name)
            joined.extend(data^)
            files += 1
    assert_true(files >= 10)
    for level in range(10):
        _ = round_trip(joined, level, "joined corpus")


def check_failures() raises:
    var text = List[UInt8]()
    for i in range(70000):
        text.append(UInt8(65 + (i * i) % 26))
    var stream = inflate_or_compress(text)
    # Exact work accounting: the full charge succeeds, any smaller budget fails, and no output escapes.
    var budget = Budget(STEPS)
    _ = _inflate(stream, len(text), budget)
    var steps = STEPS - budget.remaining
    var exact = Budget(steps)
    assert_bytes(_inflate(stream, len(text), exact), text)
    assert_equal(exact.remaining, 0)
    for limit in [UInt64(0), UInt64(1), steps // 2, steps - 1]:
        var small = Budget(limit)
        var out: List[UInt8] = [7]
        var caught = False
        try:
            out = _inflate(stream, len(text), small)
        except error:
            caught = True
            assert_equal(error.kind, StoreErrorKind.LIMIT)
            assert_true(Bool(error.offset))
        assert_true(caught)
        assert_equal(len(out), 1)

    var compress = Budget(STEPS)
    _ = _deflate(text, 6, compress)
    var compress_steps = STEPS - compress.remaining
    var enough = Budget(compress_steps)
    _ = _deflate(text, 6, enough)
    assert_equal(enough.remaining, 0)
    for limit in [UInt64(0), compress_steps // 2, compress_steps - 1]:
        var small = Budget(limit)
        var out: List[UInt8] = [7]
        var caught = False
        try:
            out = _deflate(text, 6, small)
        except error:
            caught = True
            assert_equal(error.kind, StoreErrorKind.LIMIT)
        assert_true(caught)
        assert_equal(len(out), 1)

    for level in [-1, 10]:
        var caught = False
        try:
            _ = _deflate(text, level, compress)
        except error:
            caught = True
            assert_equal(error.kind, StoreErrorKind.FORMAT)
        assert_true(caught)
    var negative = False
    try:
        _ = _inflate(stream, -1, compress)
    except error:
        negative = True
        assert_equal(error.kind, StoreErrorKind.LIMIT)
    assert_true(negative)
    assert_equal(len(inflate_all(stream, len(text))), len(text))

    # Every truncation of a valid stream is refused at the end of the input; no prefix decodes.
    for cut in range(len(stream)):
        expect_inflate_error(stream[:cut], StoreErrorKind.FORMAT, cut, label=String("truncated at ", cut))


def inflate_or_compress(data: List[UInt8]) raises -> List[UInt8]:
    var budget = Budget(STEPS)
    return _deflate(data, 6, budget)


def main() raises:
    comptime if _WRITE:
        write_fixtures()
        return
    check_fixtures()
    check_round_trips()
    check_failures()
