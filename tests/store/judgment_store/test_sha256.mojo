"""Check SHA-256 against independent vectors, padding boundaries, and streamed partitions (ST1.2)."""
from std.testing import assert_equal
from std.collections import Array as InlineArray
from judgment_store import Sha256, sha256


def nibble(byte: UInt8) raises -> UInt8:
    if byte >= 48 and byte <= 57:
        return byte - 48
    if byte >= 97 and byte <= 102:
        return byte - 87
    raise Error("invalid hexadecimal test data")


def parse_hex(text: String) raises -> List[UInt8]:
    var bytes = text.as_bytes()
    assert_equal(len(bytes) % 2, 0)
    var out = List[UInt8](capacity=len(bytes) // 2)
    for i in range(0, len(bytes), 2):
        out.append((nibble(bytes[i]) << 4) | nibble(bytes[i + 1]))
    return out^


def message(spec: String) raises -> List[UInt8]:
    var fields = spec.split(":")
    if fields[0] == "hex":
        assert_equal(len(fields), 2)
        return parse_hex(String(fields[1]))
    assert_equal(String(fields[0]), "repeat")
    assert_equal(len(fields), 3)
    var byte = parse_hex(String(fields[1]))
    assert_equal(len(byte), 1)
    var count = Int(fields[2])
    var out = List[UInt8](capacity=count)
    for _ in range(count):
        out.append(byte[0])
    return out^


def check_digest(actual: InlineArray[UInt8, 32], expected: List[UInt8], label: String) raises:
    assert_equal(len(expected), 32)
    for i in range(32):
        if actual[i] != expected[i]:
            raise Error(String(label, ": digest differs at byte ", i))


def main() raises:
    var text: String
    with open("tests/store/reference/sha256_vectors.txt", "r") as file:
        text = file.read()
    var vectors = 0
    var checks = 0
    var chunks: List[Int] = [1, 7, 63, 64, 65, 127, 128, 129, 1024]
    for line in text.split("\n"):
        if line.byte_length() == 0 or line.startswith("#"):
            continue
        var fields = line.split(" ")
        assert_equal(len(fields), 3)
        var name = String(fields[0])
        var data = message(String(fields[1]))
        var expected = parse_hex(String(fields[2]))
        check_digest(sha256(data[:]), expected, name)
        checks += 1
        for chunk in chunks:
            var state = Sha256()
            state.update(data[0:0])
            var start = 0
            while start < len(data):
                var end = min(start + chunk, len(data))
                state.update(data[start:end])
                state.update(data[start:start])
                start = end
            check_digest(state^.finish(), expected, String(name, " chunk ", chunk))
            checks += 1
        # Exercise every two-part split near both padding and block boundaries.
        if len(data) <= 256:
            for split in range(len(data) + 1):
                var state = Sha256()
                state.update(data[:split])
                state.update(data[split:])
                check_digest(state^.finish(), expected, String(name, " split ", split))
                checks += 1
        vectors += 1
    assert_equal(vectors, 17)
    # Finalizing a copy leaves the original incremental state usable.
    var state = Sha256()
    var abc = String("abc")
    var expected = parse_hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    state.update(abc.as_bytes()[:1])
    _ = state.copy().finish()
    state.update(abc.as_bytes()[1:])
    check_digest(state.copy().finish(), expected, "finish snapshot then continue")
    check_digest(state^.finish(), expected, "repeated finish")
    print("sha256: ", vectors, " reference vectors, ", checks + 2, " digest checks passed")
