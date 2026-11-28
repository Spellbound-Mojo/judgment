"""Check domain-separated reference vectors, Identity hex round-trips, and Reference parts."""
from std.testing import assert_equal, assert_false, assert_true
from judgment_store import Identity, Reference, StoreErrorKind, core_identity, identity


def main() raises:
    var text: String
    with open("tests/store/reference/identity_vectors.txt", "r") as file:
        text = file.read()
    var empty = List[UInt8]()
    var lines = 0
    for row in text.split("\n"):
        if row.byte_length() == 0:
            continue
        var fields = row.split(" ")
        var name = String(fields[0])
        var hex = String(fields[1])
        var actual = identity(empty[:]) if name == "empty-declaration" else core_identity(name)
        assert_equal(String(actual), hex)
        var parsed = Identity.from_hex(hex)
        assert_equal(parsed, actual)
        lines += 1
    assert_equal(lines, 16)
    var a = core_identity("core.True")
    var b = core_identity("core.False")
    assert_true(a != b)
    assert_equal(Reference(a, 0), Reference(a, 0))
    assert_false(Reference(a, 0) == Reference(a, 1))
    assert_false(Reference(a, 0) == Reference(b, 0))
    var caught = False
    try:
        _ = Identity.from_hex("not-hex")
    except error:
        caught = error.kind == StoreErrorKind.FORMAT
    assert_true(caught)
    print("identities: 16 independent vectors, hex round-trips, and references verified")
