"""Independent ST1.4 byte vectors for bounded shared parsing and borrowed node payloads."""
from std.memory import Pointer
from std.testing import TestSuite, assert_equal, assert_true
from termbank import BankErrorKind, Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_LITERAL_KIND, DECL_TYPE_CONSTRUCTOR, DagBank, NONE, TheoryId
from judgment_store import StoreErrorKind
from judgment_store._declaration_input import _DeclarationReader, _FieldWalker
from judgment_store._identity_types import Identity
from judgment_store._st9_decls import _CoreHeads, _rebuild_declaration
from judgment_store._st9_import import _st1_4_outline
from store.support.st9_bank import Core


def _u32(mut bytes: List[UInt8], n: UInt32):
    for i in range(4):
        bytes.append(UInt8(n >> UInt32(8 * i)))


def _put(mut bytes: List[UInt8], at: Int, n: UInt32):
    for i in range(4):
        bytes[at + i] = UInt8(n >> UInt32(8 * i))


def _type() -> List[UInt8]:
    # Form 32, no references or nodes, name "K", nullary arity (u32).
    return [32, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 75, 0, 0, 0, 0]


def _outline_refused(bytes: List[UInt8]) -> Bool:
    var refs = List[Identity]()
    var name = List[UInt8]()
    try:
        _ = _st1_4_outline(bytes, refs, name)
    except error:
        return error.kind == StoreErrorKind.FORMAT
    return False


def _rebuild_error(bytes: List[UInt8]) raises -> Optional[StoreErrorKind]:
    var bank = DagBank()
    var writer = bank.writer()
    var core = Core(bank, writer)
    var view = writer.view()
    var root = TheoryId(core.root)
    var segment = writer.new_segment(root)
    var budget = Budget(UInt64.MAX)
    try:
        _ = _rebuild_declaration(bytes, core.refs, _CoreHeads(view), view, writer, segment, root, NONE, budget)
    except error:
        return error.kind
    return None


def _rebuild_refused(bytes: List[UInt8], expected: StoreErrorKind = StoreErrorKind.FORMAT) raises -> Bool:
    var error = _rebuild_error(bytes)
    return Bool(error) and error.value() == expected


def test_valid_and_truncated() raises:
    var bytes = _type()
    var refs = List[Identity]()
    var name = List[UInt8]()
    assert_equal(_st1_4_outline(bytes, refs, name), DECL_TYPE_CONSTRUCTOR)
    assert_equal(String(unsafe_from_utf8=name), "K")
    assert_equal(len(refs), 0)
    assert_true(not _rebuild_error(bytes), "the nullary constructor reconstructs without any refusal")
    for length in range(len(bytes)):
        var truncated = List[UInt8]()
        truncated.extend(bytes[:length])
        assert_true(_outline_refused(truncated), "inspection rejects every truncated prefix")
        assert_true(_rebuild_refused(truncated), "reconstruction rejects every truncated prefix")
    for offset in [1, 5, 9]:
        var oversized = bytes.copy()
        _put(oversized, offset, UInt32.MAX)
        assert_true(_outline_refused(oversized) and _rebuild_refused(oversized), "counts fit remaining bytes")
    bytes.append(0)
    assert_true(_outline_refused(bytes) and _rebuild_refused(bytes), "both readers require full consumption")


def test_bad_node_and_reference_encodings() raises:
    var unknown = _type()
    unknown[0] = 31
    assert_true(_outline_refused(unknown) and _rebuild_refused(unknown), "declaration form is explicit")
    var prefix: List[UInt8] = [32, 0, 0, 0, 0, 1, 0, 0, 0]
    var bad = prefix.copy()
    bad.append(255)
    bad.extend(_type()[9:])
    assert_true(_outline_refused(bad) and _rebuild_refused(bad), "unknown node tag is a format refusal")
    bad = prefix.copy()
    bad.append(1)  # TVAR, empty name, impossible class count.
    _u32(bad, 0)
    _u32(bad, UInt32.MAX)
    bad.extend(_type()[9:])
    assert_true(_outline_refused(bad) and _rebuild_refused(bad), "class indices are bounded before iteration")
    bad = prefix.copy()
    bad.append(22)  # LIT, reference slot zero, impossible byte count.
    _u32(bad, 0)
    _u32(bad, UInt32.MAX)
    bad.extend(_type()[9:])
    assert_true(_outline_refused(bad) and _rebuild_refused(bad), "literal bytes cannot exceed input")
    var part: List[UInt8] = [32]
    _u32(part, 1)
    part.resize(len(part) + 32, 0)
    _u32(part, 65536)
    part.extend(_type()[5:])
    assert_true(_outline_refused(part) and _rebuild_refused(part), "parts fit the wire format's 16-bit domain")
    var forward = prefix.copy()
    forward.append(19)  # APP references node zero before it exists.
    _u32(forward, 0)
    _u32(forward, 0)
    forward.extend(_type()[9:])
    assert_true(_rebuild_refused(forward, StoreErrorKind.LIBRARY), "semantic node resolution still rejects forward edges")
    forward[9] = 2  # TCON uses a declaration-reference slot instead of a child node.
    assert_true(_rebuild_refused(forward, StoreErrorKind.LIBRARY), "semantic reference resolution still rejects absent slots")


def test_optional_flags() raises:
    # ACU fields begin D, *T, ?R. Metadata inspection shares the same flag parser as rebuilding.
    var bytes: List[UInt8] = [32 + DECL_ACU_OPERATOR]
    _u32(bytes, 0)
    _u32(bytes, 0)
    _u32(bytes, 0)
    _u32(bytes, 0)
    bytes.append(2)
    assert_true(_outline_refused(bytes), "optional flag two is not a repeated optional value")
    var reader = _DeclarationReader(bytes[9:])
    var fields = _FieldWalker(DECL_ACU_OPERATOR)
    _ = fields.next(reader)
    _ = fields.next(reader)
    var refused = False
    try:
        _ = fields.next(reader)
    except error:
        refused = error.kind == BankErrorKind.ARITY
    assert_true(refused, "the common structural walker refuses the malformed flag")


def test_literal_groups() raises:
    # Hand-authored LITERAL_KIND fields: S N T ?T; *NR; *ND; ?D;.
    # Each repeated NR/ND group occupies five bytes, regardless of its different operand domains.
    for present in [0, 1]:
        var bytes: List[UInt8] = [32 + DECL_LITERAL_KIND, 0, 0, 0, 0, 0, 0, 0, 0]
        _u32(bytes, 1)
        bytes.append(76)  # L
        bytes.append(1)   # mode
        _u32(bytes, 0)    # type
        bytes.append(UInt8(present))
        if present:
            _u32(bytes, 3)
        var nr_count = len(bytes)
        _u32(bytes, 2)
        bytes.append(7)
        _u32(bytes, 4)
        bytes.append(9)
        _u32(bytes, 6)
        var nd_count = len(bytes)
        _u32(bytes, 1)
        bytes.append(8)
        _u32(bytes, 5)
        bytes.append(UInt8(1 - present))
        if not present:
            _u32(bytes, 2)
        var refs = List[Identity]()
        var name = List[UInt8]()
        assert_equal(_st1_4_outline(bytes, refs, name), DECL_LITERAL_KIND)
        assert_equal(String(unsafe_from_utf8=name), "L")
        var expected: List[Int] = [0, 1, 0, present]
        if present:
            expected.append(3)
        var groups: List[Int] = [2, 7, 4, 9, 6, 1, 8, 5, 1 - present]
        expected.extend(groups[:])
        if not present:
            expected.append(2)
        var reader = _DeclarationReader(bytes[9:])
        var walker = _FieldWalker(DECL_LITERAL_KIND)
        for value in expected:
            var field = walker.next(reader)
            assert_true(Bool(field))
            assert_equal(field.value().value, value)
        assert_true(not walker.next(reader))
        reader.finish()
        for at in [nr_count, nd_count]:
            var bad = bytes.copy()
            _put(bad, at, UInt32.MAX)
            assert_true(_outline_refused(bad), "repeated five-byte groups are bounded before iteration")


def test_large_payloads_are_borrowed() raises:
    for tag in [UInt8(1), UInt8(22)]:
        var bytes: List[UInt8] = [tag]
        if tag == 22:
            _u32(bytes, 0)
        _u32(bytes, 1 << 20)
        var start = len(bytes)
        bytes.resize(start + (1 << 20), 0xA5)
        if tag == 1:
            _u32(bytes, 0)
        var reader = _DeclarationReader(bytes)
        var node = reader.node()
        assert_equal(len(node.bytes), 1 << 20)
        assert_equal(Int(Pointer(to=node.bytes[0])), Int(Pointer(to=bytes[start])), "skipping a payload uses its original storage")
        reader.finish()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
