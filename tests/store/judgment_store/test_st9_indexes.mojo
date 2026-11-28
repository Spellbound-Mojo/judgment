"""Ordered ST9 metadata ranges and batch library edit checks (Rule L1, Definition L-4)."""
from std.collections import Dict
from std.memory import Pointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, DagBank, TheoryId, DeclId
from judgment_store._identity_types import Identity, Reference, identity
from judgment_store._st9_codec import _Digest
from judgment_store._manifest import _Manifest, _ManifestSuperseded, _ManifestWithdrawn, _ManifestDecl, _ManifestStatement, AXIOM, PROVEN, DEFINITIONAL
from judgment_store._st9_library import _decl_index, _St9Imports, _St9Meta, _St9MetaView, _sid_of, _same_declarations, _EditGraph, _check_edits, _check_replacement, _LoadedEdits, _check_section4
from judgment_store._st9_bank import _St9Core
from judgment_store._order import _sorted_identities
from store.support.st9_bank import name
from judgment_store._st9_loader import _st9_put_decls
from judgment_store.errors import StoreErrorKind


def _id(n: Int) -> Identity:
    var bytes = _Digest(fill=0)
    bytes[30] = UInt8(n >> 8)
    bytes[31] = UInt8(n)
    return Identity(bytes^)


def test_incremental_import_prefix() raises:
    var bank = DagBank()
    var w = bank.writer()
    var core = _St9Core(bank, w)
    var budget = Budget(UInt64.MAX)
    var meta = _St9Meta()
    var root = TheoryId(core.root)
    var segment = w.new_segment(root)
    for n in [90, 10, 70]:
        var decl = w.declare(DECL_TYPE_CONSTRUCTOR, segment, root, Span([name(w, String("prefix.", n)), UInt32(0)]))
        meta.own.append(decl.index)
        meta.identities.append(_id(n))
    _ = w.publish()
    var view = bank.check_view()
    var imports = _St9Imports(view, core, budget, ordered=True)
    var expected = core.identities.copy()
    for start in [0, 1, 1, 3]:
        var old = imports.through
        imports.advance(view, core, meta, start, budget, ordered=True)
        for i in range(old, start):
            expected.append(meta.identities[i])
        assert_equal(imports.sorted, _sorted_identities(expected, budget))
        assert_equal(imports.through, start)
        for i in range(start):
            assert_equal(imports.identity_of[meta.own[i]], meta.identities[i])
            assert_equal(imports.kinds[meta.identities[i]], DECL_TYPE_CONSTRUCTOR)
        var retry = Budget(0)
        imports.advance(view, core, meta, start, retry, ordered=True)
        assert_equal(retry.remaining, UInt64(0), "retry and rows-only pieces reuse the same prefix")
    # Detached additions retain the original library kind even for a stand-in.
    core.library_kinds[meta.identities[0]] = DECL_PROVEN
    var detached = _St9Imports(view, core, budget, ordered=False)
    detached.advance(view, core, meta, 3, budget, ordered=False)
    assert_equal(len(detached.sorted), 0, "detached publication does not materialize unused sorted prefixes")
    assert_equal(detached.kinds[meta.identities[0]], DECL_PROVEN)


def test_latest_declaration_index() raises:
    var bank = DagBank()
    var base = List[_ManifestDecl]()
    base.append(_ManifestDecl(_id(30), 0, 0, DECL_PROVEN, [1], [1], [5]))
    base.append(_ManifestDecl(_id(10), 0, 1, DECL_PROVEN, [2], [0], [0, 4]))
    base.append(_ManifestDecl(_id(30), 2, 5, DECL_PROVEN, [3], [1, 2], [1, 5]))
    base.append(_ManifestDecl(_id(20), 1, 0, DECL_PROVEN, [4], [0], [4]))
    var budget = Budget(UInt64.MAX)
    var profile: List[Identity] = [_id(70), _id(80)]
    var index = _decl_index(bank.check_view(), _St9Meta(), [], [], base, profile, budget)
    assert_equal(len(index), 3)
    assert_equal(index[0].identity, _id(10))
    assert_equal(index[1].identity, _id(20))
    assert_equal(index[2].identity, _id(30))
    assert_equal(index[2].partition, 2)
    assert_equal(index[2].position, 5)
    var expected_name: List[UInt8] = [3]
    assert_equal(index[2].name, expected_name)
    assert_equal(index[0].cites, [2])
    assert_equal(index[1].cites, [2])
    assert_equal(index[2].cites, [0], "self citation removed after duplicate resolution")
    assert_equal(index[0].proof_cites, [2, 3])
    assert_equal(index[1].proof_cites, [3])
    assert_equal(index[2].proof_cites, [0, 4], "profile positions follow the unique output count")
    assert_equal(base[2].cites, [1, 2], "immutable base records remain unchanged")
    base[0].proof_cites = [6]  # Superseded input still must be validated.
    var refused = False
    try:
        _ = _decl_index(bank.check_view(), _St9Meta(), [], [], base, profile, budget)
    except e:
        assert_equal(e.kind, StoreErrorKind.FORMAT)
        refused = True
    assert_true(refused)


def test_metadata_ranges() raises:
    var m = _St9Meta()
    for i in range(6):
        m.own.append(UInt32(100 + i))
        m.identities.append(_id(i + 1))
        m.decl_bytes.append([UInt8(i)])
    m.provide(0, _id(10), PROVEN)
    m.provide(2, _id(11), DEFINITIONAL, 3)
    m.provide(2, _id(12), DEFINITIONAL, 4)
    m.provide(4, _id(13), AXIOM)
    m.provide(5, _id(14), PROVEN)
    m.proven = [0, 5]
    m.keyed = [5]
    m.keyed_names.append([String("a")])
    var whole = _St9MetaView(m, 0, 6)
    assert_equal(_sid_of(whole, 2), _id(11), "first statement at a repeated position")
    assert_equal(_sid_of(whole, 1), _id(0))
    assert_equal(_sid_of(whole, 6), _id(0))
    var middle = _St9MetaView(m, 2, 5)
    assert_equal(len(middle.own()), 3)
    assert_equal(middle.own()[0], UInt32(102))
    assert_equal(middle.own()[2], UInt32(104))
    assert_equal([middle.position(0), middle.position(1), middle.position(2)], [0, 0, 2])
    assert_equal([middle.stmt_part()[0], middle.stmt_part()[1], middle.stmt_part()[2]], [3, 4, 0])
    assert_equal(middle.stmt_kind()[2], AXIOM)
    assert_equal(len(middle.proven()), 0)
    var prefix = _St9MetaView(m, 0, 2)
    assert_equal(len(prefix.stmt_sid()), 1, "exclusive end excludes every duplicate at the boundary")
    var tail = _St9MetaView(m, 5, 6)
    assert_equal(tail.proven()[0] - tail.start, 0)
    assert_equal(tail.keyed()[0] - tail.start, 0)
    assert_equal(tail.keyed_names()[0][0], String("a"))
    assert_equal(Int(Pointer(to=middle.decl_bytes()[0][0])), Int(Pointer(to=m.decl_bytes[2][0])),
                 "partition declarations borrow the original canonical bytes")
    assert_equal(Int(Pointer(to=tail.keyed_names()[0][0])), Int(Pointer(to=m.keyed_names[0][0])),
                 "partition names borrow the original metadata")
    var empty = _St9MetaView(m, 2, 2)
    assert_equal(len(empty.own()), 0)
    assert_equal(len(empty.stmt_sid()), 0)


def test_exact_declaration_range() raises:
    var meta = _St9Meta()
    for i in range(4):
        var bytes: List[UInt8] = [UInt8(i), UInt8(i + 1)]
        meta.identities.append(identity(bytes))
        meta.decl_bytes.append(bytes^)
        meta.own.append(UInt32(i))
    var part = _St9MetaView(meta, 1, 3)
    var encoded = _st9_put_decls(part.decl_bytes())
    assert_true(_same_declarations(part, encoded))
    for offset in [4, 40]:
        var changed = encoded.copy()
        changed[offset] ^= 1
        assert_true(not _same_declarations(part, changed), "both the identity and exact bytes must agree")
    encoded.append(0)
    var refused = False
    try:
        _ = _same_declarations(part, encoded)
    except e:
        assert_equal(e.kind, StoreErrorKind.FORMAT)
        refused = True
    assert_true(refused)


def test_edit_citation_order() raises:
    var index = List[_ManifestDecl]()
    index.append(_ManifestDecl(_id(10), 0, 0, DECL_PROVEN, [], []))
    index.append(_ManifestDecl(_id(11), 0, 1, DECL_PROVEN, [], [], [0]))
    index.append(_ManifestDecl(_id(12), 0, 2, DECL_PROVEN, [], [0], [8]))
    var base: List[_ManifestStatement] = [_ManifestStatement(_id(40), AXIOM, Optional[Int](0), Reference(_id(10), 0), 0)]
    var budget = Budget(100_000)
    for variant in range(2):
        if variant == 1:
            index[1].cites = [0]
        var message = String()
        try:
            _check_edits([], [], [_id(40)], base, index, Dict[Int, Int](), Dict[Identity, Int](), budget)
        except e:
            assert_equal(e.kind, StoreErrorKind.LIBRARY)
            message = e.message
        var source = "proof" if variant == 0 else "record"
        assert_equal(message, String("withdraw ", _id(40), ": declaration ", _id(11), "'s ", source, " cites its provider"))
    index[1].cites.clear()
    index[1].proof_cites.clear()
    index[2].cites.clear()
    # The only remaining citation names a profile entry and cannot cite provider 0.
    _check_edits([], [], [_id(40)], base, index, Dict[Int, Int](), Dict[Identity, Int](), budget)
    var replacement: List[_ManifestStatement] = [_ManifestStatement(_id(40), PROVEN, Optional[Int](0), Reference(_id(11), 0), 0)]
    _check_edits(replacement, [_id(40)], [], base, index, Dict[Int, Int](), Dict[Identity, Int](), budget)
    var refused = False
    try:
        _check_edits(replacement, [], [_id(40)], base, index, Dict[Int, Int](), Dict[Identity, Int](), budget)
    except e:
        refused = e.message.endswith("this version provides it again")
    assert_true(refused)


def test_replacement_dependents() raises:
    var index = List[_ManifestDecl]()
    index.append(_ManifestDecl(_id(10), 0, 0, DECL_PROVEN, [], [], [2]))
    index.append(_ManifestDecl(_id(11), 0, 1, DECL_PROVEN, [], [0]))
    index.append(_ManifestDecl(_id(12), 0, 2, DECL_PROVEN, [], [], [1]))
    var budget = Budget(100_000)
    for variant in range(3):
        if variant == 1:
            index[0].proof_cites = [0]
        elif variant == 2:
            index[0].proof_cites = [8]
        var graph = _EditGraph(index, budget)
        var message = String()
        try:
            _check_replacement(_id(40), _id(10), index, graph, budget)
        except e:
            message = e.message
        if variant == 0:
            assert_true(message.endswith(String("declaration ", _id(12), ", which depends on the theorem")))
        elif variant == 1:
            assert_true(message.endswith("the new proof cites the theorem it proves"))
        else:
            assert_equal(message, String())


def test_large_withdrawal_batch() raises:
    var index = List[_ManifestDecl]()
    var base = List[_ManifestStatement]()
    var withdraw = List[Identity]()
    for i in range(192):
        index.append(_ManifestDecl(_id(i + 1), 0, i, DECL_PROVEN, [], []))
        base.append(_ManifestStatement(_id(i + 1000), PROVEN, Optional[Int](0), Reference(_id(i + 1), 0), 0))
        withdraw.append(_id(i + 1000))
    var budget = Budget(3 * 192)
    _check_edits([], [], withdraw, base, index, Dict[Int, Int](), Dict[Identity, Int](), budget)
    assert_equal(budget.remaining, UInt64(0))


def test_loaded_edit_projections() raises:
    var m = _Manifest([], None, [], [], [], [])
    m.superseded.append(_ManifestSuperseded(_id(40), Reference(_id(10), 2), 3))
    m.withdrawn.append(_ManifestWithdrawn(Reference(_id(11), 7), None, "", None))
    var budget = Budget(2)
    var edits = _LoadedEdits(m, budget)
    assert_equal(budget.remaining, UInt64(0))
    for partition in range(5):
        for part in range(4):
            for statement in range(40, 42):
                var st = _ManifestStatement(_id(statement), PROVEN, Optional[Int](partition),
                                            Reference(_id(10), UInt32(part)), 0)
                assert_equal(edits.drops(st), partition == 3 and part == 2 and statement == 40)
    var profile = _ManifestStatement(_id(40), PROVEN, None, Reference(_id(10), 2), 0)
    assert_true(not edits.drops(profile), "supersession requires the earlier partition")
    for part in range(9):
        var st = _ManifestStatement(_id(99), PROVEN, None, Reference(_id(11), UInt32(part)), 0)
        assert_true(edits.drops(st), "withdrawal applies to every provider part")
    assert_true((_id(10), 3) in edits.replaced_proofs)
    assert_true((_id(10), 2) not in edits.replaced_proofs)
    assert_true((_id(11), 3) not in edits.replaced_proofs)
    # Building indexes has linear logical cost, including repeated edit records.
    for i in range(1024):
        m.superseded.append(_ManifestSuperseded(_id(i), Reference(_id(i + 1), 0), i))
    var linear = Budget(1026)
    var large = _LoadedEdits(m, linear)
    assert_equal(linear.remaining, UInt64(0))
    assert_true((_id(1024), 1023) in large.replaced_proofs)


def _word(mut bytes: List[UInt8], n: Int):
    for i in range(4):
        bytes.append(UInt8((n >> (8 * i)) & 255))


def test_provenance_identity_membership() raises:
    var m = _St9Meta()
    for i in range(128):
        m.own.append(UInt32(i))
        m.identities.append(_id(128 - i))
        m.provide(i, _id(128 - i), AXIOM)
    var bytes = List[UInt8]()
    _word(bytes, 128)
    for i in range(1, 129):
        var id = _id(i)
        for b in id.bytes:
            bytes.append(b)
        # A valid dependency class and an empty source string.
        var name = String("PROFILE_AXIOM")
        _word(bytes, name.byte_length())
        for b in name.as_bytes():
            bytes.append(b)
        _word(bytes, 0)
    var part = _St9MetaView(m, 0, len(m.own))
    _check_section4(part, bytes)
    for variant in range(4):
        var bad = bytes.copy()
        if variant == 0:
            bad[4 + 31] = 0  # Sorted but not an own identity.
        elif variant == 1:
            bad[0] = 127  # Missing an own identity.
        elif variant == 2:
            bad[4 + 32 + 4 + 13 + 4 + 31] = 1  # Duplicate second identity.
        else:
            bad.shrink(len(bad) - 1)
        var refused = False
        try:
            _check_section4(part, bad)
        except e:
            refused = e.kind == StoreErrorKind.FORMAT
        assert_true(refused, "foreign, missing, repeated and truncated provenance is refused")


def run() raises:
    test_latest_declaration_index()
    test_incremental_import_prefix()
    test_provenance_identity_membership()
    test_metadata_ranges()
    test_exact_declaration_range()
    test_edit_citation_order()
    test_replacement_dependents()
    test_large_withdrawal_batch()
    test_loaded_edit_projections()


def main() raises:
    run()
