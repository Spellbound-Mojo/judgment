"""Shared catalog lifetime, lookup precedence, and atomic rebase of pending changes (ST7.4)."""
from std.collections import Array, Dict
from std.memory import Pointer
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import NONE
from judgment_store import Library, LibraryChange, StoreErrorKind
from judgment_store._identity_types import Identity, Reference
from judgment_store._library_dir import _publish
from judgment_store._manifest import PROVEN, _Manifest, _ManifestDecl, _ManifestName, _ManifestPartition, _ManifestStatement, _encode_manifest
from judgment_store.theorem_library import _name_into
from store.support.library_fs import bytes_of, hash_of, manifest_of, remove_tree


def identity(n: Int) -> Identity:
    var bytes = Array[UInt8, 32](fill=0)
    bytes[31] = UInt8(n)
    return Identity(bytes^)


def fixture(named: Bool = False) -> _Manifest:
    var data = bytes_of("catalog partition")
    var parts = List[_ManifestPartition]()
    parts.append(_ManifestPartition("lib", 0, hash_of(data), len(data), 0, hash_of(data), [], 2, 2, 0, 0))
    var statements = List[_ManifestStatement]()
    statements.append(_ManifestStatement(identity(10), PROVEN, Optional(0), Reference(identity(1), 0), 0))
    statements.append(_ManifestStatement(identity(11), PROVEN, Optional(0), Reference(identity(2), 0), 0))
    var names = List[_ManifestName]()
    if named:
        # Valid SIDs take precedence even when an alias uses the same spelling or names an absent SID.
        names.append(_ManifestName(String(identity(10)), 1, []))
        names.append(_ManifestName(String(identity(99)), 1, []))
        names.append(_ManifestName("collision", 1, []))
        names.append(_ManifestName(String("judgment.stmt.", identity(99)), 0, []))
    var m = _Manifest([], None, parts^, statements^, names^, [])
    m.decls.append(_ManifestDecl(identity(1), 0, 0, 4, bytes_of("collision"), []))
    m.decls.append(_ManifestDecl(identity(2), 0, 1, 4, bytes_of("collision"), []))
    return m^


def escaped_change() -> LibraryChange:
    var lib = Library("/unused", identity(50), fixture())
    return lib.change()


def main() raises:
    var plain = Library("/unused", identity(50), fixture())
    var copied = plain.copy()
    var change = plain.change()
    assert_true(Pointer(to=plain._catalog[]) == Pointer(to=copied._catalog[]))
    assert_true(Pointer(to=plain._catalog[]) == Pointer(to=change.library._catalog[]))
    assert_true(plain.find("collision").value().sid == identity(10), "first provider in manifest order")
    assert_true(escaped_change().library.find("collision").value().sid == identity(10), "outlives original handle")
    var crossed = fixture()
    crossed.statements[0].provider = Reference(identity(2), 0)
    crossed.statements[1].provider = Reference(identity(1), 0)
    var reordered = Library("/unused", identity(50), crossed^)
    assert_true(reordered.find("collision").value().sid == identity(10), "statement order wins over declaration order")
    var named = Library("/unused", identity(51), fixture(True))
    assert_true(named.find("collision").value().sid == identity(11), "alias wins over provider name")
    assert_true(named.find(String(identity(10))).value().sid == identity(10), "SID wins over alias")
    assert_true(not named.find(String(identity(99))))
    assert_true(not named.find(String("judgment.stmt.", identity(99))))
    var budget = Budget(UInt64.MAX)
    var resolved = named.resolve(["collision", String(identity(10))], budget)
    assert_equal(resolved[0].bytes, identity(11).bytes)
    assert_equal(resolved[1].bytes, identity(10).bytes)
    # The snapshot importer uses the same precedence, including a target it must refuse.
    var targets: List[UInt32] = [41, NONE]
    var why: List[String] = ["", "unsupported part"]
    var aliases = Dict[String, UInt32]()
    var unresolved = Dict[String, String]()
    for key in ["collision", String(identity(10)), String(identity(99)), String("judgment.stmt.", identity(99))]:
        _name_into(aliases, unresolved, key, named._catalog[], targets, why)
    assert_equal(aliases.get(String(identity(10))).value(), UInt32(41))
    assert_equal(unresolved.get("collision").value(), String("unsupported part"))
    assert_equal(len(aliases), 1)
    assert_equal(len(unresolved), 3)

    var reserved = fixture()
    var forbidden = String("judgment.stmt.", identity(99))
    reserved.decls[0].name = bytes_of(forbidden)
    var provider = Library("/unused", identity(52), reserved^)
    assert_true(not provider.find(forbidden))
    aliases.clear()
    unresolved.clear()
    _name_into(aliases, unresolved, provider._catalog[].labels[0], provider._catalog[], targets, why)
    assert_equal(len(aliases), 0)
    assert_equal(len(unresolved), 1)
    assert_equal(unresolved.get(forbidden).value(), String("names no statement of this library version"),
                 "explicit refusal blocks the session's raw declaration-name fallback")
    # One multipart provider: part 0 and an out-of-range part retain the first-name fallback.
    var multipart = fixture()
    multipart.decls.clear()
    multipart.statements.clear()
    var joined = List[UInt8]()
    for i in range(128):
        if i:
            joined.append(0)
        joined.extend(String("part_", i).as_bytes())
        multipart.statements.append(_ManifestStatement(identity(i + 1), PROVEN, Optional(0),
                                                       Reference(identity(250), UInt32(i + 1)), 0))
    multipart.statements.append(_ManifestStatement(identity(129), PROVEN, Optional(0), Reference(identity(250), 0), 0))
    multipart.statements.append(_ManifestStatement(identity(130), PROVEN, Optional(0), Reference(identity(250), 129), 0))
    multipart.decls.append(_ManifestDecl(identity(250), 0, 0, 5, joined^, []))
    var many = Library("/unused", identity(53), multipart^)
    for i in range(128):
        assert_true(many.find(String("part_", i)).value().sid == identity(i + 1))
    assert_equal(many._name(128), String("part_0"))
    assert_equal(many._name(129), String("part_0"))

    # Repeated references to one long provider name retain one label, not one string per statement.
    var repeated = fixture()
    repeated.decls.clear()
    repeated.statements.clear()
    var long_name = List[UInt8](length=32768, fill=UInt8(120))
    repeated.decls.append(_ManifestDecl(identity(250), 0, 0, 4, long_name^, []))
    for i in range(128):
        repeated.statements.append(_ManifestStatement(identity(i + 1), PROVEN, Optional(0),
                                                       Reference(identity(250), 0), 0))
    var shared = Library("/unused", identity(54), repeated^)
    assert_equal(len(shared._catalog[].labels), 1)
    assert_equal(len(shared._catalog[]._provider_names), 1)
    assert_equal(len(shared._catalog[].snapshot_labels), 1)
    for at in shared._catalog[].label_indices:
        assert_equal(at, 0)
    assert_true(shared.find(shared._catalog[].labels[0]).value().sid == identity(1))

    var dir = mkdtemp()
    var path = dir + "/lib"
    var m = fixture()
    var bytes = _encode_manifest(m, budget)
    var parts = List[List[UInt8]]()
    parts.append(bytes_of("catalog partition"))
    var v1 = _publish(path, parts, bytes, None, budget).manifest
    var opened = Library.open(path)
    var pending = opened.change()
    pending.withdraw("collision")
    var next = manifest_of([], [], v1)
    var v2 = _publish(path, [], next, v1, budget).manifest
    var failed = False
    try:
        pending.rebase()
    except error:
        failed = error.kind == StoreErrorKind.MISSING_DEPENDENCY
    assert_true(failed, "withdrawal cannot rebase onto a version that no longer has its statement")
    assert_true(pending.base() == v1)
    assert_true(Pointer(to=pending.library._catalog[]) == Pointer(to=opened._catalog[]))
    assert_true(opened.find("collision").value().sid == identity(10))
    var empty = opened.change()
    empty.rebase()
    assert_true(empty.base() == v2)
    assert_true(not empty.library.find("collision"))
    assert_true(opened.version() == v1 and opened.find("collision").value().sid == identity(10))
    remove_tree(dir)
