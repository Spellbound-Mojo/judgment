"""One bounded, checked version reader for current versions, ancestors and snapshots (SG2–4)."""
from std.os import remove
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_store import Library, StoreErrorKind
from judgment_store._identity_types import Identity
from judgment_store._library_dir import _open_snapshot, _publish, _read_version
from judgment_store._manifest import _decode_manifest
from store.support.library_fs import bytes_of, hash_of, manifest_of, remove_tree, write_file


def refusal(path: String, version: Optional[Identity], expected: StoreErrorKind) raises:
    var budget = Budget(UInt64.MAX)
    var failed = False
    try:
        _ = _read_version(path, version, budget)
    except error:
        failed = error.kind == expected
    assert_true(failed, String("expected ", expected))


def main() raises:
    var dir = mkdtemp()
    var path = dir + "/lib"
    var first = manifest_of([], [], None)
    var v1 = hash_of(first)
    var second = manifest_of([], [], v1)
    var v2 = hash_of(second)
    var budget = Budget(UInt64.MAX)
    _ = _publish(path, [], first, None, budget)
    _ = _publish(path, [], second, v1, budget)
    var exact = Budget(UInt64.MAX)
    _ = _decode_manifest(second, exact, v2)
    var read = Budget(UInt64.MAX)
    var selected = _read_version(path, None, read)
    assert_true(selected.version == v2)
    assert_equal(read.remaining, exact.remaining, "selected manifest is decoded exactly once")
    _ = _decode_manifest(first, exact, v1)
    read = Budget(UInt64.MAX)
    var old = _read_version(path, v1, read)
    assert_true(old.version == v1)
    assert_equal(read.remaining, exact.remaining, "each ancestor is decoded once")
    assert_true(Library.open(path, v1).version() == v1)
    var snapshot = _open_snapshot(path, budget)
    assert_true(snapshot.manifest_hash == v2)
    snapshot.close()
    # A valid manifest on disk does not make it an ancestor.
    var data = bytes_of("outside")
    var parts = List[List[UInt8]]()
    parts.append(data.copy())
    var other = manifest_of(["outside"], parts, None)
    var outside = hash_of(other)
    write_file(path + "/manifests", String(outside, ".jlm"), other)
    refusal(path, outside, StoreErrorKind.FORMAT)
    # Selected and traversed manifests both have their named digest checked.
    var corrupt = second.copy()
    corrupt[0] ^= 1
    write_file(path + "/manifests", String(v2, ".jlm"), corrupt)
    refusal(path, None, StoreErrorKind.DIGEST)
    refusal(path, v1, StoreErrorKind.DIGEST)
    write_file(path + "/manifests", String(v2, ".jlm"), second)
    remove(String(path, "/manifests/", v1, ".jlm"))
    refusal(path, v1, StoreErrorKind.MISSING_DEPENDENCY)
    # A sparse oversized file is refused by its size before allocating its bytes.
    with open(String(path, "/manifests/", v2, ".jlm"), "w") as file:
        _ = file.seek(67_108_864)
        file.write("x")
    refusal(path, None, StoreErrorKind.LIMIT)
    write_file(path + "/manifests", String(v2, ".jlm"), second)
    var tiny = Budget(0)
    var failed = False
    try:
        _ = _read_version(path, None, tiny)
    except error:
        failed = error.kind == StoreErrorKind.LIMIT
    assert_true(failed)
    remove(path + "/CURRENT")
    refusal(path, None, StoreErrorKind.FORMAT)
    remove_tree(dir)
