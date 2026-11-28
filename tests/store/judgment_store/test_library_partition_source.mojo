"""Two-pass reads pin the selected ancestor and root, with bounded reads and failure cleanup."""
from std.ffi import c_int, external_call
from std.os import remove
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import Budget
from judgment_store import StoreError, StoreErrorKind
from judgment_store._library_dir import _open_selected_snapshot, _publish
from judgment_store._library_files import _open_root, _rename_at
from judgment_store._manifest import _Manifest, _decode_manifest, _encode_manifest
from store.support.library_fs import bytes_of, hash_of, manifest_of, names_in, remove_tree, write_file
from store.support.container import assert_bytes


def main() raises:
    var dir = mkdtemp()
    var path = dir + "/lib"
    var data = bytes_of("AAAA")
    var other = bytes_of("BBBB")
    var later = bytes_of("CCCC")
    var setup = Budget(UInt64.MAX)
    var first = manifest_of(["A", "B"], [data.copy(), other.copy()], None)
    var v1 = _publish(path, [data.copy(), other.copy()], first, None, setup).manifest
    var second = manifest_of(["A", "C"], [data.copy(), later.copy()], v1)
    _ = _publish(path, [later.copy()], second, v1, setup)
    # The unselected ancestor partition may be absent.
    remove(String(path, "/parts/", hash_of(other), ".jlp"))
    var parent = _open_root(dir, False)
    def choose(m: _Manifest, mut budget: Budget) raises StoreError {imm parent, imm path, imm later} -> Optional[List[Int]]:
        # Replace the named root after its manifest is selected, before its parts open.
        _rename_at(parent, "lib", "original")
        var replacement = manifest_of(["new"], [later.copy()], None)
        _ = _publish(path, [later.copy()], replacement, None, budget)
        if len(m.partitions) != 2:
            raise StoreError(StoreErrorKind.FORMAT, "expected ancestor manifest")
        return Optional[List[Int]]([0])
    var pinned = _open_selected_snapshot(path, setup, choose, v1)
    _ = external_call["close", c_int](parent)
    assert_true(pinned.manifest_hash == v1)
    assert_equal(pinned.fds[1], c_int(-1))
    # Atomic pathname replacement cannot change either read of the original descriptor.
    write_file(dir + "/original/parts", String(hash_of(data), ".jlp"), other)
    var short = Budget(15)
    assert_bytes(pinned.read_partition(0, short), data)
    var failed = False
    try:
        _ = pinned.read_partition(0, short)
    except error:
        failed = error.kind == StoreErrorKind.LIMIT
    assert_true(failed)
    assert_equal(short.remaining, UInt64(3))
    var exact = Budget(16)
    assert_bytes(pinned.read_partition(0, exact), data)
    assert_bytes(pinned.read_partition(0, exact), data)
    assert_equal(exact.remaining, UInt64(0))
    pinned.close()
    def all_parts(m: _Manifest, mut budget: Budget) raises StoreError -> Optional[List[Int]]:
        return None
    var before = len(names_in("/proc/self/fd"))
    failed = False
    try:
        _ = _open_selected_snapshot(dir + "/original", setup, all_parts, v1)
    except error:
        failed = error.kind == StoreErrorKind.MISSING_DEPENDENCY
    assert_true(failed, "a missing later selected file refuses opening")
    assert_equal(len(names_in("/proc/self/fd")), before, "all prior descriptors are closed")
    # A matching sparse file length must be refused before allocating its bytes.
    var oversized = _decode_manifest(first, setup)
    oversized.partitions[0].length = 1 << 32
    var encoded = _encode_manifest(oversized, setup)
    var oversized_id = hash_of(encoded)
    write_file(path + "/manifests", String(oversized_id, ".jlm"), encoded)
    write_file(path, "CURRENT", bytes_of(String(oversized_id, "\n")))
    with open(String(path, "/parts/", hash_of(data), ".jlp"), "w") as file:
        _ = file.seek((1 << 32) - 1)
        file.write("x")
    failed = False
    try:
        _ = _open_selected_snapshot(path, setup, all_parts)
    except error:
        failed = error.kind == StoreErrorKind.LIMIT
    assert_true(failed, "oversized selected partitions are refused before reading")
    assert_equal(len(names_in("/proc/self/fd")), before)
    remove_tree(dir)
