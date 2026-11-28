"""Ordered snapshot opening, legacy normalization and failure cleanup."""
from std.ffi import c_int
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from judgment_store import StoreErrorKind
from judgment_store._library_dir import _open_snapshot, _publish
from judgment_store._load_selection import LibrarySelection
from store.support.library_fs import bytes_of, hash_of, manifest_of, names_in, remove_tree, write_file
from store.support.container import assert_bytes
from termbank import Budget


def ordered_and_legacy() raises:
    var path = mkdtemp()
    var a = bytes_of("AAAA")
    var b = bytes_of("BBBB")
    var c = bytes_of("CCCC")
    var budget = Budget(1 << 40)
    _ = _publish(path, [a.copy(), b.copy(), c.copy()],
                 manifest_of(["A", "B", "C"], [a.copy(), b.copy(), c.copy()], None), None, budget)
    var complete = _open_snapshot(path, budget)
    assert_true(complete.positions is None)
    for fd in complete.fds:
        assert_true(fd >= 0)
    complete.close()
    var selected = _open_snapshot(path, budget, selection=LibrarySelection(partitions=["C", "A", "C"]))
    assert_true(selected.positions.value() == [0, 2])
    assert_equal(len(selected.fds), 3)
    assert_equal(selected.fds[1], c_int(-1))
    assert_bytes(selected.read_partition(0, budget), a)
    assert_bytes(selected.read_partition(2, budget), c)
    selected.close()
    var explicit: List[Int] = [2, 0, 2]
    var legacy = _open_snapshot(path, budget, positions=explicit^)
    assert_true(legacy.positions.value() == [0, 2])
    assert_equal(legacy.fds[1], c_int(-1))
    legacy.close()
    # Selected opening must ignore a bad unselected file's length.
    write_file(String(path, "/parts"), String(hash_of(b), ".jlp"), bytes_of("bad"))
    selected = _open_snapshot(path, budget, selection=LibrarySelection(partitions=["C", "A"]))
    selected.close()
    # C fails only after A has opened; all descriptors must be closed.
    write_file(String(path, "/parts"), String(hash_of(c), ".jlp"), bytes_of("bad"))
    var descriptors = len(names_in("/proc/self/fd"))
    var failed = False
    try:
        _ = _open_snapshot(path, budget, selection=LibrarySelection(partitions=["C", "A"]))
    except error:
        failed = error.kind == StoreErrorKind.DIGEST
    assert_true(failed)
    assert_equal(len(names_in("/proc/self/fd")), descriptors)
    # Every explicit index is validated before any bad part is opened.
    for invalid in [-1, 3]:
        failed = False
        var indices: List[Int] = [0, invalid]
        try:
            _ = _open_snapshot(path, budget, positions=indices^)
        except error:
            failed = error.kind == StoreErrorKind.FORMAT
        assert_true(failed)
        assert_equal(len(names_in("/proc/self/fd")), descriptors)
    remove_tree(String(path, "/parts"))
    var empty_positions = List[Int]()
    var empty = _open_snapshot(path, budget, positions=empty_positions^)
    assert_equal(len(empty.positions.value()), 0)
    for fd in empty.fds:
        assert_equal(fd, c_int(-1))
    empty.close()
    remove_tree(path)


def main() raises:
    ordered_and_legacy()
    print("snapshot selection: ordered open, legacy normalization, pinned CURRENT and cleanup passed")
