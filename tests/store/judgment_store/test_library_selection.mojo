"""Hand-derived selection closures, component boundaries and pinned snapshots."""
from std.ffi import c_int, external_call
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from judgment_store._load_selection import LibrarySelection, _resolve_selection, _subject_matches
from judgment_store._library_dir import _open_snapshot, _publish
from judgment_store._manifest import _Manifest, _ManifestPartition
from judgment_store import StoreErrorKind
from store.support.library_fs import bytes_of, hash_of, manifest_of, remove_tree
from store.support.container import assert_bytes
from termbank import Budget


def graph() -> _Manifest:
    var parts = List[_ManifestPartition]()
    var names: List[String] = ["Base", "algebra#0", "algebra/groups#12", "algebra/groups#2", "algebraic#0", "legacy", "legacy"]
    var deps: List[List[Int]] = [[], [0], [1], [1], [], [], [5]]
    var file = hash_of(bytes_of("x"))
    for i in range(len(names)):
        parts.append(_ManifestPartition(names[i], 1 if i == 6 else 0, file, 1, 0, file, deps[i].copy(), 0, 0, 0, 0))
    return _Manifest([], None, parts^, [], [], [])


def resolve_cases() raises:
    var m = graph()
    var budget = Budget(100000)
    assert_true(_resolve_selection(m, LibrarySelection(subjects=["algebra"]), budget) == [0, 1, 2, 3])
    assert_true(_resolve_selection(m, LibrarySelection(subjects=["algebra/groups"]), budget) == [0, 1, 2, 3])
    assert_true(_resolve_selection(m, LibrarySelection(partitions=["legacy", "legacy"]), budget) == [5, 6])
    assert_true(_resolve_selection(m, LibrarySelection(["algebra/groups#2", "algebra/groups#2"], ["algebra", "algebra"]), budget) == [0, 1, 2, 3])
    assert_true(_resolve_selection(m, LibrarySelection(partitions=["algebraic#0", "algebra#0"]), budget) == [0, 1, 4])
    assert_true(_subject_matches("数论/基础#0", "数论"))
    assert_true(not _subject_matches("数论性#0", "数论"))
    assert_true(not _subject_matches("algebra#", "algebra"))
    assert_true(not _subject_matches("algebra#oops", "algebra"))
    for name in ["algeb", "missing"]:
        for subject in [False, True]:
            var selection = LibrarySelection(subjects=[name]) if subject else LibrarySelection(partitions=[name])
            var failed = False
            try:
                _ = _resolve_selection(m, selection, budget)
            except error:
                failed = error.kind == StoreErrorKind.MISSING_DEPENDENCY
            assert_true(failed)
    for name in ["", "/algebra", "algebra/", "algebra//groups", "algebra#0"]:
        var failed = False
        try:
            _ = _resolve_selection(m, LibrarySelection(subjects=[name]), budget)
        except error:
            failed = error.kind == StoreErrorKind.FORMAT
        assert_true(failed)
    # Explicit empty: seven marks, seven backward positions, seven outputs.
    var exact = Budget(21)
    assert_equal(len(_resolve_selection(m, LibrarySelection(), exact)), 0)
    assert_equal(exact.remaining, UInt64(0))
    for steps in [UInt64(6), UInt64(20)]:
        var limited = Budget(steps)
        var failed = False
        try:
            _ = _resolve_selection(m, LibrarySelection(), limited)
        except error:
            failed = error.kind == StoreErrorKind.LIMIT
        assert_true(failed)
        assert_equal(limited.remaining, UInt64(6 if steps == 6 else 0))
    var empty = _Manifest([], None, [], [], [], [])
    var zero = Budget(0)
    assert_equal(len(_resolve_selection(empty, LibrarySelection(), zero)), 0)


def snapshots() raises:
    var path = mkdtemp()
    var a = bytes_of("AAAA")
    var b = bytes_of("BBBB")
    var budget = Budget(1 << 40)
    var first = _publish(path, [a.copy(), b.copy()], manifest_of(["A", "B"], [a.copy(), b.copy()], None), None, budget).manifest
    var pinned = _open_snapshot(path, budget, selection=LibrarySelection(partitions=["B"]))
    assert_equal(pinned.manifest_hash, first)
    assert_true(pinned.positions.value() == [1])
    assert_equal(pinned.fds[0], c_int(-1))
    # Another version has B at a different position. The first snapshot
    # still uses its own manifest, position and pinned descriptor.
    var second = _publish(path, [], manifest_of(["B"], [b.copy()], first), first, budget).manifest
    assert_equal(pinned.manifest.partitions[1].name, "B")
    assert_bytes(pinned.read_partition(1, budget), b)
    pinned.close()
    var current = _open_snapshot(path, budget, selection=LibrarySelection(partitions=["B"]))
    assert_equal(current.manifest_hash, second)
    assert_true(current.positions.value() == [0])
    current.close()
    # Unselected files and even the parts directory are not requirements of
    # an explicit empty selection. Full loading must still refuse absence.
    remove_tree(String(path, "/parts"))
    var empty = _open_snapshot(path, budget, selection=LibrarySelection())
    assert_equal(len(empty.positions.value()), 0)
    assert_equal(empty.fds[0], c_int(-1))
    empty.close()
    var failed = False
    try:
        _ = _open_snapshot(path, budget)
    except error:
        failed = error.kind == StoreErrorKind.MISSING_DEPENDENCY
    assert_true(failed)
    remove_tree(path)


def main() raises:
    resolve_cases()
    snapshots()
    print("selection: closure, duplicates, path boundaries, exact budget and snapshot identity passed")
