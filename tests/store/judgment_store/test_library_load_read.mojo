"""Pinned descriptor reads preserve the hand-derived two-charge boundary."""
from std.ffi import c_int
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from judgment_store import StoreErrorKind
from judgment_store._library_dir import _open_snapshot, _publish
from judgment_store._load_read import _read_partition_descriptor
from termbank import Budget
from store.support.library_fs import bytes_of, hash_of, manifest_of, remove_tree
from store.support.container import assert_bytes


def main() raises:
    var path = mkdtemp()
    var data = bytes_of("ABCD")
    var manifest = manifest_of(["A"], [data.copy()], None)
    var setup = Budget(1 << 40)
    _ = _publish(path, [data.copy()], manifest, None, setup)
    var snapshot = _open_snapshot(path, setup)
    var file = hash_of(data)
    # Each four-byte read charges 4 for reading, then 4 for hashing. A
    # refused charge spends nothing: budgets 3/4/7/8/9 leave 3/0/3/0/1.
    var budgets: List[UInt64] = [3, 4, 7, 8, 9]
    var remaining: List[UInt64] = [3, 0, 3, 0, 1]
    for i in range(len(budgets)):
        for direct in [False, True]:
            var budget = Budget(budgets[i])
            var failed = False
            var read = List[UInt8]()
            try:
                read = _read_partition_descriptor(snapshot.fds[0], file, 4, budget) if direct else snapshot.read_partition(0, budget)
            except error:
                failed = True
                assert_equal(error.kind, StoreErrorKind.LIMIT)
                assert_equal(error.offset.value(), 0)
                assert_equal(error.message, String("budget exhausted: needs 4, has ", remaining[i]))
            if not failed:
                assert_bytes(read, data)
            assert_equal(failed, i < 3)
            assert_equal(budget.remaining, remaining[i])
    # Length mismatch after opening is a digest refusal. Both announced
    # lengths charge twice before inspecting the still-pinned four bytes.
    for length in [3, 5]:
        var budget = Budget(100)
        var failed = False
        try:
            _ = _read_partition_descriptor(snapshot.fds[0], file, length, budget)
        except error:
            failed = True
            assert_equal(error.kind, StoreErrorKind.DIGEST)
            assert_equal(error.message, "partition is longer than the manifest says" if length == 3 else String("partition ", file, " does not hash to its name"))
        assert_true(failed)
        assert_equal(budget.remaining, UInt64(100 - 2 * length))
    # Wrong digest and bad descriptor are distinct, after the same charges.
    for bad_fd in [False, True]:
        var budget = Budget(100)
        var failed = False
        var expected = hash_of(bytes_of("ABCE"))
        try:
            _ = _read_partition_descriptor(c_int(-1) if bad_fd else snapshot.fds[0], expected, 4, budget)
        except error:
            failed = True
            assert_equal(error.kind, StoreErrorKind.IO if bad_fd else StoreErrorKind.DIGEST)
        assert_true(failed)
        assert_equal(budget.remaining, UInt64(92))
    # The helper never consumes ownership or changes the descriptor offset.
    assert_bytes(snapshot.read_partition(0, setup), data)
    snapshot.close()
    var failed = False
    var unchanged = setup.remaining
    try:
        _ = snapshot.read_partition(0, setup)
    except error:
        failed = True
        assert_equal(error.kind, StoreErrorKind.FORMAT)
        assert_equal(error.message, "partition not opened in this snapshot")
    assert_true(failed)
    assert_equal(setup.remaining, unchanged)
    remove_tree(path)
    print("descriptor path: ten budget boundaries, four read faults, retained ownership and closed guard")
