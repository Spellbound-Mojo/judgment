"""Word boundaries and an independent queue oracle for selection membership."""
from std.testing import assert_equal, assert_true
from judgment_store import StoreErrorKind
from judgment_store._load_selection import LibrarySelection, _resolve_selection, _SelectionMarks, _selection_word_count
from judgment_store._manifest import _Manifest, _ManifestPartition
from store.support.library_fs import bytes_of, hash_of
from store.support.selection import boundary_graph, queue_oracle, request_cost
from termbank import Budget


def boundary_cases() raises:
    for size in [0, 1, 63, 64, 65]:
        var marks = _SelectionMarks(size)
        assert_equal(len(marks.words), 0 if size == 0 else 2 if size == 65 else 1)
        for i in range(size):
            assert_true(not marks.contains(i))
        if size:
            marks.include(size - 1)
            marks.include(size - 1)
            for i in range(size):
                assert_equal(marks.contains(i), i == size - 1)
        for invalid in [-1, size]:
            for writing in [False, True]:
                var failed = False
                try:
                    if writing:
                        marks.include(invalid)
                    else:
                        _ = marks.contains(invalid)
                except error:
                    failed = error.kind == StoreErrorKind.FORMAT
                assert_true(failed)
        var m = boundary_graph(size)
        var requests = List[String]()
        if size:
            requests.extend([String("p", size - 1), String("p", size - 1)])
        var expected = queue_oracle(m, requests)
        # Three n-position passes plus comparisons and each selected edge once.
        var cost = 3 * size + request_cost(m, requests)
        for i in expected:
            cost += len(m.partitions[i].dependencies)
        var exact = Budget(UInt64(cost))
        assert_true(_resolve_selection(m, LibrarySelection(requests.copy()), exact) == expected)
        assert_equal(exact.remaining, UInt64(0))
        if size:
            for limit in [size - 1, cost - 1]:
                var budget = Budget(UInt64(limit))
                var failed = False
                try:
                    _ = _resolve_selection(m, LibrarySelection(requests.copy()), budget)
                except error:
                    failed = error.kind == StoreErrorKind.LIMIT
                assert_true(failed)
                assert_equal(budget.remaining, UInt64(size - 1 if limit == size - 1 else 0))
    assert_equal(_selection_word_count(0x7fffffffffffffff), 0x0200000000000000)
    var failed = False
    try:
        _ = _selection_word_count(-1)
    except error:
        failed = error.kind == StoreErrorKind.FORMAT
    assert_true(failed)


def refusal_order() raises:
    var m = boundary_graph(65)
    var missing: List[String] = ["missing"]
    var cost = 65 + request_cost(m, missing)
    var exact = Budget(UInt64(cost))
    var failed = False
    try:
        _ = _resolve_selection(m, LibrarySelection(missing.copy(), ["bad//subject"]), exact)
    except error:
        failed = error.kind == StoreErrorKind.MISSING_DEPENDENCY
    assert_true(failed)
    assert_equal(exact.remaining, UInt64(0))
    # An invalid edge is charged before its FORMAT check or a bit access.
    var bad = boundary_graph(1)
    bad.partitions[0].dependencies.append(1)
    for limit in [7, 8]:
        var budget = Budget(UInt64(limit))
        failed = False
        try:
            _ = _resolve_selection(bad, LibrarySelection(partitions=["p0"]), budget)
        except error:
            failed = error.kind == (StoreErrorKind.LIMIT if limit == 7 else StoreErrorKind.FORMAT)
        assert_true(failed)
        assert_equal(budget.remaining, UInt64(0))


def main() raises:
    boundary_cases()
    refusal_order()
    print("packed selection: 0/1/63/64/65, queue oracle, shared edges, exact charges and refusal order passed")
