"""Exact closure capacity from first-time marks, without an extra budget pass."""
from std.testing import assert_equal, assert_true
from judgment_store import StoreErrorKind
from judgment_store._load_selection import LibrarySelection, _resolve_selection, _SelectionMarks
from judgment_store._manifest import _Manifest
from store.support.selection import boundary_graph, queue_oracle, request_cost
from termbank import Budget


def check_capacity(m: _Manifest, requests: List[String]) raises:
    var expected = queue_oracle(m, requests)
    var cost = 3 * len(m.partitions) + request_cost(m, requests)
    for i in expected:
        cost += len(m.partitions[i].dependencies)
    var budget = Budget(UInt64(cost))
    var actual = _resolve_selection(m, LibrarySelection(requests.copy()), budget)
    assert_true(actual == expected)
    assert_equal(actual.capacity(), len(expected))
    assert_equal(budget.remaining, UInt64(0))
    if cost:
        var limited = Budget(UInt64(cost - 1))
        var failed = False
        try:
            _ = _resolve_selection(m, LibrarySelection(requests.copy()), limited)
        except error:
            failed = error.kind == StoreErrorKind.LIMIT
        assert_true(failed)
        assert_equal(limited.remaining, UInt64(0))


def main() raises:
    var marks = _SelectionMarks(65)
    assert_equal(marks.count, 0)
    for i in [0, 64, 64, 0, 63, 63]:
        marks.include(i)
    assert_equal(marks.count, 3)
    var failed = False
    try:
        marks.include(65)
    except error:
        failed = error.kind == StoreErrorKind.FORMAT
    assert_true(failed)
    assert_equal(marks.count, 3)
    for size in [0, 1, 63, 64, 65]:
        var m = boundary_graph(size)
        check_capacity(m, [])
        if size:
            # Duplicate requests and converging dependency edges count once.
            check_capacity(m, [String("p", size - 1), String("p", size - 1), "p0"])
            var all = List[String]()
            for part in m.partitions:
                all.append(part.name)
            all.extend(["p0", String("p", size - 1)])
            check_capacity(m, all)
    print("selection capacity: exact sparse/dense/empty reserve, unique marks and unchanged limit boundary passed")
