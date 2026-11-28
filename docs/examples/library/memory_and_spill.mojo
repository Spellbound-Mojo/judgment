"""Cap workspace memory, recover after a limit refusal, and spill a sealed bank to disk."""
from std.os import listdir
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from judgment import Session


def _long_name(i: Int) -> String:
    var name = String("sym_", i, "_")
    for _ in range(16384):
        name += "x"
    return name^


def main() raises:
    var s = Session(work=100_000_000)
    var t = s.declare_type("T")
    var c = s.symbol("c", t)

    # Cap workspace storage at its current usage; an allocation that needs a new chunk raises LIMIT.
    var used = s.memory_used()
    assert_true(used > 0)
    s.set_memory_limit(used)
    assert_equal(s.memory_limit(), used)

    var blocked = String()
    for i in range(16):
        var name = _long_name(i)
        try:
            _ = s.symbol(name, t)
        except e:
            assert_equal(String(e.kind), "LIMIT")
            blocked = name
            break
    assert_true(Bool(blocked))
    assert_equal(c.format(), "c")
    print("Memory cap enforced: LIMIT; earlier handle still valid")

    # Raise the cap and retry the refused declaration.
    s.set_memory_limit(s.memory_used() + (64 << 20))
    assert_equal(s.symbol(blocked, t).format(), blocked)
    print("After raising cap: declaration succeeded")

    # Configure spill storage, seal verified rows, reopen, and spill eligible pages to disk.
    var spill_dir = mkdtemp()
    s.set_spill_directory(spill_dir)
    assert_equal(len(listdir(spill_dir)), 0)
    for i in range(16, 96):
        _ = s.symbol(_long_name(i), t)
    var snapshot = s.seal()
    var reopened = Session.open(snapshot, work=100_000_000)
    var spilled = reopened.spill()
    assert_true(spilled > 0)
    assert_equal(len(listdir(spill_dir)), 1)
    assert_equal(reopened.import_symbol("c").format(), "c")
    assert_equal(reopened.import_symbol(_long_name(20)).format(), _long_name(20))
    print("Spilled verified pages to disk and read symbol back: True")
