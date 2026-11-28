"""Late spill configuration is atomic, keeps private files exclusive, and locks after activity (TD1.11)."""
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import BankErrorKind
from termbank.dag import DagBank
from termbank.dag.spill import SpillFile


def _write_and_read(path: String) raises:
    var bank = DagBank()
    bank.set_spill_path(path + ".unused")
    bank.set_spill_path("")
    bank.set_spill_path(path)
    var refused = False
    try:
        bank.set_spill_path(path + "\0bad")
    except e:
        refused = e.kind == BankErrorKind.STORAGE
    assert_true(refused)
    var raw = List[UInt8](length=65536, fill=23)
    var block = bank.spill_block(Span(raw))
    assert_true(exists(path), "a refused path change preserves the previous setting")
    bank.set_spill_path(path)
    for other in [path + ".other", String("")]:
        refused = False
        try:
            bank.set_spill_path(other)
        except e:
            refused = e.kind == BankErrorKind.WORKSPACE
        assert_true(refused)
    var back = List[UInt8]()
    bank.read_spilled(block, back)
    assert_equal(back, raw, "the active file remains readable after refused relocation")


def test_path_lifecycle() raises:
    var path = mkdtemp() + "/spill"
    _write_and_read(path)
    assert_true(not exists(path), "the private file is removed with its bank")
    # Failed exclusive open must preserve the existing user file and allow virgin reconfiguration.
    with open(path, "w") as f:
        f.write("user data")
    var bank = DagBank()
    bank.set_spill_path(path)
    var raw = List[UInt8](length=32, fill=7)
    var refused = False
    try:
        _ = bank.spill_block(Span(raw))
    except e:
        refused = e.kind == BankErrorKind.STORAGE
    assert_true(refused)
    bank.set_spill_path(path + ".new")
    _ = bank.spill_block(Span(raw))
    with open(path, "r") as f:
        assert_equal(f.read(), "user data")


def test_cache_activity_locks_path() raises:
    var path = mkdtemp() + "/spill"
    var spill = SpillFile("", 1 << 20)
    spill.set_path(path, 1 << 20)
    spill.ensure_frames()
    assert_equal(spill.blocks(), 0)
    assert_true(not exists(path))
    var refused = False
    try:
        spill.set_path(path + ".other", 1 << 20)
    except e:
        refused = e.kind == BankErrorKind.WORKSPACE
    assert_true(refused, "cache activity locks configuration even before the first block")
    spill.set_path(path, 1 << 20)


def run() raises:
    test_path_lifecycle()
    test_cache_activity_locks_path()
    print("dag spill config: ok")


def main() raises:
    run()
