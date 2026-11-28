"""Live workspace limits and shared-bank spill configuration preserve G6/G9 and TD1.11–12."""
from std.os import listdir, mkdir, rmdir
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from judgment import Session
from judgment_core import ErrorKind
from judgment_shell import LibErrorKind


def _long_name(i: Int) -> String:
    var name = String("storage_", i, "_")
    for _ in range(16384):
        name += "x"
    return name^


def test_live_limit() raises:
    var s = Session(work=100000000)
    var t = s.declare_type("T")
    var c = s.symbol("c", t)
    var used = s.memory_used()
    var initial = s.memory_limit()
    var work = s.work_remaining()
    assert_true(used > 0)
    for cap in [UInt64(0), used - 1]:
        var refused = False
        try:
            s.set_memory_limit(cap)
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused)
        assert_equal(s.memory_limit(), initial)
        assert_equal(s.memory_used(), used)
    s.set_memory_limit(used)
    assert_equal(s.memory_limit(), used)
    assert_equal(s.work_remaining(), work, "configuration is independent of proof work")
    # Exhaust the existing pool chunk: at least one of these names requires a fresh allocation.
    var failed_name = String()
    for i in range(16):
        var name = _long_name(i)
        try:
            _ = s.symbol(name, t)
        except e:
            assert_equal(e.kind, LibErrorKind.LIMIT)
            failed_name = name
            break
    assert_true(Bool(failed_name), "the live meter, not just a configuration field, enforces the limit")
    assert_equal(c.format(), "c", "existing handles survive refusal")
    s.set_memory_limit(s.memory_used() + (64 << 20))
    assert_equal(s.symbol(failed_name, t).format(), failed_name, "raising the limit permits the same operation")
    var checkpoint = s.snapshot()
    s.set_memory_limit(UInt64.MAX)
    s.rollback(checkpoint)
    assert_equal(s.memory_limit(), UInt64.MAX, "rollback does not undo operational settings")


def test_scope_limits() raises:
    var s = Session(work=100000000)
    _ = s.declare_type("T")
    var cap = s.memory_used() + (16 << 20)
    s.set_memory_limit(cap)
    var tx = s.transaction()
    var refused = False
    try:
        s.set_memory_limit(UInt64.MAX)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    tx.discard()
    assert_equal(s.memory_limit(), cap)
    var remaining = cap - s.memory_used()
    var child = s.fork()
    assert_equal(child.memory_limit(), remaining, "a new fork inherits the remaining workspace allowance")
    refused = False
    try:
        s.set_memory_limit(UInt64.MAX)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    child.set_memory_limit(UInt64.MAX)
    assert_equal(child.memory_limit(), UInt64.MAX)
    assert_equal(s.memory_limit(), cap, "a fork's setting is local")


def _spill_lifetime(directory: String) raises:
    var initial = Session().seal()
    var s = Session.open(initial, work=100000000)
    var other = Session.open(initial)
    var old_cap = other.memory_limit()
    s.set_memory_limit(s.memory_used() + (64 << 20))
    assert_equal(other.memory_limit(), old_cap, "independent sessions retain their own limits")
    s.set_spill_directory(directory)
    s.set_spill_directory("")
    var unused = mkdtemp()
    s.set_spill_directory(unused)
    s.set_spill_directory(directory)
    assert_equal(len(listdir(directory)), 0, "file creation is deferred")
    var t = s.declare_type("T")
    for i in range(80):
        _ = s.symbol(_long_name(i), t)
    var sealed = s.seal()
    assert_equal(len(listdir(unused)), 0)
    var after = Session.open(sealed)
    rmdir(directory)
    var failed = False
    try:
        _ = after.spill()
    except e:
        failed = e.kind == LibErrorKind.KERNEL
    assert_true(failed, "an I/O failure leaves the checked snapshot available")
    assert_equal(after.import_symbol(_long_name(0)).format(), _long_name(0))
    mkdir(directory)
    assert_true(after.spill() > 0, "verified pages spill into the selected directory")
    assert_equal(len(listdir(directory)), 1)
    assert_equal(after.import_symbol(_long_name(0)).format(), _long_name(0), "read a name from spilled storage")
    assert_true(after.memory_limit() > (64 << 20), "a newly opened session has its own allowance")
    after.set_spill_directory(directory)
    for path in [unused, String("")]:
        var refused = False
        try:
            after.set_spill_directory(path)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "an active spill file cannot be relocated or disabled")
    assert_equal(after.import_symbol(_long_name(79)).format(), _long_name(79))
    _ = after.declare_type("AfterFailedSpill")
    var next_snapshot = after.seal()
    var next_session = Session.open(next_snapshot)
    _ = next_session.import_type("AfterFailedSpill")
    _ = other.declare_type("OldSnapshotStillValid")
    var closed = False
    try:
        s.set_memory_limit(UInt64.MAX)
    except e:
        closed = e.kind == LibErrorKind.SHAPE
    assert_true(closed)
    closed = False
    try:
        s.set_spill_directory(directory)
    except e:
        closed = e.kind == LibErrorKind.SHAPE
    assert_true(closed)


def test_spilling() raises:
    var directory = mkdtemp()
    _spill_lifetime(directory)
    assert_equal(len(listdir(directory)), 0, "the final bank owner removes its private spill file")
    var s = Session()
    assert_equal(s.spill(), 0, "spilling is disabled by default")
    for i in range(2):
        var path = directory + ("/missing" if i == 0 else "\0bad")
        var refused = False
        try:
            s.set_spill_directory(path)
        except e:
            assert_equal(e.kind, LibErrorKind.KERNEL if i == 0 else LibErrorKind.SHAPE)
            if i == 0:
                assert_true(Bool(e.kernel_kind))
                assert_equal(e.kernel_kind.value(), ErrorKind.STORAGE)
            refused = True
        assert_true(refused)
    s.set_spill_directory(directory)
    var tx = s.transaction()
    var refused = False
    try:
        s.set_spill_directory("")
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    tx.discard()
    var child = s.fork()
    refused = False
    try:
        child.set_spill_directory(directory)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)


def main() raises:
    test_live_limit()
    test_scope_limits()
    test_spilling()
    print("ws session storage: ok")
