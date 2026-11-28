"""Cache replacement, shared cold fills, and concurrent integrity failures."""
from std.ffi import c_int, external_call
from std.memory import ArcPointer
from std.tempfile import mkdtemp
from std.sys import get_defined_string
from std.testing import assert_equal, assert_true
from fp.algebra import par_traverse_n
from fp.callables import OnceThunk, Unary
from fp.effects import ThreadTransferable
from fp.effects.async_runtime import BlockingPool, IO, IORuntimeConfig, Profile, run as run_io
from termbank import BankErrorKind
from termbank.hash import mix64
from termbank.dag.spill import SpillFile, SUB_BLOCK


@fieldwise_init
struct Read(OnceThunk, Movable, ThreadTransferable):
    var file: ArcPointer[SpillFile]
    var page: UInt64
    comptime Out = Int
    comptime Error = Never

    def call_once(deinit self) -> Int:
        try:
            return Int(self.file[].load[DType.uint8](0, self.page * UInt64(SUB_BLOCK)))
        except e:
            return -1 if e.kind == BankErrorKind.STORAGE else -2


@fieldwise_init
struct Spawn(Unary):
    comptime Arg = Read
    comptime Out = IO[Int, Never]
    comptime Error = Never

    def call(self, var job: Read) -> IO[Int, Never]:
        return IO[Int, Never].blocking(job^)


def readers(file: ArcPointer[SpillFile], page: UInt64, expected: Int, config: IORuntimeConfig) raises:
    var jobs = List[Read]()
    for _ in range(8):
        jobs.append(Read(file.copy(), page))
    var result = run_io(par_traverse_n(8, jobs^, Spawn()), config)
    assert_true(Bool(result), "all readers finish")
    var outcome = result.take()
    assert_true(outcome.is_ok(), "all jobs return")
    var values = outcome^._take_ok()
    assert_equal(len(values), 8)
    for value in values:
        assert_equal(value, expected)


def empty_ways() raises:
    var file = SpillFile(mkdtemp() + "/empty-ways", UInt64(16 * SUB_BLOCK))
    var bytes = List[UInt8](length=64 * SUB_BLOCK, fill=11)
    _ = file.append(Span(bytes))
    file.ensure_frames()
    var a = List[UInt64]()
    var b = List[UInt64]()
    for page in range(64):
        if mix64(UInt64(page)) % 2 == 0:
            a.append(UInt64(page))
        else:
            b.append(UInt64(page))
    assert_true(len(a) >= 8 and len(b) >= 8)
    for _ in range(3):
        for i in range(8):
            assert_equal(file.load[DType.uint8](0, a[i] * UInt64(SUB_BLOCK)), 11)
            assert_equal(file.load[DType.uint8](0, b[i] * UInt64(SUB_BLOCK)), 11)
        assert_equal(file.misses(), 16, "all ways are used before an occupied way is replaced")


def run() raises:
    comptime if get_defined_string["TEST_VARIANT", ""]() != "weak_hash":
        empty_ways()
    var path = mkdtemp() + "/cache"
    # One set, eight frames. Sixteen cold pages exceed the frame allowance.
    var file = ArcPointer(SpillFile(path, UInt64(8 * SUB_BLOCK)))
    var bytes = List[UInt8](length=16 * SUB_BLOCK, fill=37)
    assert_equal(file[].append(Span(bytes)), 0)
    file[].ensure_frames()
    # A changing clock must not cause a replay of a fitting working set to evict
    # a page while another way is empty.
    for page in range(8):
        assert_equal(file[].load[DType.uint8](0, UInt64(page * SUB_BLOCK)), 37)
    assert_equal(file[].misses(), 8)
    for _ in range(8):
        for page in range(8):
            assert_equal(file[].load[DType.uint8](0, UInt64(page * SUB_BLOCK)), 37)
    assert_equal(file[].misses(), 8, "a fitting working set stays resident")
    var config = IORuntimeConfig()
    config.profile = Profile.current_thread()
    config.max_blocking_threads = 8
    config.blocking_pool = BlockingPool(max_workers=8, idle_timeout=config.blocking_idle_timeout)
    for page in range(8, 16):
        var before = file[].misses()
        readers(file, UInt64(page), 37, config)
        assert_equal(file[].misses() - before, 1, "same-page readers share one verified fill")
    # Evict the first page, damage it, and make every waiting reader observe
    # STORAGE; failed fills must clear their loading claim and wake waiters.
    var cpath = List[UInt8]()
    for byte in path.as_bytes():
        cpath.append(byte)
    cpath.append(0)
    var fd = external_call["open", c_int, num_fixed_args=2](cpath.unsafe_ptr(), c_int(2), UInt32(0))
    assert_true(fd >= 0)
    var bad = List[UInt8](length=1, fill=99)
    assert_equal(external_call["pwrite", Int](fd, bad.unsafe_ptr(), UInt64(1), Int64(0)), 1)
    _ = external_call["close", c_int](fd)
    readers(file, 0, -1, config)
    # A failed fill does not poison another page or consume a cache way forever.
    readers(file, 15, 37, config)
    print("spill cache: fitting set, shared cold fills, integrity errors and wakeups passed")


def main() raises:
    run()
