"""Check error categories, offsets, typed propagation, and kernel error wrapping (ST1.1)."""
from std.testing import assert_equal, assert_true
from judgment_core import ErrorKind, KernelError
from judgment_store import StoreError, StoreErrorKind
from judgment_store.errors import _charge
from termbank import Budget


def fail(kind: StoreErrorKind, offset: Optional[Int]) raises StoreError:
    raise StoreError(kind, "bad section", offset)


def forward(kind: StoreErrorKind, offset: Optional[Int]) raises StoreError:
    fail(kind, offset)


def kernel_failure() raises KernelError:
    raise KernelError(ErrorKind.BAD_HANDLE, "stale declaration")


def store_boundary() raises StoreError:
    try:
        kernel_failure()
    except error:
        raise StoreError(error, 17)


def implicit_boundary() raises StoreError:
    kernel_failure()


def main() raises:
    var budget = Budget(3)
    _charge(budget, 2)
    var refused = False
    try:
        _charge(budget, 2, 19)
    except error:
        refused = error.kind == StoreErrorKind.LIMIT and error.offset.value() == 19
        assert_equal(error.message, "budget exhausted: needs 2, has 1")
    assert_true(refused)
    assert_equal(budget.remaining, UInt64(1))
    refused = False
    try:
        _charge[True](budget, 2, 23)
    except error:
        refused = error.kind == StoreErrorKind.LIMIT and error.offset.value() == 23
        assert_equal(error.message, "deflate: budget exhausted: needs 2 more steps")
    assert_true(refused)
    assert_equal(budget.remaining, UInt64(1))
    var kinds: List[StoreErrorKind] = [
        StoreErrorKind.FORMAT, StoreErrorKind.DIGEST, StoreErrorKind.IDENTITY,
        StoreErrorKind.MISSING_DEPENDENCY, StoreErrorKind.KERNEL, StoreErrorKind.LIBRARY,
        StoreErrorKind.REPLAY, StoreErrorKind.VERSION, StoreErrorKind.LIMIT, StoreErrorKind.IO,
        StoreErrorKind.CONFLICT, StoreErrorKind.LOCKED,
    ]
    var names: List[String] = [
        "FORMAT", "DIGEST", "IDENTITY", "MISSING_DEPENDENCY", "KERNEL", "LIBRARY", "REPLAY", "VERSION", "LIMIT", "IO", "CONFLICT", "LOCKED",
    ]
    var offsets: List[Optional[Int]] = [None, 0, 123]
    for i in range(len(kinds)):
        assert_equal(String(kinds[i]), names[i])
        for j in range(len(kinds)):
            assert_equal(kinds[i] == kinds[j], i == j)
        for offset in offsets:
            var caught = False
            try:
                forward(kinds[i], offset)
            except error:
                caught = True
                assert_equal(error.kind, kinds[i])
                assert_equal(error.message, "bad section")
                assert_equal(Bool(error.offset), Bool(offset))
                if offset:
                    assert_equal(error.offset.value(), offset.value())
            assert_true(caught)

    assert_equal(String(StoreError(StoreErrorKind.FORMAT, "bad section")), "FORMAT: bad section")
    assert_equal(String(StoreError(StoreErrorKind.DIGEST, "bad checksum", 0)), "DIGEST at byte 0: bad checksum")
    var source = StoreError(StoreErrorKind.VERSION, "unknown version", 12)
    var copied = source.copy()
    source.message = "changed"
    source.offset = None
    assert_equal(copied.message, "unknown version")
    assert_equal(copied.offset.value(), 12)

    var kernel_kinds: List[ErrorKind] = [
        ErrorKind.ILL_TYPED, ErrorKind.NOT_A_PROP, ErrorKind.BAD_HANDLE, ErrorKind.WRONG_KERNEL,
        ErrorKind.SCOPE, ErrorKind.SIDE_CONDITION, ErrorKind.MISMATCH, ErrorKind.DECLARATION,
        ErrorKind.NAME_CLASH, ErrorKind.ENCODING, ErrorKind.LIMIT, ErrorKind.CAPACITY,
        ErrorKind.UNSUPPORTED, ErrorKind.INTERNAL,
    ]
    for kind in kernel_kinds:
        var wrapped = StoreError(KernelError(kind, "original detail"))
        assert_equal(wrapped.kind, StoreErrorKind.KERNEL)
        assert_equal(wrapped.message, String("kernel ", kind, ": original detail"))
        assert_true(not wrapped.offset)

    var caught = False
    try:
        store_boundary()
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.KERNEL)
        assert_equal(error.message, "kernel BAD_HANDLE: stale declaration")
        assert_equal(error.offset.value(), 17)
    assert_true(caught)
    caught = False
    try:
        implicit_boundary()
    except error:
        caught = True
        assert_equal(error.kind, StoreErrorKind.KERNEL)
        assert_equal(error.message, "kernel BAD_HANDLE: stale declaration")
        assert_true(not error.offset)
    assert_true(caught)
    print("errors: 10 kinds, offsets, typed propagation, implicit conversion, and 14 kernel kinds passed")
