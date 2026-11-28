"""Construction shares one algorithm with diagnostic-only and typed error boundaries."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank
from judgment_core import Constructor, ConstructorWithError, ErrorKind, KernelError, ScratchLimits, core_prefix


def run() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var setup = Budget(UInt64.MAX)
    _ = core_prefix(w[], setup)
    var original = Constructor(w, ScratchLimits(1 << 16, 1 << 28), setup)
    var name = w[].intern_bytes("error.type".as_bytes(), setup)
    var failed = False
    try:
        _ = original.declare_type_operator(UInt64(name.index), -1, setup)
    except error:
        failed = True
        assert_equal(String(error), "a type operator's arity exceeds 65,535")
    assert_true(failed, "the default boundary retains its original diagnostic")
    var zero = Budget(0)
    failed = False
    try:
        _ = original.type_operator(UInt64(name.index), zero)
    except error:
        failed = True
        assert_equal(String(error), "LIMIT: budget exhausted: needs 1, has 0")
    assert_true(failed)
    var other = DagBank()
    var writer = ArcPointer(other.writer())
    _ = core_prefix(writer[], setup)
    var typed = ConstructorWithError[KernelError](writer, ScratchLimits(1 << 16, 1 << 28), setup)
    var other_name = writer[].intern_bytes("error.type".as_bytes(), setup)
    failed = False
    try:
        _ = typed.declare_type_operator(UInt64(other_name.index), -1, setup)
    except error:
        failed = True
        assert_equal(error.kind, ErrorKind.DECLARATION)
    assert_true(failed)
    failed = False
    try:
        _ = typed.type_operator(UInt64(other_name.index), zero)
    except error:
        failed = True
        assert_equal(error.kind, ErrorKind.LIMIT)
    assert_true(failed)


def main() raises:
    run()
