"""Store error kinds survive real construction failures, nested causes, and contextual offsets."""
from std.memory import ArcPointer
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from termbank import BankError, BankErrorKind, Budget
from termbank.dag import DagBank
from judgment_core import CheckFail, ErrorKind, KernelError, Refusal, RefusalKind, ScratchLimits
from judgment_shell import LibError, LibErrorKind
from judgment_store import Library, StoreError, StoreErrorKind
from judgment_store.errors import _context
from judgment_store._construction_dag import _DagConstruction
from judgment_store._construction_types import Derivations
from judgment_store._st9_bank import _St9Core
from store.support.library_fs import remove_tree


def main() raises:
    for kind in [BankErrorKind.LIMIT, BankErrorKind.CAPACITY, BankErrorKind.STORAGE, BankErrorKind.ARITY]:
        var error = StoreError(BankError(kind, "misleading LIMIT: budget exhausted"))
        assert_equal(error.kind, StoreErrorKind.LIMIT if kind == BankErrorKind.LIMIT or kind == BankErrorKind.CAPACITY
                     else StoreErrorKind.KERNEL)
    for kind in [RefusalKind.LIMIT, RefusalKind.CAPACITY, RefusalKind.STORAGE]:
        var expected = StoreErrorKind.KERNEL if kind == RefusalKind.STORAGE else StoreErrorKind.LIMIT
        var check = CheckFail(kind, 17, 3)
        var from_check = LibError(LibErrorKind.KERNEL, "not a budget diagnostic")
        from_check.check_fail = check
        assert_equal(StoreError(from_check).kind, expected)
        var from_row = LibError(LibErrorKind.KERNEL, "not a budget diagnostic")
        from_row.refusal = Refusal(kind, 4, 5, 17, 3)
        assert_equal(StoreError(from_row).kind, expected)
        var from_kernel = LibError(KernelError(check))
        assert_equal(StoreError(from_kernel).kind, expected)
    assert_equal(StoreError(LibError(LibErrorKind.SHAPE, "LIMIT: CAPACITY: budget exhausted")).kind,
                 StoreErrorKind.LIBRARY)
    for offset in [Optional[Int](), Optional(0), Optional(23)]:
        var error = _context(StoreError(StoreErrorKind.FORMAT, "LIMIT: bad input", offset), "loading: ")
        assert_equal(error.kind, StoreErrorKind.FORMAT)
        assert_equal(Bool(error.offset), Bool(offset))
        if offset:
            assert_equal(error.offset.value(), offset.value())
    # A real Constructor charge, previously erased before reaching Store.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var setup = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), setup)
    var name = w[].intern_bytes("bool".as_bytes(), setup)
    var zero = Budget(0)
    var refused = False
    try:
        _ = engine.type_operator(UInt64(name.index), zero)
    except error:
        refused = error.kind == StoreErrorKind.LIMIT
    assert_true(refused, "the engine's zero-budget refusal retains LIMIT")
    var derived = Derivations()
    refused = False
    try:
        _ = derived.eq_refl(engine.engine, UInt64(engine.engine.core.true_), UInt64(engine.engine.core.prop), zero)
    except error:
        refused = error.kind == StoreErrorKind.LIMIT
    assert_true(refused, "derived construction retains the same typed boundary")
    var path = mkdtemp()
    var library = Library.create(path, "classical")
    refused = False
    try:
        _ = library.profile_snapshot(zero)
    except error:
        refused = error.kind == StoreErrorKind.LIMIT
    assert_true(refused, "a profile fails with LIMIT inside construction")
    var ample = Budget(1 << 40)
    _ = library.profile_snapshot(ample)
    var cost = (UInt64(1) << 40) - ample.remaining
    for steps in [UInt64(1), UInt64(100), cost // 2, cost - 1]:
        var limited = Budget(steps)
        refused = False
        try:
            _ = library.profile_snapshot(limited)
        except error:
            refused = error.kind == StoreErrorKind.LIMIT
        assert_true(refused, String("nested profile exhaustion retains LIMIT at budget ", steps))
    remove_tree(path)
