"""The producer's `_DagSink` over `termbank.dag`'s writer.

Names become `POOL` rows through `intern_bytes`. Proof steps become
`PROOF` rows through `intern_proof`, in article order, with the operands
in their kind's layout narrowed to the bank's `UInt32` ids and immediates.
The bank checks each operand against the layout and deduplicates. One
operand buffer is reused, so a commit allocates nothing in steady state.
"""
from std.memory import ArcPointer
from termbank import BankError, BankErrorKind, Budget
from termbank.dag import CtxId, DSetId, DagWriter, HSetId, NONE, NodeId, TheoryId
from .errors import StoreError, StoreErrorKind
from ._producer import _DagSink, _Step


def _store_error(error: BankError) -> StoreError:
    """A bank refusal as Store's error: budget and capacity are `LIMIT`, the rest a refused row (`LIBRARY`)."""
    if error.kind == BankErrorKind.LIMIT or error.kind == BankErrorKind.CAPACITY:
        return StoreError(StoreErrorKind.LIMIT, error.message)
    return StoreError(StoreErrorKind.LIBRARY, String("bank refused a produced row: ", error.message))


@always_inline
def _u32(value: UInt64, what: StaticString) raises StoreError -> UInt32:
    if value > UInt64(UInt32.MAX):
        raise StoreError(StoreErrorKind.LIMIT, String(what, " does not fit the bank's 32-bit ids"))
    return UInt32(value)


struct _DagWriterSink(_DagSink):
    """The bank's one writer, as the producer's sink.

    The writer is shared with the producer's construction engine, inside one
    `_Producer` on one thread, and nowhere else: the bank still has one
    writer per producer.
    """

    var writer: ArcPointer[DagWriter]
    var ops: List[UInt32]

    def __init__(out self, var writer: DagWriter):
        self.writer = ArcPointer(writer^)
        self.ops = List[UInt32]()

    def __init__(out self, writer: ArcPointer[DagWriter]):
        self.writer = writer
        self.ops = List[UInt32]()

    def name(mut self, bytes: Span[UInt8, _], mut budget: Budget) raises StoreError -> UInt64:
        try:
            return UInt64(Int(self.writer[].intern_bytes(bytes, budget)))
        except error:
            raise _store_error(error)

    def theory(mut self, entries: Span[UInt32, _], kind: UInt8, ambient: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        var a = TheoryId(NONE) if ambient == UInt64.MAX else TheoryId(_u32(ambient, "an ambient theory"))
        try:
            return UInt64(Int(self.writer[].intern_theory(entries, kind, a, budget)))
        except error:
            raise _store_error(error)

    def commit(mut self, rule: UInt8, operands: Span[UInt64, _], step: _Step, mut budget: Budget) raises StoreError -> UInt64:
        self.ops.clear()
        for x in operands:
            self.ops.append(_u32(x, "a proof operand"))
        var conclusion = NodeId(_u32(step.conclusion, "a conclusion"))
        var hyps = HSetId(_u32(step.hyps, "a hypothesis set"))
        var deps = DSetId(_u32(step.deps, "a dependency set"))
        var context = CtxId(_u32(step.context, "a context"))
        var signature = TheoryId(_u32(step.signature, "a signature"))
        var home = TheoryId(_u32(step.home, "a home"))
        try:
            var id = self.writer[].intern_proof(rule, self.ops, conclusion, hyps, deps, context, signature, home, budget)
            return UInt64(Int(id))
        except error:
            raise _store_error(error)

    def publish(mut self) -> UInt64:
        """Publish every row appended so far, for the checker to read."""
        return UInt64(self.writer[].publish())
