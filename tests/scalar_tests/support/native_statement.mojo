"""Synthetic statement-only source used exclusively by native-admission refusal fixtures."""
from judgment_shell import LibError, LibErrorKind
from std.collections import Array
from judgment_shell._ws_snapshots import ImportBase, ImportedLayer, TheoremIdentity, TheoremSource
from termbank import Budget
from termbank.dag import DECL_AXIOM, DagWriter, TheoryId


def _id(fill: UInt8) -> TheoremIdentity:
    return TheoremIdentity(Array[UInt8, 32](fill=fill))


struct _StatementOnly(TheoremSource):
    """An explicit negative fixture, through the public source protocol: imported True is not native evidence."""

    def __init__(out self):
        pass

    def resolve(self, names: List[String], mut budget: Budget) raises LibError -> List[TheoremIdentity]:
        budget.charge(UInt64(len(names)))
        if len(names) != 1 or names[0] != "test.statement":
            raise LibError(LibErrorKind.KERNEL, "the fixture exports only test.statement")
        return [_id(0x22)]

    def declare(self, wanted: List[TheoremIdentity], mut w: DagWriter, base: ImportBase,
                mut budget: Budget) raises LibError -> ImportedLayer:
        budget.charge(UInt64(len(wanted)))
        var seg = w.new_segment(TheoryId(base.theory))
        var name = w.intern_bytes(String("test.statement").as_bytes(), budget)
        var operands: List[UInt32] = [name.index, base.view.core().true_, 0]
        var declaration = w.declare(DECL_AXIOM, seg, TheoryId(base.theory), Span(operands))
        var layer = ImportedLayer(_id(0x33), "bridge-negative")
        layer.decls.append(declaration.index)
        layer.identities.append(_id(0x11))
        layer.standins[_id(0x11)] = declaration.index
        layer.providers[_id(0x22)] = declaration.index
        layer.segment = Optional((seg.index, UInt32(1)))
        return layer^

