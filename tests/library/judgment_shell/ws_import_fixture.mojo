"""The checked theorem-import test source and its simulated failure modes."""
from judgment_shell import LibError, LibErrorKind
from std.collections import Array
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import DECL_AXIOM, DagWriter, TheoryId
from judgment_shell._ws_snapshots import ImportBase, ImportedLayer, TheoremIdentity, TheoremSource


def _id(fill: UInt8) -> TheoremIdentity:
    return TheoremIdentity(Array[UInt8, 32](fill=fill))


comptime _GOOD = 0
comptime _RAISE = 1
comptime _NOT_PROP = 2
comptime _UNLISTED = 3


struct _Fake(TheoremSource):
    # One theorem, "lib.t", stating True; its library Proven's identity is 0x11…, its statement's 0x22….
    var mode: Int
    var whole_layer: Bool
    var written: ArcPointer[List[UInt32]]

    def __init__(out self, mode: Int, whole_layer: Bool = False):
        self.mode = mode
        self.whole_layer = whole_layer
        self.written = ArcPointer(List[UInt32]())

    def resolve(self, names: List[String], mut budget: Budget) raises LibError -> List[TheoremIdentity]:
        var out = List[TheoremIdentity]()
        for n in names:
            if n == "LIMIT: diagnostic only":
                raise LibError(LibErrorKind.KERNEL, n)
            if n != "lib.t":
                raise LibError(LibErrorKind.KERNEL, String("not exported: ", n))
            out.append(_id(0x22))
        return out^

    def declare(self, wanted: List[TheoremIdentity], mut w: DagWriter, base: ImportBase, mut budget: Budget) raises LibError -> ImportedLayer:
        var core = base.view.core()
        var statement = core.true_
        if self.mode == _NOT_PROP:
            statement = core.prop
        var seg = w.new_segment(TheoryId(base.theory))
        var name = w.intern_bytes(String("lib.t").as_bytes(), budget)
        var ops: List[UInt32] = [name.index, statement, 0]
        var d = w.declare(DECL_AXIOM, seg, TheoryId(base.theory), Span(ops))
        self.written[].append(d.index)
        if self.mode == _RAISE:
            raise LibError(LibErrorKind.KERNEL, "the library could not be read")
        if self.mode == _UNLISTED:
            # A second axiom the layer does not list: it would be trusted without provenance.
            var other = w.intern_bytes(String("lib.hidden").as_bytes(), budget)
            var ops2: List[UInt32] = [other.index, core.true_, 0]
            _ = w.declare(DECL_AXIOM, seg, TheoryId(base.theory), Span(ops2))
        var layer = ImportedLayer(_id(0x33), "lib")
        layer.decls.append(d.index)
        layer.identities.append(_id(0x11))
        layer.standins[_id(0x11)] = d.index
        layer.providers[_id(0x22)] = d.index
        layer.segment = Optional((seg.index, UInt32(1)))
        layer.whole_layer_in_order = self.whole_layer
        return layer^


struct _AliasSource(TheoremSource):
    """Provide one new fact and two export names for the previous import."""
    var omit_existing: Bool

    def __init__(out self, omit_existing: Bool):
        self.omit_existing = omit_existing

    def resolve(self, names: List[String], mut budget: Budget) raises LibError -> List[TheoremIdentity]:
        var wanted = List[TheoremIdentity]()
        for name in names:
            budget.charge(1)
            if name == "new":
                wanted.append(_id(0x44))
            elif name == "old" or name == "alias":
                wanted.append(_id(0x22))
            else:
                raise LibError(LibErrorKind.KERNEL, "unknown export")
        return wanted^

    def declare(self, wanted: List[TheoremIdentity], mut w: DagWriter, base: ImportBase,
                mut budget: Budget) raises LibError -> ImportedLayer:
        var parent = TheoryId(base.theory)
        var seg = w.new_segment(parent)
        var name = w.intern_bytes(String("lib.new").as_bytes(), budget)
        var ops: List[UInt32] = [name.index, base.view.core().false_, 0]
        var row = w.declare(DECL_AXIOM, seg, parent, Span(ops)).index
        var layer = ImportedLayer(_id(0x33), "lib")
        layer.decls.append(row)
        layer.identities.append(_id(0x55))
        layer.providers[_id(0x44)] = row
        if not self.omit_existing:
            layer.providers[_id(0x22)] = base.imported[_id(0x11)]
        layer.segment = (seg.index, UInt32(1))
        return layer^
