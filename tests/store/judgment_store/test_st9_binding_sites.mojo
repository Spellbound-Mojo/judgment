"""Binding-site locals in ST9 partitions (ST9.3, ST9.8): a `LOCAL` row's type and name, and its fix frame after it.

A rows-only partition fixes x : Prop over the empty frame and makes the
local node of x. The loader commits the `LOCAL` row with its fix frame
through `fix` (TD1.7) and gives the local node the local's id as its
payload. Loading the same rows again over the same bank, on a fresh
chain, as a profile's or a detached chain's rows meet a later chain's,
maps both rows to the bank's local and frame and appends no row.

Refused (`FORMAT`), before any row is committed or at the row: a `LOCAL`
row without a name, one not followed by its fix frame, a partition that
ends with a `LOCAL` row, and a binding site that an earlier row of the
same chain committed in this load, in the same partition or an earlier
one of the chain. A fix frame or an assume frame whose theory field names
another theory than its parent's is refused too (TD1.7): `fix` and
`assume` take the parent's, so the row would load as another row.
"""
from std.collections import Array as InlineArray
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import (
    CtxId, DECL_CONSTANT, DagBank, DagWriter, HeadId, LocalId, NodeId, PoolId, T_CONTEXT, T_LOCAL, TheoryId,
)
from judgment_store.errors import StoreError, StoreErrorKind
from judgment_store._identity_types import Identity
from judgment_store._st9_codec import _St9Export
from judgment_store._st9_loader import _St9LoadChain, _st9_load, _st9_load_frames, _st9_put_decls, _st9_put_imports
from judgment_store._identity_types import _identity_less
from judgment_store._st9_rows import (
    _St9Rows, _T_CONTEXT, _T_HSET, _T_LOCAL, _T_LOCAL_NODE, _T_REF, _T_SPINE, _T_THEORY, _T_TYPE,
)
from store.support.st9_bank import Core
from store.support.st9_example import ops


def prop_identity(bank: DagBank, core: Core) raises -> Identity:
    """The identity of the declaration of `Prop`, the one import of the rows below."""
    var view = bank.check_view()
    var d = view.head(view.node(core.prop).head).decl
    for i in range(len(core.decls)):
        if core.decls[i] == d:
            return core.identities[i]
    raise Error("no declaration of Prop")


def prefix() -> _St9Rows:
    """Rows 0 to 4: `Prop`, the root theory, the empty frame and the name "x"."""
    var rows = _St9Rows()
    rows.add(_T_REF, ops([0, 0]))  # 0 core.Prop
    rows.add(_T_TYPE, ops([0, 0]))  # 1 Prop
    rows.add(_T_THEORY, ops([0]))  # 2 the root theory
    rows.add(_T_CONTEXT, ops([-1, 0, 2]))  # 3 the empty frame
    var x: List[UInt8] = [120]
    rows.add_pool(x)  # 4 "x"
    return rows^


def fixed() -> _St9Rows:
    """The prefix, then x : Prop over the empty frame (5), its fix frame (6) and its local node (7)."""
    var rows = prefix()
    rows.add(_T_LOCAL, ops([1, 4]))  # 5
    rows.add(_T_CONTEXT, ops([3, 1, 2, 5]))  # 6
    rows.add(_T_LOCAL_NODE, ops([5]))  # 7
    return rows^


struct Fresh(Movable):
    var bank: DagBank
    var w: DagWriter
    var core: Core
    var imports: List[UInt8]

    def __init__(out self) raises:
        self.bank = DagBank()
        self.w = self.bank.writer()
        self.core = Core(self.bank, self.w)
        var ids: List[Identity] = [prop_identity(self.bank, self.core)]
        self.imports = _st9_put_imports(ids)


def load(mut f: Fresh, rows: _St9Rows) raises StoreError -> List[UInt32]:
    var b = Budget(UInt64.MAX)
    var decls = _st9_put_decls(List[List[UInt8]]())
    var loaded = _st9_load(rows, f.imports, decls, List[_St9Export](), f.core.refs, f.core.base(), f.bank, f.w, b)
    return loaded.ids.copy()


def refused(rows: _St9Rows, what: String, needle: String) raises:
    """Loading `rows` into a fresh bank is refused with `FORMAT`, naming `needle`."""
    var f = Fresh()
    var message = String()
    var kind = StoreErrorKind.LIBRARY
    var failed = False
    try:
        _ = load(f, rows)
    except e:
        failed = True
        kind = e.kind
        message = e.message
    assert_true(failed, String(what, ": refused"))
    assert_true(kind == StoreErrorKind.FORMAT, String(what, ": FORMAT, not ", message))
    assert_true(message.find(needle) >= 0, String(what, ": ", message))


def test_load_and_map() raises:
    var f = Fresh()
    var ids = load(f, fixed())
    var view = f.bank.check_view()
    var x = LocalId(ids[5])
    var row = view.local(x)
    assert_equal(row.parent.index, UInt32(0), "fixed over the empty frame")
    assert_equal(row.type.index, f.core.prop.index, "of type Prop")
    var name = List[UInt8]()
    view.append_bytes(row.name, name)
    assert_equal(String(unsafe_from_utf8=name), "x", "named x")
    assert_equal(view.local_frame(x).value().index, ids[6], "its fix frame is the row after it")
    var n = view.node(NodeId(ids[7]))
    assert_equal(n.head.index, view.core().local, "a local node")
    assert_equal(n.payload, UInt64(ids[5]), "whose payload is the local's id")
    # The same rows on a fresh chain over the same bank: the binding site maps to the bank's local and frame.
    var locals = view.count[T_LOCAL]()
    var frames = view.count[T_CONTEXT]()
    var again = load(f, fixed())
    for r in [5, 6, 7]:
        assert_equal(again[r], ids[r], String("row ", r, " maps to the first load's"))
    view = f.bank.check_view()
    assert_equal(view.count[T_LOCAL](), locals, "no new local")
    assert_equal(view.count[T_CONTEXT](), frames, "no new frame")
    # Another name over the same frame is another local.
    var other = prefix()
    var y: List[UInt8] = [121]
    other.add_pool(y)  # 5 "y"
    other.add(_T_LOCAL, ops([1, 5]))  # 6
    other.add(_T_CONTEXT, ops([3, 1, 2, 6]))  # 7
    var third = load(f, other)
    assert_true(third[6] != ids[5], "y is not x")
    print("st9 binding sites: a LOCAL row with its fix frame loads through fix and maps on a later chain")


def test_refusals() raises:
    var nameless = prefix()
    nameless.add(_T_LOCAL, ops([1, -1]))  # 5
    nameless.add(_T_CONTEXT, ops([3, 1, 2, 5]))  # 6
    refused(nameless, "a LOCAL row without a name", "a type and a name")
    var last = prefix()
    last.add(_T_LOCAL, ops([1, 4]))  # 5, the last row
    refused(last, "a partition ending with a LOCAL row", "ends with a LOCAL row")
    var apart = prefix()
    apart.add(_T_LOCAL, ops([1, 4]))  # 5
    apart.add(_T_HSET, ops([0]))  # 6
    apart.add(_T_CONTEXT, ops([3, 1, 2, 5]))  # 7
    refused(apart, "a LOCAL row not followed by its fix frame", "not followed by its fix frame")
    var twice = fixed()
    twice.add(_T_LOCAL, ops([1, 4]))  # 8: x : Prop over the empty frame again
    twice.add(_T_CONTEXT, ops([3, 1, 2, 8]))  # 9
    refused(twice, "a repeated binding site", "repeats a row of this load")
    # The same binding site in a later partition of the chain.
    var f = Fresh()
    var b = Budget(UInt64.MAX)
    var decls = _st9_put_decls(List[List[UInt8]]())
    var chain = _St9LoadChain()
    _ = _st9_load_frames(fixed(), f.imports, decls, List[_St9Export](), f.core.refs, f.core.base(), f.bank, f.w, chain,
                         b)
    var later = _St9Rows(8)
    later.add(_T_LOCAL, ops([1, 4]))  # 8: rows 1 and 4 are the first partition's
    later.add(_T_CONTEXT, ops([3, 1, 2, 8]))  # 9
    var message = String()
    try:
        _ = _st9_load_frames(later, f.imports, decls, List[_St9Export](), f.core.refs, f.core.base(), f.bank, f.w,
                             chain, b)
    except e:
        assert_true(e.kind == StoreErrorKind.FORMAT, String(e))
        message = e.message
    assert_true(message.find("repeats a row of this load") >= 0, String("a binding site an earlier partition of the ",
                                                                         "chain committed: ", message))
    print("st9 binding sites: a nameless LOCAL row, one without its frame, one last, and a repeated binding site",
          "within a partition and across a chain: FORMAT")


def identity_of(bank: DagBank, core: Core, node: NodeId) raises -> Identity:
    """The identity of the core declaration whose head heads `node`."""
    var view = bank.check_view()
    var d = view.head(view.node(node).head).decl
    for i in range(len(core.decls)):
        if core.decls[i] == d:
            return core.identities[i]
    raise Error("no core declaration")


def theory_frames(entry: Int, theory: Int, positions: List[Int]) -> _St9Rows:
    """`Prop`, `True`, the root theory (row 5) and another theory (row 6), whose generator is a constant declared
    after the core, the empty frame (row 7), then a fix frame of x : Prop (entry 1) or an assume frame of `True`
    (entry 2) over it whose theory field is row `theory`. `positions` are the three declarations' places in
    section 1."""
    var rows = _St9Rows()
    rows.add(_T_REF, ops([positions[0], 0]))  # 0 core.Prop
    rows.add(_T_REF, ops([positions[1], 0]))  # 1 core.True
    rows.add(_T_REF, ops([positions[2], 0]))  # 2 the constant
    rows.add(_T_TYPE, ops([0, 0]))  # 3 Prop
    rows.add(_T_SPINE, ops([1, 0]))  # 4 True
    rows.add(_T_THEORY, ops([0]))  # 5 the root theory
    rows.add(_T_THEORY, ops([1, 2]))  # 6 the theory after the constant
    rows.add(_T_CONTEXT, ops([-1, 0, 5]))  # 7 the empty frame
    if entry == 1:
        var x: List[UInt8] = [120]
        rows.add_pool(x)  # 8 "x"
        rows.add(_T_LOCAL, ops([3, 8]))  # 9
        rows.add(_T_CONTEXT, ops([7, 1, theory, 9]))  # 10
    else:
        rows.add(_T_CONTEXT, ops([7, 2, theory, 4]))  # 8
    return rows^


def load_theory_frames(entry: Int, theory: Int) raises:
    """Load `theory_frames(entry, theory)` into a fresh bank that also holds a constant declared after the core, in
    its own segment."""
    var f = Fresh()
    var b = Budget(UInt64.MAX)
    var root = TheoryId(f.core.root)
    var segment = f.w.new_segment(root)
    var ops_c = [f.w.intern_bytes(String("demo.c").as_bytes(), b).index, f.core.prop.index, UInt32(0)]
    var c = f.w.declare(DECL_CONSTANT, segment, root, Span(ops_c))
    _ = f.w.publish()
    var c_id = Identity(InlineArray[UInt8, 32](fill=0xEE))
    var refs = f.core.refs.copy()
    refs[c_id] = c.index
    var ids: List[Identity] = [prop_identity(f.bank, f.core), identity_of(f.bank, f.core, f.core.true_n), c_id]
    # Section 1 lists them strictly increasing; each REF row names its declaration's place there.
    var positions = List[Int]()
    for i in range(3):
        var k = 0
        for j in range(3):
            if _identity_less(ids[j], ids[i]):
                k += 1
        positions.append(k)
    var sorted = List[Identity]()
    for k in range(3):
        for i in range(3):
            if positions[i] == k:
                sorted.append(ids[i])
    var imports = _st9_put_imports(sorted)
    var rows = theory_frames(entry, theory, positions)
    var decls = _st9_put_decls(List[List[UInt8]]())
    _ = _st9_load(rows, imports, decls, List[_St9Export](), refs, f.core.base(), f.bank, f.w, b)


def test_frame_theory() raises:
    for entry in [1, 2]:
        var what = String("a fix frame") if entry == 1 else String("an assume frame")
        load_theory_frames(entry, 5)
        var message = String()
        var failed = False
        try:
            load_theory_frames(entry, 6)
        except e:
            failed = True
            message = String(e)
            assert_true(message.startswith("FORMAT"), String(what, ": FORMAT, not ", message))
        assert_true(failed, String(what, " naming another theory than its parent's is refused"))
        assert_true(message.find("a frame whose theory is not its parent's") >= 0, String(what, ": ", message))
    print("st9 binding sites: a fix frame and an assume frame load at their parent's theory and are refused at",
          "another: FORMAT")


def run() raises:
    """Run the test's checks."""
    test_load_and_map()
    test_refusals()
    test_frame_theory()


def main() raises:
    run()
