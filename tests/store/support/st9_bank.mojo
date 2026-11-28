"""A bank on `core_prefix` and its ST9 library, for the partition tests and the article slice (ST9.8, ST9.9).

`Core` bootstraps a bank with judgment_core's logic core; `theory_pass`
stands in for S2's theory pass; `publish` writes a partition from a bank
and `load` reads one into a fresh bank.
"""
from std.collections import Dict
from termbank import Budget
from termbank.dag import (
    AnswerRow, CoreIds, DagBank, DagWriter, DeclId, FactRow, HeadId, NONE, NodeId, ProofId, SegId, T_THEORY, TheoryId, VERDICT_THEORY,
    Verdict,
)
from judgment_core import core_prefix
from judgment_store._identity_types import Identity, core_identity, identity
from judgment_store._st9_codec import _St9Export, _st9_encode, _st9_decode, _st9_encode_exports, _st9_decode_exports, _Digest
from judgment_store._st9_decls import _DeclIds, _dag_declaration_bytes, _key_scratch
from judgment_store._st9_loader import _st9_core_refs, _st9_load, _st9_put_imports, _st9_put_decls
from judgment_store._st9_partition import _St9Sections, _st9_write_partition, _st9_read_partition
from judgment_store._st9_rows import _T_PART
from judgment_store._st9_writer import _LayoutOperands, _St9Selection, _st9_rows_from_bank

def name(mut w: DagWriter, text: String) raises -> UInt32:
    var b = Budget(UInt64.MAX)
    return w.intern_bytes(text.as_bytes(), b).index


def node(mut w: DagWriter, head: HeadId, children: List[NodeId]) raises -> NodeId:
    var b = Budget(UInt64.MAX)
    return w.intern_node(head, 0, Span(children), b)


struct Core(Movable):
    """The logic core as `core_prefix` commits it, with its declarations in order and their identities."""

    var ids: CoreIds
    var decls: List[UInt32]
    var identities: List[Identity]
    var refs: Dict[Identity, UInt32]
    var base_vector: List[UInt32]
    var segment: UInt32
    var root: UInt32
    var frame: UInt32
    var prop: NodeId
    var true_n: NodeId
    var eq_h: HeadId
    var propext: UInt32

    def __init__(out self, mut bank: DagBank, mut w: DagWriter) raises:
        var b = Budget(UInt64.MAX)
        self.ids = core_prefix(w, b)
        _ = w.publish()
        var view = bank.check_view()
        var c = _st9_core_refs(view)
        self.base_vector = c.base.copy()
        self.refs = c.refs.copy()
        self.segment = c.base[0]
        self.decls = List[UInt32]()
        self.identities = List[Identity]()
        var name = List[UInt8]()
        for k in range(1, Int(c.base[1]) + 1):
            var d = view.decl_at(SegId(self.segment), UInt32(k)).value()
            name.clear()
            view.append_bytes(view.decl(d).name, name)
            self.decls.append(d.index)
            self.identities.append(core_identity(String(unsafe_from_utf8=name)))
        self.root = self.ids.root
        self.frame = 0
        self.prop = NodeId(self.ids.prop)
        self.true_n = NodeId(self.ids.true_)
        self.eq_h = HeadId(self.ids.eq)
        self.propext = self.ids.propext

    def base(self) -> List[UInt32]:
        return self.base_vector.copy()


def theory_pass(mut bank: DagBank, root: UInt32, signature: UInt32 = NONE) raises:
    """The theory pass, stood in for: every row so far decided, each theory's signature answer `signature` or itself.

    An article's bank passes the empty theory, as S2's construction engine
    builds every term over it.
    """
    var view = bank.check_view()
    var answers = List[AnswerRow]()
    for t in range(Int(view.count[T_THEORY]())):
        answers.append(AnswerRow(1, UInt32(t), NONE, NONE, UInt32(t) if signature == NONE else signature, 0, 1))
    _ = bank.submit(Verdict(view, view.theory_mark(), view.top(), view.top(), 0, List[FactRow](), answers^, kind=VERDICT_THEORY))


@fieldwise_init
struct Library(Movable):
    var file: List[UInt8]
    var root: _Digest
    var decl_bytes: List[List[UInt8]]
    var blocks: List[UInt8]
    var part_rows: Int


def less(a: Identity, b: Identity) -> Bool:
    for i in range(32):
        if a.bytes[i] != b.bytes[i]:
            return a.bytes[i] < b.bytes[i]
    return False


def sorted_identities(ids: List[Identity]) -> List[Identity]:
    var out = ids.copy()
    for i in range(1, len(out)):
        var x = out[i]
        var j = i
        while j > 0 and less(x, out[j - 1]):
            out[j] = out[j - 1]
            j -= 1
        out[j] = x
    return out^


def position_of(ids: List[Identity], id: Identity) raises -> Int:
    for i in range(len(ids)):
        if ids[i] == id:
            return i
    raise Error("not listed")


def publish(bank: DagBank, core: Core, own: List[UInt32], proofs: List[UInt32], names: List[String],
            verified: Bool = True, export_decls: List[UInt32] = []) raises -> Library:
    """The writer: rows from the bank, declarations as ST1.4 bytes, the export table, the partition file."""
    var b = Budget(UInt64.MAX)
    var keys = _key_scratch()
    var view = bank.check_view()
    var sel = _St9Selection(256, core.segment)
    # Section 1 lists the imported identities in increasing order: a REF row names its position there.
    var sorted = sorted_identities(core.identities)
    for i in range(len(core.decls)):
        sel.import_declaration(DeclId(core.decls[i]), position_of(sorted, core.identities[i]))
    for i in range(len(own)):
        sel.own_declaration(DeclId(own[i]), i)
    for p in proofs:
        sel.export(ProofId(p))
    var rows = _st9_rows_from_bank(view, sel, _LayoutOperands(), b, require_verified=verified)
    var part_rows = 0
    for r in range(rows.count()):
        if rows.tag(r) == _T_PART:
            part_rows += 1
    # Declarations in commit order: each identity is known before a later one cites it.
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var decl_bytes = List[List[UInt8]]()
    for d in own:
        var bytes = _dag_declaration_bytes(view, DeclId(d), ids, keys, b)
        ids.set(d, identity(bytes))
        decl_bytes.append(bytes^)
    # The export table: by name, each entry's proof as its row number.
    var exports = List[_St9Export]()
    for i in range(len(proofs)):
        # Each entry's declaration: given, or by default the last ones, in order.
        var at = len(own) - len(proofs) + i
        if len(export_decls) > 0:
            for j in range(len(own)):
                if own[j] == export_decls[i]:
                    at = j
        exports.append(_St9Export(names[i], _Digest(fill=UInt8(i)), at, sel.proof_rows[i]))
    var dag = _st9_encode(rows, len(core.decls), len(own), b)
    var sections = _St9Sections()
    sections.set(1, _st9_put_imports(sorted))
    sections.set(2, _st9_put_decls(decl_bytes))
    var file = _st9_write_partition(sections^, dag, _st9_encode_exports(exports, b), b)
    return Library(file^, dag.root.copy(), decl_bytes^, dag.blocks.copy(), part_rows)




@fieldwise_init
struct Loaded(Movable):
    var bank: DagBank
    var core: Core
    var decls: List[UInt32]
    var proofs: List[UInt32]
    var names: List[String]
    var plain: UInt32
    """The fresh bank's empty theory, interned after the load."""


def load_all(lib: Library, own: Int) raises -> Loaded:
    """A fresh bank with core_prefix, the partition loaded into it, with its exports."""
    var b = Budget(UInt64.MAX)
    var fresh = DagBank()
    var fw = fresh.writer()
    var core = Core(fresh, fw)
    var sections = _st9_read_partition(lib.file, b)
    var rows = _st9_decode(sections.directory, sections.blocks, lib.root.copy(), len(core.decls), own, b)
    var exports = _st9_decode_exports(sections.contents[9], rows, own, b)
    var loaded = _st9_load(rows, sections.contents[0], sections.contents[1], exports, core.refs, core.base(), fresh, fw, b)
    var plain = fw.intern_theory(Span(List[UInt32]()), 0, TheoryId(NONE), b).index
    _ = fw.publish()
    return Loaded(fresh^, core^, loaded.decls.copy(), loaded.proofs.copy(), loaded.names.copy(), plain)


def load(lib: Library, own: Int) raises -> Tuple[DagBank, Core, List[UInt32]]:
    """A fresh bank with core_prefix, the partition loaded into it."""
    var b = Budget(UInt64.MAX)
    var fresh = DagBank()
    var fw = fresh.writer()
    var core = Core(fresh, fw)
    var sections = _st9_read_partition(lib.file, b)
    var rows = _st9_decode(sections.directory, sections.blocks, lib.root.copy(), len(core.decls), own, b)
    var exports = _st9_decode_exports(sections.contents[9], rows, own, b)
    var loaded = _st9_load(rows, sections.contents[0], sections.contents[1], exports, core.refs, core.base(), fresh, fw, b)
    return (fresh^, core^, loaded.decls.copy())

