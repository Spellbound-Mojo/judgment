"""A converter's bank on `core_prefix` and its ST9 partition.

`_St9Core` bootstraps a bank with judgment_core's logic core and keeps its
declarations, in order, with their identities. `_st9_publish_bank` writes
one partition from the bank: every row the selection reaches, the
partition's own declarations as ST1.4 bytes after the core's, and the
export table. The article slice test and the conversion driver share them.
"""
from std.collections import Dict
from termbank import Budget, Sha256
from termbank.dag import DagBank, DagView, DagWriter, DeclId, HeadId, NodeId, ProofId, SegId, T_DECL
from judgment_core import Scratch, ScratchLimits, check_theory, core_prefix
from ._identity_types import Identity, core_identity, identity
from ._order import _ByIdentity, _merge_order, _sorted_identities
from ._st9_codec import _St9Export, _st9_encode, _st9_encode_exports, _Digest
from ._st9_decls import _DagTables, _DeclIds, _bank, _dag_declaration_bytes, _key_scratch, _u32
from .errors import StoreError, StoreErrorKind
from ._st9_loader import _join, _st9_core_refs, _st9_put_imports, _st9_put_decls
from ._st9_partition import _St9Sections, _st9_write_partition
from ._st9_writer import _LayoutOperands, _St9Selection, _st9_rows_from_bank


struct _St9Core(Movable):
    """The logic core as `core_prefix` commits it: its declarations in order, their identities and its segment."""

    var decls: List[UInt32]
    var identities: List[Identity]
    var segment: UInt32
    var root: UInt32
    var refs: Dict[Identity, UInt32]
    """Its declarations by identity, as a load resolves imports."""
    var base: List[UInt32]
    """The root theory's version vector: the core's (segment, count) pairs."""
    var profile_start: Int
    """Where the profile's declarations begin in `decls` and `identities`; the core's come first."""
    var library_start: Int
    """Where a base library's declarations begin, after the profile's: imported like them, but not the profile."""
    var prefix: List[UInt32]
    """The imported prefix's version vector: `base`, joined with the profile's closed segments, and a statement-only
    import's segment once one is taken (`take_import`)."""
    var import_start: Int
    """Where a statement-only import's declarations begin in `decls` (ST9.8); -1 when there is none."""
    var core_end: UInt64
    """The sequence number that ends the core prefix: the bank's committed rows once the core is published."""
    var library_kinds: Dict[Identity, UInt8]
    """The library kind of each imported library declaration: `DECL_PROVEN` for a `Proven`'s `Axiom` stand-in, whose
    bank kind is `DECL_AXIOM`; otherwise its bank kind."""

    def __init__(out self, mut bank: DagBank, mut w: DagWriter) raises StoreError:
        """Commit the core prefix through `w` and publish it.

        Args:
            bank: The empty bank `w` writes.
            w: Its writer.
        """
        var b = Budget(UInt64.MAX)
        var ids = core_prefix(w, b)
        _ = w.publish()
        self.core_end = UInt64(bank.committed())
        var view = bank.check_view()
        var c = _st9_core_refs(view)
        self.profile_start = Int(c.base[1])
        self.library_start = Int(c.base[1])
        self.refs = c.refs.copy()
        self.base = c.base.copy()
        self.prefix = c.base.copy()
        self.segment = c.base[0]
        self.root = ids.root
        self.decls = List[UInt32]()
        self.identities = List[Identity]()
        self.library_kinds = Dict[Identity, UInt8]()
        self.import_start = -1
        var name = List[UInt8]()
        for k in range(1, Int(c.base[1]) + 1):
            var d = view.decl_at(SegId(self.segment), UInt32(k)).value()
            name.clear()
            view.append_bytes(view.decl(d).name, name)
            self.decls.append(d.index)
            self.identities.append(core_identity(String(unsafe_from_utf8=name)))

    def add_profile(mut self, view: DagView, decls: List[UInt32], mut budget: Budget) raises StoreError:
        """Take a profile's declarations, built after the core in commit order, as part of the imported prefix.

        Each one's identity is that of its ST1.4 bytes, under its own name
        (a profile's providers keep their names); a later one may cite an
        earlier one. Imports, identity seeding and support records then
        cover the core and the profile alike.

        Args:
            view: The bank's view.
            decls: The profile's declarations, in commit order.
            budget: Charged.
        """
        self.profile_start = len(self.decls)
        var ids = _DeclIds()
        for i in range(len(self.decls)):
            ids.set(self.decls[i], self.identities[i])
        var keys = _key_scratch()
        for d in decls:
            var id = identity(_dag_declaration_bytes(view, DeclId(d), ids, keys, budget))
            ids.set(d, id)
            self.decls.append(d)
            self.identities.append(id)
            self.refs[id] = d
            try:
                var row = view.decl(DeclId(d))
                self.prefix = _join(self.prefix, row.segment.index, row.position)
            except e:
                raise StoreError(StoreErrorKind.LIBRARY, String("a profile declaration: ", e))
        self.library_start = len(self.decls)

    def add_library(mut self, decls: List[UInt32], identities: List[Identity]):
        """Take a loaded base library's declarations, after the core and the profile, as imports of a later version.

        They are imported through `REF` rows like the profile's, but they are
        not the profile: the manifest's profile list stops before them.

        Args:
            decls: The library's declarations, in commit order.
            identities: Their identities.
        """
        for i in range(len(decls)):
            self.decls.append(decls[i])
            self.identities.append(identities[i])
            self.refs[identities[i]] = decls[i]

    def take_import(mut self, decls: List[UInt32], identities: List[Identity], kinds: List[UInt8], segment: UInt32):
        """Take a statement-only import's declarations, in their committed order, after everything taken before.

        They are imported like a base library's (`add_library`), their
        library kinds are noted, and the import segment closes the prefix:
        a partition written or loaded over the import extends it.

        Args:
            decls: The import segment's declarations, in commit order.
            identities: Their library identities.
            kinds: Their library kinds (`DECL_PROVEN` for a stand-in).
            segment: The import segment.
        """
        self.import_start = len(self.decls)
        self.add_library(decls, identities)
        for i in range(len(identities)):
            self.library_kinds[identities[i]] = kinds[i]
        if len(decls) > 0:
            self.prefix = _join(self.prefix, segment, UInt32(len(decls)))

    def profile(self) -> List[Identity]:
        """The profile's identities, strictly increasing: a manifest's profile list."""
        var ids = List[Identity]()
        for i in range(self.profile_start, self.library_start):
            ids.append(self.identities[i])
        # Uncharged: a built-in profile's size is fixed by the code, not by any input.
        var out = List[Identity](capacity=len(ids))
        for k in _merge_order(_ByIdentity(ids), len(ids)):
            out.append(ids[k])
        return out^


def _st9_decide_theories(mut bank: DagBank, trusted: Bool = False) raises StoreError:
    """Decide every published theory the bank has not: a profile's, before its theorems' keys are read.

    `add_profile` reads a profile theorem's statement key in its parent
    theory, which needs that theory's signature verdict.

    Args:
        bank: The bank, its writer's rows published.
        trusted: The undecided rows are a statement-only import (ST9.8): its class layer's coregularity is the
            library's (`check_theory`'s `trusted`).

    Raises:
        StoreError: `LIBRARY` when the theory pass refuses a row.
    """
    var view = bank.check_view()
    if view.theory_mark() >= view.top():
        return
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts, trusted)
    if tv.stop:
        raise StoreError(StoreErrorKind.LIBRARY, String("the theory pass refused a profile row: ", tv.stop.value()))
    try:
        _ = bank.submit(tv^.take())
    except e:
        raise _bank(e)


def _st9_statement_identity(view: DagView, key: NodeId, ids: _DeclIds, mut budget: Budget) raises StoreError -> Identity:
    """The statement identity of a statement's key (Definition I-6).

    SHA-256 of `judgment/stmt/1`, a zero byte, and the serialization of
    Definition I-1 of an object with the one root `key` and no fields: the
    reference table, then the node table, written by `_DagTables` as a
    declaration's are. `ids` must hold every declaration the key cites.

    Args:
        view: The bank's view.
        key: The key, a bank node: `Constructor.provided_statement`'s result.
        ids: Declaration identities.
        budget: Charged per node.

    Returns:
        The identity.

    Raises:
        StoreError: `MISSING_DEPENDENCY` for a cited declaration with no identity; `LIBRARY` for an open or
            malformed term; `LIMIT` for budget.
    """
    var tables = _DagTables()
    var nodes = List[UInt8]()
    try:
        tables.root(view, key.index, budget)
        var arrow = view.head(HeadId(view.core().arrow)).decl
        tables.write_nodes(view, arrow, nodes, budget)
    except e:
        raise _bank(e)
    var out = List[UInt8](capacity=4 + 36 * len(tables.refs) + len(nodes))
    _u32(out, len(tables.refs))
    for r in tables.refs:
        var id = ids.get(UInt32(r >> 32))
        for i in range(32):
            out.append(id.bytes[i])
        _u32(out, Int(r & 0xFFFF_FFFF))
    out.extend(nodes[:])
    var state = Sha256()
    state.update(String("judgment/stmt/1\0").as_bytes())
    state.update(out[:])
    return Identity(state^.finish())


@fieldwise_init
struct _St9Library(Movable):
    """One written partition: the file, its Merkle root, its declarations' bytes and its blocks."""

    var file: List[UInt8]
    var root: _Digest
    var decl_bytes: List[List[UInt8]]
    var blocks: List[UInt8]



def _st9_publish_bank(bank: DagBank, core: _St9Core, own: List[UInt32], proofs: List[UInt32], names: List[String],
                      export_decls: List[UInt32], verified: Bool = True) raises StoreError -> _St9Library:
    """Write one partition of `bank`.

    Args:
        bank: The bank; with `verified`, every published row must be below its watermark.
        core: Its logic core, imported by identity.
        own: The partition's declarations in commit order.
        proofs: The exported proofs, by name order of `names`.
        names: The export names, sorted.
        export_decls: Each export's declaration, one of `own`.
        verified: Whether to require every row verified.

    Returns:
        The partition.
    """
    var b = Budget(UInt64.MAX)
    var keys = _key_scratch()
    var view = bank.check_view()
    var sel = _St9Selection(Int(view.count[T_DECL]()), core.segment)
    # Section 1 lists the imported identities in increasing order: a REF row names its position there.
    var sorted = _sorted_identities(core.identities, b)
    var position = Dict[Identity, Int]()
    for i in range(len(sorted)):
        if sorted[i] not in position:
            position[sorted[i]] = i
    for i in range(len(core.decls)):
        sel.import_declaration(DeclId(core.decls[i]), position[core.identities[i]])
    for i in range(len(own)):
        sel.own_declaration(DeclId(own[i]), i)
    for p in proofs:
        sel.export(ProofId(p))
    var rows = _st9_rows_from_bank(view, sel, _LayoutOperands(), b, require_verified=verified)
    # Declarations in commit order: each identity is known before a later one cites it.
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var at = Dict[UInt32, Int]()
    var decl_bytes = List[List[UInt8]]()
    for i in range(len(own)):
        var bytes = _dag_declaration_bytes(view, DeclId(own[i]), ids, keys, b)
        ids.set(own[i], identity(bytes))
        decl_bytes.append(bytes^)
        at[own[i]] = i
    var exports = List[_St9Export]()
    for i in range(len(proofs)):
        exports.append(_St9Export(names[i], _Digest(fill=UInt8(i)), at[export_decls[i]], sel.proof_rows[i]))
    var dag = _st9_encode(rows, len(core.decls), len(own), b)
    var sections = _St9Sections()
    sections.set(1, _st9_put_imports(sorted))
    sections.set(2, _st9_put_decls(decl_bytes))
    var file = _st9_write_partition(sections^, dag, _st9_encode_exports(exports, b), b)
    return _St9Library(file^, dag.root.copy(), decl_bytes^, dag.blocks.copy())
