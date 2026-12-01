"""Trusted statement-only import of a proof-DAG library (ST9.8, library format 2.2).

A theorem is imported without its proof rows and without the library's
prefix. The manifest's declaration index (ST7.3 section 7) gives the
closure: the wanted declarations, every declaration their ST1.4 records
cite, transitively, and the whole class layer (`Class`, `ClassRelation`
and `Instance`, whose arities membership reads, and what they cite). Only the
partitions holding the closure are read, and of those only section 2.

The closure is declared in the library's commit order, (partition,
section-2 position), into one new segment after the profile. That order
is topological, since the library committed it, and it is the order a
whole-library load gives the same declarations, so a theory "just after"
an imported declaration names the same set in both (ST9.1). A `Proven` is
declared as an `Axiom` with the same fields and bound, through `_St9Core`,
to the library `Proven`'s identity: its stand-in. A stand-in is never an
own declaration of a written library. A bounded theory pass and a check
of the new rows then run over the import segment.

Trust: every byte used is pinned by the hash chain `CURRENT` → manifest →
declaration identity: each declaration's bytes must have the identity the
manifest's index lists. Of a partition file only the container header,
the first two section headers and section 2's payload are read. The
trusted party is the version's producer, transitively through its bases;
an imported statement holds in every model of all of the library's
axioms (ST9.8). The imported statements are
trusted, not rechecked: their proofs were checked when the library was
published (ST9.8).
"""
from fp.adt import GraphScratch, GraphView, GraphVisitor, dag_visit_memoized
from fp.callables import OnceThunk
from fp.data import Ok, Err
from fp.effects.async_runtime import IO
from ._effects import _BudgetResult, _run_store_io
from std.collections import Array as InlineArray, Dict
from std.memory import ArcPointer, Pointer
from termbank import Budget
from termbank.dag import (
    DECL_AXIOM, DECL_CLASS, DECL_CLASS_RELATION, DECL_INSTANCE, DECL_PROVEN, DagBank, DagView,
    DagWriter, DeclId, NONE, SegId, TheoryId,
)
from .container import ContainerLimits
from .errors import StoreError, StoreErrorKind
from ._check_dag import _check_all
from ._identity_types import Identity, _identity_less, identity
from ._library_dir import _LibraryVersion, _read_version
from ._manifest import (
    PROFILE, _Manifest,
)
from ._st9_bank import _St9Core, _st9_decide_theories
from ._declaration_input import _DeclarationReader, _FieldWalker, _S
from ._st9_decls import _CoreHeads, _DeclIds, _bank, _dag_declaration_bytes, _key_scratch, _rebuild_declaration
from ._st9_loader import _join, _st9_core_refs
from ._st9_input import _declaration_starts, _section_declaration
from ._sections import _inflate_section


struct _St9Imported(Movable):
    """What a statement-only import declared, and the version it read."""

    var decls: List[UInt32]
    """The import segment's declarations, in commit order."""
    var identities: List[Identity]
    """Their library identities, in the same order."""
    var segment: Optional[Tuple[UInt32, Int]]
    """The import segment and its declaration count; None when nothing was imported."""
    var standins: Dict[Identity, UInt32]
    """Each imported library `Proven`'s identity → its `Axiom` stand-in."""
    var providers: Dict[Identity, UInt32]
    """Each statement whose provider was imported → that declaration (a stand-in or a declaration)."""
    var manifest: ArcPointer[_Manifest]
    """Shared immutable version metadata; publication borrows it without copying its arrays."""
    var current: Identity
    """The version's manifest hash."""
    var bytes_read: Int
    """The partition files' bytes read: each one's container header, first two section headers and section 2."""
    var decl_bytes: Int
    """The imported declarations' ST1.4 bytes."""
    var partitions_read: Int
    """How many partitions were read."""

    def __init__(out self, current: Identity, var manifest: _Manifest = _Manifest([], None, [], [], [], [])):
        self.decls = List[UInt32]()
        self.identities = List[Identity]()
        self.segment = None
        self.standins = Dict[Identity, UInt32]()
        self.providers = Dict[Identity, UInt32]()
        self.manifest = ArcPointer(manifest^)
        self.current = current
        self.bytes_read = 0
        self.decl_bytes = 0
        self.partitions_read = 0


def _read_import_version(path: String, version: Optional[Identity], mut budget: Budget) raises StoreError -> _LibraryVersion:
    """Execute the shared checked manifest reader through an owned IO action."""
    return _run_store_io(IO[_BudgetResult[_LibraryVersion], StoreError].blocking(
        _ReadImportVersion(path, version, budget))).take(budget)


@fieldwise_init
struct _ImportSection(Movable):
    var bytes: List[UInt8]
    var bytes_read: Int

    def take(deinit self) -> List[UInt8]:
        return self.bytes^


def _st9_section2(path: String, length: Int, mut budget: Budget) raises StoreError -> _ImportSection:
    """A kind-6 partition's section 2, inflated, read by seeking (ST1.3): the container header, then each section's
    12-byte header, skipping section 1's payload; the file's other bytes are not read. Returns the content and the
    bytes read.

    The container's digest is not checked: a statement-only import checks
    each declaration it takes against the identity the manifest's index
    lists (ST9.8), which pins exactly the bytes it uses.

    Raises:
        StoreError: `FORMAT` for another container or a malformed header or section; `IO`; `LIMIT`.
    """
    return _run_store_io(IO[_BudgetResult[_ImportSection], StoreError].blocking(
        _ReadImportSection(path, length, budget))).take(budget)


def _st9_section2_read(path: String, length: Int, mut budget: Budget) raises StoreError -> _ImportSection:
    """Read owned inputs inside a blocking IO leaf; no session or writer is captured."""
    var header: List[UInt8]
    var h1: List[UInt8]
    var h2: List[UInt8]
    var payload: List[UInt8]
    var n1 = 0
    var n2 = 0
    try:
        with open(path, "r") as f:
            header = f.read_bytes(61)
            h1 = f.read_bytes(12)
            if len(h1) == 12:
                for i in range(8):
                    n1 |= Int(h1[4 + i]) << (8 * i)
            if n1 < 0 or n1 > length:
                n1 = 0
            _ = f.seek(61 + 12 + n1)
            h2 = f.read_bytes(12)
            if len(h2) == 12:
                for i in range(8):
                    n2 |= Int(h2[4 + i]) << (8 * i)
            if n2 < 0 or n2 > length:
                n2 = 0
            payload = f.read_bytes(n2)
    except e:
        raise StoreError(StoreErrorKind.IO, String("reading ", path, ": ", e))
    if len(header) != 61 or header[0] != 74 or header[1] != 68 or header[2] != 71 or header[3] != 66:
        raise StoreError(StoreErrorKind.FORMAT, String(path, ": not a container"))
    if header[56] != 6:
        raise StoreError(StoreErrorKind.FORMAT, String(path, ": not a proof-DAG partition (container kind 6)"), 56)
    if len(h1) != 12 or _u32(h1, 0) != 1 or 61 + 24 + n1 > length:
        raise StoreError(StoreErrorKind.FORMAT, String(path, ": section 1 is not where ST9.1 puts it"), 61)
    if len(h2) != 12 or _u32(h2, 0) != 2 or 61 + 24 + n1 + n2 > length or len(payload) != n2:
        raise StoreError(StoreErrorKind.FORMAT, String(path, ": section 2 is not where ST9.1 puts it"), 61 + 12 + n1)
    # Section 2 compresses well: its raw length may exceed the file's. The limit is ST1.3's section limit, as for a
    # whole read (`_st9_read_partition`); the stream's own ratio bound still caps it by the bytes read.
    return _ImportSection(_inflate_section(payload, ContainerLimits().max_section_bytes, budget), 61 + 24 + n2)


def _whole_layer_in_order(m: _Manifest, order: List[Int], decls: List[UInt32], view: DagView) raises StoreError -> Bool:
    """Whether an import may take its class layer's coregularity from the library (ST9.8): it declared every
    `Class`, `ClassRelation` and `Instance` of the version's index, in strictly increasing (partition, section-2
    position) order, each with the kind the index lists (a `Proven`'s stand-in an `Axiom`)."""
    var layer = 0
    for d in m.decls:
        if _class_layer(d.kind):
            layer += 1
    var seen = 0
    for i in range(len(order)):
        ref e = m.decls[order[i]]
        if i > 0:
            ref p = m.decls[order[i - 1]]
            if not (p.partition < e.partition or (p.partition == e.partition and p.position < e.position)):
                return False
        var kind: UInt8
        try:
            kind = view.decl_kind(DeclId(decls[i]))
        except err:
            raise _bank(err)
        if kind != e.kind and not (e.kind == DECL_PROVEN and kind == DECL_AXIOM):
            return False
        if _class_layer(e.kind):
            seen += 1
    return seen == layer


def _class_layer(kind: UInt8) -> Bool:
    return kind == DECL_CLASS or kind == DECL_CLASS_RELATION or kind == DECL_INSTANCE


struct _ManifestCitesGraph[mo: Origin[mut=False]](GraphView):
    comptime Node = Int
    comptime Error = Never

    var m: Pointer[_Manifest, Self.mo]

    def __init__(out self, m: Pointer[_Manifest, Self.mo]):
        self.m = m

    @always_inline
    def node_key(self, node: Int) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: Int) -> Int:
        return len(self.m[].decls[node].cites)

    @always_inline
    def child(self, node: Int, index: Int) -> Int:
        return self.m[].decls[node].cites[index]


struct _ImportMarkVisitor[mo: Origin[mut=False], ko: Origin[mut=True], ao: Origin[mut=True]](GraphVisitor):
    comptime Node = Int
    comptime Error = Never

    var m: Pointer[_Manifest, Self.mo]
    var keys: Pointer[List[Int], Self.ko]
    var at: Pointer[Dict[Int, Int], Self.ao]

    def __init__(out self, m: Pointer[_Manifest, Self.mo], keys: Pointer[List[Int], Self.ko],
                 at: Pointer[Dict[Int, Int], Self.ao]):
        self.m = m
        self.keys = keys
        self.at = at

    def visit(mut self, node: Int) -> Bool:
        var key = (self.m[].decls[node].partition << 31) | self.m[].decls[node].position
        self.keys[].append(key)
        self.at[][key] = node
        return True


def _st9_import_closure(m: _Manifest, wanted: List[Identity], all: Bool) raises StoreError -> List[Int]:
    """The section-7 positions to import, in commit order: the wanted declarations (or every one but the superseded
    axioms, with `all`), the whole class layer, and everything their records cite, transitively.

    A wanted identity names a statement (section 3) or a declaration (section 7). A profile statement needs nothing.

    Raises:
        StoreError: `MISSING_DEPENDENCY` for an identity the version neither states nor declares.
    """
    var n = len(m.decls)
    var roots = List[Int]()
    if all:
        # Every declaration but a superseded axiom (section 8), which provides nothing in the version and whose
        # canonical name its statement's new provider bears; a record that cites one still brings it in.
        var replaced = List[Bool](length=n, fill=False)
        for e in m.superseded:
            var at = m.find_decl(e.provider.identity)
            if at and m.decls[at.value()].kind == DECL_AXIOM:
                replaced[at.value()] = True
        for i in range(n):
            if not replaced[i]:
                roots.append(i)
    else:
        for id in wanted:
            var at = m.find_decl(id)
            if not at:
                # Section 3 is strictly increasing by statement identity: bisect it.
                var found = False
                var lo = 0
                var hi = len(m.statements)
                while lo < hi:
                    var mid = (lo + hi) // 2
                    if _identity_less(m.statements[mid].identity, id):
                        lo = mid + 1
                    else:
                        hi = mid
                if lo < len(m.statements) and m.statements[lo].identity == id:
                    found = True
                    ref st = m.statements[lo]
                    if st.kind != PROFILE:
                        at = m.find_decl(st.provider.identity)
                        if not at:
                            raise StoreError(StoreErrorKind.FORMAT, String("statement ", id, "'s provider is not in the declaration index"))
                if not found:
                    raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("the library neither states nor declares ", id))
            if at:
                roots.append(at.value())
        for i in range(n):
            if _class_layer(m.decls[i].kind):
                roots.append(i)
    var keys = List[Int]()
    var at = Dict[Int, Int]()
    var graph = _ManifestCitesGraph(Pointer(to=m))
    var visitor = _ImportMarkVisitor(Pointer(to=m), Pointer(to=keys), Pointer(to=at))
    var scratch = GraphScratch[UInt8]()
    for r in roots:
        dag_visit_memoized(graph, r, visitor, scratch, keep_memo=True)
    # Commit order: by partition, then section-2 position.
    sort(keys)
    var out = List[Int](capacity=len(keys))
    for k in keys:
        out.append(at.get(k).value())
    return out^


struct _St9Declared(Movable):
    """What `_st9_declare_closure` wrote: the declarations in commit order, their identities and library kinds, the
    stand-ins and the segment, with the bytes read."""

    var decls: List[UInt32]
    var identities: List[Identity]
    var kinds: List[UInt8]
    var standins: Dict[Identity, UInt32]
    var segment: SegId
    var bytes_read: Int
    var partitions_read: Int
    var decl_bytes: Int

    def __init__(out self):
        self.decls = List[UInt32]()
        self.identities = List[Identity]()
        self.kinds = List[UInt8]()
        self.standins = Dict[Identity, UInt32]()
        self.segment = SegId(NONE)
        self.bytes_read = 0
        self.partitions_read = 0
        self.decl_bytes = 0


def _st9_declare_closure(path: String, m: _Manifest, order: List[Int], mut w: DagWriter,
                         mut known: Dict[Identity, UInt32], prefix: List[UInt32],
                         mut budget: Budget) raises StoreError -> _St9Declared:
    """Declare the closure `order` (positions in the index, in commit order) into one new segment over the theory
    `prefix` (a version vector), each declaration parented on the theory just after the one before, a `Proven` as its
    `Axiom` stand-in (ST9.8). Each declaration's bytes are read from its partition's section 2 and must have the
    index's identity; `known` resolves the identities they cite and takes each new one."""
    # Closure order is monotone by partition: retain only the current section and its offsets.
    var out = _St9Declared()
    var current = -1
    var s2 = List[UInt8]()
    var starts = List[Int]()
    var view = w.view()
    var heads = _CoreHeads(view)
    var root: TheoryId
    try:
        root = w.intern_theory(Span(prefix), 0, TheoryId(NONE), budget)
        out.segment = w.new_segment(root)
    except e:
        raise _bank(e)
    for i in range(len(order)):
        ref entry = m.decls[order[i]]
        var p = entry.partition
        if p != current:
            if p < current:
                raise StoreError(StoreErrorKind.FORMAT, "declaration closure is not in partition order")
            # Drop the preceding allocation before inflating the next section.
            _ = s2^
            _ = starts^
            ref record = m.partitions[p]
            var read = _st9_section2(String(path, "/parts/", record.file, ".jlp"), record.length, budget)
            out.bytes_read += read.bytes_read
            out.partitions_read += 1
            s2 = read^.take()
            starts = _declaration_starts(s2)
            if len(starts) != record.declarations:
                raise StoreError(StoreErrorKind.FORMAT, "a partition's section 2 differs from its declaration count")
            current = p
        var declaration = _section_declaration(s2, starts, entry.position)
        if declaration.id != entry.identity:
            raise StoreError(StoreErrorKind.IDENTITY, String("declaration ", entry.identity, " in partition ", p,
                             " has other bytes"))
        out.decl_bytes += len(declaration.bytes)
        var parent = root
        if i > 0:
            var vec = _join(prefix, out.segment.index, UInt32(i))
            try:
                parent = w.intern_theory(Span(vec), 0, TheoryId(NONE), budget)
            except e:
                raise _bank(e)
        view = w.view()
        var rebuilt = _rebuild_declaration(declaration.bytes, known, heads, view, w, out.segment, parent, NONE, budget,
                                           as_axiom=True)
        known[entry.identity] = rebuilt.decl.index
        out.decls.append(rebuilt.decl.index)
        out.identities.append(entry.identity)
        out.kinds.append(entry.kind)
        if entry.kind == DECL_PROVEN:
            out.standins[entry.identity] = rebuilt.decl.index
    # Every row written is published, so that a check view sees the last declaration too.
    _ = w.publish()
    return out^


def _st9_import_statements(path: String, version: Optional[Identity], wanted: List[Identity], mut bank: DagBank,
                           w: ArcPointer[DagWriter], mut core: _St9Core, mut budget: Budget,
                           all: Bool = False) raises StoreError -> _St9Imported:
    """Import the statements `wanted` from a library version, trusted, without proofs.

    The bank holds the core and the profile, committed through `w`, and
    `core` describes them. The closure (`_st9_import_closure`) is declared
    in commit order into one new segment after `core.prefix`, each
    declaration's parent the theory just after the one before; a `Proven`
    as its `Axiom` stand-in. `core` then takes the import (`take_import`):
    the declarations resolve by their library identities and the import
    segment closes its prefix. A bounded theory pass and a check of the new
    rows follow.

    Args:
        path: The library directory.
        version: The version to read, by manifest hash: `CURRENT` or an ancestor; none for `CURRENT`.
        wanted: Statement or declaration identities.
        bank: The bank.
        w: Its writer.
        core: The bank's core and profile; it takes the import.
        budget: Charged.
        all: Import every declaration of the version (`_st9_import_all`); `wanted` is then ignored.

    Returns:
        What was imported.

    Raises:
        StoreError: `LIBRARY` for a version over another profile, or with a row the
            bank refuses;
            `MISSING_DEPENDENCY` for a wanted identity the version lacks or a citation the session cannot resolve;
            `DIGEST` or `IDENTITY` for bytes that break the hash chain; `FORMAT`, `IO`, `LIMIT`.
    """
    var found = _read_import_version(path, version, budget)
    var current = found.version
    var out = _St9Imported(current, found^.take_manifest())
    ref m = out.manifest[]
    # The library was written over the profile the bank holds (ST7.3 check 3, by identities).
    var profile = core.profile()
    var same = len(profile) == len(m.profile)
    for i in range(min(len(profile), len(m.profile))):
        if not (profile[i] == m.profile[i]):
            same = False
    if not same:
        raise StoreError(StoreErrorKind.LIBRARY, "the library was written over another profile than the bank holds")
    var order = _st9_import_closure(m, wanted, all)
    if len(order) == 0:
        return out^
    var known = core.refs.copy()
    _ = w[].publish()
    var view = bank.check_view()
    # The trusted pass needs the import's class layer to be the only one over the profile, and its rows to be the
    # only undecided ones (ST9.8): no earlier import or base library in the bank, and every earlier row decided.
    var alone = core.import_start < 0 and core.library_start == len(core.decls) and view.theory_mark() == view.top()
    var declared = _st9_declare_closure(path, m, order, w[], known, core.prefix, budget)
    var segment = declared.segment
    var kinds = declared.kinds.copy()
    out.decls = declared.decls.copy()
    out.identities = declared.identities.copy()
    out.standins = declared.standins.copy()
    out.bytes_read = declared.bytes_read
    out.partitions_read = declared.partitions_read
    out.decl_bytes = declared.decl_bytes
    out.segment = Optional((segment.index, len(out.decls)))
    core.take_import(out.decls, out.identities, kinds, segment.index)
    for st in m.statements:
        if st.kind == PROFILE:
            continue
        var d = known.get(st.provider.identity)
        if d and st.provider.identity in core.library_kinds:
            out.providers[st.identity] = d.value()
    # The import segment's theories and rows, decided and checked: nothing else is in the bank's pending tail.
    # The theory pass decides the import's rows. Its class layer's coregularity and acyclicity are the library's
    # (ST9.8) when the import holds the version's whole class layer, in the library's commit order, each declaration
    # of the kind the index lists, directly over the profile with nothing else undecided (`alone`): checked here from
    # the index and the bank, not assumed. Otherwise the pass rechecks them.
    _st9_decide_theories(bank, trusted=alone and _whole_layer_in_order(m, order, out.decls, bank.check_view()))
    var report = _check_all(bank, 1)
    if len(report.refused) > 0 or report.watermark != bank.committed():
        raise StoreError(StoreErrorKind.LIBRARY, String("an imported declaration is refused or unverified: ",
                         len(report.refused), " refused"))
    return out^


def _st9_import_all(path: String, version: Optional[Identity], mut bank: DagBank, w: ArcPointer[DagWriter],
                    mut core: _St9Core, mut budget: Budget) raises StoreError -> _St9Imported:
    """Import a version's whole statement layer, trusted (ST9.8): `_st9_import_statements` of every declaration, as a
    later version's writer imports its base (D3).

    Raises:
        StoreError: As `_st9_import_statements`.
    """
    return _st9_import_statements(path, version, List[Identity](), bank, w, core, budget, all=True)


def _u32(data: List[UInt8], at: Int) raises StoreError -> Int:
    if at + 4 > len(data):
        raise StoreError(StoreErrorKind.FORMAT, "truncated u32", at)
    var v = 0
    for i in range(4):
        v |= Int(data[at + i]) << (8 * i)
    return v


def _st1_4_outline(data: Span[UInt8, _], mut refs: List[Identity], mut name: List[UInt8]) raises StoreError -> UInt8:
    """Read reference identities and declaration names with the reconstruction parser's bounded grammar.

    Node payloads remain borrowed spans, so skipping a large literal or type-variable name never copies it.
    Semantic reference resolution and proof checking remain the loader's responsibility.
    """
    var r = _DeclarationReader(data)
    try:
        var kind = r.kind()
        for _ in range(r.count(36)):
            refs.append(r.reference()[0])
        for _ in range(r.count(1)):
            _ = r.node()
        var fields = _FieldWalker(kind)
        while True:
            var field = fields.next(r)
            if not field:
                break
            if field.value().letter == _S:
                if len(name) > 0:
                    name.append(0)
                name.extend(field.value().bytes)
        r.finish()
        return kind
    except error:
        raise _bank(error)


struct _St9Layer(Movable):
    """What `_st9_declare_into` declared into a session's workspace: the layer a `TheoremSource` returns."""

    var decls: List[UInt32]
    var identities: List[Identity]
    var standins: Dict[Identity, UInt32]
    var providers: Dict[Identity, UInt32]
    """Each statement whose provider this layer declared → that declaration."""
    var segment: Optional[Tuple[UInt32, UInt32]]
    var whole_layer_in_order: Bool
    var version: Identity
    var name: String

    def __init__(out self, version: Identity):
        self.decls = List[UInt32]()
        self.identities = List[Identity]()
        self.standins = Dict[Identity, UInt32]()
        self.providers = Dict[Identity, UInt32]()
        self.segment = None
        self.whole_layer_in_order = False
        self.version = version
        self.name = String()


def _st9_declare_into(path: String, version: Identity, wanted: List[Identity], mut w: DagWriter, theory: UInt32,
                      imported: Dict[Identity, UInt32], mut budget: Budget) raises StoreError -> _St9Layer:
    """Declare the wanted statements' closure from a library version into another bank's workspace, statement-only
    (ST9.8), for `Library.declare`: the rows are untrusted, and the session decides and checks them.

    The workspace's core resolves by name, earlier imports by their library identities (`imported`), and every
    other declaration of `theory`'s vector by its ST1.4 identity: the profile's must be the version's profile
    (ST7.3 check 3). Declarations an earlier import holds are not declared again. The layer claims the whole class
    layer in order (ST9.8) only when the theory holds exactly the version's profile beyond the core and earlier
    imports; a wanted statement whose provider the session declared itself gets no provider (the session refuses
    it).

    Raises:
        StoreError: `LIBRARY` for another profile; as `_st9_import_statements` otherwise.
    """
    var found = _read_import_version(path, Optional(version), budget)
    ref m = found.manifest
    var out = _St9Layer(found.version)
    if len(m.partitions) > 0:
        out.name = m.partitions[0].name
    var view = w.view()
    var known = _st9_core_refs(view).refs.copy()
    for item in imported.items():
        known[item.key] = item.value
    # The theory's vector, and the identity of each of its declarations the core and the imports do not name.
    var prefix = List[UInt32]()
    var ids = _DeclIds()
    var named = Dict[UInt32, Bool]()
    for item in known.items():
        ids.set(item.value, item.key)
        named[item.value] = True
    var keys = _key_scratch()
    # The identities of the theory's other declarations: its profile's, and the session's own.
    var others = List[Identity]()
    var hashed_all = True
    try:
        for i in range(view.theory_count(TheoryId(theory))):
            var e = view.theory_entry(TheoryId(theory), i)
            prefix.append(e[0].index)
            prefix.append(e[1])
            for k in range(1, Int(e[1]) + 1):
                budget.charge(1)
                var d = view.decl_at(e[0], UInt32(k)).value()
                if d.index in named:
                    continue
                try:
                    var id = identity(_dag_declaration_bytes(view, d, ids, keys, budget))
                    ids.set(d.index, id)
                    known[id] = d.index
                    named[d.index] = True
                    others.append(id)
                except:
                    ids.note(d.index, "a declaration of the session's theory without an ST1.4 identity")
                    hashed_all = False
    except e:
        raise _bank(e)
    for p in m.profile:
        if p not in known:
            raise StoreError(StoreErrorKind.LIBRARY, "the library was written over another profile than the session holds")
    var order = List[Int]()
    for i in _st9_import_closure(m, wanted, False):
        if m.decls[i].identity not in known:
            order.append(i)
    if len(order) > 0:
        var declared = _st9_declare_closure(path, m, order, w, known, prefix, budget)
        out.decls = declared.decls.copy()
        out.identities = declared.identities.copy()
        out.standins = declared.standins.copy()
        out.segment = Optional((declared.segment.index, UInt32(len(out.decls))))
        # The library decided its class layer against its own profile only (ST9.8): the claim stands only when the
        # session's theory holds exactly that profile, nothing else beyond the core and earlier imports; a declaration
        # whose identity is not computed counts as something else (fail closed).
        out.whole_layer_in_order = (hashed_all and _same_identities(others, m.profile)
                                    and _whole_layer_in_order(m, order, out.decls, w.view()))
    # Each wanted statement's provider: declared now, or by an earlier import of the session.
    for st in m.statements:
        if st.kind == PROFILE or st.identity not in wanted:
            continue
        var d = known.get(st.provider.identity)
        if d and (st.provider.identity in out.identities or st.provider.identity in imported):
            out.providers[st.identity] = d.value()
    return out^


def _same_identities(a: List[Identity], sorted_b: List[Identity]) -> Bool:
    """Whether `a` holds exactly the identities of `sorted_b` (strictly increasing, as a manifest's profile list)."""
    if len(a) != len(sorted_b):
        return False
    var set = Dict[Identity, Bool]()
    for x in a:
        set[x] = True
    for x in sorted_b:
        if x not in set:
            return False
    return len(set) == len(sorted_b)


@fieldwise_init
struct _ReadImportVersion(OnceThunk):
    var path: String
    var version: Optional[Identity]
    var budget: Budget
    comptime Out = _BudgetResult[_LibraryVersion]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var budget = self.budget
        try:
            var value = _read_version(self.path, self.version, budget)
            return Self.Out(Ok(value^), budget.remaining)
        except e:
            return Self.Out(Err(e^), budget.remaining)


@fieldwise_init
struct _ReadImportSection(OnceThunk):
    var path: String
    var length: Int
    var budget: Budget
    comptime Out = _BudgetResult[_ImportSection]
    comptime Error = Never

    def call_once(deinit self) -> Self.Out:
        var budget = self.budget
        try:
            var value = _st9_section2_read(self.path, self.length, budget)
            return Self.Out(Ok(value^), budget.remaining)
        except e:
            return Self.Out(Err(e^), budget.remaining)
