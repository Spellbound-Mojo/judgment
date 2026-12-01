"""Opening a `Session` over a snapshot and exporting its theorems: the bank checks a session's
base must pass, the workspace slot a session opens, the commit of a seal, and the `TheoremExport` writer.
"""
from .errors import _classified_error
from ._ws_state import _take_workspace
from .errors import _is_limit
from ._construction_types import Constructor
from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import GraphFoldHandler, GraphView, dag_fold
from termbank import Budget
from termbank.dag import (
    CtxId, DagView, DECL_LITERAL_KIND, DeclId, DSetId, HeadId, HSetId, LocalId, NodeId, NONE, PoolId, proof_layout,
    ProofId, T_CONTEXT, T_DECL, T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF, TABLES, Translation,
)
from termbank.dag import dependency_tag_table, operand_tables
from judgment_core import (
    check_dag_chunk, check_theory, Chunk, DagCheckView, rows_verdict, Scratch, ScratchLimits, UNKNOWN,
    WorkspaceSlot, WriterSource,
)
from .errors import _charge, from_refusal, _kernel_error, LibError, LibErrorKind
from .dependency_class import DependencyClass
from ._ws_snapshots import (
    export_ref, ExportImport, ExportRow, _profile_extent, ProfileMarker, REF_CORE, REF_IMPORT, REF_OWN, REF_PROFILE,
    _SnapshotStore, TheoremExport, TheoremIdentity, _verified_whole,
)
from ._ws_state import _DagState, _pool_string, _SETUP_WORK
from ._ws_rows import _CORE_NAMES


def _literal_kind_named(mut st: _DagState, name: String) raises LibError -> UInt32:
    # The latest literal kind of the name above the core among the session's verified declarations, or NONE; one unit
    # per declaration scanned.
    var view = st.ws[][].view()
    var first = Int(view.counts_at(st.core_end)[T_DECL])
    var end = Int(view.counts_at(view.watermark())[T_DECL])
    st.fmt_charge(UInt64(end - first) + 1)
    var found = UInt32(NONE)
    for d in range(first, end):
        if view.decl_kind(DeclId(UInt32(d))) == DECL_LITERAL_KIND:
            if _pool_string(view, PoolId(view.decl_operand(DeclId(UInt32(d)), 0))) == name:
                found = UInt32(d)
    return found


def _commit_to_bank(mut st: _DagState, store: ArcPointer[_SnapshotStore]) raises LibError -> Translation:
    # The session's workspace, settled, committed into the bank, and its ids' translation; the session is closed
    # whatever happens.
    var child = _take_workspace(st)
    st.merged = True
    return child^.commit(store[].writer[], st.work)


def _own_profile_axioms(st: _DagState, first: Int, end: Int) -> List[UInt32]:
    # The declarations from `first` to `end` the session classifies `PROFILE_AXIOM`, in declaration order: one lookup
    # per declaration.
    var out = List[UInt32]()
    for d in range(first, end):
        var p = st.tables.provenance.get(d)
        if p and p.value().cls == DependencyClass.PROFILE_AXIOM:
            out.append(UInt32(d))
    return out^


def _check_base(store: ArcPointer[_SnapshotStore]) raises LibError -> UInt64:
    # The bank's rows past its watermark, checked as base rows: the theory pass (trusting no layer), then the row
    # checks, each verdict submitted; every row must then be verified and decided. Each pass runs on a saturating
    # allowance, as a session's own checks: the rows were paid for when the session made them.
    var top = UInt64(store[].writer[].view().top())
    var bank_view = store[].bank.check_view()
    if bank_view.theory_mark() < top:
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(bank_view, bank_view.theory_mark(), top, Budget(UInt64.MAX), ts)
        if tv.stop:
            raise from_refusal(tv.stop.value())
        try:
            _ = store[].bank.submit(tv^.take())
        except e:
            raise _kernel_error("submitting the theory verdict: ", e)
    var cv = store[].bank.check_view()
    if cv.watermark() < top:
        var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var verdict = check_dag_chunk(DagCheckView(cv), Chunk(cv.watermark(), top), Budget(UInt64.MAX), s)
        if len(verdict.refused) > 0:
            raise from_refusal(verdict.refused[0])
        if verdict.stop:
            raise from_refusal(verdict.stop.value())
        try:
            _ = store[].bank.submit(rows_verdict(cv, verdict))
        except e:
            raise _kernel_error("submitting the row verdict: ", e)
    try:
        return _verified_whole(store[].bank)
    except e:
        raise _kernel_error("checking the committed prefix: ", e)


struct _ExportDepsGraphView(GraphView, Movable):
    comptime Node = Tuple[Int, UInt32]
    comptime Error = LibError
    var view: DagView
    var core_local: UInt32
    var first_local: UInt32
    var end_local: UInt32

    def __init__(out self, view: DagView, core_local: UInt32, first_local: UInt32, end_local: UInt32):
        self.view = view.copy()
        self.core_local = core_local
        self.first_local = first_local
        self.end_local = end_local

    @always_inline
    def node_key(self, node: Tuple[Int, UInt32]) -> UInt64:
        return (UInt64(node[0]) << 32) | UInt64(node[1])

    def _local_of(self, payload: UInt64) raises LibError -> UInt32:
        if payload < UInt64(self.first_local) or payload >= UInt64(self.end_local):
            raise LibError(LibErrorKind.KERNEL, "a local node of no local of the session")
        return UInt32(payload)

    def _proof_deps(self, id: UInt32) raises LibError -> List[Tuple[Int, UInt32]]:
        var out = List[Tuple[Int, UInt32]]()
        var row = self.view.proof(ProofId(id))
        var ops = List[UInt32]()
        for i in range(Int(self.view.proof_ops_count(ProofId(id)))):
            ops.append(self.view.proof_operand(ProofId(id), i))
        var tables = operand_tables(proof_layout(row.rule), ops)
        for i in range(len(ops)):
            if tables[i] >= 0:
                out.append((tables[i], ops[i]))
        return out^

    def child_count(self, node: Tuple[Int, UInt32]) raises LibError -> Int:
        var table = node[0]
        var id = node[1]
        if table == T_NODE:
            var n = self.view.node(NodeId(id))
            var extra = 1 if (n.head.index == self.core_local or self.view.head(n.head).payload_kind == 2) else 0
            return extra + Int(n.arity)
        if table == T_LOCAL:
            return 2
        if table == T_CONTEXT:
            return 2 if self.view.context(CtxId(id)).entry_kind != 0 else 0
        if table == T_HSET:
            return self.view.hset_count(HSetId(id))
        if table == T_DSET:
            return self.view.dset_count(DSetId(id))
        if table == T_PROOF:
            return len(self._proof_deps(id))
        if table == T_POOL:
            return 0
        raise LibError(LibErrorKind.KERNEL, String("a row of table ", table, " in the closure"))

    def child(self, node: Tuple[Int, UInt32], index: Int) raises LibError -> Tuple[Int, UInt32]:
        # Reverse order matches the LIFO emission order of the explicit dependency stack.
        var table = node[0]
        var id = node[1]
        if table == T_NODE:
            var n = self.view.node(NodeId(id))
            var is_local = n.head.index == self.core_local
            var is_pool = not is_local and self.view.head(n.head).payload_kind == 2
            var extra = 1 if (is_local or is_pool) else 0
            var total = extra + Int(n.arity)
            var pos = total - 1 - index
            if extra == 1 and pos == 0:
                if is_local:
                    return (T_LOCAL, self._local_of(n.payload))
                return (T_POOL, UInt32(n.payload))
            return (T_NODE, self.view.child(NodeId(id), pos - extra).index)
        if table == T_LOCAL:
            var l = self.view.local(LocalId(id))
            return (T_NODE, l.type.index) if index == 0 else (T_POOL, l.name.index)
        if table == T_CONTEXT:
            var c = self.view.context(CtxId(id))
            if index == 0:
                return (T_LOCAL if c.entry_kind == 1 else T_NODE, c.entry)
            return (T_CONTEXT, c.parent.index)
        if table == T_HSET:
            var pos = self.view.hset_count(HSetId(id)) - 1 - index
            return (T_NODE, self.view.hset_item(HSetId(id), pos).index)
        if table == T_DSET:
            var pos = self.view.dset_count(DSetId(id)) - 1 - index
            var item = self.view.dset_item(DSetId(id), pos)
            return (dependency_tag_table(item >> 32), UInt32(item & 0xFFFF_FFFF))
        var deps = self._proof_deps(id)
        return deps[len(deps) - 1 - index]


struct _ExportEmitFold[eo: MutOrigin](GraphFoldHandler, Movable):
    comptime Node = Tuple[Int, UInt32]
    comptime Result = UInt8
    comptime Error = LibError
    var exp: Pointer[_Exporter, Self.eo]

    def __init__(out self, exp: Pointer[_Exporter, Self.eo]):
        self.exp = exp

    @always_inline
    def enter(mut self, node: Tuple[Int, UInt32], state: NoneType) raises LibError -> Optional[UInt8]:
        var table = node[0]
        var id = node[1]
        if table == T_DECL or id < self.exp[].core[table]:
            return UInt8(0)
        var key = (table << 32) | Int(id)
        if key in self.exp[].own:
            return UInt8(0)
        return None

    @always_inline
    def fold(mut self, node: Tuple[Int, UInt32], state: NoneType, children: Span[UInt8, _]) raises LibError -> UInt8:
        var table = node[0]
        var id = node[1]
        var key = (table << 32) | Int(id)
        if key not in self.exp[].own:
            self.exp[].out.rows.append(ExportRow(UInt8(table), self.exp[].fields(table, id)))
            self.exp[].own[key] = export_ref(REF_OWN, UInt32(len(self.exp[].out.rows) - 1))
        return UInt8(0)


struct _Exporter(Movable):
    # The closure walk of `export`: rows above the core, the profile and the imports, each emitted after its
    # references, iteratively.
    var view: DagView
    var out: TheoremExport
    var own: Dict[Int, UInt64]
    var core: List[UInt32]
    var profile_first: UInt32
    var profile_end: UInt32
    var prefix_decls: UInt32
    var core_local: UInt32
    var imports: Dict[Int, UInt32]
    var import_identity: Dict[Int, TheoremIdentity]
    var import_version: Dict[Int, TheoremIdentity]
    var first_local: UInt32
    var end_local: UInt32

    def __init__(out self, st: _DagState, name: String) raises LibError:
        self.view = st.ws[][].view()
        self.out = TheoremExport(name.copy(), st.profile)
        self.out.trusted_layers = st.tables.trusted_layers.copy()
        self.own = Dict[Int, UInt64]()
        var counts = self.view.counts_at(st.core_end)
        self.core = List[UInt32]()
        for t in range(TABLES):
            self.core.append(counts[t])
        var prefix = self.view.counts_at(st.snapshot_seq)
        self.prefix_decls = prefix[T_DECL]
        self.profile_first = counts[T_DECL]
        # Only the recorded profile's declarations are cited by position.
        self.profile_end = st.profile_decls
        self.core_local = self.view.core().local
        self.imports = Dict[Int, UInt32]()
        self.import_identity = st.tables.import_identity.copy()
        self.import_version = st.tables.import_version.copy()
        self.first_local = prefix[T_LOCAL]
        self.end_local = self.view.counts_at(self.view.top())[T_LOCAL]

    def take(deinit self) -> TheoremExport:
        return self.out^

    def decl_ref(mut self, d: UInt32, part: UInt32 = 0) raises LibError -> UInt64:
        var version = self.import_version.get(Int(d))
        if version:
            var at = self.imports.get(Int(d))
            if not at:
                self.imports[Int(d)] = UInt32(len(self.out.imports))
                self.out.imports.append(ExportImport(self.import_identity[Int(d)], version.value()))
                at = self.imports.get(Int(d))
            return export_ref(REF_IMPORT, at.value(), part)
        if d < self.profile_first:
            if part != 0:
                raise LibError(LibErrorKind.KERNEL, "a core declaration's head is cited by its head id")
            return export_ref(REF_CORE, d)
        if d < self.profile_end:
            return export_ref(REF_PROFILE, d - self.profile_first, part)
        if d < self.prefix_decls:
            raise LibError(LibErrorKind.KERNEL, "the proof cites a declaration of the snapshot outside the profile")
        raise LibError(LibErrorKind.KERNEL, "the proof cites another declaration of the session: not supported yet")

    def head_ref(mut self, h: UInt32) raises LibError -> UInt64:
        # A NODE row's head field is always a head: a core head by its head id, whether or not it has a declaration.
        var row = self.view.head(HeadId(h))
        if row.decl == NONE or (row.decl < self.profile_first and not self.import_version.get(Int(row.decl))):
            if h >= self.core[T_HEAD]:
                raise LibError(LibErrorKind.KERNEL, "a head outside the core cited as the core's")
            return export_ref(REF_CORE, h)
        return self.decl_ref(row.decl, UInt32(row.part))

    def ref_of(mut self, table: Int, id: UInt32) raises LibError -> UInt64:
        # The reference of a row, exporting it and what it references first.
        if table == T_DECL:
            return self.decl_ref(id)
        if id < self.core[table]:
            return export_ref(REF_CORE, id)
        var graph = _ExportDepsGraphView(self.view, self.core_local, self.first_local, self.end_local)
        var handler = _ExportEmitFold(Pointer(to=self))
        _ = dag_fold(graph, (table, id), handler, None)
        return self.own[(table << 32) | Int(id)]

    def ref(mut self, table: Int, id: UInt32) raises LibError -> UInt64:
        # A reference whose row was already emitted (or needs none).
        if table == T_DECL:
            return self.decl_ref(id)
        if id < self.core[table]:
            return export_ref(REF_CORE, id)
        return self.own[(table << 32) | Int(id)]

    def local_of(self, payload: UInt64) raises LibError -> UInt32:
        # A local node's payload is its `LOCAL` row (TD1.7); only the session's own locals are exported.
        if payload < UInt64(self.first_local) or payload >= UInt64(self.end_local):
            raise LibError(LibErrorKind.KERNEL, "a local node of no local of the session")
        return UInt32(payload)

    def fields(mut self, table: Int, id: UInt32) raises LibError -> List[UInt64]:
        var out = List[UInt64]()
        if table == T_POOL:
            for i in range(self.view.pool_length(PoolId(id))):
                out.append(UInt64(self.view.pool_byte(PoolId(id), i)))
        elif table == T_NODE:
            var n = self.view.node(NodeId(id))
            out.append(self.head_ref(n.head.index))
            if n.head.index == self.core_local:
                out.append(self.ref(T_LOCAL, self.local_of(n.payload)))
            elif self.view.head(n.head).payload_kind == 2:
                out.append(self.ref(T_POOL, UInt32(n.payload)))
            else:
                out.append(n.payload)
            for i in range(Int(n.arity)):
                out.append(self.ref(T_NODE, self.view.child(NodeId(id), i).index))
        elif table == T_LOCAL:
            var l = self.view.local(LocalId(id))
            # Every local has a name (TD1.7).
            out.append(self.ref(T_POOL, l.name.index))
            out.append(self.ref(T_NODE, l.type.index))
        elif table == T_CONTEXT:
            var c = self.view.context(CtxId(id))
            if c.entry_kind == 0:
                # Only the session's base frame: the empty frame rebased onto the session's theory, which the receiver
                # takes as its own top. A rebase of a fix or an assume would lose its parent.
                if c.parent.index != 0:
                    raise LibError(LibErrorKind.KERNEL, "a rebase of a nonempty frame: not supported yet")
                out.append(export_ref(REF_CORE, NONE))
                out.append(0)
                out.append(0)
            else:
                out.append(self.ref(T_CONTEXT, c.parent.index))
                out.append(UInt64(c.entry_kind))
                out.append(self.ref(T_LOCAL if c.entry_kind == 1 else T_NODE, c.entry))
        elif table == T_HSET:
            for i in range(self.view.hset_count(HSetId(id))):
                out.append(self.ref(T_NODE, self.view.hset_item(HSetId(id), i).index))
        elif table == T_DSET:
            for i in range(self.view.dset_count(DSetId(id))):
                var item = self.view.dset_item(DSetId(id), i)
                out.append(item >> 32)
                out.append(self.ref(dependency_tag_table(item >> 32), UInt32(item & 0xFFFF_FFFF)))
        else:
            var row = self.view.proof(ProofId(id))
            out.append(UInt64(row.rule))
            var ops = List[UInt32]()
            for i in range(Int(self.view.proof_ops_count(ProofId(id)))):
                ops.append(self.view.proof_operand(ProofId(id), i))
            var tables = operand_tables(proof_layout(row.rule), ops)
            for i in range(len(ops)):
                out.append(UInt64(ops[i]) if tables[i] < 0 else self.ref(tables[i], ops[i]))
        return out^


def _adopt_segment(mut engine: Constructor, view: DagView, first: Int, end: Int, mut keying: Budget) raises LibError -> Int:
    var segment = view.decl(DeclId(UInt32(first))).segment
    var after = first + 1
    while after < end and view.decl(DeclId(UInt32(after))).segment.index == segment.index:
        after += 1
    engine.close_segment()
    engine.resume(segment.index, UInt32(after - first), keying)
    for k in range(first, after):
        engine.adopt_declaration(UInt32(k), keying)
    return after


def _open_slot(var ws: ArcPointer[WorkspaceSlot], profile: Int, core_end: UInt64, marker: Optional[ProfileMarker],
               work: UInt64, known: Optional[Tuple[UInt32, Bool]]) raises LibError -> ArcPointer[_DagState]:
    # A session over a workspace: the engine adopts every declaration of its prefix beyond the core. `known` is the
    # profile's extent when it was already checked against the bank (a fork's), else the marker is checked here.
    # The engine's setup reads the core prefix, a fixed size: its own bound, apart from the session's allowance.
    var setup = Budget(_SETUP_WORK)
    var engine: Constructor
    # The connectives' and equality's heads are the core's, read before any snapshot declaration is adopted: a
    # library that defines a constant of one of these names rebinds the name, never the session's connective.
    var core_heads = Dict[String, UInt64]()
    var wv = ws[][].view()
    var first: Int
    var end: Int
    try:
        engine = Constructor(WriterSource(ws), ScratchLimits(1 << 16, 1 << 28), setup)
        for name in materialize[_CORE_NAMES]():
            var head = engine.constant(UInt64(engine.w[].intern_bytes(String(name).as_bytes(), setup).index), setup)
            if head & UNKNOWN != 0:
                raise LibError(LibErrorKind.KERNEL, String("the core has no ", name))
            core_heads[String(name)] = head
        first = Int(wv.counts_at(core_end)[T_DECL])
        end = Int(wv.counts_at(ws[][].prefix_seq())[T_DECL])
    except e:
        raise _kernel_error("opening the session's core: ", e)
    # The snapshot's declarations beyond the core become the engine's, segment by segment, as a later library
    # version's base does (ST7.2): its theory is then the snapshot's, and they resolve by name and provide. The engine
    # keys their statements on the saturating allowance (weights, Definition LC-18); the session's allowance pays one
    # unit per declaration and segment adopted.
    var allowance = Budget(work)
    var keying = Budget(UInt64.MAX)
    var extent: Tuple[UInt32, Bool]
    if known:
        extent = known.value()
    else:
        try:
            extent = _profile_extent(wv, core_end, ws[][].prefix_seq(), profile, marker, allowance)
        except e:
            # Only the caller's marker allowance is spent by this read.
            if _is_limit(e):
                raise _classified_error(e, LibErrorKind.LIMIT, String(e))
            raise _kernel_error("reading the snapshot's profile: ", e)
    _charge(allowance, UInt64(end - first))
    var d = first
    while d < end:
        _charge(allowance, 1)
        try:
            d = _adopt_segment(engine, wv, d, end, keying)
        except e:
            raise _kernel_error("adopting a snapshot declaration: ", e)
    engine.close_segment()
    engine.log_caches()
    var state = ArcPointer(_DagState(ws^, engine^, profile, core_end, extent[0], extent[1], allowance.remaining))
    state[].core_heads = core_heads^
    return state^
