"""The write side of `Library`: a pending change's exports replayed into a version over its base, and published.

`_publish_change` builds the bank `convert_dag --base` builds: the core, the
profile, the base version's statement layer imported (ST9.8) with the
construction engine resumed after it, then replays each `TheoremExport`
through the engine, checks every new row, and publishes the new
declarations as a detached addition (ST9.1) whose parent is the base. The
publication is refused (`CONFLICT`) unless the base is still `CURRENT`.

An export carries no trust: each proof row is recomputed by its rule from
its operands, and the kernel checks it here and again on every load.
"""
from std.collections import Array, Dict
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import (
    CtxId, DSetId, DagBank, DagWriter, DeclId, HSetId, HeadId, LocalId, NONE, NodeId, PoolId, ProofId, RULE_THM,
    TABLES, T_CONTEXT, T_DECL, T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF,
    dependency_tag_table, operand_tables, proof_layout,
)
from judgment_core import Scratch, ScratchLimits, check_theory
from judgment_shell import REF_CORE, REF_IMPORT, REF_OWN, REF_PROFILE, TheoremExport

from ._check_dag import _check_all
from ._construction_dag import _DagConstruction
from ._identity_types import Identity
from ._profiles import _profile_name, _profiled
from ._st9_bank import _St9Core, _st9_decide_theories, _st9_statement_identity
from ._st9_decls import _DeclIds
from ._st9_import import _St9Imported, _st9_import_all
from ._st9_library import (
    _St9Alias, _St9Base, _st9_adopt, _st9_write_publish_library,
)
from .errors import StoreError, StoreErrorKind, _context


# ----------------------------------------------------------------------------- replaying an export


def _ref_kind(r: UInt64) -> UInt64:
    return r >> 62


def _ref_part(r: UInt64) -> UInt32:
    return UInt32((r >> 32) & 0x3FFF_FFFF)


def _ref_index(r: UInt64) -> UInt32:
    return UInt32(r & 0xFFFF_FFFF)


struct _Replay(Movable):
    """One export's rows replayed into a bank: each own row's bank id, in an order where every row follows what it
    references.

    A fix frame must be the row just after its local (TD1.7), so a local
    that a fix frame fixes is made with that frame (`Constructor.nd_fix`),
    and a row that references the local waits for the frame.
    """

    var ids: List[UInt32]
    var tables: List[Int]
    var fixer: Dict[Int, Int]
    """A local's own row → the fix frame's own row that fixes it."""
    var imports: List[UInt32]
    """Each of the export's imports → its declaration in the bank."""
    var core: List[UInt32]
    """Each table's rows in the core prefix: a core reference is below them."""

    def __init__(out self, x: TheoremExport, imported: _St9Imported, by_identity: Dict[Identity, UInt32],
                 core: List[UInt32]) raises StoreError:
        self.ids = List[UInt32]()
        self.tables = List[Int]()
        self.fixer = Dict[Int, Int]()
        self.imports = List[UInt32]()
        self.core = core.copy()
        for row in x.rows:
            self.ids.append(NONE)
            self.tables.append(Int(row.table))
        for i in range(len(x.rows)):
            ref row = x.rows[i]
            if Int(row.table) != T_CONTEXT:
                continue
            if len(row.fields) != 3 or row.fields[1] > 2:
                raise StoreError(StoreErrorKind.REPLAY, String("frame ", i, " has entry kind ", row.fields[1] if len(row.fields) > 1 else 0,
                                   ": only 0 (the base frame), 1 (fix) and 2 (assume)"))
            if row.fields[1] == 1 and _ref_kind(row.fields[2]) == REF_OWN:
                var l = Int(_ref_index(row.fields[2]))
                if l in self.fixer:
                    raise StoreError(StoreErrorKind.REPLAY, String("local ", l, " is fixed by two frames, ", self.fixer[l], " and ", i))
                self.fixer[l] = i
        for imp in x.imports:
            var d = by_identity.get(Identity(imp.identity.bytes.copy()))
            if not d:
                raise StoreError(StoreErrorKind.REPLAY, String("the export cites a declaration the base does not hold: ", imp.identity))
            self.imports.append(d.value())

    def _core(self, table: Int, i: UInt32) raises StoreError -> UInt32:
        # A core prefix row of `table`: refused past the prefix, where it would bind to another row of the bank.
        if i >= self.core[table]:
            raise StoreError(StoreErrorKind.REPLAY, String("core reference ", i, " of table ", table, " is past the core prefix (", self.core[table],
                               " rows)"))
        return i

    def decl(self, r: UInt64, core: _St9Core) raises StoreError -> UInt32:
        # A declaration reference: (CORE, decl id), (PROFILE, k) or (IMPORT, i).
        var kind = _ref_kind(r)
        var i = _ref_index(r)
        if kind == REF_CORE:
            return self._core(T_DECL, i)
        if kind == REF_PROFILE:
            var at = core.profile_start + Int(i)
            if at >= core.library_start:
                raise StoreError(StoreErrorKind.REPLAY, String("the export cites profile declaration ", i, ", past the profile"))
            return core.decls[at]
        if kind == REF_IMPORT:
            if Int(i) >= len(self.imports):
                raise StoreError(StoreErrorKind.REPLAY, String("import ", i, " is not one of the export's ", len(self.imports)))
            return self.imports[Int(i)]
        raise StoreError(StoreErrorKind.REPLAY, "a declaration is never an own row of an export but its theorem")

    def head(self, r: UInt64, core: _St9Core, w: ArcPointer[DagWriter]) raises StoreError -> UInt32:
        # A NODE's head: (CORE, head id), or a profile or imported declaration's head for a part.
        if _ref_kind(r) == REF_CORE:
            return self._core(T_HEAD, _ref_index(r))
        var d = self.decl(r, core)
        var h = w[].view().head_of(DeclId(d), UInt16(_ref_part(r)))
        if not h:
            raise StoreError(StoreErrorKind.REPLAY, String("declaration ", d, " has no head for part ", _ref_part(r)))
        return h.value().index

    def id(self, table: Int, r: UInt64, core: _St9Core, top: UInt32) raises StoreError -> UInt32:
        # A reference of `table` in the bank.
        var kind = _ref_kind(r)
        var i = _ref_index(r)
        if kind == REF_OWN:
            if Int(i) >= len(self.ids) or self.tables[Int(i)] != table:
                raise StoreError(StoreErrorKind.REPLAY, String("row reference ", i, " is not a row of table ", table))
            if self.ids[Int(i)] == NONE:
                raise StoreError(StoreErrorKind.REPLAY, String("row ", i, " is referenced before it is replayed"))
            return self.ids[Int(i)]
        if table == T_DECL:
            return self.decl(r, core)
        if kind == REF_CORE:
            if i == NONE:
                if table != T_CONTEXT:
                    raise StoreError(StoreErrorKind.REPLAY, "only a context reference names the base frame")
                return top
            return self._core(table, i)
        raise StoreError(StoreErrorKind.REPLAY, String("a ", "profile" if kind == REF_PROFILE else "library", " reference to a row of table ", table))

    def deps(self, x: TheoremExport, i: Int, core: _St9Core, w: ArcPointer[DagWriter]) raises StoreError -> List[Int]:
        # The own rows row i references; a reference to a local that a frame fixes is one to the frame.
        var out = List[Int]()
        ref row = x.rows[i]
        ref f = row.fields
        var refs = List[UInt64]()
        var t = Int(row.table)
        if t == T_NODE:
            var h = self.head(f[0], core, w)
            var v = w[].view()
            if h == v.core().local or v.head(HeadId(h)).payload_kind == 2:
                refs.append(f[1])
            for k in range(2, len(f)):
                refs.append(f[k])
        elif t == T_LOCAL:
            refs.append(f[0])
            refs.append(f[1])
        elif t == T_CONTEXT:
            if f[1] != 0:
                refs.append(f[0])
                if f[1] == 1 and self.fixer.get(Int(_ref_index(f[2]))) and _ref_kind(f[2]) == REF_OWN:
                    # The frame makes its local: it needs the local's name and type.
                    var l = Int(_ref_index(f[2]))
                    refs.append(x.rows[l].fields[0])
                    refs.append(x.rows[l].fields[1])
                else:
                    refs.append(f[2])
        elif t == T_HSET:
            for r in f:
                refs.append(r)
        elif t == T_DSET:
            for k in range(1, len(f), 2):
                refs.append(f[k])
        elif t == T_PROOF:
            var ops = List[UInt64]()
            for k in range(1, len(f)):
                ops.append(f[k])
            var tables = operand_tables(proof_layout(UInt8(f[0])), ops)
            for k in range(len(ops)):
                if tables[k] >= 0:
                    refs.append(ops[k])
        elif t == T_DECL:
            refs.append(f[0])
            refs.append(f[1])
            refs.append(f[2])
        for r in refs:
            if _ref_kind(r) != REF_OWN:
                continue
            var j = Int(_ref_index(r))
            if j >= i and not (t == T_CONTEXT and self.fixer.get(j)):
                raise StoreError(StoreErrorKind.REPLAY, String("row ", i, " references row ", j, ", not an earlier one"))
            var fx = self.fixer.get(j)
            if fx and fx.value() != i:
                out.append(fx.value())
            else:
                out.append(j)
        return out^

    def order(self, x: TheoremExport, core: _St9Core, w: ArcPointer[DagWriter]) raises StoreError -> List[Int]:
        # Every own row after the rows it references, iteratively (depth first, in row order).
        var out = List[Int]()
        var state = List[UInt8]()  # 0 unvisited, 1 on the stack, 2 placed
        for _ in range(len(x.rows)):
            state.append(0)
        for start in range(len(x.rows)):
            if state[start] != 0:
                continue
            var stack = List[Int]()
            stack.append(start)
            while len(stack) > 0:
                var top = stack[len(stack) - 1]
                if state[top] == 2:
                    _ = stack.pop()
                    continue
                state[top] = 1
                var pending = False
                for d in self.deps(x, top, core, w):
                    if state[d] == 0:
                        stack.append(d)
                        pending = True
                    elif state[d] == 1 and d != top:
                        raise StoreError(StoreErrorKind.REPLAY, String("the export's rows ", top, " and ", d, " reference each other"))
                if pending:
                    continue
                _ = stack.pop()
                state[top] = 2
                out.append(top)
        return out^


def _replay_export(x: TheoremExport, imported: _St9Imported, by_identity: Dict[Identity, UInt32],
                   core_counts: List[UInt32], mut engine: _DagConstruction, w: ArcPointer[DagWriter], core: _St9Core,
                   mut budget: Budget, replacing: Bool = False) raises StoreError -> Tuple[UInt32, UInt32, UInt32]:
    """Replay an export's rows through the construction engine and declare its theorem; returns the declaration, the
    proof row its `thm` row cites, and the part that provides its statement.

    A statement a provider already states (an earlier export of the change, the base's or the profile's) is not
    declared again (Rule L1): its proof rows stay, checked and unreferenced, and the provider and its part are
    returned, so the export's name becomes an alias of the statement. Otherwise a later declaration's theory would
    name a restatement the writer leaves out. A replacement of a base theorem's proof (I4b, `replacing`) is declared
    whatever the providers."""
    var r = _Replay(x, imported, by_identity, core_counts)
    var top = engine.engine.top
    var declared = NONE
    var cited = NONE
    var part = UInt32(0)
    var bytes = List[UInt8]()
    var nodes = List[NodeId]()
    for i in r.order(x, core, w):
        ref f = x.rows[i].fields
        var t = Int(x.rows[i].table)
        if t == T_POOL:
            bytes.clear()
            for b in f:
                bytes.append(UInt8(b))
            r.ids[i] = w[].intern_bytes(Span(bytes), budget).index
        elif t == T_NODE:
            var h = r.head(f[0], core, w)
            var view = w[].view()
            var payload = f[1]
            if h == view.core().local:
                # A local node's payload is its LOCAL row's id (TD1.7).
                payload = UInt64(r.id(T_LOCAL, f[1], core, top))
            elif view.head(HeadId(h)).payload_kind == 2:
                payload = UInt64(r.id(T_POOL, f[1], core, top))
            nodes.clear()
            for k in range(2, len(f)):
                nodes.append(NodeId(r.id(T_NODE, f[k], core, top)))
            r.ids[i] = w[].intern_node(HeadId(h), payload, Span(nodes), budget).index
        elif t == T_LOCAL:
            if not r.fixer.get(i):
                # A free variable: no frame of the export fixes it. It is the engine's variable of its name and type,
                # with its fix frame, as an article's `var` makes it (D10). Every local has a name (TD1.7).
                var type = r.id(T_NODE, f[1], core, top)
                if f[0] == (REF_CORE << 62) | UInt64(NONE):
                    raise StoreError(StoreErrorKind.REPLAY, String("local ", i, " has no name"))
                r.ids[i] = UInt32(engine.engine.variable(UInt64(r.id(T_POOL, f[0], core, top)), UInt64(type), budget))
        elif t == T_CONTEXT:
            if f[1] == 0:
                # A frame without an entry, (REF_CORE NONE, 0, 0): the session's base frame, which is the replay's.
                # Were it a rebase inside the proof, a row citing it here is refused by the check that follows.
                r.ids[i] = top
                continue
            var parent = r.id(T_CONTEXT, f[0], core, top)
            if f[1] == 1 and _ref_kind(f[2]) == REF_OWN and r.fixer.get(Int(_ref_index(f[2]))):
                var l = Int(_ref_index(f[2]))
                ref lf = x.rows[l].fields
                if lf[0] == (REF_CORE << 62) | UInt64(NONE):
                    raise StoreError(StoreErrorKind.REPLAY, String("local ", l, " has no name"))
                var name = r.id(T_POOL, lf[0], core, top)
                var made = engine.engine.nd_fix(parent, UInt64(name), UInt64(r.id(T_NODE, lf[1], core, top)), budget)
                r.ids[l] = made[0]
                r.ids[i] = made[1]
            elif f[1] == 1:
                raise StoreError(StoreErrorKind.REPLAY, String("frame ", i, " fixes a local that is not the export's"))
            elif f[1] != 2:
                raise StoreError(StoreErrorKind.REPLAY, String("frame ", i, " has entry kind ", f[1]))
            else:
                r.ids[i] = engine.engine.nd_assume(parent, UInt64(r.id(T_NODE, f[2], core, top)), budget)
        elif t == T_HSET:
            var items = List[UInt32]()
            for x_ in f:
                items.append(r.id(T_NODE, x_, core, top))
            sort(items)
            nodes.clear()
            for v in items:
                nodes.append(NodeId(v))
            r.ids[i] = w[].intern_hset(Span(nodes), budget).index
        elif t == T_DSET:
            var items = List[UInt64]()
            for k in range(0, len(f) - 1, 2):
                items.append((f[k] << 32) | UInt64(r.id(dependency_tag_table(f[k]), f[k + 1], core, top)))
            sort(items)
            r.ids[i] = w[].intern_dset(Span(items), budget).index
        elif t == T_PROOF:
            var ops = List[UInt64]()
            for k in range(1, len(f)):
                ops.append(f[k])
            var tables = operand_tables(proof_layout(UInt8(f[0])), ops)
            for k in range(len(ops)):
                if tables[k] >= 0:
                    ops[k] = UInt64(r.id(tables[k], ops[k], core, top))
            r.ids[i] = engine.engine.nd_row(UInt8(f[0]), ops, budget)
        elif t == T_DECL:
            var name = r.id(T_POOL, f[0], core, top)
            var proof = r.id(T_PROOF, f[2], core, top)
            var statement = r.id(T_NODE, f[1], core, top)
            var view = w[].view()
            var row = view.proof(ProofId(proof))
            if view.hset_count(row.hyps) != 0:
                raise StoreError(StoreErrorKind.REPLAY, "the theorem's proof has hypotheses")
            var hyps = List[UInt64]()
            if not replacing:
                var provider = engine.engine.statement_provider(Span(hyps), UInt64(row.conclusion.index), budget)
                if provider:
                    declared = provider.value()[0]
                    part = provider.value()[1]
                    cited = proof
                    continue
            var thm = engine.engine.theorem(UInt64(proof), Span(hyps), UInt64(row.conclusion.index), budget,
                                            name=UInt64(name))
            if w[].view().decl_operand(thm[0], 1) != statement:
                raise StoreError(StoreErrorKind.REPLAY, "the declared theorem does not state the export's statement")
            _ = engine.engine.nd_row(RULE_THM, [UInt64(thm[1]), UInt64(thm[0].index)], budget)
            declared = thm[0].index
            cited = thm[1]
        else:
            raise StoreError(StoreErrorKind.REPLAY, String("a row of table ", t, " in an export"))
    if declared == NONE:
        raise StoreError(StoreErrorKind.REPLAY, "the export declares no theorem")
    return (declared, cited, part)


# ----------------------------------------------------------------------------- publishing a change


struct _ChangeBank(Movable):
    """The bank `convert_dag --base` builds over a version: the core, the profile and the version's statement layer
    imported (ST9.8), the construction engine resumed after it; then each export replayed and every new row checked."""

    var bank: DagBank
    var w: ArcPointer[DagWriter]
    var core: _St9Core
    var engine: _DagConstruction
    var imported: _St9Imported
    var declared: List[UInt32]
    """Each export's `Proven`, in order; for a statement already provided, its provider."""
    var parts: List[UInt32]
    """The part of each `declared` that provides the export's statement: 0 for a `Proven`."""
    var stated: List[Identity]
    """Each export's statement identity (Definition I-6), in order."""
    var proofs: List[UInt32]
    """Each export's proof row, the one its `thm` row cites, in order."""

    def __init__(out self, path: String, version: Identity, profile: Int, exports: List[TheoremExport],
                 replacing: List[Bool] = List[Bool]()) raises StoreError:
        """Replay over a library version; with an empty `path`, over the core and the profile alone (an export with
        no imports)."""
        var budget = Budget(UInt64.MAX)
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        self.core = _St9Core(self.bank, self.w[])
        var prefix = self.w[].view()
        var counts = prefix.counts_at(prefix.top())
        var core_counts = List[UInt32]()
        for t in range(TABLES):
            core_counts.append(counts[t])
        self.engine = _profiled(self.bank, self.w, self.core, profile, budget)
        self.declared = List[UInt32]()
        self.parts = List[UInt32]()
        self.stated = List[Identity]()
        self.proofs = List[UInt32]()
        if path.byte_length() > 0:
            self.imported = _st9_import_all(path, Optional(version), self.bank, self.w, self.core, budget)
        else:
            self.imported = _St9Imported(version)
        if self.imported.segment:
            self.engine.engine.resume(self.imported.segment.value()[0], UInt32(self.imported.segment.value()[1]), budget)
            self.engine.engine.close_segment()
        # Every base declaration is adopted, a replaced theorem's included: an export's rows cite declarations by
        # their `D` operands only, and `Constructor.theorem` declares the new proof whatever the providers. The writer
        # makes it the theorem's provider (`supersede`, I4b), and its proof citations decide circularity there.
        _st9_adopt(self.engine.engine, self.imported.decls, budget)
        var by_identity = Dict[Identity, UInt32]()
        for k in range(len(self.imported.identities)):
            by_identity[self.imported.identities[k]] = self.imported.decls[k]
        for i in range(len(exports)):
            var got: Tuple[UInt32, UInt32, UInt32]
            try:
                got = _replay_export(exports[i], self.imported, by_identity, core_counts, self.engine, self.w,
                                    self.core, budget, replacing=i < len(replacing) and replacing[i])
            except error:
                var refused = _context(error, String("replaying ", exports[i].name, ": "))
                if error.kind != StoreErrorKind.LIMIT and error.kind != StoreErrorKind.IO:
                    refused.kind = StoreErrorKind.REPLAY
                raise refused^
            self.declared.append(got[0])
            self.proofs.append(got[1])
            self.parts.append(got[2])
        # Each theorem's statement identity, keyed over the core, the profile and the import, as the writer keys it.
        var ids = _DeclIds()
        for k in range(len(self.core.decls)):
            ids.set(self.core.decls[k], self.core.identities[k])
        for i in range(len(self.declared)):
            var key = self.engine.engine.provided_statement(self.declared[i], budget, part=self.parts[i])
            self.stated.append(_st9_statement_identity(self.w[].view(), key, ids, budget))
        _ = self.w[].publish()
        var view = self.bank.check_view()
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
        if tv.stop:
            raise StoreError(StoreErrorKind.REPLAY, String("the theory pass refused a replayed row: ", tv.stop.value()))
        _ = self.bank.submit(tv^.take())
        var report = _check_all(self.bank, 4)
        if len(report.refused) > 0 or report.watermark != self.bank.committed():
            raise StoreError(StoreErrorKind.REPLAY, String("the kernel refused ", len(report.refused), " replayed rows"))


def _publish_change(path: String, version: Identity, profile: Int, exports: List[TheoremExport],
                    replaces: List[Tuple[Int, Identity]], withdraw: List[Identity],
                    var aliases: List[_St9Alias]) raises StoreError -> Identity:
    """Publish the exports and withdrawals as the version after `version` (ST7.2, ST9.1); returns the new `CURRENT`.

    `aliases` are the base's, kept; each export's name becomes an alias of its statement (section 4), unless it is a
    canonical name. `replaces` pairs an export, by position, with the base theorem whose proof it replaces (I4b), by
    statement identity: the export must prove that statement.

    Raises:
        StoreError: `REPLAY` when the base does not import, an export does not replay or the kernel refuses a row
            of it; `CONFLICT` unless `version` is still `CURRENT`, or for an export's name that names another
            statement; `LIBRARY` for a replacement that proves another statement than its theorem's or names no
            export of the change; what the writer raises.
    """
    var replacing = List[Bool](length=len(exports), fill=False)
    for pair in replaces:
        if pair[0] < 0 or pair[0] >= len(exports):
            raise StoreError(StoreErrorKind.LIBRARY, String("replace ", pair[1], ": export ", pair[0], " is not in the change"))
        replacing[pair[0]] = True
    var c: _ChangeBank
    try:
        c = _ChangeBank(path, version, profile, exports, replacing)
    except e:
        raise _context(e, "replaying exports: ")
    var supersede = List[Identity]()
    for pair in replaces:
        if not (c.stated[pair[0]] == pair[1]):
            raise StoreError(StoreErrorKind.LIBRARY, String("replace ", pair[1], ": ", exports[pair[0]].name,
                                                            " proves another statement, ", c.stated[pair[0]]))
        supersede.append(pair[1])
    for i in range(len(exports)):
        # A canonical name is the statement's own: it must be the statement the export proves, and adds no alias.
        if exports[i].name.startswith("judgment.stmt."):
            var named: Identity
            try:
                named = Identity.from_hex(String(exports[i].name[byte=14:]))
            except:
                raise StoreError(StoreErrorKind.LIBRARY, String(exports[i].name, ": not a canonical name"))
            if not (named == c.stated[i]):
                raise StoreError(StoreErrorKind.LIBRARY, String(exports[i].name, " is the canonical name of another ",
                                                                "statement; the export proves ", c.stated[i]))
            continue
        aliases.append(_St9Alias(exports[i].name, c.declared[i], Identity(Array[UInt8, 32](fill=0)), List[String](),
                                 part=c.parts[i]))
    ref imp = c.imported
    var base = _St9Base(imp.current, imp.manifest.copy(), [], [], imported=True)
    var budget = Budget(UInt64.MAX)
    var name = imp.manifest[].partitions[0].name if len(imp.manifest[].partitions) > 0 else String(_LIBRARY_NAME)
    var result = _st9_write_publish_library(path, c.bank, c.w, c.engine.engine, c.core, name,
                                            Dict[UInt32, Tuple[String, String]](), budget, base=Optional(base^),
                                            supersede=supersede, withdraw=withdraw, aliases=aliases)
    return result[1]


comptime _LIBRARY_NAME = "library"
"""The theory name of a version's partitions when the base has none to take it from (a created library)."""


struct _EmptyBank(Movable):
    # The core and the profile, for a library's first version.
    var bank: DagBank
    var w: ArcPointer[DagWriter]
    var core: _St9Core
    var engine: _DagConstruction

    def __init__(out self, profile: Int) raises StoreError:
        var budget = Budget(UInt64.MAX)
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        self.core = _St9Core(self.bank, self.w[])
        self.engine = _profiled(self.bank, self.w, self.core, profile, budget)
        _ = self.w[].publish()
        _ = _check_all(self.bank, 4)


def _st9_create(path: String, profile: Int) raises StoreError -> Identity:
    """Publish a library's first version: the profile's statements and no declaration of its own.

    Raises:
        StoreError: `CONFLICT` when the directory already has a `CURRENT`; `LIBRARY` when the profile does not
            build; what the writer raises.
    """
    var c: _EmptyBank
    try:
        c = _EmptyBank(profile)
    except e:
        raise _context(e, String("the ", _profile_name(profile), " profile: "))
    var budget = Budget(UInt64.MAX)
    var result = _st9_write_publish_library(path, c.bank, c.w, c.engine.engine, c.core, String(_LIBRARY_NAME),
                                            Dict[UInt32, Tuple[String, String]](), budget)
    return result[1]
