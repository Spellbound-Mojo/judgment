"""Loading a proof-DAG partition into a fresh bank: the commit loop and the failure forward pass (ST9.8, steps 6 and 9).

Each load commits into a fresh `DagBank` that holds only the logic core
and the partition's dependencies; a failed load discards that bank, which
is how the load stays atomic (G9).

**The commit loop** visits the decoded rows in row order and keeps a map
from row numbers to the bank's ids:

- a `REF` row maps to the declaration its section-1 identity names, and
  keeps its part for the nodes whose head it names;
- a `PART` row maps to the head that its own declaration's rebuild
  registered for its part, which must exist (`FORMAT`);
- a `DECL` row is rebuilt from its section-2 bytes (`_st9_decls`), in the
  partition's own segment over the imported prefix (the core and a
  profile), its parent the theory after the previous own declaration; a
  `Proven` takes its export-table proof;
- a `THEORY` row's version vector is the root theory's, joined with each
  generator's (segment, position), with the row's kind and ambient;
- a `CONTEXT` row without a parent is the bank's empty frame; another
  frame takes its parent's sorts with its entry's sorted type variables
  (Definition LC-7(5), `_frame_sorts`);
- a `LOCAL` row and the fix frame that must follow it are committed
  together by `fix` (TD1.7): the local's parent is that frame's parent,
  and a binding site the bank holds maps to its local and frame. A local
  node's payload is its `LOCAL` row's id. Every other row is interned or
  appended by its key (`assume` for an assume frame). A row equal to one
  committed earlier in this load is refused (`FORMAT`); one equal to a row
  the bank held before maps to it.

**The forward pass** marks, in one increasing scan, every row that
references a failed or marked row (TD1.5), for re-checking's withdrawals.

Sections 1 and 2 follow ST8.1: section 1 lists the imported identities,
strictly increasing (a `REF` row carries its part), and section 2 each own
declaration's identity and ST1.4 bytes, which must hash to it.
"""
from std.collections import Array as InlineArray, Dict
from std.memory import Pointer
from fp.adt import GraphScratch, GraphVisitor, dag_visit_memoized
from termbank import BankError, BankErrorKind, Budget
from ._dag_graph import _BankDagNodeGraph
from termbank.dag import (
    CtxId, DECL_ACU_OPERATOR, DECL_PROVEN, DSetId, DagBank, DagView, DagWriter, DeclId, HSetId, HeadId, LocalId, NONE, NodeId, PoolId,
    ProofId, RULE_THM, SegId, T_CONTEXT, T_DECL, T_DSET, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF,
    T_THEORY, TheoryId, proof_layout,
)
from .errors import StoreError, StoreErrorKind
from ._identity_types import Identity, _identity_less, core_identity, identity
from ._order import _Precedes, _stable_order
from ._st9_codec import _St9Export
from ._st9_decls import _CoreHeads
from ._st9_input import _St9Input, _St9SectionInput
from ._st9_rows import (
    _St9Rows, _St9Visitor, _walk_row, _NONE, _T_BVAR, _T_LOCAL_NODE, _T_LAMBDA, _T_LET, _T_APP, _T_TVAR, _T_SPINE,
    _T_TYPE, _T_LITERAL, _T_CLASS, _T_POOL, _T_LOCAL, _T_CONTEXT, _T_HSET, _T_DSET, _T_THEORY, _T_DECL, _T_REF,
    _T_PART, _T_PROOF,
)


@always_inline
def _u32(mut out: List[UInt8], v: Int):
    for i in range(4):
        out.append(UInt8((UInt64(v) >> UInt64(8 * i)) & 0xFF))


def _st9_put_imports(identities: List[Identity]) raises StoreError -> List[UInt8]:
    """Section 1 as ST8.1 lays it out: a `u32` count, then the 32-byte identities, strictly increasing.

    A `REF` row names its declaration by position here and carries its part itself (ST9.3).
    """
    var out = List[UInt8]()
    _u32(out, len(identities))
    for i in range(len(identities)):
        if i > 0 and not _identity_less(identities[i - 1], identities[i]):
            raise StoreError(StoreErrorKind.LIBRARY, String("section 1's identities must be strictly increasing: ",
                             identities[i - 1], " then ", identities[i], " at ", i))
        for j in range(32):
            out.append(identities[i].bytes[j])
    return out^


def _st9_put_decls(decls: Span[mut=False, List[UInt8], _]) -> List[UInt8]:
    """Section 2 as ST8.1 lays it out: a `u32` count, then each declaration's identity and its ST1.4 bytes with a `u32` length."""
    var out = List[UInt8]()
    _u32(out, len(decls))
    for d in decls:
        var id = identity(d)
        for j in range(32):
            out.append(id.bytes[j])
        _u32(out, len(d))
        out.extend(Span(d))
    return out^


struct _St9Loaded(Movable):
    """A loaded partition: each row's id in the bank, the sequence number of each row it appended, and the exports."""

    var ids: List[UInt32]
    var seqs: List[UInt64]
    """The sequence number of each row this load appended; `UInt64.MAX` for a row the bank held already."""
    var names: List[String]
    var proofs: List[UInt32]
    var decls: List[UInt32]

    def __init__(out self, rows: Int):
        self.ids = List[UInt32](length=rows, fill=NONE)
        self.seqs = List[UInt64](length=rows, fill=UInt64.MAX)
        self.names = List[String]()
        self.proofs = List[UInt32]()
        self.decls = List[UInt32]()

    def take_declarations(deinit self) -> List[UInt32]:
        """Consume reconstruction metadata after transferring its declaration handles."""
        return self.decls^


struct _CoreRefs(Movable):
    """The logic core of a bank as a load needs it: its declarations by identity, and the root theory's vector."""

    var refs: Dict[Identity, UInt32]
    var base: List[UInt32]

    def __init__(out self):
        self.refs = Dict[Identity, UInt32]()
        self.base = List[UInt32]()


def _st9_core_refs(view: DagView) raises StoreError -> _CoreRefs:
    """The core declarations of a bank that `core_prefix` bootstrapped, by `core_identity` of their names, and the root's vector."""
    var out = _CoreRefs()
    try:
        var root = TheoryId(view.core().root)
        var name = List[UInt8]()
        for i in range(view.theory_count(root)):
            var e = view.theory_entry(root, i)
            out.base.append(e[0].index)
            out.base.append(e[1])
            for k in range(1, Int(e[1]) + 1):
                var d = view.decl_at(e[0], UInt32(k))
                if not d:
                    raise BankError(BankErrorKind.UNKNOWN_ID, "a core position without a declaration")
                name.clear()
                view.append_bytes(view.decl(d.value()).name, name)
                out.refs[core_identity(String(unsafe_from_utf8=name))] = d.value().index
    except e:
        raise _bank(e)
    return out^


struct _FrameSortsVisitor[fo: Origin[mut=True], bo: Origin[mut=True]](GraphVisitor):
    comptime Node = UInt32
    comptime Error = BankError

    var view: DagView
    var tvar: UInt32
    var found: Pointer[List[UInt64], Self.fo]
    var budget: Pointer[Budget, Self.bo]

    def __init__(out self, view: DagView, tvar: UInt32, found: Pointer[List[UInt64], Self.fo],
                 budget: Pointer[Budget, Self.bo]):
        self.view = view.copy()
        self.tvar = tvar
        self.found = found
        self.budget = budget

    def visit(mut self, node: UInt32) raises BankError -> Bool:
        self.budget[].charge(1)
        var n = NodeId(node)
        if self.view.node_head(n).index == self.tvar:
            if self.view.node_arity(n) > 0:
                self.found[].append((UInt64(6) << 32) | UInt64(node))
            return False
        return True


def _frame_sorts(mut w: DagWriter, view: DagView, parent: DSetId, entry: NodeId, mut budget: Budget) raises BankError -> DSetId:
    """A frame's sorted type variables: its parent's with those of its entry node (Definition LC-7(5)), as tag-6 items.

    A local's type adds nothing beyond its fix frame, which is on the parent's chain. The parent's set when the entry
    adds none.
    """
    var found = List[UInt64]()
    var graph = _BankDagNodeGraph(view)
    var visitor = _FrameSortsVisitor(view, view.core().tvar, Pointer(to=found), Pointer(to=budget))
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, entry.index, visitor, scratch)
    if len(found) == 0:
        return parent
    var items = List[UInt64]()
    for i in range(view.dset_count(parent)):
        items.append(view.dset_item(parent, i))
    for x in found:
        items.append(x)
    sort(items)
    var unique = List[UInt64]()
    for x in items:
        if len(unique) == 0 or unique[len(unique) - 1] != x:
            unique.append(x)
    return w.intern_dset(Span(unique), budget)


def _bank(error: BankError) -> StoreError:
    if error.kind == BankErrorKind.LIMIT:
        return StoreError(StoreErrorKind.LIMIT, error.message)
    return StoreError(StoreErrorKind.LIBRARY, String("loading a partition: ", error.message))


struct _St9LoadChain(Movable):
    """The rows a load committed so far, by library number (ST9.1): each one's bank id and tag.

    A later sub-partition of the chain references those rows by number; its
    own rows are numbered from `base()`. `counts` holds each table's row
    count before the load's first partition, and `made` marks each bank
    row at or above it that a row of this load committed: a row equal to
    one of those is refused, since a chain stores every row once. A bank
    row the load made without a row, a declaration's parent theory, may
    still be a later row's.
    """

    var ids: List[UInt32]
    var tags: List[UInt8]
    var counts: InlineArray[UInt32, 16]
    var made: List[List[Bool]]
    """By table, for bank id `counts[table] + i`: whether a row of this load committed it."""
    var started: Bool
    var acu: Dict[Int, List[UInt64]]
    """By operator node: the tag-1 items of the ACU declarations this load rebuilt for it, sorted: the signature's
    `ACU_OPERATORS` answer set (TD1.6), which a partition does not carry."""

    def __init__(out self):
        self.acu = Dict[Int, List[UInt64]]()
        self.ids = List[UInt32]()
        self.tags = List[UInt8]()
        self.counts = InlineArray[UInt32, 16](fill=0)
        self.made = List[List[Bool]]()
        for _ in range(16):
            self.made.append(List[Bool]())
        self.started = False

    def commit(mut self, table: Int, id: UInt32) -> Bool:
        """Note that a row of this load committed bank row (table, id); False when one already had."""
        if id < self.counts[table]:
            return True
        var i = Int(id - self.counts[table])
        if i >= len(self.made[table]):
            self.made[table].resize(i + 1, False)
        if self.made[table][i]:
            return False
        self.made[table][i] = True
        return True

    @always_inline
    def base(self) -> Int:
        """The next partition's first row number."""
        return len(self.tags)


def _st9_load(rows: _St9Rows, imports: Span[mut=False, UInt8, _], declarations: Span[mut=False, UInt8, _], exports: List[_St9Export],
              refs: Dict[Identity, UInt32], base: List[UInt32], mut bank: DagBank, mut w: DagWriter,
              mut budget: Budget, prefix: Optional[List[UInt32]] = None,
              continuing: Optional[Tuple[SegId, Int]] = None) raises StoreError -> _St9Loaded:
    """Commit one decoded partition into a bank (ST9.8, step 6): `_st9_load_frames` with no earlier partition."""
    var chain = _St9LoadChain()
    return _st9_load_frames(rows, imports, declarations, exports, refs, base, bank, w, chain, budget, prefix=prefix.copy(),
                            continuing=continuing)


def _st9_load_frames(rows: _St9Rows, imports: Span[mut=False, UInt8, _], declarations: Span[mut=False, UInt8, _],
                     exports: List[_St9Export], refs: Dict[Identity, UInt32], base: List[UInt32], mut bank: DagBank,
                     mut w: DagWriter, mut chain: _St9LoadChain, mut budget: Budget,
                     prefix: Optional[List[UInt32]] = None,
                     continuing: Optional[Tuple[SegId, Int]] = None) raises StoreError -> _St9Loaded:
    """Commit a decoded partition into a bank (ST9.8, step 6).

    `chain` holds the rows the earlier sub-partitions of the same load
    committed (ST9.1): the partition's rows are numbered from
    `chain.base()`, a reference below it names one of those rows, and the
    partition's rows are added to it. Every row is stored once in a chain,
    so a row equal to one committed earlier in this load, by this partition
    or an earlier one, is refused: for a `LOCAL` row, its binding site.

    Args:
        rows: The partition's rows, numbered from `chain.base()`.
        imports: Section 1's content.
        declarations: Section 2's content.
        exports: The export table.
        refs: Identities of the declarations the bank holds: the logic core and the dependencies.
        base: The root theory's version vector, as (segment, count) pairs: the logic core's entries. `THEORY` rows
            join their generators onto it.
        bank: The bank, holding the logic core and the dependencies only.
        w: The bank's writer.
        chain: The rows earlier partitions of this load committed; receives this partition's.
        budget: Charged per row and operand.
        prefix: The imported prefix's version vector, the core's and a profile's closed segments, when a profile
            is loaded: the partition's own segment and declarations extend it. Without it, `base`.
        continuing: For sub-partition k ≥ 1 of a theory, the segment sub-partitions 0 to k − 1 were loaded into
            and how many declarations it holds: this partition's declarations continue it (ST9.1).

    Raises:
        StoreError: `MISSING_DEPENDENCY` for an import the bank lacks; `FORMAT` for a duplicate row or binding
            site, a `LOCAL` row without a name or without its fix frame just after it, a partition that ends with
            a `LOCAL` row, a frame whose theory is not its parent's, rows not numbered from the chain's next row,
            or a malformed section; `LIBRARY` for a row the bank refuses; `LIMIT` for budget.
    """
    var input = _St9SectionInput(imports, declarations)
    return _st9_load_input(rows, input, exports, refs, base, bank, w, chain, budget,
                           prefix=prefix.copy(), continuing=continuing)


def _st9_load_input[Input: _St9Input](rows: _St9Rows, input: Input, exports: List[_St9Export],
                    refs: Dict[Identity, UInt32], base: List[UInt32], mut bank: DagBank,
                    mut w: DagWriter, mut chain: _St9LoadChain, mut budget: Budget,
                    prefix: Optional[List[UInt32]] = None,
                    continuing: Optional[Tuple[SegId, Int]] = None,
                    allow_duplicate_rows: Bool = False) raises StoreError -> _St9Loaded:
    """Shared reconstruction for validated disk sections and in-memory snapshot records.

    All row order, reference resolution, binding-site uniqueness, segment continuation and
    proof handling live here. The adapter only lends bytes and identities; callers must
    still run the theory pass and check every committed row before returning their fresh bank.
    """
    _st9_check_locals(rows, budget)
    var n = rows.count()
    var first_row = rows.base
    if first_row != chain.base():
        raise StoreError(StoreErrorKind.FORMAT, "a partition's rows are not numbered from the rows loaded before it")
    var out = _St9Loaded(n)
    var imported = List[UInt32](capacity=input.import_count())
    for i in range(input.import_count()):
        var found = refs.get(input.import_identity(i))
        if not found:
            raise StoreError(StoreErrorKind.MISSING_DEPENDENCY, String("import ", i, " names a declaration the session lacks"), 4 + 32 * i)
        imported.append(found.value())
    var ndecls = input.declaration_count()
    # Own declarations join the identities as they are rebuilt: a later one may cite an earlier one.
    var known = Dict[Identity, UInt32]()
    var proof_rows = List[Int](length=ndecls, fill=-1)
    for e in exports:
        if e.declaration >= ndecls:
            raise StoreError(StoreErrorKind.FORMAT, "an export names a declaration outside section 2")
        proof_rows[e.declaration] = e.proof
    var own_base = prefix.value().copy() if prefix else base.copy()
    _ = w.publish()
    var before = bank.check_view()
    var heads = _CoreHeads(before)
    var current = before.copy()
    if not chain.started:
        chain.counts[T_POOL] = before.count[T_POOL]()
        chain.counts[T_NODE] = before.count[T_NODE]()
        chain.counts[T_LOCAL] = before.count[T_LOCAL]()
        chain.counts[T_CONTEXT] = before.count[T_CONTEXT]()
        chain.counts[T_HSET] = before.count[T_HSET]()
        chain.counts[T_DSET] = before.count[T_DSET]()
        chain.counts[T_THEORY] = before.count[T_THEORY]()
        chain.counts[T_PROOF] = before.count[T_PROOF]()
        chain.started = True
    # Indexed by library number: the earlier partitions' rows, then this one's.
    for _ in range(n):
        chain.ids.append(NONE)
    # Indexed by r − first_row: this partition's rows only.
    var parts = List[UInt16](length=n, fill=0)
    var sorts = List[UInt32](length=n, fill=NONE)
    # The fix frame a LOCAL row's `fix` returned, for the CONTEXT row just after it.
    var fix_frame: UInt32 = NONE
    var own_segment: SegId
    var root: TheoryId
    # A continued segment already holds the earlier sub-partitions' declarations.
    var first = continuing.value()[1] if continuing else 0
    var own_count = first
    var segment_of = Dict[UInt32, Tuple[UInt32, UInt32]]()
    # The declarations this partition's REF rows name: a generator among them brings its segment's base theory.
    var imported_decl = Dict[UInt32, Bool]()
    var children = List[NodeId]()
    var ops = List[UInt32]()
    var items = List[UInt64]()
    var declaration_failure = Optional[StoreError]()
    try:
        root = w.intern_theory(Span(own_base), 0, TheoryId(NONE), budget)
        if continuing:
            own_segment = continuing.value()[0]
        elif ndecls == 0:
            # A rows-only sub-partition (ST9.1) opens no segment: the first one with declarations does.
            own_segment = SegId(NONE)
        else:
            own_segment = w.new_segment(root)
        var empty_sorts = w.intern_dset(Span(List[UInt64]()), budget)
        for r in range(first_row, rows.end()):
            var i = r - first_row
            budget.charge(UInt64(1 + rows.op_count(r)))
            var tag = rows.tag(r)
            var s0 = w.sequence()
            var table = -1
            var id: UInt32
            if tag == _T_REF:
                var p = Int(rows.op(r, 0))
                if p >= len(imported):
                    raise BankError(BankErrorKind.ARITY, "a REF row names a position outside section 1")
                id = imported[p]
                if rows.op(r, 1) > 0xFFFF:
                    raise BankError(BankErrorKind.ARITY, "a REF row's part beyond 16 bits")
                parts[i] = UInt16(rows.op(r, 1))
                var d = before.decl(DeclId(id))
                segment_of[id] = (d.segment.index, d.position)
                imported_decl[id] = True
            elif tag == _T_DECL:
                var p = Int(rows.op(r, 0))
                if p != own_count - first or p >= ndecls:
                    raise BankError(BankErrorKind.ARITY, "own declarations must appear in section-2 order")
                var parent = root
                if own_count > 0:
                    var vec = _join(own_base, own_segment.index, UInt32(own_count))
                    parent = w.intern_theory(Span(vec), 0, TheoryId(NONE), budget)
                var proof: UInt32 = NONE
                if proof_rows[p] >= 0:
                    if proof_rows[p] >= r:
                        raise BankError(BankErrorKind.ARITY, "a Proven's proof row follows its declaration")
                    proof = chain.ids[proof_rows[p]]
                _ = w.publish()
                current = bank.check_view()
                var rebuilt: UInt32
                var rebuilt_kind: UInt8
                try:
                    var made = input.rebuild(p, refs, heads, current, w, own_segment, parent, proof, budget, known)
                    rebuilt = made.decl.index
                    rebuilt_kind = made.kind
                except e:
                    # Leave the BankError-only boundary before propagating the original typed cause.
                    declaration_failure = e^
                    break
                if rebuilt_kind == DECL_ACU_OPERATOR:
                    # The operator's ACU_OPERATORS answer set in the declaration's signature, interned between the
                    # declaration and the next theory row, as the producer interned it (TD1.6, "Signature answers"):
                    # the theory pass computes the answer and needs the set's row. It is no row of the partition.
                    var operator = Int(w.view().decl_operand(DeclId(rebuilt), 0))
                    var items = chain.acu.get(operator, List[UInt64]()).copy()
                    items.append((UInt64(1) << 32) | UInt64(rebuilt))
                    sort(items)
                    _ = w.intern_dset(Span(items), budget)
                    chain.acu[operator] = items^
                # The declaration's head is read by the nodes after it.
                _ = w.publish()
                current = bank.check_view()
                id = rebuilt
                known[input.declaration_identity(p)] = rebuilt
                own_count += 1
                segment_of[id] = (own_segment.index, UInt32(own_count))
                table = T_DECL
            elif tag == _T_PART:
                # The head its declaration's rebuild registered for part p ≥ 1.
                var decl = chain.ids[Int(rows.op(r, 0))]
                if rows.op(r, 1) > 0xFFFF:
                    raise BankError(BankErrorKind.ARITY, "a PART row's part beyond 16 bits")
                var h = current.head_of(DeclId(decl), UInt16(rows.op(r, 1)))
                if not h:
                    raise BankError(BankErrorKind.ARITY, "a PART row names a part its declaration does not have")
                id = h.value().index
            elif tag == _T_POOL:
                table = T_POOL
                var start = rows.byte_start(r)
                id = w.intern_bytes(Span(rows.bytes)[start:start + rows.byte_count(r)], budget).index
            elif tag <= _T_CLASS:
                table = T_NODE
                id = _node(rows, r, tag, chain.ids, parts, heads, current, w, children, budget)
            elif tag == _T_LOCAL:
                table = T_LOCAL
                # `_st9_check_locals`: a name, and the fix frame just after, whose parent is the local's (ST9.3).
                var parent = Int(rows.op(r + 1, 0))
                var type = NodeId(chain.ids[Int(rows.op(r, 0))])
                # The fix frame takes its parent's sorts with the type's sorted type variables (Definition
                # LC-7(5)), interned now: nothing may come between a local and its frame.
                var frame_sorts = _frame_sorts(w, w.view(), DSetId(_sorts_of(parent, first_row, sorts, chain.ids,
                                                                               w.view())), type, budget)
                s0 = w.sequence()
                var fixed = w.fix(CtxId(chain.ids[parent]), type, PoolId(chain.ids[Int(rows.op(r, 1))]), frame_sorts)
                id = fixed[0].index
                fix_frame = fixed[1].index
                sorts[i + 1] = frame_sorts.index
                if w.sequence() > s0:
                    # The local and its frame are the two rows `fix` appended.
                    out.seqs[i] = s0
                    out.seqs[i + 1] = s0 + 1
            elif tag == _T_CONTEXT:
                table = T_CONTEXT
                var parent = rows.op(r, 0)
                var entry = rows.op(r, 1)
                var theory = TheoryId(chain.ids[Int(rows.op(r, 2))])
                if parent == _NONE:
                    id = 0  # the bank's empty frame
                    sorts[i] = empty_sorts.index
                    table = -1
                elif entry == 1:
                    # Committed with its local by `fix`, the row just before (`_st9_check_locals`).
                    id = fix_frame
                    fix_frame = NONE
                    if rows.op(r, 3) != UInt64(r - 1) or id == NONE:
                        raise BankError(BankErrorKind.ARITY, "a fix frame that does not follow its LOCAL row")
                else:
                    var parent_sorts = DSetId(_sorts_of(Int(parent), first_row, sorts, chain.ids, w.view()))
                    if entry == 2:
                        # Definition LC-7(5): an assume frame adds its proposition's sorted type variables.
                        parent_sorts = _frame_sorts(w, w.view(), parent_sorts, NodeId(chain.ids[Int(rows.op(r, 3))]), budget)
                        id = w.assume(CtxId(chain.ids[Int(parent)]), NodeId(chain.ids[Int(rows.op(r, 3))]),
                                      parent_sorts).index
                    else:
                        id = w.intern_context(CtxId(chain.ids[Int(parent)]), theory, parent_sorts).index
                    sorts[i] = parent_sorts.index
                if entry != 0 and w.view().context(CtxId(id)).theory.index != theory.index:
                    # A frame with an entry takes its parent's theory (TD1.7; Definition LC-7(3), (4)): `fix` and `assume`
                    # derive it from the parent, so a row naming another theory would be loaded as a different row.
                    raise BankError(BankErrorKind.ARITY, "a frame whose theory is not its parent's")
            elif tag == _T_HSET:
                table = T_HSET
                children.clear()
                for k in range(Int(rows.op(r, 0))):
                    children.append(NodeId(chain.ids[Int(rows.op(r, 1 + k))]))
                _sort_nodes(children, budget)
                id = w.intern_hset(Span(children), budget).index
            elif tag == _T_DSET:
                table = T_DSET
                items.clear()
                var k = 4
                for g in range(4):
                    for _ in range(Int(rows.op(r, g))):
                        items.append((UInt64(g + 1) << 32) | UInt64(chain.ids[Int(rows.op(r, k))]))
                        k += 1
                _sort_items(items, budget)
                id = w.intern_dset(Span(items), budget).index
            elif tag == _T_THEORY:
                table = T_THEORY
                var count = Int(rows.op(r, 0))
                var vec = base.copy()
                for k in range(count):
                    var generator = chain.ids[Int(rows.op(r, 1 + k))]
                    var place = segment_of.get(generator)
                    if not place:
                        raise BankError(BankErrorKind.ARITY, "a generator that is not a declaration row")
                    if generator in imported_decl:
                        # An imported generator's theory is everything committed before it (ST9.1): its segment's
                        # base, which in a whole load holds the earlier chains a detached chain's import segment
                        # held before it, and its segment up to it.
                        var view = w.view()
                        var below = view.segment_base(SegId(place.value()[0]))
                        for e in range(view.theory_count(below)):
                            var entry = view.theory_entry(below, e)
                            vec = _join(vec, entry[0].index, entry[1])
                    vec = _join(vec, place.value()[0], place.value()[1])
                var kind: UInt8 = 0
                var ambient = TheoryId(NONE)
                if count >= 2:
                    kind = UInt8(rows.op(r, 1 + count))
                    if kind == 2:
                        ambient = TheoryId(chain.ids[Int(rows.op(r, 2 + count))])
                id = w.intern_theory(Span(vec), kind, ambient, budget).index
            else:
                table = T_PROOF
                id = _proof(rows, r, tag, chain.ids, w, ops, budget)
            chain.ids[r] = id
            out.ids[i] = id
            if w.sequence() > s0 and out.seqs[i] == UInt64.MAX:
                out.seqs[i] = w.sequence() - 1
            if table >= 0 and table != T_DECL and not chain.commit(table, id) and not allow_duplicate_rows:
                raise BankError(BankErrorKind.ARITY, String("row ", r, " (tag ", tag, ") repeats a row of this load"))
        if not declaration_failure:
            _ = w.publish()
    except e:
        if e.kind == BankErrorKind.ARITY:
            raise StoreError(StoreErrorKind.FORMAT, String("loading a partition: ", e.message))
        raise _bank(e)
    if declaration_failure:
        raise declaration_failure.take()
    for r in range(first_row, rows.end()):
        chain.tags.append(rows.tag(r))
    for e in exports:
        out.names.append(e.name)
        out.proofs.append(chain.ids[e.proof])
    for r in range(first_row, rows.end()):
        if rows.tag(r) == _T_DECL:
            out.decls.append(chain.ids[r])
    return out^


def _st9_check_locals(rows: _St9Rows, mut budget: Budget) raises StoreError:
    """Refuse (`FORMAT`), before any row is committed, a `LOCAL` row without a name, or one not followed by its fix
    frame: a `CONTEXT` row of entry kind 1 with a parent, whose local is it (ST9.3, ST9.8). So a partition never ends
    with a `LOCAL` row: a local and its fix frame are committed together by `fix` (TD1.7)."""
    try:
        budget.charge(UInt64(rows.end() - rows.base))
    except e:
        raise StoreError(StoreErrorKind.LIMIT, String("checking LOCAL rows: ", e))
    for r in range(rows.base, rows.end()):
        if rows.tag(r) != _T_LOCAL:
            continue
        if rows.op_count(r) != 2 or rows.op(r, 1) == _NONE:
            raise StoreError(StoreErrorKind.FORMAT, String("row ", r, ": a LOCAL row has a type and a name"))
        if r + 1 == rows.end():
            raise StoreError(StoreErrorKind.FORMAT, String("row ", r, ": a partition ends with a LOCAL row"))
        if (rows.tag(r + 1) != _T_CONTEXT or rows.op_count(r + 1) != 4 or rows.op(r + 1, 1) != 1
                or rows.op(r + 1, 0) == _NONE or rows.op(r + 1, 3) != UInt64(r)):
            raise StoreError(StoreErrorKind.FORMAT, String("row ", r, ": a LOCAL row not followed by its fix frame"))


@always_inline
def _sorts_of(row: Int, first_row: Int, sorts: List[UInt32], ids: List[UInt32], view: DagView) raises BankError -> UInt32:
    """A `CONTEXT` row's sorts: this partition's as computed, an earlier sub-partition's from the bank."""
    if row >= first_row:
        return sorts[row - first_row]
    return view.context(CtxId(ids[row])).sorts.index


def _join(vec: List[UInt32], segment: UInt32, position: UInt32) -> List[UInt32]:
    """A version vector with segment's entry raised to at least `position`, kept sorted by segment."""
    var out = List[UInt32]()
    var placed = False
    var i = 0
    while i < len(vec):
        if not placed and segment < vec[i]:
            out.append(segment)
            out.append(position)
            placed = True
        if vec[i] == segment:
            out.append(segment)
            out.append(max(vec[i + 1], position))
            placed = True
        else:
            out.append(vec[i])
            out.append(vec[i + 1])
        i += 2
    if not placed:
        out.append(segment)
        out.append(position)
    return out^


struct _ByNode[o: Origin[mut=False]](_Precedes):
    var items: Span[NodeId, Self.o]

    def __init__(out self, ref[Self.o] items: List[NodeId]):
        self.items = Span(items)

    def precedes(self, a: Int, b: Int) -> Bool:
        return self.items[a].index < self.items[b].index


struct _ByItem[o: Origin[mut=False]](_Precedes):
    var items: Span[UInt64, Self.o]

    def __init__(out self, ref[Self.o] items: List[UInt64]):
        self.items = Span(items)

    def precedes(self, a: Int, b: Int) -> Bool:
        return self.items[a] < self.items[b]


def _sort_nodes(mut items: List[NodeId], mut budget: Budget) raises BankError:
    """Sort a set row's nodes by index, charged as `_stable_order`."""
    var order: List[Int]
    try:
        order = _stable_order(_ByNode(items), len(items), budget)
    except e:
        raise BankError(BankErrorKind.LIMIT, e.message)
    var out = List[NodeId](capacity=len(items))
    for i in order:
        out.append(items[i])
    items = out^


def _sort_items(mut items: List[UInt64], mut budget: Budget) raises BankError:
    """Sort a dependency set row's items, charged as `_stable_order`."""
    var order: List[Int]
    try:
        order = _stable_order(_ByItem(items), len(items), budget)
    except e:
        raise BankError(BankErrorKind.LIMIT, e.message)
    var out = List[UInt64](capacity=len(items))
    for i in order:
        out.append(items[i])
    items = out^


def _node(rows: _St9Rows, r: Int, tag: UInt8, ids: List[UInt32], parts: List[UInt16], heads: _CoreHeads,
          view: DagView, mut w: DagWriter, mut children: List[NodeId], mut budget: Budget) raises BankError -> UInt32:
    """Intern a `NODE` row: its head from its kind or its declaration, its payload and its children."""
    children.clear()
    var head: UInt32
    var payload: UInt64 = 0
    var first = 0
    if tag == _T_BVAR:
        return w.intern_node(HeadId(heads.bvar), rows.op(r, 0), Span(children), budget).index
    if tag == _T_LOCAL_NODE:
        # Its payload is its LOCAL row's id: this partition's, or an earlier sub-partition's (ST9.1).
        return w.intern_node(HeadId(view.core().local), UInt64(ids[Int(rows.op(r, 0))]), Span(children), budget).index
    if tag == _T_LAMBDA or tag == _T_LET:
        head = heads.lam if tag == _T_LAMBDA else heads.let_
    elif tag == _T_APP:
        head = heads.app
        first = 1
    elif tag == _T_TVAR:
        head = heads.tvar
        payload = UInt64(ids[Int(rows.op(r, 0))])
        first = 2
    elif tag == _T_SPINE or tag == _T_TYPE:
        head = _head(rows, Int(rows.op(r, 0)), ids, parts, view)
        first = 2
    elif tag == _T_LITERAL:
        head = _head(rows, Int(rows.op(r, 0)), ids, parts, view)
        payload = UInt64(ids[Int(rows.op(r, 1))])
        return w.intern_node(HeadId(head), payload, Span(children), budget).index
    else:
        head = _head(rows, Int(rows.op(r, 0)), ids, parts, view)
        return w.intern_node(HeadId(head), 0, Span(children), budget).index
    for i in range(first, rows.op_count(r)):
        children.append(NodeId(ids[Int(rows.op(r, i))]))
    return w.intern_node(HeadId(head), payload, Span(children), budget).index


def _head(rows: _St9Rows, row: Int, ids: List[UInt32], parts: List[UInt16], view: DagView) raises BankError -> UInt32:
    """A node's head from the row its head field names: a `PART` row is a head; a `DECL` row is part 0, a `REF` row its part."""
    if row < rows.base:
        raise BankError(BankErrorKind.ARITY, "a node's head is an earlier sub-partition's row")
    if rows.tag(row) == _T_PART:
        return ids[row]
    var h = view.head_of(DeclId(ids[row]), parts[row - rows.base])
    if not h:
        raise BankError(BankErrorKind.UNKNOWN_ID, "a node's declaration has no head")
    return h.value().index


def _proof(rows: _St9Rows, r: Int, tag: UInt8, ids: List[UInt32], mut w: DagWriter, mut ops: List[UInt32],
           mut budget: Budget) raises BankError -> UInt32:
    """Intern a `PROOF` row: references in its layout map to the bank's ids, immediates, counts and flags stay."""
    ops.clear()
    var rule = tag - _T_PROOF
    var layout = proof_layout(rule).as_bytes()
    var at = 0
    var i = 0
    if rule == RULE_THM:
        # `J` is implicit exactly when `D` names a `REF` row: the imported `Proven`'s own proof (ST9.3).
        var d_row = Int(rows.op(r, 1))
        if d_row < rows.base:
            raise BankError(BankErrorKind.ARITY, "a thm row's declaration is an earlier sub-partition's row")
        var imported = rows.tag(d_row) == _T_REF
        if (rows.op(r, 0) == _NONE) != imported:
            raise BankError(BankErrorKind.ARITY, "a thm row's proof is implicit exactly when its declaration is a REF row")
        if imported:
            if rows.op(d_row, 1) != 0:
                raise BankError(BankErrorKind.ARITY, "a thm row cites a part of an imported declaration")
            var view = w.view()
            var d = DeclId(ids[d_row])
            if view.decl_kind(d) != DECL_PROVEN:
                raise BankError(BankErrorKind.ARITY, "a thm row's imported declaration is not a Proven")
            ops.append(view.decl_operand(d, Int(view.decl(d).ops_count) - 1))
            at = 1
            i = 1
    while i < len(layout):
        var c = layout[i]
        if c == 42 or c == 63:
            var count = Int(rows.op(r, at))
            ops.append(UInt32(count))
            at += 1
            var end = i + 1
            while layout[end] != 59:
                end += 1
            for _ in range(count):
                for j in range(i + 1, end):
                    ops.append(_operand(rows, r, at, layout[j], ids))
                    at += 1
            i = end + 1
        else:
            ops.append(_operand(rows, r, at, c, ids))
            at += 1
            i += 1
    return w.intern_proof(rule, Span(ops), NodeId(ids[Int(rows.op(r, at))]), HSetId(ids[Int(rows.op(r, at + 1))]),
                          DSetId(ids[Int(rows.op(r, at + 2))]), CtxId(ids[Int(rows.op(r, at + 3))]),
                          TheoryId(ids[Int(rows.op(r, at + 4))]), TheoryId(ids[Int(rows.op(r, at + 5))]), budget).index


@always_inline
def _operand(rows: _St9Rows, r: Int, at: Int, letter: UInt8, ids: List[UInt32]) -> UInt32:
    var v = rows.op(r, at)
    if letter == 78:  # N: an immediate
        return UInt32(v)
    return ids[Int(v)]


# ---------------------------------------------------------------------------
# The forward pass (TD1.5, ST9.8 step 9).


struct _Marks(_St9Visitor):
    """Reads a row's operands in ST9.3's order and notes whether any reference names a marked row."""

    var marks: List[Bool]
    var rows: _St9Rows
    var r: Int
    var at: Int
    var hit: Bool

    def __init__(out self, var rows: _St9Rows):
        self.marks = List[Bool](length=rows.count(), fill=False)
        self.rows = rows^
        self.r = 0
        self.at = 0
        self.hit = False

    @always_inline
    def next(mut self) -> UInt64:
        var v = self.rows.op(self.r, self.at)
        self.at += 1
        return v

    @always_inline
    def cite(mut self, v: UInt64):
        if v != _NONE and self.marks[Int(v)]:
            self.hit = True

    def back(mut self, stream: Int, kind: Int) raises StoreError:
        self.cite(self.next())

    def opt_back(mut self, stream: Int, kind: Int) raises StoreError:
        self.cite(self.next())

    def delta(mut self, stream: Int, kind: Int) raises StoreError:
        self.cite(self.next())

    def adjacent(mut self, stream: Int, kind: Int) raises StoreError:
        self.cite(self.next())

    def value(mut self, stream: Int, low: UInt64, limit: UInt64) raises StoreError -> Int:
        return Int(self.next())

    def count(mut self, target: Int, minimum: Int) raises StoreError -> Int:
        return Int(self.next())

    def set(mut self, n: Int, kind: Int) raises StoreError:
        for _ in range(n):
            self.cite(self.next())

    def position(mut self, which: Int) raises StoreError:
        _ = self.next()

    def raw_bytes(mut self, n: Int) raises StoreError:
        pass


def _st9_dependents(var rows: _St9Rows, failed: List[Int], mut budget: Budget) raises StoreError -> List[Bool]:
    """Mark every row that is failed or references a marked row, in one increasing scan.

    The rows are one partition's, numbered from 0.
    """
    if rows.base != 0:
        raise StoreError(StoreErrorKind.LIBRARY, "the forward pass reads one partition numbered from 0")
    var m = _Marks(rows^)
    for f in failed:
        m.marks[f] = True
    for r in range(m.rows.count()):
        try:
            budget.charge(UInt64(1 + m.rows.op_count(r)))
        except e:
            raise StoreError(StoreErrorKind.LIMIT, e.message)
        m.r = r
        m.at = 0
        m.hit = False
        _walk_row(m, m.rows.tag(r))
        if m.hit:
            m.marks[r] = True
    var marks = List[Bool]()
    swap(marks, m.marks)
    return marks^
