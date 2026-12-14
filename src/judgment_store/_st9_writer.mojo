"""The ST9 writer's mark and number passes: a partition's rows from a `termbank.dag` view (ST9.2, ST9.9 steps 1 and 2).

**Mark.** The roots are the partition's own declarations and the proofs of
its export-table entries. A seen-set walk follows only reachable rows (TD1.2). A
reference to a declaration that is not one of the partition's own marks a
`REF` row and stops there. The walk uses no recursion (G2), and each
visited row and operand is charged (G3).

**Number.** Sort the reached sequence numbers, number the rows
B to B + N - 1, and emit each as an `_St9Rows` row, its references as row
numbers. Every reference points to a smaller sequence number, so the rows
it names are numbered first.

**Chains** (ST9.1). A sub-partition continues one row numbering across its
chain: B is the number of rows the earlier sub-partitions stored, and
`_St9Chain` keeps each stored bank row's number. The reachability walk does not
mark a row an earlier sub-partition stored, so every row is stored once,
in the first sub-partition that reaches it, and later ones reference it by
its number. A partition's `DECL`, `PART` and `REF` rows are its own: a
declaration of an earlier sub-partition is imported through a `REF` row,
as one of the profile's.

**Pieces** (ST9.1). A run's rows are marked once (`_st9_mark_run`) and may
be emitted as several sub-partitions (`_st9_emit_piece`): a commit-order
range of its rows each, with the `REF` rows those cite, cut by the size
estimate (`_st9_piece_ends`) at or before the run's first own `DECL` row
and never between a `LOCAL` row and its fix frame. The earlier pieces are
rows-only. A piece whose container is too large is taken back
(`_st9_unemit`) and cut again (`_st9_mid_cut`).

What a row references and how it is laid out follow TD1.7 and ST9.3:

- a node's head is published as its declaration (`DECL` or `REF`), or, for
  a structural head, as its tag;
- a local node names its `LOCAL` row, its payload, and a type variable or
  literal names its `POOL` row through its payload;
- a `LOCAL` row writes its type and its name, not its parent: that is the
  parent of its fix frame, the row just after it (TD1.7, ST9.3);
- a `THEORY` row lists the generators of its version vector, the
  declaration at position k of each segment other than the logic core's,
  with its kind and a join's ambient theory when it has two or more;
- a frame's `sorts` set, heads, segments, facts and answers are not
  published (ST9.7).

An own declaration's operands are the caller's: `_DeclOperands` lists the
rows a declaration cites (types, terms, declarations, a `Proven`'s proof),
since their layout is ST1.4's. Positions in sections 1 and 2 come
from `_St9Selection`.

Only rows below the watermark are published (`LIBRARY` otherwise). The
seen set is per run and proportional to its closure; the number arrays
are per chain, one entry per row of each published table.
"""
from std.collections import Array as InlineArray, Dict
from termbank import BankError, BankErrorKind, Budget
from termbank.dag import (
    CtxId, DSetId, DagView, DeclId, HSetId, HeadId, LocalId, NONE, NodeId, PoolId, ProofId, RULE_THM, SegId, TABLES,
    T_CONTEXT, T_DECL, T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF, T_THEORY, TheoryId, decl_layout,
    proof_layout,
)
from .errors import StoreError, StoreErrorKind
from ._st9_cites import _St9Cites
from ._st9_rows import (
    _St9Rows, _NONE, _T_BVAR, _T_LOCAL_NODE, _T_TVAR, _T_LITERAL, _T_CLASS, _T_LOCAL, _T_CONTEXT, _T_HSET,
    _T_DSET, _T_THEORY, _T_DECL, _T_REF, _T_PART, _T_PROOF,
)


comptime _FOREIGN: UInt8 = 10
"""A foreign head's kind: a client head, never published."""
comptime _ABSENT: UInt32 = UInt32.MAX


@always_inline
def _ref(table: Int, id: UInt32) -> UInt64:
    return (UInt64(table) << 32) | UInt64(id)


def _bank(error: BankError) -> StoreError:
    """A refusal of the passes as Store's error: budget is `LIMIT`, anything else `LIBRARY`."""
    if error.kind == BankErrorKind.LIMIT:
        return StoreError(StoreErrorKind.LIMIT, error.message)
    return StoreError(StoreErrorKind.LIBRARY, String("a partition cannot publish this bank's rows: ", error.message))


@always_inline
def _refuse(message: StaticString) -> BankError:
    return BankError(BankErrorKind.PAYLOAD, message)


trait _DeclOperands(Movable, Deinitable):
    """The rows an own declaration cites, by its ST1.4 layout: types, terms, declarations, a `Proven`'s proof."""

    def references(mut self, view: DagView, decl: DeclId, mut out: List[UInt64]) raises BankError:
        """Append `table << 32 | id` for every row the declaration cites."""
        ...


struct _NoOperands(_DeclOperands):
    """Declarations cite nothing: for partitions whose own declarations are leaves."""

    def __init__(out self):
        pass

    def references(mut self, view: DagView, decl: DeclId, mut out: List[UInt64]) raises BankError:
        pass


struct _LayoutOperands(_DeclOperands):
    """An own declaration cites its operands' rows by `decl_layout`: terms and types, declarations, and a `Proven`'s proof."""

    def __init__(out self):
        pass

    def references(mut self, view: DagView, decl: DeclId, mut out: List[UInt64]) raises BankError:
        var layout = decl_layout(view.decl_kind(decl)).as_bytes()
        var at = 0
        var i = 0
        while i < len(layout):
            var c = layout[i]
            if c == 42 or c == 63:
                var n = Int(view.decl_operand(decl, at))
                at += 1
                var end = i + 1
                while layout[end] != 59:
                    end += 1
                for _ in range(n):
                    for j in range(i + 1, end):
                        _cite(view, decl, layout[j], at, out)
                        at += 1
                i = end + 1
            else:
                _cite(view, decl, c, at, out)
                at += 1
                i += 1


def _cite(view: DagView, decl: DeclId, letter: UInt8, at: Int, mut out: List[UInt64]) raises BankError:
    var v = view.decl_operand(decl, at)
    if letter == 84 or letter == 82:  # T, R
        out.append(_ref(T_NODE, v))
    elif letter == 68:  # D
        out.append(_ref(T_DECL, v))
    elif letter == 74:  # J
        out.append(_ref(T_PROOF, v))


struct _St9Selection(Movable):
    """What a partition publishes: its own declarations, its imports and its export proofs."""

    var own: List[Int]
    """Section-2 position by `DeclId`, -1 for a declaration that is not the partition's own."""
    var imported: List[Int]
    """Section-1 position by `DeclId`, -1 for one the partition does not import."""
    var parts: List[UInt32]
    """The part of each imported declaration, by `DeclId`."""
    var proofs: List[UInt32]
    """The `ProofId` of each export-table entry."""
    var proof_rows: List[Int]
    """After `_st9_rows_from_bank`: the row number of each export-table entry's proof."""
    var core_segment: UInt32
    """The logic core's segment, whose entries are not generators."""
    var decl_redirect: Dict[UInt32, UInt32]
    """Optional remap for dropped restatement citations (`D` operands and `DSET` decl deps)."""
    var theory_redirect: Dict[UInt32, UInt32]
    """Optional remap for `THEORY` generators naming a dropped restatement (to the last kept decl in that segment, or `NONE`)."""

    def __init__(out self, declarations: Int, core_segment: UInt32):
        self.own = List[Int](length=declarations, fill=-1)
        self.imported = List[Int](length=declarations, fill=-1)
        self.parts = List[UInt32](length=declarations, fill=0)
        self.proofs = List[UInt32]()
        self.proof_rows = List[Int]()
        self.core_segment = core_segment
        self.decl_redirect = Dict[UInt32, UInt32]()
        self.theory_redirect = Dict[UInt32, UInt32]()

    def own_declaration(mut self, decl: DeclId, position: Int):
        self.own[Int(decl.index)] = position

    def import_declaration(mut self, decl: DeclId, position: Int, part: UInt32 = 0):
        self.imported[Int(decl.index)] = position
        self.parts[Int(decl.index)] = part

    def redirect_declaration(mut self, dropped: DeclId, target: DeclId):
        self.decl_redirect[dropped.index] = target.index

    def redirect_theory(mut self, dropped: DeclId, target: UInt32):
        self.theory_redirect[dropped.index] = target

    @always_inline
    def decl_target(self, decl: UInt32) -> UInt32:
        if len(self.decl_redirect) == 0:
            return decl
        return self.decl_redirect.get(decl, decl)

    @always_inline
    def theory_target(self, decl: UInt32) -> UInt32:
        if len(self.theory_redirect) == 0:
            return decl
        return self.theory_redirect.get(decl, decl)

    def export(mut self, proof: ProofId):
        self.proofs.append(proof.index)


struct _Writer[D: _DeclOperands](Movable):
    """The two passes' state: per-table marks and row numbers, and an operand buffer."""

    var marks: List[List[Bool]]
    var numbers: List[List[UInt32]]
    var refs: List[UInt64]
    var items: List[UInt64]
    var ops: List[UInt64]
    var bytes: List[UInt8]
    var decls: Self.D

    def __init__(out self, view: DagView, var decls: Self.D):
        self = Self(view, decls^, _fresh_numbers(view))

    def __init__(out self, view: DagView, var decls: Self.D, var numbers: List[List[UInt32]], dense_marks: Bool = True):
        """Start a partition's passes with a chain's numbers: rows numbered already are an earlier partition's."""
        self.marks = List[List[Bool]]()
        for t in range(TABLES):
            self.marks.append(List[Bool](length=len(numbers[t]) if dense_marks else 0, fill=False))
        self.numbers = numbers^
        self.refs = List[UInt64]()
        self.items = List[UInt64]()
        self.ops = List[UInt64]()
        self.bytes = List[UInt8]()
        self.decls = decls^

    @always_inline
    def number(self, table: Int, id: UInt32) raises BankError -> UInt64:
        var n = self.numbers[table][Int(id)]
        if n == _ABSENT:
            raise _refuse("a published row cites an unpublished row")
        return UInt64(n)


def _published(t: Int) -> Bool:
    """Whether a partition publishes rows of bank table `t`."""
    return (t == T_POOL or t == T_NODE or t == T_LOCAL or t == T_CONTEXT or t == T_HSET or t == T_DSET or t == T_THEORY
            or t == T_DECL or t == T_PROOF or t == T_HEAD)


def _fresh_numbers(view: DagView) -> List[List[UInt32]]:
    """One `_ABSENT` number per row of each published table."""
    var out = List[List[UInt32]]()
    for t in range(TABLES):
        var n = Int(_count(view, t)) if _published(t) else 0
        out.append(List[UInt32](length=n, fill=_ABSENT))
    return out^


struct _St9Chain(Movable):
    """What the earlier sub-partitions of a chain stored (ST9.1): each stored bank row's number, and every row's tag.

    A sub-partition's rows are numbered from `base()`, the rows stored before
    it, and it references those rows by number. `DECL` and `HEAD` rows are
    each partition's own (`DECL`, `PART` and `REF` rows) and are never kept.
    """

    var numbers: List[List[UInt32]]
    """The library number by table and bank id; `_ABSENT` for a row no earlier sub-partition stored."""
    var tags: List[UInt8]
    """Every stored row's tag, by library number."""
    var cites: _St9Cites
    """The citation sets of the chain's rows and the exports' proof citations (ST9.1), as sub-partitions are
    written."""

    def __init__(out self, view: DagView):
        """An empty chain over `view`'s tables: the first sub-partition's rows are numbered from 0."""
        self.numbers = _fresh_numbers(view)
        self.tags = List[UInt8]()
        self.cites = _St9Cites()

    @always_inline
    def base(self) -> Int:
        """The next sub-partition's first row number."""
        return len(self.tags)

    def keep(mut self, table: Int, id: UInt32, number: Int, tag: UInt8) raises StoreError:
        """Record that bank row (table, id) is stored as row `number`, the next one, with `tag`: a loaded base
        library's row, for a later version (`_st9_seed_chain`)."""
        if number != len(self.tags):
            raise StoreError(StoreErrorKind.LIBRARY, "a chain's rows are kept in order")
        self.tags.append(tag)
        if table == T_DECL or table == T_HEAD or table < 0:
            return
        if Int(id) >= len(self.numbers[table]):
            raise StoreError(StoreErrorKind.LIBRARY, "a loaded row outside the writer's view")
        if self.numbers[table][Int(id)] == _ABSENT:
            self.numbers[table][Int(id)] = UInt32(number)

    def stored(self, table: Int, id: UInt32) -> Bool:
        """Whether an earlier sub-partition stored bank row (table, id)."""
        return (table != T_DECL and table != T_HEAD and Int(id) < len(self.numbers[table])
                and self.numbers[table][Int(id)] != _ABSENT)


def _count(view: DagView, table: Int) -> UInt32:
    if table == T_POOL:
        return view.count[T_POOL]()
    if table == T_NODE:
        return view.count[T_NODE]()
    if table == T_LOCAL:
        return view.count[T_LOCAL]()
    if table == T_CONTEXT:
        return view.count[T_CONTEXT]()
    if table == T_HSET:
        return view.count[T_HSET]()
    if table == T_DSET:
        return view.count[T_DSET]()
    if table == T_THEORY:
        return view.count[T_THEORY]()
    if table == T_DECL:
        return view.count[T_DECL]()
    if table == T_HEAD:
        return view.count[T_HEAD]()
    return view.count[T_PROOF]()


def _references[D: _DeclOperands](view: DagView, sel: _St9Selection, table: Int, id: UInt32,
                                   mut w: _Writer[D], mut out: List[UInt64]) raises BankError:
    """The rows that row (table, id) references, as published."""
    out.clear()
    if table == T_NODE:
        var n = view.node(NodeId(id))
        var kind = view.head_class(n.head)
        if kind == _FOREIGN:
            raise _refuse("a foreign head is never published")
        var h = view.head(n.head)
        if h.part != 0:
            # A part p ≥ 1: a PART row of an own declaration, or a REF row with the part, at the HEAD row's position.
            out.append(_ref(T_HEAD, n.head.index))
        elif h.decl != NONE:
            out.append(_ref(T_DECL, h.decl))
        if kind == _T_LOCAL_NODE:
            if n.payload >= UInt64(view.count[T_LOCAL]()):
                raise _refuse("a local node whose payload names no local")
            out.append(_ref(T_LOCAL, UInt32(n.payload)))
        elif kind == _T_TVAR or kind == _T_LITERAL:
            out.append(_ref(T_POOL, UInt32(n.payload)))
        for i in range(Int(n.arity)):
            out.append(_ref(T_NODE, view.child(NodeId(id), i).index))
    elif table == T_LOCAL:
        # Its parent is its fix frame's, which `_mark_fix_frame` marks with it.
        var l = view.local(LocalId(id))
        out.append(_ref(T_NODE, l.type.index))
        out.append(_ref(T_POOL, l.name.index))
    elif table == T_CONTEXT:
        var c = view.context(CtxId(id))
        if c.parent.index != NONE:
            out.append(_ref(T_CONTEXT, c.parent.index))
        out.append(_ref(T_THEORY, c.theory.index))
        if c.entry_kind == 1:
            out.append(_ref(T_LOCAL, c.entry))
        elif c.entry_kind == 2:
            out.append(_ref(T_NODE, c.entry))
    elif table == T_HSET:
        for i in range(view.hset_count(HSetId(id))):
            out.append(_ref(T_NODE, view.hset_item(HSetId(id), i).index))
    elif table == T_DSET:
        for i in range(view.dset_count(DSetId(id))):
            out.append(_dset_ref(view.dset_item(DSetId(id), i), sel))
    elif table == T_THEORY:
        var t = TheoryId(id)
        for i in range(view.theory_count(t)):
            var e = view.theory_entry(t, i)
            if e[0].index != sel.core_segment:
                var d = view.decl_at(e[0], e[1])
                if not d:
                    raise _refuse("a theory entry names no declaration")
                var target = sel.theory_target(d.value().index)
                if target != NONE:
                    out.append(_ref(T_DECL, target))
        if view.theory_kind(t) == 2:
            out.append(_ref(T_THEORY, view.theory_ambient(t)))
    elif table == T_HEAD:
        # Only a part head is ever marked: an own declaration's PART row cites its DECL row.
        var h = view.head(HeadId(id))
        if sel.own[Int(h.decl)] >= 0:
            out.append(_ref(T_DECL, h.decl))
        elif sel.imported[Int(h.decl)] < 0:
            raise _refuse("a part of a declaration the partition neither owns nor imports")
    elif table == T_DECL:
        if sel.own[Int(id)] >= 0:
            var before = len(out)
            w.decls.references(view, DeclId(id), out)
            if len(sel.decl_redirect) > 0:
                for k in range(before, len(out)):
                    if Int(out[k] >> 32) == T_DECL:
                        out[k] = _ref(T_DECL, sel.decl_target(UInt32(out[k] & 0xFFFF_FFFF)))
        elif sel.imported[Int(id)] < 0:
            raise _refuse("a published row cites a declaration the partition neither owns nor imports")
    elif table == T_PROOF:
        var p = view.proof(ProofId(id))
        var layout = proof_layout(p.rule).as_bytes()
        var at = 0
        var i = 0
        if _implicit_premise(view, sel, ProofId(id)):
            # A `thm` of an imported `Proven`: its proof is the importer's, never this partition's (ST9.3).
            at = 1
            i = 1
        elif p.rule == RULE_THM and len(sel.decl_redirect) > 0:
            var orig = view.proof_operand(ProofId(id), 1)
            var target = sel.decl_target(orig)
            if target != orig:
                var target_proof = view.decl_operand(DeclId(target), Int(view.decl(DeclId(target)).ops_count) - 1)
                out.append(_ref(T_PROOF, target_proof))
                at = 1
                i = 1
        while i < len(layout):
            var c = layout[i]
            if c == 42 or c == 63:  # `*` and `?`: a count or flag, then its group that many times
                var end = i + 1
                while layout[end] != 59:
                    end += 1
                var n = Int(view.proof_operand(ProofId(id), at))
                at += 1
                for _ in range(n):
                    for j in range(i + 1, end):
                        _proof_letter(view, sel, ProofId(id), layout[j], at, out)
                        at += 1
                i = end + 1
            else:
                _proof_letter(view, sel, ProofId(id), c, at, out)
                at += 1
                i += 1
        out.append(_ref(T_NODE, p.conclusion.index))
        out.append(_ref(T_HSET, p.hyps.index))
        out.append(_ref(T_DSET, p.deps.index))
        out.append(_ref(T_CONTEXT, p.context.index))
        out.append(_ref(T_THEORY, p.signature.index))
        out.append(_ref(T_THEORY, p.home.index))


def _implicit_premise(view: DagView, sel: _St9Selection, p: ProofId) raises BankError -> Bool:
    """Whether `p` is a `thm` row whose declaration is imported: its `J` is the declaration's proof, not published."""
    if view.proof(p).rule != RULE_THM:
        return False
    return sel.imported[Int(sel.decl_target(view.proof_operand(p, 1)))] >= 0


def _dset_ref(item: UInt64, sel: _St9Selection) raises BankError -> UInt64:
    """A dependency item `tag << 32 | id` as the row it names (TD1.7's tags 1 to 4)."""
    var tag = item >> 32
    var id = UInt32(item & 0xFFFF_FFFF)
    if tag == 1:
        return _ref(T_DECL, sel.decl_target(id))
    if tag == 2:
        return _ref(T_NODE, id)
    if tag == 3:
        return _ref(T_LOCAL, id)
    if tag == 4:
        return _ref(T_CONTEXT, id)
    raise _refuse("a dependency item of a tag no partition publishes")


def _proof_letter(view: DagView, sel: _St9Selection, p: ProofId, letter: UInt8, at: Int, mut out: List[UInt64]) raises BankError:
    var v = view.proof_operand(p, at)
    if letter == 74:  # J
        out.append(_ref(T_PROOF, v))
    elif letter == 82 or letter == 84:  # R, T
        out.append(_ref(T_NODE, v))
    elif letter == 68:  # D
        out.append(_ref(T_DECL, sel.decl_target(v)))
    elif letter == 76:  # L
        out.append(_ref(T_LOCAL, v))
    elif letter == 67 or letter == 72:  # C, H
        out.append(_ref(T_CONTEXT, v))


def _row_size[D: _DeclOperands](view: DagView, table: Int, id: UInt32, references: Int) raises BankError -> Int:
    """A row's size estimate (ST9.1): one byte, two for each row it references, and a `POOL` row's bytes."""
    var size = 1 + 2 * references
    if table == T_POOL:
        size += view.pool_length(PoolId(id))
    return size


def _st9_run_ends[D: _DeclOperands](view: DagView, var decls: D, core_segment: UInt32, imported: List[UInt32],
                                    own: List[UInt32], proofs: List[UInt32], limit: Int, chain: _St9Chain,
                                    mut budget: Budget) raises StoreError -> List[Int]:
    """Split a theory's declarations, in commit order, into sub-partitions by their rows' size estimate.

    A run ends before the declaration whose newly reachable rows would take
    the run's size past `limit`, unless the run is empty. A declaration's
    newly reachable rows are those its `DECL` row and its export proof reach
    that no earlier declaration of the library reached, in this run or an
    earlier one, and that no base partition stored, stopping at imported
    declarations: the core's, the profile's and the earlier runs'. One pass,
    linear in the library: a row is visited once, and again only when the
    declaration that reached it starts the next run.

    Args:
        view: A view of the writer's bank.
        decls: What each declaration cites.
        core_segment: The logic core's segment.
        imported: The core's and the profile's declarations.
        own: The theory's declarations in commit order.
        proofs: Each one's export proof, `NONE` for none.
        limit: The size limit of a run.
        chain: The rows a base library's partitions stored; empty for a first version.
        budget: Charged one unit per row visited.

    Returns:
        Each run's end position in `own`, increasing; the last is `len(own)`.

    Raises:
        StoreError: `LIBRARY` for a row the partition could not publish; `LIMIT` for budget.
    """
    var ends = List[Int]()
    try:
        var w = _Writer(view, decls^)
        # Rows a base library's partitions stored are reachable from no run.
        for t in range(TABLES):
            for k in range(len(chain.numbers[t])):
                if chain.numbers[t][k] != _ABSENT:
                    w.marks[t][k] = True
        var sel = _St9Selection(Int(view.count[T_DECL]()), core_segment)
        for d in imported:
            sel.import_declaration(DeclId(d), 0)
        var start = 0
        var total = 0
        var stack = List[UInt64]()
        var out = List[UInt64]()
        # The rows the current declaration marked: a run's end before it clears just these.
        var marked = List[UInt64]()
        var i = 0
        while i < len(own):
            sel.own_declaration(DeclId(own[i]), i - start)
            stack.clear()
            stack.append(_ref(T_DECL, own[i]))
            if proofs[i] != NONE:
                stack.append(_ref(T_PROOF, proofs[i]))
            marked.clear()
            var cost = 0
            while len(stack) > 0:
                var r = stack.pop()
                var t = Int(r >> 32)
                var x = UInt32(r & 0xFFFF_FFFF)
                if t >= len(w.marks) or len(w.marks[t]) == 0 or w.marks[t][Int(x)]:
                    continue
                budget.charge(1)
                w.marks[t][Int(x)] = True
                marked.append(r)
                _references(view, sel, t, x, w, out)
                cost += _row_size[D](view, t, x, len(out))
                for y in out:
                    stack.append(y)
                if t == T_LOCAL:
                    # Its fix frame goes in the same run (TD1.7's adjacency).
                    var f = view.local_frame(LocalId(x))
                    if f:
                        stack.append(_ref(T_CONTEXT, f.value().index))
            if total + cost > limit and i > start:
                # The run ends before this declaration: the run's declarations become imports, and the marks reset.
                ends.append(i)
                for j in range(start, i):
                    sel.own[Int(own[j])] = -1
                    sel.import_declaration(DeclId(own[j]), 0)
                sel.own[Int(own[i])] = -1
                for r in marked:
                    w.marks[Int(r >> 32)][Int(r & 0xFFFF_FFFF)] = False
                start = i
                total = 0
                continue
            total += cost
            i += 1
        ends.append(len(own))
    except e:
        raise _bank(e)
    return ends^


def _st9_rows_from_bank[D: _DeclOperands](view: DagView, mut sel: _St9Selection, var decls: D, mut budget: Budget,
                                          require_verified: Bool = True) raises StoreError -> _St9Rows:
    """Mark a partition's rows from its roots and number them in commit order (ST9.9, steps 1 and 2).

    Args:
        view: A view of the writer's bank.
        sel: The own declarations with their section-2 positions, the imports with their section-1 positions and parts, and the export proofs; receives each export's proof row (`proof_rows`).
        decls: What each own declaration cites.
        budget: Charged per reached row and reference, and for ordering the reached rows.
        require_verified: Refuse rows at or above the watermark, as a library requires; tests without a checker pass False.

    Returns:
        The rows in library order, references as row numbers (ST9.3's operand order).

    Raises:
        StoreError: `LIBRARY` for an unverified row, a foreign head, a declaration neither own nor imported, or a dependency item of tag 5 or 6; `LIMIT` for budget.
    """
    var chain = _St9Chain(view)
    return _st9_chain_rows(view, sel, decls^, chain, budget, require_verified)


def _st9_chain_rows[D: _DeclOperands](view: DagView, mut sel: _St9Selection, var decls: D, mut chain: _St9Chain,
                                      mut budget: Budget, require_verified: Bool = True) raises StoreError -> _St9Rows:
    """`_st9_rows_from_bank` for the next sub-partition of `chain` (ST9.1): rows an earlier sub-partition stored are
    referenced by their numbers, and this partition's rows are numbered from `chain.base()` and added to `chain`.

    The run's rows as one piece (`_st9_mark_run`, `_st9_emit_piece`).

    Raises:
        StoreError: As `_st9_rows_from_bank`; `LIMIT` for a chain past 2³² rows.
    """
    var run = _st9_mark_run(view, sel, decls^, chain, budget, require_verified)
    try:
        var rows = _st9_emit_piece(view, sel, run, 0, len(run.seqs), chain, budget)
        _st9_finish_run(run, chain)
        return rows^
    except e:
        _st9_finish_run(run, chain)
        raise e^


struct _St9Run[D: _DeclOperands](Movable):
    """A run's rows, marked once, for one or more sub-partitions (ST9.1): every marked row in commit order.

    The chain's numbers are held here from `_st9_mark_run` to `_st9_finish_run`.
    `REF` rows (a declaration, or a part of one, the run does not own) are
    each partition's own, so a piece emits those its rows cite; every other
    row is in exactly one piece.
    """

    var w: _Writer[Self.D]
    var seqs: List[UInt64]
    """Every marked row's sequence number, increasing."""
    var rows: List[UInt64]
    """Each one's `table << 32 | id`."""
    var is_ref: List[Bool]
    """Whether it is a `REF` row."""
    var first_decl: Int
    """The index of the run's first own `DECL` row; a row-level cut comes at or before it."""
    var emitted: List[UInt64]
    """The rows the last piece numbered, for `_st9_unemit`."""
    var last_base: Int
    var kept: List[UInt64]
    """The rows the run's earlier pieces numbered and the chain keeps, for `_st9_unemit_run`."""
    var run_base: Int
    """The chain's next row when the run began."""
    var last_kept: Int
    """`len(kept)` before the last piece."""

    def __init__(out self, var w: _Writer[Self.D], run_base: Int):
        self.w = w^
        self.seqs = List[UInt64]()
        self.rows = List[UInt64]()
        self.is_ref = List[Bool]()
        self.first_decl = 0
        self.emitted = List[UInt64]()
        self.last_base = 0
        self.kept = List[UInt64]()
        self.run_base = run_base
        self.last_kept = 0


def _ref_row(sel: _St9Selection, view: DagView, table: Int, id: UInt32) raises BankError -> Bool:
    """Whether bank row (table, id) is published as a `REF` row: a declaration, or a part of one, not own."""
    if table == T_DECL:
        return sel.own[Int(id)] < 0
    if table == T_HEAD:
        return sel.own[Int(view.head(HeadId(id)).decl)] < 0
    return False


def _st9_mark_run[D: _DeclOperands](view: DagView, mut sel: _St9Selection, var decls: D, mut chain: _St9Chain,
                                    mut budget: Budget, require_verified: Bool = True) raises StoreError -> _St9Run[D]:
    """Walk a run's reachable rows (ST9.9, step 1), stopping at rows `chain` stored, then sort in commit order.

    A seen set bounds the walk, including local/fix-frame cycles. Sequence
    lookups use logarithmic checkpoint search; ordering costs O(R log R)
    for R reached rows, without scanning or allocating marks for the bank.
    The chain's numbers move into the run until `_st9_finish_run`.

    Raises:
        StoreError: As `_st9_rows_from_bank`.
    """
    var numbers = List[List[UInt32]]()
    swap(numbers, chain.numbers)
    var run = _St9Run[D](_Writer[D](view, decls^, numbers^, dense_marks=False), chain.base())
    var out = List[UInt64]()
    var pending = List[UInt64]()
    var seen = Dict[UInt64, Bool]()
    try:
        for d in range(len(sel.own)):
            if sel.own[d] >= 0:
                pending.append(_ref(T_DECL, UInt32(d)))
        for p in sel.proofs:
            pending.append(_ref(T_PROOF, p))
        # Seen rows bound the walk, including the LOCAL/fix-frame pair.
        # Earlier chain rows terminate it; only this run's closure is visited.
        while len(pending):
            var r = pending.pop()
            var table = Int(r >> 32)
            var id = UInt32(r & 0xFFFF_FFFF)
            if table >= TABLES or Int(id) >= len(run.w.numbers[table]):
                raise _refuse("a published row cites a row outside the view")
            if table != T_DECL and table != T_HEAD and run.w.numbers[table][Int(id)] != _ABSENT:
                continue
            if r in seen:
                continue
            budget.charge(1)
            seen[r] = True
            var seq = view.sequence_of(table, id)
            if require_verified and seq >= view.watermark():
                raise _refuse("a partition publishes only verified rows")
            run.seqs.append(seq)
            _references(view, sel, table, id, run.w, out)
            budget.charge(UInt64(len(out)))
            pending.extend(Span(out))
            if table == T_LOCAL:
                var frame = view.local_frame(LocalId(id))
                if not frame:
                    raise _refuse("a local whose fix frame is not in the view")
                pending.append(_ref(T_CONTEXT, frame.value().index))
        # Commit order is the format's canonical order, independent of walk order.
        var bits = 0
        var count = len(run.seqs)
        while count:
            bits += 1
            count >>= 1
        budget.charge(UInt64(len(run.seqs)) * UInt64(bits))
        sort(run.seqs)
        run.first_decl = -1
        for seq in run.seqs:
            var r = view.locate(seq)
            var is_r = _ref_row(sel, view, r.table, r.index)
            if run.first_decl < 0 and r.table == T_DECL and not is_r:
                run.first_decl = len(run.rows)
            run.rows.append(_ref(r.table, r.index))
            run.is_ref.append(is_r)
        if run.first_decl < 0:
            run.first_decl = len(run.seqs)
    except e:
        swap(chain.numbers, run.w.numbers)
        raise _bank(e)
    return run^


def _st9_piece_imports[D: _DeclOperands](view: DagView, sel: _St9Selection, mut run: _St9Run[D], lo: Int, hi: Int,
                                         mut budget: Budget) raises StoreError -> List[UInt32]:
    """The imported declarations a piece's `REF` rows would name (`_st9_emit_piece`): those its rows cite, and those
    whose parts they cite, each once, in increasing `DeclId` order.

    A partition of a later version lists only these in section 1 (ST9.1), so the caller numbers their positions
    before emitting the piece.
    """
    var out = List[UInt64]()
    var seen = Dict[UInt32, Bool]()
    var decls = List[UInt32]()
    try:
        for j in range(lo, hi):
            if run.is_ref[j]:
                continue
            var x = run.rows[j]
            budget.charge(1)
            _references(view, sel, Int(x >> 32), UInt32(x & 0xFFFF_FFFF), run.w, out)
            for y in out:
                var table = Int(y >> 32)
                var id = UInt32(y & 0xFFFF_FFFF)
                if not _ref_row(sel, view, table, id):
                    continue
                var d = id if table == T_DECL else view.head(HeadId(id)).decl
                if d not in seen:
                    seen[d] = True
                    decls.append(d)
    except e:
        raise _bank(e)
    sort(decls)
    return decls^


def _st9_emit_piece[D: _DeclOperands](view: DagView, mut sel: _St9Selection, mut run: _St9Run[D], lo: Int, hi: Int,
                                      mut chain: _St9Chain, mut budget: Budget) raises StoreError -> _St9Rows:
    """Number and emit one sub-partition's piece of a run (ST9.9, step 2): the run's rows at indices [lo, hi) that
    are not `REF` rows, and the `REF` rows those cite, in commit order, numbered from `chain.base()`.

    Rows an earlier piece or partition stored are referenced by number. The
    piece's tags join `chain`; `_st9_unemit` takes the piece back. With
    `hi` the run's end, the export proofs' rows are noted in `sel.proof_rows`.

    Raises:
        StoreError: `LIBRARY` for a row the partition cannot publish; `LIMIT` for a chain past 2³² rows.
    """
    var base = chain.base()
    var out = List[UInt64]()
    var rows = _St9Rows(base)
    run.emitted.clear()
    run.last_base = base
    run.last_kept = len(run.kept)
    try:
        # The REF rows the piece's rows cite.
        var cited = Dict[UInt64, Bool]()
        for j in range(lo, hi):
            if run.is_ref[j]:
                continue
            var x = run.rows[j]
            budget.charge(1)
            _references(view, sel, Int(x >> 32), UInt32(x & 0xFFFF_FFFF), run.w, out)
            for y in out:
                if _ref_row(sel, view, Int(y >> 32), UInt32(y & 0xFFFF_FFFF)):
                    cited[y] = True
        for j in range(hi):
            if run.is_ref[j]:
                if run.rows[j] not in cited:
                    continue
            elif j < lo:
                continue
            var x = run.rows[j]
            var table = Int(x >> 32)
            var id = UInt32(x & 0xFFFF_FFFF)
            _emit(view, sel, table, id, run.w, rows, out)
            if rows.end() - 1 >= Int(_ABSENT):
                raise BankError(BankErrorKind.LIMIT, "a chain of sub-partitions past 2³² rows")
            run.w.numbers[table][Int(id)] = UInt32(rows.end() - 1)
            run.emitted.append(x)
        if hi == len(run.seqs):
            sel.proof_rows.clear()
            for p in sel.proofs:
                sel.proof_rows.append(Int(run.w.numbers[T_PROOF][Int(p)]))
        # This piece's DECL, PART and REF rows are its own: never kept in the chain.
        for x in run.emitted:
            var table = Int(x >> 32)
            if table == T_DECL or table == T_HEAD:
                run.w.numbers[table][Int(x & 0xFFFF_FFFF)] = _ABSENT
            else:
                run.kept.append(x)
        for i in range(rows.count()):
            chain.tags.append(rows.tags[i])
        return rows^
    except e:
        for x in run.emitted:
            run.w.numbers[Int(x >> 32)][Int(x & 0xFFFF_FFFF)] = _ABSENT
        run.emitted.clear()
        raise _bank(e)


def _st9_unemit[D: _DeclOperands](mut run: _St9Run[D], mut chain: _St9Chain):
    """Take back the last piece `_st9_emit_piece` emitted: its rows' numbers and its tags in `chain`."""
    for x in run.emitted:
        run.w.numbers[Int(x >> 32)][Int(x & 0xFFFF_FFFF)] = _ABSENT
    run.emitted.clear()
    run.kept.resize(run.last_kept, 0)
    chain.tags.resize(run.last_base, 0)


def _st9_unemit_run[D: _DeclOperands](mut run: _St9Run[D], mut chain: _St9Chain):
    """Take back every piece of the run: the chain is as it was before `_st9_mark_run`, but for the numbers' owner."""
    _st9_unemit(run, chain)
    for x in run.kept:
        run.w.numbers[Int(x >> 32)][Int(x & 0xFFFF_FFFF)] = _ABSENT
    run.kept.clear()
    chain.tags.resize(run.run_base, 0)


def _st9_finish_run[D: _DeclOperands](mut run: _St9Run[D], mut chain: _St9Chain):
    """Return the chain's numbers, which the run held, to `chain`."""
    swap(chain.numbers, run.w.numbers)


def _st9_piece_ends[D: _DeclOperands](view: DagView, sel: _St9Selection, mut run: _St9Run[D], limit: Int,
                                      mut budget: Budget) raises StoreError -> List[Int]:
    """Where a run's rows are cut into sub-partitions by their size estimate (ST9.1): each piece's end index.

    Pieces are filled in commit order: a piece ends before the row whose
    estimate would take it past `limit`, unless the piece is empty, at a
    cut that comes at or before the run's first own `DECL` row and not
    between a `LOCAL` row and its fix frame. A run within `limit` is one
    piece. `REF` rows are each piece's own and are not counted.
    """
    var ends = List[Int]()
    var out = List[UInt64]()
    var total = 0
    var start = 0
    try:
        for j in range(len(run.seqs)):
            if run.is_ref[j]:
                continue
            var x = run.rows[j]
            var table = Int(x >> 32)
            var id = UInt32(x & 0xFFFF_FFFF)
            budget.charge(1)
            _references(view, sel, table, id, run.w, out)
            var cost = _row_size[D](view, table, id, len(out))
            if total + cost > limit and j > start and _cut_allowed(view, run, j):
                ends.append(j)
                start = j
                total = 0
            total += cost
    except e:
        raise _bank(e)
    ends.append(len(run.seqs))
    return ends^


def _cut_allowed[D: _DeclOperands](view: DagView, run: _St9Run[D], j: Int) raises BankError -> Bool:
    """Whether a run's rows may be cut before index `j` (ST9.1): at or before its first own `DECL` row, and not
    between a `LOCAL` row and its fix frame, the bank's next row (TD1.7)."""
    if j > run.first_decl:
        return False
    var x = run.rows[j]
    if Int(x >> 32) == T_CONTEXT and view.context(CtxId(UInt32(x & 0xFFFF_FFFF))).entry_kind == 1:
        var k = j - 1
        while k >= 0 and run.is_ref[k]:
            k -= 1
        if k >= 0 and Int(run.rows[k] >> 32) == T_LOCAL and run.seqs[k] + 1 == run.seqs[j]:
            return False
    return True


def _st9_mid_cut[D: _DeclOperands](view: DagView, run: _St9Run[D], lo: Int, hi: Int) raises StoreError -> Int:
    """A cut inside [lo, hi) for a piece whose container is too large (ST9.1): the allowed cut nearest the middle of
    its rows, by count, at or below it; 0 when there is none."""
    try:
        var j = min((lo + hi) // 2, run.first_decl, hi - 1)
        while j > lo:
            if not run.is_ref[j] and _cut_allowed(view, run, j):
                return j
            j -= 1
    except e:
        raise _bank(e)
    return 0


def _emit[D: _DeclOperands](view: DagView, sel: _St9Selection, table: Int, id: UInt32, mut w: _Writer[D],
                            mut rows: _St9Rows, mut refs: List[UInt64]) raises BankError:
    """Append row (table, id) to `rows` with its fields in ST9.3's order and its references as row numbers."""
    w.ops.clear()
    if table == T_POOL:
        w.bytes.clear()
        view.append_bytes(PoolId(id), w.bytes)
        rows.add_pool(w.bytes)
        return
    if table == T_NODE:
        var n = view.node(NodeId(id))
        var kind = view.head_class(n.head)
        var h = view.head(n.head)
        var arity = Int(n.arity)
        if kind == _T_BVAR:
            w.ops.append(n.payload)
        elif kind == _T_LOCAL_NODE:
            w.ops.append(w.number(T_LOCAL, UInt32(n.payload)))
        elif kind == _T_TVAR:
            w.ops.append(w.number(T_POOL, UInt32(n.payload)))
            w.ops.append(UInt64(arity))
            for i in range(arity):
                w.ops.append(w.number(T_NODE, view.child(NodeId(id), i).index))
        elif kind == _T_LITERAL:
            w.ops.append(_head_number(w, n.head, h.decl, h.part))
            w.ops.append(w.number(T_POOL, UInt32(n.payload)))
        elif kind == _T_CLASS:
            w.ops.append(_head_number(w, n.head, h.decl, h.part))
        else:
            # λ and let: their children; application: n, then the children; spine and type: the declaration, n, the children.
            if kind == 6 or kind == 7:
                w.ops.append(_head_number(w, n.head, h.decl, h.part))
            if kind == 4 or kind == 6 or kind == 7:
                w.ops.append(UInt64(arity))
            for i in range(arity):
                w.ops.append(w.number(T_NODE, view.child(NodeId(id), i).index))
        rows.add(kind, w.ops)
    elif table == T_LOCAL:
        var l = view.local(LocalId(id))
        w.ops.append(w.number(T_NODE, l.type.index))
        w.ops.append(w.number(T_POOL, l.name.index))
        rows.add(_T_LOCAL, w.ops)
    elif table == T_CONTEXT:
        var c = view.context(CtxId(id))
        w.ops.append(_NONE if c.parent.index == NONE else w.number(T_CONTEXT, c.parent.index))
        w.ops.append(UInt64(c.entry_kind))
        w.ops.append(w.number(T_THEORY, c.theory.index))
        if c.entry_kind == 1:
            w.ops.append(w.number(T_LOCAL, c.entry))
        elif c.entry_kind == 2:
            w.ops.append(w.number(T_NODE, c.entry))
        rows.add(_T_CONTEXT, w.ops)
    elif table == T_HSET:
        # Items sorted by row number: across a chain, numbers need not follow bank ids (ST9.1).
        var n = view.hset_count(HSetId(id))
        w.ops.append(UInt64(n))
        w.items.clear()
        for i in range(n):
            w.items.append(w.number(T_NODE, view.hset_item(HSetId(id), i).index))
        _sort(w.items)
        for x in w.items:
            w.ops.append(x)
        rows.add(_T_HSET, w.ops)
    elif table == T_DSET:
        # Four groups by tag, each sorted by row number: across a chain, numbers need not follow bank ids (ST9.1).
        var n = view.dset_count(DSetId(id))
        for _ in range(4):
            w.ops.append(0)
        for g in range(4):
            w.items.clear()
            for i in range(n):
                if Int(view.dset_item(DSetId(id), i) >> 32) == g + 1:
                    var r = _dset_ref(view.dset_item(DSetId(id), i), sel)
                    w.items.append(w.number(Int(r >> 32), UInt32(r & 0xFFFF_FFFF)))
            _sort(w.items)
            var kept = 0
            for k in range(len(w.items)):
                if k == 0 or w.items[k] != w.items[k - 1]:
                    w.ops.append(w.items[k])
                    kept += 1
            w.ops[g] = UInt64(kept)
        rows.add(_T_DSET, w.ops)
    elif table == T_THEORY:
        _references(view, sel, T_THEORY, id, w, refs)
        var t = TheoryId(id)
        var kind = view.theory_kind(t)
        w.items.clear()
        for x in refs:
            if Int(x >> 32) == T_DECL:
                w.items.append(w.number(T_DECL, UInt32(x & 0xFFFF_FFFF)))
        _sort(w.items)
        var unique = 0
        for k in range(len(w.items)):
            if k == 0 or w.items[k] != w.items[k - 1]:
                w.items[unique] = w.items[k]
                unique += 1
        w.items.shrink(unique)
        w.ops.append(UInt64(len(w.items)))
        for x in w.items:
            w.ops.append(x)
        if len(w.items) >= 2:
            w.ops.append(UInt64(kind))
            if kind == 2:
                w.ops.append(w.number(T_THEORY, view.theory_ambient(t)))
        rows.add(_T_THEORY, w.ops)
    elif table == T_HEAD:
        var h = view.head(HeadId(id))
        if sel.own[Int(h.decl)] >= 0:
            w.ops.append(w.number(T_DECL, h.decl))
            w.ops.append(UInt64(h.part))
            rows.add(_T_PART, w.ops)
        else:
            w.ops.append(UInt64(sel.imported[Int(h.decl)]))
            w.ops.append(UInt64(h.part))
            rows.add(_T_REF, w.ops)
    elif table == T_DECL:
        var own = sel.own[Int(id)]
        if own >= 0:
            w.ops.append(UInt64(own))
            rows.add(_T_DECL, w.ops)
        else:
            w.ops.append(UInt64(sel.imported[Int(id)]))
            w.ops.append(UInt64(sel.parts[Int(id)]))
            rows.add(_T_REF, w.ops)
    else:
        var p = view.proof(ProofId(id))
        var layout = proof_layout(p.rule).as_bytes()
        var at = 0
        var i = 0
        if _implicit_premise(view, sel, ProofId(id)):
            w.ops.append(_NONE)
            at = 1
            i = 1
        elif p.rule == RULE_THM and len(sel.decl_redirect) > 0:
            var orig = view.proof_operand(ProofId(id), 1)
            var target = sel.decl_target(orig)
            if target != orig:
                var target_proof = view.decl_operand(DeclId(target), Int(view.decl(DeclId(target)).ops_count) - 1)
                w.ops.append(w.number(T_PROOF, target_proof))
                at = 1
                i = 1
        while i < len(layout):
            var c = layout[i]
            if c == 42 or c == 63:
                var end = i + 1
                while layout[end] != 59:
                    end += 1
                var n = Int(view.proof_operand(ProofId(id), at))
                w.ops.append(UInt64(n))
                at += 1
                for _ in range(n):
                    for j in range(i + 1, end):
                        w.ops.append(_operand(view, sel, w, ProofId(id), layout[j], at))
                        at += 1
                i = end + 1
            else:
                w.ops.append(_operand(view, sel, w, ProofId(id), c, at))
                at += 1
                i += 1
        w.ops.append(w.number(T_NODE, p.conclusion.index))
        w.ops.append(w.number(T_HSET, p.hyps.index))
        w.ops.append(w.number(T_DSET, p.deps.index))
        w.ops.append(w.number(T_CONTEXT, p.context.index))
        w.ops.append(w.number(T_THEORY, p.signature.index))
        w.ops.append(w.number(T_THEORY, p.home.index))
        rows.add(_T_PROOF + p.rule, w.ops)


def _head_number[D: _DeclOperands](w: _Writer[D], head: HeadId, decl: UInt32, part: UInt16) raises BankError -> UInt64:
    """A node's head field: the HEAD row's number for a part (its PART or REF row), else the declaration's row."""
    if part != 0:
        return w.number(T_HEAD, head.index)
    return w.number(T_DECL, decl)


def _operand[D: _DeclOperands](view: DagView, sel: _St9Selection, w: _Writer[D], p: ProofId, letter: UInt8, at: Int) raises BankError -> UInt64:
    var v = view.proof_operand(p, at)
    if letter == 74:
        return w.number(T_PROOF, v)
    if letter == 82 or letter == 84:
        return w.number(T_NODE, v)
    if letter == 68:
        return w.number(T_DECL, sel.decl_target(v))
    if letter == 76:
        return w.number(T_LOCAL, v)
    if letter == 67 or letter == 72:
        return w.number(T_CONTEXT, v)
    return UInt64(v)  # N: an immediate


def _sort(mut items: List[UInt64]):
    """Insertion sort when short, else the library sort: generator lists are short, sets may not be."""
    if len(items) > 32:
        sort(items)
        return
    for i in range(1, len(items)):
        var x = items[i]
        var j = i
        while j > 0 and items[j - 1] > x:
            items[j] = items[j - 1]
            j -= 1
        items[j] = x
