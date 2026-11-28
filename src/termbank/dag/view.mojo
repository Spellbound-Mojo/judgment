"""Snapshots of a bank as published sequence numbers, and their in-place readers.

A view is two acquire loads, the last watermark record and `committed`,
and a count of each table below its bounds. It holds no lock and no pin;
readers return owned scalar rows or fill caller lists, and allocate nothing.
"""
from std.atomic import Atomic, Ordering
from std.collections import Array as InlineArray
from std.memory import ArcPointer, Pointer
from fp.effects import ThreadTransferable
from ..budget import Budget
from ..errors import BankError, BankErrorKind
from ..hash import fnv1a64
from .ids import (
    AnswerId, CtxId, DSetId, DeclId, FactId, HSetId, HeadId, LocalId, NONE, NodeId, PoolId, ProofId, RowId, SegId, Seq,
    TABLES, T_CONTEXT, T_DECL, T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF, T_SEGMENT, T_THEORY, TheoryId,
)
from .kinds import (
    DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CLASS, DECL_CLASS_RELATION, DECL_CONSTANT, DECL_INSTANCE, DECL_DEFINITION, DECL_LITERAL_KIND,
    DECL_OVERLOADED_CONSTANT, DECL_PROVEN, DECL_SPECIFICATION, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION,
    ENTRY_FIX, LITERAL_LAWS, LITERAL_OPS,
)
from .index import Probe
from .store import CoreIds, RECORD, _DagStore

comptime LOOKUP_CHARGE: UInt64 = 1
"""What a view's lookup charges, whatever it finds or compares (TD1.10, Definition LC-18)."""


@always_inline
def _unknown(table: Int, id: UInt32) -> BankError:
    return BankError(BankErrorKind.UNKNOWN_ID, String("id ", id, " of table ", table, " is not in the view"))


@fieldwise_init
struct HeadRow(ImplicitlyCopyable):
    """A `HEAD` row."""

    var name: PoolId
    """The name's bytes."""
    var key: UInt64
    """`fnv1a64` of the name."""
    var arity: UInt32
    """`n` of the arity."""
    var at_least: Bool
    """True for `at_least(n)`, false for `fixed(n)`."""
    var payload_kind: UInt8
    """0 `NONE`, 1 `IMMEDIATE`, 2 `POOLED`."""
    var binder: UInt8
    """Variables bound over the last argument: 0 or 1."""
    var bvar: Bool
    """True for the bound-variable atom."""
    var flags: UInt8
    """Client flags, propagated to every node above."""
    var decl: UInt32
    """The declaration it is the head of, or `NONE`."""
    var part: UInt16
    """Which part of that declaration it names; 0 without one."""


@fieldwise_init
struct NodeRow(ImplicitlyCopyable):
    """A `NODE` row."""

    var head: HeadId
    """The head."""
    var arity: UInt32
    """The child count."""
    var payload: UInt64
    """The payload: immediate, or a pooled string's index."""
    var shash: UInt64
    """The structural hash."""
    var loose: UInt32
    """The loose bound."""
    var flags: UInt8
    """The head's flags OR the children's."""


@fieldwise_init
struct LocalRow(ImplicitlyCopyable):
    """A `LOCAL` row: a local's binding site."""

    var parent: CtxId
    """The frame it extends."""
    var type: NodeId
    """Its type."""
    var name: PoolId
    """Its name."""


@fieldwise_init
struct ContextRow(ImplicitlyCopyable):
    """A `CONTEXT` row."""

    var parent: CtxId
    """The parent frame; `NONE` only for row 0."""
    var theory: TheoryId
    """The frame's theory."""
    var entry_kind: UInt8
    """0 none (a rebase), 1 fix, 2 assume."""
    var entry: UInt32
    """A `LOCAL` for a fix, a `NODE` for an assume, `NONE` for a rebase."""
    var depth: UInt32
    """Frames on the chain below this one."""
    var jump: CtxId
    """The jump pointer."""
    var sorts: DSetId
    """The sorted type variables of its context, tag-6 items."""


@fieldwise_init
struct DeclRow(ImplicitlyCopyable):
    """A `DECL` row with its summary columns (TD1.7, TD1.9); operands are read with `decl_operand`."""

    var kind: UInt8
    """The `DeclKind` code."""
    var segment: SegId
    """Its segment."""
    var position: UInt32
    """Its position in the segment, from 1."""
    var parent: TheoryId
    """The theory it is declared in."""
    var name: PoolId
    """Its qualified name, or `NONE`."""
    var ops: UInt64
    """The start of its operand run."""
    var ops_count: UInt32
    """The operand count."""
    var target: UInt32
    """[`DECL`] the declaration the form concerns, or `NONE`."""
    var targs: UInt32
    """The offset of its instance type arguments in its own operand run."""
    var ntargs: UInt32
    """How many instance type arguments."""
    var params: UInt32
    """Its type-parameter count."""
    var flags: UInt8
    """Bit 0 ACU operator; 1 with a unit; 2 with a unit law; 3 at a class; 4 transparent; 5 overloaded."""
    var lit: UInt32
    """Its `LITBIND` row, or `NONE`."""


@fieldwise_init
struct LiteralRow(ImplicitlyCopyable):
    """The scalar fields of a `LITBIND` row (TD1.9); bindings and laws are read by code."""

    var carrier: NodeId
    """The carrier type."""
    var domain: UInt32
    """[`NODE`] the domain, or `NONE`."""
    var implementation: UInt8
    """The implementation code."""
    var base: UInt32
    """[`DECL`] the base kind, or `NONE`."""


@fieldwise_init
struct ProofRow(ImplicitlyCopyable):
    """A `PROOF` row (TD1.7); its operands are read with `proof_operand`."""

    var rule: UInt8
    """The node kind."""
    var ops_count: UInt32
    """The operand count."""
    var conclusion: NodeId
    """The stored conclusion."""
    var hyps: HSetId
    """The stored hypothesis set."""
    var deps: DSetId
    """The stored dependency set."""
    var context: CtxId
    """The context."""
    var signature: TheoryId
    """The signature theory."""
    var home: TheoryId
    """The home theory."""


@fieldwise_init
struct FactKey(ImplicitlyCopyable, TrivialRegisterPassable):
    """A fact's key: a (term, signature theory) pair."""

    var term: NodeId
    """The term or type."""
    var signature: TheoryId
    """The signature theory."""


@fieldwise_init
struct AnswerKey(ImplicitlyCopyable, TrivialRegisterPassable):
    """An answer's key: (kind, a, b, c), with `NONE` for unused parts."""

    var kind: UInt8
    """The answer kind, 1 to 7."""
    var a: UInt32
    """The key's first part."""
    var b: UInt32
    """The key's second part, or `NONE`."""
    var c: UInt32
    """The key's third part, or `NONE`."""


@fieldwise_init
struct FactRow(ImplicitlyCopyable, ThreadTransferable):
    """A verified fact about a (term, signature) pair: the stored form of `Fact`."""

    var term: UInt32
    """[`NODE`] the term or type."""
    var signature: UInt32
    """[`THEORY`] the signature theory."""
    var type: UInt32
    """[`NODE`] its type; `NONE` for a type node."""
    var home: UInt32
    """[`THEORY`] its home theory for this signature."""
    var scope: UInt32
    """[`CONTEXT`] the innermost frame that fixes one of its locals, or `NONE`."""
    var locals: UInt32
    """[`DSET`] its locals, tag-3 items."""
    var sorted_tvars: UInt32
    """[`DSET`] its sorted type variables, tag-6 items."""
    var flags: UInt8
    """Bit 0 canonical for the signature; bit 1 a type; bit 2 of type `Prop`."""
    var weight: UInt64
    """Its weight (Definition LC-18)."""

    def key(self) -> FactKey:
        """The fact's key.

        Returns:
            (term, signature).
        """
        return FactKey(NodeId(self.term), TheoryId(self.signature))

    def same_value(self, other: Self) -> Bool:
        """Compare all fields.

        Args:
            other: The other fact.

        Returns:
            True when the two facts say the same thing.
        """
        return (self.term == other.term and self.signature == other.signature and self.type == other.type
                and self.home == other.home and self.scope == other.scope and self.locals == other.locals
                and self.sorted_tvars == other.sorted_tvars and self.flags == other.flags and self.weight == other.weight)


@fieldwise_init
struct AnswerRow(ImplicitlyCopyable, ThreadTransferable):
    """An entry of the checked theory snapshot: the stored form of `Answer`."""

    var kind: UInt8
    """The answer kind, 1 to 7."""
    var a: UInt32
    """The key's first part."""
    var b: UInt32
    """The key's second part, or `NONE`."""
    var c: UInt32
    """The key's third part, or `NONE`."""
    var value: UInt32
    """The answer's row, or `NONE`; a `DSET` for `CLOSURE`, `MEMBER` and `WITNESS`."""
    var flags: UInt8
    """Bit 0: the answer of a yes/no question."""
    var weight: UInt64
    """Its weight (Definition LC-18)."""

    def key(self) -> AnswerKey:
        """The answer's key.

        Returns:
            (kind, a, b, c).
        """
        return AnswerKey(self.kind, self.a, self.b, self.c)

    def same_value(self, other: Self) -> Bool:
        """Compare all fields.

        Args:
            other: The other answer.

        Returns:
            True when equal.
        """
        return (self.kind == other.kind and self.a == other.a and self.b == other.b and self.c == other.c
                and self.value == other.value and self.flags == other.flags and self.weight == other.weight)


struct ReaderEpoch(Movable):
    """A reader's announced epoch: memory retired after it is not freed until this guard is dropped."""

    var _store: ArcPointer[_DagStore]
    var _slot: Int

    def __init__(out self, store: ArcPointer[_DagStore]):
        """Claim a clear epoch slot, waiting for one when all are taken.

        Args:
            store: The bank's storage.
        """
        self._store = store.copy()
        self._slot = self._store[].enter_epoch()

    def __deinit__(deinit self):
        """Clear the slot."""
        self._store[].leave_epoch(self._slot)


@fieldwise_init
struct RowRef(ImplicitlyCopyable):
    """The table and id of a sequence number."""

    var table: Int
    """The table's tag."""
    var index: UInt32
    """The row's id in that table."""


struct DagView(Copyable, ThreadTransferable):
    """An immutable snapshot of a bank: rows below `top()` can be read, rows below `watermark()` are verified."""

    var _store: ArcPointer[_DagStore]
    var _bound: UInt64
    var _citable: UInt64
    var _facts: UInt64
    var _answers: UInt64
    var _verified_only: Bool
    var _held: Bool
    """Whether this view owns a `ReaderEpoch`, so reads skip their own epoch."""
    var _guard: Optional[ArcPointer[ReaderEpoch]]
    """The epoch a guarded view owns, shared by its copies and left when the last of them is dropped."""
    var _stopped: Bool
    var _generation: UInt32
    var _theory_mark: UInt64
    var _decided_theories: UInt32
    var _decided_decls: UInt32
    var _counts: InlineArray[UInt32, TABLES]
    var _citable_counts: InlineArray[UInt32, TABLES]

    def __init__(out self, store: ArcPointer[_DagStore], verified_only: Bool):
        """Take a snapshot; the bank calls this.

        Args:
            store: The bank's storage.
            verified_only: True to stop at the watermark (`verified_view`), false to read up to `committed` (`check_view`).
        """
        ref s = store[]
        var records = s.wm_count.load[ordering=Ordering.ACQUIRE]()
        var r = (records - 1) * UInt64(RECORD)
        var wm = s.wm.get_resident(r)
        var theory_mark = s.wm.get_resident(r + 1)
        var facts = s.wm.get_resident(r + 2)
        var answers = s.wm.get_resident(r + 3)
        var flags = s.wm.get_resident(r + 4)
        var committed = s.committed.load[ordering=Ordering.ACQUIRE]()
        var bound = wm if verified_only else max(committed, wm)
        self._counts = s.counts_at(bound)
        self._citable_counts = self._counts.copy() if bound == wm else s.counts_at(wm)
        self._store = store.copy()
        self._bound = bound
        self._citable = wm
        self._theory_mark = theory_mark
        var decided = s.counts_at(theory_mark)
        self._decided_theories = decided[T_THEORY]
        self._decided_decls = decided[T_DECL]
        self._facts = facts
        self._answers = answers
        self._verified_only = verified_only
        self._held = False
        self._guard = None
        self._stopped = (flags & 1) == 1
        self._generation = s.generation

    def refreshed(self) -> Self:
        """Take a new snapshot of the same bank, of the same kind as this one (`check_view` or `verified_view`).

        Returns:
            The newer view.
        """
        return Self(self._store, self._verified_only)

    def guarded(self) -> Self:
        """The same view, read on the fast path: it enters one epoch now and owns it, so no read enters its own.

        The epoch is shared by the view's copies and left when the last of them is dropped, so it cannot end
        while the view is in use (TD1.10). It costs one allocation per call: take one per chunk, not per read.

        Returns:
            The guarded view.
        """
        var v = self.copy()
        v._guard = Optional(ArcPointer(ReaderEpoch(self._store)))
        v._held = True
        return v^

    def prefetch_capacity(self) -> Int:
        """Maximum page probes for one lookahead, zero before the first spill.

        Returns:
            At most 32 pages and one quarter of the existing frame cache.
        """
        ref file = self._store[].spill[]
        return min(32, max(1, file.frames() // 4)) if file.blocks() > 0 else 0

    def prefetch_rows(self, first: Seq, end: Seq, pages: Int = 32) raises BankError -> Int:
        """Warm column pages for a bounded upcoming scan using the existing cache.

        This synchronous operation belongs in a caller-owned fp IO job. It
        holds an epoch across every read, verifies digests exactly as demand
        reads do, and does not change any graph or proof-checking result.

        Args:
            first: First sequence number to scan.
            end: Exclusive bound, no more than 1,024 rows after `first`.
            pages: Maximum page probes, clamped to the cache lookahead share.

        Returns:
            Number of page probes, including pages already cached.

        Raises:
            BankError: `UNKNOWN_ID` for an invalid range; storage errors from reads.
        """
        if first > end or end > self._bound or end - first > 1024:
            raise BankError(BankErrorKind.UNKNOWN_ID, "invalid prefetch row range")
        var limit = min(max(pages, 0), self.prefetch_capacity())
        if not limit or first == end:
            return 0
        var slot = self._enter()
        try:
            var lo = self.counts_at(first)
            var hi = self.counts_at(end)
            var left = limit
            ref s = self._store[]
            s.node_head.prefetch(UInt64(lo[T_NODE]), UInt64(hi[T_NODE]), left)
            s.node_form.prefetch(UInt64(lo[T_NODE]), UInt64(hi[T_NODE]), left)
            s.node_data.prefetch(UInt64(lo[T_NODE]), UInt64(hi[T_NODE]), left)
            s.node_shash.prefetch(UInt64(lo[T_NODE]), UInt64(hi[T_NODE]), left)
            s.node_loose.prefetch(UInt64(lo[T_NODE]), UInt64(hi[T_NODE]), left)
            s.node_flags.prefetch(UInt64(lo[T_NODE]), UInt64(hi[T_NODE]), left)
            s.prf_rule.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.prf_form.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.prf_data.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.prf_conclusion.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.prf_hyps.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.prf_deps.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.prf_context.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.prf_signature.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.prf_home.prefetch(UInt64(lo[T_PROOF]), UInt64(hi[T_PROOF]), left)
            s.ctx_parent.prefetch(UInt64(lo[T_CONTEXT]), UInt64(hi[T_CONTEXT]), left)
            s.ctx_theory.prefetch(UInt64(lo[T_CONTEXT]), UInt64(hi[T_CONTEXT]), left)
            s.ctx_entry_kind.prefetch(UInt64(lo[T_CONTEXT]), UInt64(hi[T_CONTEXT]), left)
            s.ctx_entry.prefetch(UInt64(lo[T_CONTEXT]), UInt64(hi[T_CONTEXT]), left)
            s.ctx_depth.prefetch(UInt64(lo[T_CONTEXT]), UInt64(hi[T_CONTEXT]), left)
            s.ctx_jump.prefetch(UInt64(lo[T_CONTEXT]), UInt64(hi[T_CONTEXT]), left)
            s.ctx_sorts.prefetch(UInt64(lo[T_CONTEXT]), UInt64(hi[T_CONTEXT]), left)
            s.hset_items.prefetch(UInt64(lo[T_HSET]), UInt64(hi[T_HSET]), left)
            s.hset_count.prefetch(UInt64(lo[T_HSET]), UInt64(hi[T_HSET]), left)
            s.dset_items.prefetch(UInt64(lo[T_DSET]), UInt64(hi[T_DSET]), left)
            s.dset_count.prefetch(UInt64(lo[T_DSET]), UInt64(hi[T_DSET]), left)
            s.decl_kind.prefetch(UInt64(lo[T_DECL]), UInt64(hi[T_DECL]), left)
            s.decl_parent.prefetch(UInt64(lo[T_DECL]), UInt64(hi[T_DECL]), left)
            s.decl_ops.prefetch(UInt64(lo[T_DECL]), UInt64(hi[T_DECL]), left)
            s.decl_ops_count.prefetch(UInt64(lo[T_DECL]), UInt64(hi[T_DECL]), left)
            s.thy_vector.prefetch(UInt64(lo[T_THEORY]), UInt64(hi[T_THEORY]), left)
            s.thy_count.prefetch(UInt64(lo[T_THEORY]), UInt64(hi[T_THEORY]), left)
            # The first proof's conclusion and set descriptors are predictable
            # dependency pages even when the proof itself is still resident.
            # Charge the reference reads too, so discovery cannot become an
            # unbounded traversal of the graph.
            if lo[T_PROOF] < hi[T_PROOF] and left > 0:
                var p = UInt64(lo[T_PROOF])
                left -= 1
                var n = s.prf_conclusion.get(p)
                if n < self._counts[T_NODE]:
                    s.node_head.prefetch(UInt64(n), UInt64(n) + 1, left)
                    s.node_form.prefetch(UInt64(n), UInt64(n) + 1, left)
                    s.node_data.prefetch(UInt64(n), UInt64(n) + 1, left)
                    s.node_shash.prefetch(UInt64(n), UInt64(n) + 1, left)
                if left > 0:
                    left -= 1
                    var h = s.prf_hyps.get(p)
                    if h < self._counts[T_HSET]:
                        s.hset_items.prefetch(UInt64(h), UInt64(h) + 1, left)
                        s.hset_count.prefetch(UInt64(h), UInt64(h) + 1, left)
                if left > 0:
                    left -= 1
                    var d = s.prf_deps.get(p)
                    if d < self._counts[T_DSET]:
                        s.dset_items.prefetch(UInt64(d), UInt64(d) + 1, left)
                        s.dset_count.prefetch(UInt64(d), UInt64(d) + 1, left)
            return limit - left
        finally:
            self._leave(slot)

    @always_inline
    def _enter(self) -> Int:
        if self._held:
            return -1
        var here = 0
        return self._store[].enter_epoch(UInt64(Int(Pointer(to=here))) >> 6)

    @always_inline
    def _leave(self, slot: Int):
        if slot >= 0:
            self._store[].leave_epoch(slot)

    def enter(self) -> ReaderEpoch:
        """Pin the reader's epoch until the guard is dropped (TD1.10); `guarded()` is the safer way to read under one.

        Returns:
            The guard.
        """
        return ReaderEpoch(self._store)

    # ================================================================= bounds

    @always_inline
    def generation(self) -> UInt32:
        """The workspace's truncation count when the view was made; 0 in the base.

        Returns:
            The generation.
        """
        return self._generation

    @always_inline
    def theory_stopped(self) -> Bool:
        """Tell whether the theory pass stopped for good at `theory_mark()`.

        Returns:
            True after a refused `THEORY` verdict.
        """
        return self._stopped

    @always_inline
    def bank(self) -> UInt64:
        """The bank's identity, distinct for every bank in a process.

        Returns:
            The identity token.
        """
        return self._store[].token

    @always_inline
    def top(self) -> Seq:
        """Rows below this sequence number can be read.

        Returns:
            The view's bound.
        """
        return self._bound

    @always_inline
    def watermark(self) -> Seq:
        """Rows below this sequence number are verified.

        Returns:
            The view's watermark.
        """
        return self._citable

    @always_inline
    def count[table: Int](self) -> UInt32:
        """The rows of a table below `top()`.

        Parameters:
            table: The table's tag.

        Returns:
            The count.
        """
        return self._counts[table]

    @always_inline
    def citable_count[table: Int](self) -> UInt32:
        """The rows of a table below `watermark()`.

        Parameters:
            table: The table's tag.

        Returns:
            The count.
        """
        return self._citable_counts[table]

    @always_inline
    def facts(self) -> UInt64:
        """The `FACT` rows visible in this view.

        Returns:
            The count.
        """
        return self._facts

    @always_inline
    def answers(self) -> UInt64:
        """The `ANSWER` rows visible in this view.

        Returns:
            The count.
        """
        return self._answers

    @always_inline
    def _check[table: Int](self, id: RowId[table]) raises BankError:
        if id.index >= self._counts[table]:
            raise _unknown(table, id.index)

    def require[table: Int](self, id: UInt32) raises BankError -> RowId[table]:
        """Validate an id that comes from outside the kernel: it must be citable.

        Parameters:
            table: The table's tag.

        Args:
            id: The raw index.

        Returns:
            The id.

        Raises:
            BankError: `UNKNOWN_ID` unless the id is below `citable_count` of its table.
        """
        if id >= self._citable_counts[table]:
            raise _unknown(table, id)
        return RowId[table](id)

    @always_inline
    def theory_mark(self) -> Seq:
        """Declaration and theory rows below this sequence number are decided by the theory pass.

        Returns:
            The view's theory mark.
        """
        return self._theory_mark

    @always_inline
    def theory_published(self, t: TheoryId) -> Bool:
        """Tell whether the theory pass has published its decision on a theory row, so its snapshot answers can be used.

        Args:
            t: The theory.

        Returns:
            True when the theory row is below the view's theory mark.
        """
        return t.index < self._decided_theories

    @always_inline
    def decl_decided(self, d: DeclId) -> Bool:
        """Tell whether the theory pass has published its decision on a declaration row.

        Args:
            d: The declaration.

        Returns:
            True when the declaration row is below the view's theory mark.
        """
        return d.index < self._decided_decls

    # ================================================================= sequence numbers (TD1.1)

    def locate(self, s: Seq) raises BankError -> RowRef:
        """Give the table and id of a sequence number below `top()`, reading at most 255 log tags.

        Args:
            s: The sequence number.

        Returns:
            Its table and id.

        Raises:
            BankError: `UNKNOWN_ID` when `s` is not below `top()`.
        """
        if s >= self._bound:
            raise BankError(BankErrorKind.UNKNOWN_ID, String("sequence number ", s, " is not in the view"))
        ref st = self._store[]
        var table = Int(st.log.get(s))
        return RowRef(table, st.count_at(table, s))

    def counts_at(self, s: Seq) raises BankError -> InlineArray[UInt32, TABLES]:
        """Count every table's rows below a sequence number, at most `top()`; a scan starts from these and advances one id per tag.

        Args:
            s: The sequence number.

        Returns:
            The eleven counts.

        Raises:
            BankError: `UNKNOWN_ID` when `s` exceeds `top()`.
        """
        if s > self._bound:
            raise BankError(BankErrorKind.UNKNOWN_ID, String("sequence number ", s, " is not in the view"))
        return self._store[].counts_at(s)

    def sequence_of(self, table: Int, id: UInt32) raises BankError -> Seq:
        """Find a row's commit position without allocating an inverse log.

        Binary search narrows the table-count checkpoints, then at most
        256 log tags are read. Both bounds decrease; no row payload is read.

        Args:
            table: The sequenced table's tag.
            id: The row's index in that table.

        Returns:
            The sequence number below this view's top.

        Raises:
            BankError: `UNKNOWN_ID` for a table or row outside this view.
        """
        if table < 0 or table >= TABLES:
            raise _unknown(table, id)
        if id >= self._counts[table]:
            raise _unknown(table, id)
        ref st = self._store[]
        var lo: UInt64 = 0
        var hi = (self._bound + 255) >> 8
        while lo + 1 < hi:
            var mid = lo + (hi - lo) // 2
            if st.count_at(table, mid << 8) <= id:
                lo = mid
            else:
                hi = mid
        var seq = lo << 8
        var index = st.count_at(table, seq)
        var end = min(self._bound, seq + 256)
        while seq < end:
            if Int(st.log.get_resident(seq)) == table:
                if index == id:
                    return seq
                index += 1
            seq += 1
        raise _unknown(table, id)

    # ================================================================= POOL

    def pool_length(self, p: PoolId) raises BankError -> Int:
        """A pooled string's byte count.

        Args:
            p: The string.

        Returns:
            Its length.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            return Int(self._store[].pool_length.get(UInt64(p.index)))
        finally:
            self._leave(slot)

    def pool_fnv(self, p: PoolId) raises BankError -> UInt64:
        """A pooled string's `fnv1a64`.

        Args:
            p: The string.

        Returns:
            The hash.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            return self._store[].pool_fnv.get(UInt64(p.index))
        finally:
            self._leave(slot)

    def pool_byte(self, p: PoolId, i: Int) raises BankError -> UInt8:
        """One byte of a pooled string.

        Args:
            p: The string.
            i: The byte's position.

        Returns:
            The byte.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view, `ARITY` for a position out of range.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            if i < 0 or i >= Int(s.pool_length.get(UInt64(p.index))):
                raise BankError(BankErrorKind.ARITY, "pool byte position out of range")
            return s.pool_bytes.get(s.pool_start.get(UInt64(p.index)) + UInt64(i))
        finally:
            self._leave(slot)

    def append_bytes(self, p: PoolId, mut out: List[UInt8]) raises BankError:
        """Append a pooled string's bytes to the caller's list; at the API edge only.

        Args:
            p: The string.
            out: The list to extend.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var start = s.pool_start.get(UInt64(p.index))
            var n = Int(s.pool_length.get(UInt64(p.index)))
            for i in range(n):
                out.append(s.pool_bytes.get(start + UInt64(i)))
        finally:
            self._leave(slot)

    def lookup_bytes(self, data: Span[UInt8, _], mut budget: Budget) raises BankError -> Optional[PoolId]:
        """Find the pooled string with these bytes among the rows below `top()`.

        Args:
            data: The bytes.
            budget: Charged `LOOKUP_CHARGE`, whatever the lookup finds or compares (TD1.10).

        Returns:
            Its id, or none.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            budget.charge(LOOKUP_CHARGE)
            var probe = Probe.none()
            var id = self._store[].find_bytes(data, fnv1a64(data), self._counts[T_POOL], probe)
            if id == NONE:
                return None
            return PoolId(id)
        finally:
            self._leave(slot)

    # ================================================================= HEAD

    def head(self, h: HeadId) raises BankError -> HeadRow:
        """Read a head's row.

        Args:
            h: The head.

        Returns:
            Its row.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(h)
            ref s = self._store[]
            var i = UInt64(h.index)
            return HeadRow(PoolId(s.head_name.get(i)), s.head_key.get(i), s.head_arity.get(i), s.head_arity_kind.get(i) == 1,
                           s.head_payload_kind.get(i), s.head_binder.get(i), s.head_bvar.get(i) == 1, s.head_flags.get(i),
                           s.head_decl.get(i), s.head_part.get(i))
        finally:
            self._leave(slot)

    # ================================================================= NODE

    def node(self, n: NodeId) raises BankError -> NodeRow:
        """Read a node's row.

        Args:
            n: The node.

        Returns:
            Its row.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(n)
            ref s = self._store[]
            var i = UInt64(n.index)
            return NodeRow(HeadId(s.node_head.get(i)), UInt32(s.node_arity(i)), s.node_payload(i),
                           s.node_shash.get(i), s.node_loose.get(i), s.node_flags.get(i))
        finally:
            self._leave(slot)

    @always_inline
    def node_head(self, n: NodeId) raises BankError -> HeadId:
        """Read a node's head.

        Args:
            n: The node.

        Returns:
            The head.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(n)
            return HeadId(self._store[].node_head.get(UInt64(n.index)))
        finally:
            self._leave(slot)

    @always_inline
    def node_arity(self, n: NodeId) raises BankError -> Int:
        """Read a node's child count.

        Args:
            n: The node.

        Returns:
            The count.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(n)
            return self._store[].node_arity(UInt64(n.index))
        finally:
            self._leave(slot)

    @always_inline
    def node_payload(self, n: NodeId) raises BankError -> UInt64:
        """Read a node's payload.

        Args:
            n: The node.

        Returns:
            The payload.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(n)
            return self._store[].node_payload(UInt64(n.index))
        finally:
            self._leave(slot)

    @always_inline
    def node_shash(self, n: NodeId) raises BankError -> UInt64:
        """Read a node's structural hash: one column, where `node` reads six.

        Args:
            n: The node.

        Returns:
            The hash.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(n)
            return self._store[].node_shash.get(UInt64(n.index))
        finally:
            self._leave(slot)

    @always_inline
    def node_loose(self, n: NodeId) raises BankError -> UInt32:
        """Read a node's loose bound: one column, where `node` reads six.

        Args:
            n: The node.

        Returns:
            The bound.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(n)
            return self._store[].node_loose.get(UInt64(n.index))
        finally:
            self._leave(slot)

    @always_inline
    def node_flags(self, n: NodeId) raises BankError -> UInt8:
        """Read a node's flags, its head's OR its children's: one column, where `node` reads six.

        Args:
            n: The node.

        Returns:
            The flags.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(n)
            return self._store[].node_flags.get(UInt64(n.index))
        finally:
            self._leave(slot)

    def child(self, n: NodeId, i: Int) raises BankError -> NodeId:
        """Read one child of a node.

        Args:
            n: The node.
            i: The child's position.

        Returns:
            The child.

        Raises:
            BankError: `UNKNOWN_ID` for a node outside the view, `ARITY` unless `0 ≤ i < arity`.
        """
        var slot = self._enter()
        try:
            self._check(n)
            ref s = self._store[]
            var r = UInt64(n.index)
            if i < 0 or i >= s.node_arity(r):
                raise BankError(BankErrorKind.ARITY, "child position out of range")
            return NodeId(s.node_child(r, i))
        finally:
            self._leave(slot)

    def children(self, n: NodeId, mut out: List[NodeId]) raises BankError:
        """Append a node's children to the caller's list, which allocates only when it must grow.

        Args:
            n: The node.
            out: The list to extend.

        Raises:
            BankError: `UNKNOWN_ID` for a node outside the view.
        """
        var slot = self._enter()
        try:
            self._check(n)
            ref s = self._store[]
            var r = UInt64(n.index)
            for k in range(s.node_arity(r)):
                out.append(NodeId(s.node_child(r, k)))
        finally:
            self._leave(slot)

    def lookup_node(self, head: HeadId, payload: UInt64, children: Span[NodeId, _], mut budget: Budget) raises BankError -> Optional[NodeId]:
        """Find the node with this content among the rows below `top()`; never interns.

        Args:
            head: The head.
            payload: The payload, as stored.
            children: The children.
            budget: Charged `LOOKUP_CHARGE`, whatever the lookup finds or compares (TD1.10).

        Returns:
            The node, or none.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            budget.charge(LOOKUP_CHARGE)
            var probe = Probe.none()
            var id = self._store[].find_node(head.index, payload, children, self._counts[T_NODE], probe)
            if id == NONE:
                return None
            return NodeId(id)
        finally:
            self._leave(slot)

    # ================================================================= LOCAL and CONTEXT

    def local(self, l: LocalId) raises BankError -> LocalRow:
        """Read a local's row.

        Args:
            l: The local.

        Returns:
            Its row.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(l)
            ref s = self._store[]
            var i = UInt64(l.index)
            return LocalRow(CtxId(s.local_parent.get(i)), NodeId(s.local_type.get(i)), PoolId(s.local_name.get(i)))
        finally:
            self._leave(slot)

    def local_depth(self, l: LocalId) raises BankError -> UInt32:
        """A local's binding depth: the depth of the frame that fixes it, one more than its parent's.

        Args:
            l: The local.

        Returns:
            Its binding depth.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(l)
            ref s = self._store[]
            return s.ctx_depth.get(UInt64(s.local_parent.get(UInt64(l.index)))) + 1
        finally:
            self._leave(slot)

    def lookup_local(self, parent: CtxId, type: NodeId, name: PoolId) raises BankError -> Optional[LocalId]:
        """Find the local with a binding site among the rows below `top()`.

        Args:
            parent: The frame it extends.
            type: Its type.
            name: Its name.

        Returns:
            The local, or none.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        var slot = self._enter()
        try:
            var probe = Probe.none()
            var id = self._store[].find_local(parent.index, type.index, name.index, self._counts[T_LOCAL], probe)
            if id == NONE:
                return None
            return LocalId(id)
        finally:
            self._leave(slot)

    def context(self, c: CtxId) raises BankError -> ContextRow:
        """Read a frame's row.

        Args:
            c: The frame.

        Returns:
            Its row.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(c)
            ref s = self._store[]
            var i = UInt64(c.index)
            return ContextRow(CtxId(s.ctx_parent.get(i)), TheoryId(s.ctx_theory.get(i)), s.ctx_entry_kind.get(i),
                              s.ctx_entry.get(i), s.ctx_depth.get(i), CtxId(s.ctx_jump.get(i)), DSetId(s.ctx_sorts.get(i)))
        finally:
            self._leave(slot)

    def ancestor_at(self, c: CtxId, depth: UInt32) raises BankError -> CtxId:
        """Find the frame at a depth on a frame's chain, in time logarithmic in the depth.

        Args:
            c: The frame.
            depth: A depth at most the frame's.

        Returns:
            The ancestor at that depth.

        Raises:
            BankError: `UNKNOWN_ID` for a frame outside the view, `ARITY` for a depth above the frame's.
        """
        var steps: UInt64 = 0
        return self.ancestor_at(c, depth, steps)

    def ancestor_at(self, c: CtxId, depth: UInt32, mut steps: UInt64) raises BankError -> CtxId:
        """Find the frame at a depth on a frame's chain, and count the walk's steps.

        Args:
            c: The frame.
            depth: A depth at most the frame's.
            steps: Increased by the links followed, jumps and parents, one each.

        Returns:
            The ancestor at that depth.

        Raises:
            BankError: `UNKNOWN_ID` for a frame outside the view, `ARITY` for a depth above the frame's.
        """
        var slot = self._enter()
        try:
            self._check(c)
            ref s = self._store[]
            var f = UInt64(c.index)
            if depth > s.ctx_depth.get(f):
                raise BankError(BankErrorKind.ARITY, "ancestor depth above the frame's")
            while s.ctx_depth.get(f) > depth:
                steps += 1
                var j = UInt64(s.ctx_jump.get(f))
                if s.ctx_depth.get(j) >= depth:
                    f = j
                else:
                    f = UInt64(s.ctx_parent.get(f))
            return CtxId(UInt32(f))
        finally:
            self._leave(slot)

    def lookup_context(self, parent: CtxId, theory: TheoryId) raises BankError -> Optional[CtxId]:
        """Find the frame without an entry with this parent and theory among the rows below `top()`.

        Args:
            parent: The parent frame.
            theory: The theory.

        Returns:
            The frame, or none.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        var slot = self._enter()
        try:
            var probe = Probe.none()
            var id = self._store[].find_context(parent.index, theory.index, self._counts[T_CONTEXT], probe)
            if id == NONE:
                return None
            return CtxId(id)
        finally:
            self._leave(slot)

    # ================================================================= HSET and DSET

    def hset_count(self, h: HSetId) raises BankError -> Int:
        """A hypothesis set's item count.

        Args:
            h: The set.

        Returns:
            The count.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(h)
            return Int(self._store[].hset_count.get(UInt64(h.index)))
        finally:
            self._leave(slot)

    def hset_item(self, h: HSetId, i: Int) raises BankError -> NodeId:
        """One item of a hypothesis set; items are strictly increasing.

        Args:
            h: The set.
            i: The position.

        Returns:
            The item.

        Raises:
            BankError: `UNKNOWN_ID` for a set outside the view, `ARITY` for a position out of range.
        """
        var slot = self._enter()
        try:
            self._check(h)
            ref s = self._store[]
            var r = UInt64(h.index)
            if i < 0 or i >= Int(s.hset_count.get(r)):
                raise BankError(BankErrorKind.ARITY, "set position out of range")
            return NodeId(s.hset_ops.get(s.hset_items.get(r) + UInt64(i)))
        finally:
            self._leave(slot)

    def lookup_hset(self, items: Span[NodeId, _], mut budget: Budget) raises BankError -> Optional[HSetId]:
        """Find the hypothesis set with these items among the rows below `top()`.

        Args:
            items: The items, strictly increasing.
            budget: Charged `LOOKUP_CHARGE`, whatever the lookup finds or compares (TD1.10).

        Returns:
            The set, or none.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            budget.charge(LOOKUP_CHARGE)
            var probe = Probe.none()
            var id = self._store[].find_hset(items, self._counts[T_HSET], probe)
            if id == NONE:
                return None
            return HSetId(id)
        finally:
            self._leave(slot)

    def dset_count(self, d: DSetId) raises BankError -> Int:
        """A dependency set's item count.

        Args:
            d: The set.

        Returns:
            The count.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(d)
            return Int(self._store[].dset_count.get(UInt64(d.index)))
        finally:
            self._leave(slot)

    def dset_item(self, d: DSetId, i: Int) raises BankError -> UInt64:
        """One item of a dependency set, `tag << 32 | id`; items are strictly increasing.

        Args:
            d: The set.
            i: The position.

        Returns:
            The item.

        Raises:
            BankError: `UNKNOWN_ID` for a set outside the view, `ARITY` for a position out of range.
        """
        var slot = self._enter()
        try:
            self._check(d)
            ref s = self._store[]
            var r = UInt64(d.index)
            if i < 0 or i >= Int(s.dset_count.get(r)):
                raise BankError(BankErrorKind.ARITY, "set position out of range")
            return s.dset_ops.get(s.dset_items.get(r) + UInt64(i))
        finally:
            self._leave(slot)

    def lookup_dset(self, items: Span[UInt64, _], mut budget: Budget) raises BankError -> Optional[DSetId]:
        """Find the dependency set with these items among the rows below `top()`.

        Args:
            items: The items, strictly increasing.
            budget: Charged `LOOKUP_CHARGE`, whatever the lookup finds or compares (TD1.10).

        Returns:
            The set, or none.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            budget.charge(LOOKUP_CHARGE)
            var probe = Probe.none()
            var id = self._store[].find_dset(items, self._counts[T_DSET], probe)
            if id == NONE:
                return None
            return DSetId(id)
        finally:
            self._leave(slot)

    # ================================================================= DECL (TD1.7, TD1.9)

    def decl(self, d: DeclId) raises BankError -> DeclRow:
        """Read a declaration's row and summary columns.

        Args:
            d: The declaration.

        Returns:
            Its row.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(d)
            ref s = self._store[]
            var i = UInt64(d.index)
            return DeclRow(s.decl_kind.get(i), SegId(s.decl_segment.get(i)), s.decl_position.get(i), TheoryId(s.decl_parent.get(i)),
                           PoolId(s.decl_name.get(i)), s.decl_ops.get(i), s.decl_ops_count.get(i), s.s_target.get(i),
                           s.s_targs.get(i), s.s_ntargs.get(i), s.s_params.get(i), s.s_flags.get(i), s.s_lit.get(i))
        finally:
            self._leave(slot)

    @always_inline
    def decl_kind(self, d: DeclId) raises BankError -> UInt8:
        """Read a declaration's `DeclKind` code in place.

        Args:
            d: The declaration.

        Returns:
            The code.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(d)
            return self._store[].decl_kind.get(UInt64(d.index))
        finally:
            self._leave(slot)

    @always_inline
    def decl_flags(self, d: DeclId) raises BankError -> UInt8:
        """Read a declaration's summary flags in place.

        Args:
            d: The declaration.

        Returns:
            The flags.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(d)
            return self._store[].s_flags.get(UInt64(d.index))
        finally:
            self._leave(slot)

    def decl_operand(self, d: DeclId, i: Int) raises BankError -> UInt32:
        """One operand of a declaration, in its form's grammar (`decl_layout`).

        Args:
            d: The declaration.
            i: The position.

        Returns:
            The operand.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view, `ARITY` for a position out of range.
        """
        var slot = self._enter()
        try:
            self._check(d)
            ref s = self._store[]
            var r = UInt64(d.index)
            if i < 0 or i >= Int(s.decl_ops_count.get(r)):
                raise BankError(BankErrorKind.ARITY, "operand position out of range")
            return s.decl_operands.get(s.decl_ops.get(r) + UInt64(i))
        finally:
            self._leave(slot)

    def instance_type_arg(self, d: DeclId, i: Int) raises BankError -> NodeId:
        """One instance type argument of an ACU operator, instance definition or instance, read in place.

        Args:
            d: The declaration.
            i: The argument's position, below the row's `ntargs`.

        Returns:
            The type (or, for an instance, the sort node).

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view, `ARITY` for a position out of range.
        """
        var slot = self._enter()
        try:
            self._check(d)
            ref s = self._store[]
            var r = UInt64(d.index)
            if i < 0 or i >= Int(s.s_ntargs.get(r)):
                raise BankError(BankErrorKind.ARITY, "type argument position out of range")
            return NodeId(s.decl_operands.get(s.decl_ops.get(r) + UInt64(s.s_targs.get(r)) + UInt64(i)))
        finally:
            self._leave(slot)

    def literal(self, d: DeclId) raises BankError -> LiteralRow:
        """The scalar fields of a literal kind's binding row.

        Args:
            d: A literal-kind declaration.

        Returns:
            Its row.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view, `PAYLOAD` when `d` is not a literal kind.
        """
        var slot = self._enter()
        try:
            var l = UInt64(self._lit(d))
            ref s = self._store[]
            return LiteralRow(NodeId(s.lit_carrier.get(l)), s.lit_domain.get(l), s.lit_impl.get(l), s.lit_base.get(l))
        finally:
            self._leave(slot)

    def literal_binding(self, d: DeclId, op: Int) raises BankError -> UInt32:
        """The node a literal kind binds to a `LiteralOp` code, read in place.

        Args:
            d: A literal-kind declaration.
            op: The `LiteralOp` code, 0 to 11.

        Returns:
            The bound node, or `NONE`.

        Raises:
            BankError: `UNKNOWN_ID`, `PAYLOAD` when `d` is not a literal kind, `ARITY` for a code out of range.
        """
        var slot = self._enter()
        try:
            var l = UInt64(self._lit(d))
            if op < 0 or op >= LITERAL_OPS:
                raise BankError(BankErrorKind.ARITY, "literal operation code out of range")
            return self._store[].lit_bind.get(l * UInt64(LITERAL_OPS) + UInt64(op))
        finally:
            self._leave(slot)

    def literal_law(self, d: DeclId, law: Int) raises BankError -> UInt32:
        """The law a literal kind cites for a `LiteralLaw` code, read in place.

        Args:
            d: A literal-kind declaration.
            law: The `LiteralLaw` code, 0 to 31.

        Returns:
            The law's declaration, or `NONE`.

        Raises:
            BankError: `UNKNOWN_ID`, `PAYLOAD` when `d` is not a literal kind, `ARITY` for a code out of range.
        """
        var slot = self._enter()
        try:
            var l = UInt64(self._lit(d))
            if law < 0 or law >= LITERAL_LAWS:
                raise BankError(BankErrorKind.ARITY, "literal law code out of range")
            return self._store[].lit_laws.get(l * UInt64(LITERAL_LAWS) + UInt64(law))
        finally:
            self._leave(slot)

    def _lit(self, d: DeclId) raises BankError -> UInt32:
        self._check(d)
        var l = self._store[].s_lit.get(UInt64(d.index))
        if l == NONE:
            raise BankError(BankErrorKind.PAYLOAD, "not a literal kind")
        return l

    def head_class(self, h: HeadId) raises BankError -> UInt8:
        """The class of every node a head heads, as registered (`register_head`'s `kind`).

        Args:
            h: The head.

        Returns:
            The kernel's class code.

        Raises:
            BankError: `UNKNOWN_ID` for a head outside the view.
        """
        var slot = self._enter()
        try:
            self._check(h)
            return self._store[].head_role.get(UInt64(h.index))
        finally:
            self._leave(slot)

    def core(self) -> CoreIds:
        """The core prefix's ids, as `DagWriter.set_core` recorded them, or all `NONE` before.

        Returns:
            The ids.
        """
        ref s = self._store[]
        if s.core_set.load[ordering=Ordering.ACQUIRE]() == 0:
            return CoreIds.none()
        return s.core

    def decl_type(self, d: DeclId) raises BankError -> UInt32:
        """A declaration's type summary: a constant's or definition's type, a literal kind's carrier; else `NONE`.

        An ACU operator's carrier pattern is its type arguments (`instance_type_arg`).

        Args:
            d: The declaration.

        Returns:
            The type node, or `NONE`.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(d)
            ref s = self._store[]
            var r = UInt64(d.index)
            var k = s.decl_kind.get(r)
            if k == DECL_CONSTANT or k == DECL_OVERLOADED_CONSTANT or k == DECL_DEFINITION:
                return s.decl_operands.get(s.decl_ops.get(r) + 1)
            if k == DECL_LITERAL_KIND:
                return s.lit_carrier.get(UInt64(s.s_lit.get(r)))
            return NONE
        finally:
            self._leave(slot)

    def decl_param(self, d: DeclId, i: Int) raises BankError -> NodeId:
        """One type parameter of a declaration: a node of its `params` list, read in place.

        Args:
            d: The declaration.
            i: The position, below `params` of its row.

        Returns:
            The type variable's node.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view; `ARITY` for a position out of range or a form with
                no parameter list (a type constructor has an arity only).
        """
        var slot = self._enter()
        try:
            self._check(d)
            ref s = self._store[]
            var r = UInt64(d.index)
            var k = s.decl_kind.get(r)
            var at: UInt64
            if k == DECL_CONSTANT or k == DECL_OVERLOADED_CONSTANT or k == DECL_AXIOM or k == DECL_PROVEN:
                at = 2
            elif k == DECL_DEFINITION:
                at = 4
            elif k == DECL_TYPE_DEFINITION:
                at = 3
            else:
                raise BankError(BankErrorKind.ARITY, "this form has no parameter list")
            var start = s.decl_ops.get(r) + at
            if i < 0 or UInt64(i) >= UInt64(s.decl_operands.get(start)):
                raise BankError(BankErrorKind.ARITY, "parameter position out of range")
            return NodeId(s.decl_operands.get(start + 1 + UInt64(i)))
        finally:
            self._leave(slot)

    def acu_unit(self, d: DeclId) raises BankError -> UInt32:
        """An ACU operator's unit pattern, read in place.

        Args:
            d: An ACU operator declaration.

        Returns:
            The unit's node, or `NONE`.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view, `PAYLOAD` when `d` is not an ACU operator.
        """
        var slot = self._enter()
        try:
            self._check(d)
            ref s = self._store[]
            var r = UInt64(d.index)
            if s.decl_kind.get(r) != DECL_ACU_OPERATOR:
                raise BankError(BankErrorKind.PAYLOAD, "not an ACU operator")
            var at = s.decl_ops.get(r) + 2 + UInt64(s.s_ntargs.get(r))
            if s.decl_operands.get(at) == 0:
                return NONE
            return s.decl_operands.get(at + 1)
        finally:
            self._leave(slot)

    def visible(self, theory: TheoryId, d: DeclId) raises BankError -> Bool:
        """Decide whether a declaration is in a theory: its segment's entry counts at least its position.

        Args:
            theory: The theory.
            d: The declaration.

        Returns:
            True when the theory's version vector covers the declaration.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(theory)
            self._check(d)
            ref s = self._store[]
            var seg = s.decl_segment.get(UInt64(d.index))
            var pos = s.decl_position.get(UInt64(d.index))
            var start = s.thy_vector.get(UInt64(theory.index))
            var lo = 0
            var hi = Int(s.thy_count.get(UInt64(theory.index)))
            while lo < hi:
                var mid = (lo + hi) // 2
                var g = s.thy_ops.get(start + UInt64(2 * mid))
                if g == seg:
                    return s.thy_ops.get(start + UInt64(2 * mid + 1)) >= pos
                if g < seg:
                    lo = mid + 1
                else:
                    hi = mid
            return False
        finally:
            self._leave(slot)

    def head_of(self, d: DeclId, part: UInt16 = 0) raises BankError -> Optional[HeadId]:
        """The head registered for a part of a declaration, among heads below `top()` (head by declaration, TD1.10).

        Args:
            d: The declaration.
            part: The part: 0 for a declaration with one head.

        Returns:
            Its head, or none.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        var slot = self._enter()
        try:
            var probe = Probe.none()
            var id = self._store[].find_head_of(d.index, part, self._counts[T_HEAD], probe)
            if id == NONE:
                return None
            return HeadId(id)
        finally:
            self._leave(slot)

    def lookup_decl(self, segment: SegId, name: PoolId, max_position: UInt32) raises BankError -> Optional[DeclId]:
        """The first declaration of a segment with a name, at a position at most `max_position`.

        Args:
            segment: The segment.
            name: The pooled name.
            max_position: The largest position to consider.

        Returns:
            The declaration with the smallest id, or none.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        var slot = self._enter()
        try:
            var probe = Probe.none()
            var id = self._store[].find_decl(segment.index, name.index, max_position, self._counts[T_DECL], probe)
            if id == NONE:
                return None
            return DeclId(id)
        finally:
            self._leave(slot)

    def decl_at(self, segment: SegId, position: UInt32) raises BankError -> Optional[DeclId]:
        """The declaration at a position of a segment: the generator of a `THEORY` entry.

        Args:
            segment: The segment.
            position: The position, from 1.

        Returns:
            The declaration, or none.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        var slot = self._enter()
        try:
            var probe = Probe.none()
            var id = self._store[].find_decl_at(segment.index, position, self._counts[T_DECL], probe)
            if id == NONE:
                return None
            return DeclId(id)
        finally:
            self._leave(slot)

    def instances_of(self, kappa: DeclId, mut out: List[DeclId]) raises BankError:
        """Append the view's `Instance` declarations of a type constructor, in commit order.

        Every instance whose operand 0 is `kappa` is appended, whatever
        theory it lies in: the caller decides which theory each belongs to.
        One index probe, through workspaces and spilled runs alike (TD1.10).

        Args:
            kappa: The type constructor's declaration.
            out: The list to extend.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        self._class_decls(DECL_INSTANCE, kappa, out)

    def relations_from(self, class_: DeclId, mut out: List[DeclId]) raises BankError:
        """Append the view's class relation declarations from a subclass, in commit order.

        Every relation whose operand 0 is `class_` is appended, whatever
        theory it lies in, as `instances_of` does.

        Args:
            class_: The subclass's declaration.
            out: The list to extend.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        self._class_decls(DECL_CLASS_RELATION, class_, out)

    def all_instances(self, mut out: List[DeclId]) raises BankError:
        """Append every `Instance` declaration of the view, in commit order (K2.8): one probe of the index by kind.

        Args:
            out: The list to extend.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        self._class_decls(DECL_INSTANCE, DeclId.none(), out)

    def all_instances(self, mut out: List[DeclId], mut budget: Budget) raises BankError:
        """Append the indexed instances with bounded work, in commit order.

        The finite index and insertion ordering terminate; every index visit,
        ordering comparison and output copy consumes the caller's allowance.

        Args:
            out: Receives the instances; exhaustion may leave a partial suffix.
            budget: The shared allowance, including visits through workspace prefixes.

        Raises:
            BankError: LIMIT on exhaustion or STORAGE for unreadable spilled data.
        """
        self._class_decls(DECL_INSTANCE, DeclId.none(), out, budget)

    def all_relations(self, mut out: List[DeclId]) raises BankError:
        """Append every class relation declaration of the view, in commit order.

        Args:
            out: The list to extend.

        Raises:
            BankError: `STORAGE` when a spilled block fails its digest.
        """
        self._class_decls(DECL_CLASS_RELATION, DeclId.none(), out)

    def all_relations(self, mut out: List[DeclId], mut budget: Budget) raises BankError:
        """Append indexed class relations in commit order.

        Args:
            out: The list to extend.
            budget: Work for index probes, ordering and output.

        Raises:
            BankError: `LIMIT` for exhaustion or `STORAGE` for an unreadable spilled block.
        """
        self._class_decls(DECL_CLASS_RELATION, DeclId.none(), out, budget)

    def _class_decls(self, kind: UInt8, key: DeclId, mut out: List[DeclId]) raises BankError:
        var budget = Budget(UInt64.MAX)
        self._class_decls(kind, key, out, budget)

    def _class_decls(self, kind: UInt8, key: DeclId, mut out: List[DeclId], mut budget: Budget) raises BankError:
        var slot = self._enter()
        try:
            var ids = List[UInt32]()
            self._store[].collect_class_decls(kind, key.index, self._counts[T_DECL], ids, budget)
            budget.charge(UInt64(len(ids)))
            for id in ids:
                out.append(DeclId(id))
        finally:
            self._leave(slot)

    def local_frame(self, l: LocalId) raises BankError -> Optional[CtxId]:
        """The frame that fixes a local: the row just after it in the sequence, when that row is in the view.

        Args:
            l: The local.

        Returns:
            The fix frame, or none when the row after the local is not in the view.

        Raises:
            BankError: `UNKNOWN_ID` for a local outside the view.
        """
        var slot = self._enter()
        try:
            self._check(l)
            ref s = self._store[]
            var next = s.local_seq.get(UInt64(l.index)) + 1
            if next >= self._bound or Int(s.log.get(next)) != T_CONTEXT:
                return None
            var f = s.count_at(T_CONTEXT, next)
            if s.ctx_entry_kind.get(UInt64(f)) != ENTRY_FIX or s.ctx_entry.get(UInt64(f)) != l.index:
                return None
            return CtxId(f)
        finally:
            self._leave(slot)

    def lookup_name(self, theory: TheoryId, name: PoolId) raises BankError -> Optional[DeclId]:
        """K1.3's lookup: the declaration named `name` in a theory, probing the segments of its version vector in order.

        Args:
            theory: The theory.
            name: The pooled name.

        Returns:
            The first declaration found, or none.

        Raises:
            BankError: `UNKNOWN_ID` for a theory outside the view.
        """
        var slot = self._enter()
        try:
            var entries = self.theory_count(theory)
            for i in range(entries):
                var e = self.theory_entry(theory, i)
                var found = self.lookup_decl(e[0], name, e[1])
                if found:
                    return found
            return None
        finally:
            self._leave(slot)

    # ================================================================= SEGMENT and THEORY

    def segment_base(self, g: SegId) raises BankError -> TheoryId:
        """The theory a segment extends.

        Args:
            g: The segment.

        Returns:
            Its base theory.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(g)
            return TheoryId(self._store[].seg_base.get(UInt64(g.index)))
        finally:
            self._leave(slot)

    def theory_count(self, t: TheoryId) raises BankError -> Int:
        """A theory's version-vector entry count.

        Args:
            t: The theory.

        Returns:
            The count.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(t)
            return Int(self._store[].thy_count.get(UInt64(t.index)))
        finally:
            self._leave(slot)

    def theory_kind(self, t: TheoryId) raises BankError -> UInt8:
        """How a theory row was first made: 0 an extension, 1 a merge, 2 a join (Definition LC-12).

        Args:
            t: The theory.

        Returns:
            The kind.

        Raises:
            BankError: `UNKNOWN_ID` for a theory outside the view.
        """
        var slot = self._enter()
        try:
            self._check(t)
            return self._store[].thy_kind.get(UInt64(t.index))
        finally:
            self._leave(slot)

    def theory_ambient(self, t: TheoryId) raises BankError -> UInt32:
        """For a join, the stated ambient theory that includes it; else `NONE`.

        Args:
            t: The theory.

        Returns:
            The ambient theory, or `NONE`.

        Raises:
            BankError: `UNKNOWN_ID` for a theory outside the view.
        """
        var slot = self._enter()
        try:
            self._check(t)
            return self._store[].thy_ambient.get(UInt64(t.index))
        finally:
            self._leave(slot)

    def theory_entry(self, t: TheoryId, i: Int) raises BankError -> Tuple[SegId, UInt32]:
        """One version-vector entry: a segment and its declaration count; entries are strictly increasing by segment.

        Args:
            t: The theory.
            i: The position.

        Returns:
            The segment and the count.

        Raises:
            BankError: `UNKNOWN_ID` for a theory outside the view, `ARITY` for a position out of range.
        """
        var slot = self._enter()
        try:
            self._check(t)
            ref s = self._store[]
            var r = UInt64(t.index)
            if i < 0 or i >= Int(s.thy_count.get(r)):
                raise BankError(BankErrorKind.ARITY, "theory entry out of range")
            var at = s.thy_vector.get(r) + UInt64(2 * i)
            return (SegId(s.thy_ops.get(at)), s.thy_ops.get(at + 1))
        finally:
            self._leave(slot)

    def lookup_theory(self, entries: Span[UInt32, _], mut budget: Budget) raises BankError -> Optional[TheoryId]:
        """Find the theory with these entries, as (segment, count) pairs flattened, among the rows below `top()`.

        Args:
            entries: Segment, count, segment, count, ….
            budget: Charged `LOOKUP_CHARGE`, whatever the lookup finds or compares (TD1.10).

        Returns:
            The theory, or none.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            budget.charge(LOOKUP_CHARGE)
            var probe = Probe.none()
            var id = self._store[].find_theory(entries, self._counts[T_THEORY], probe)
            if id == NONE:
                return None
            return TheoryId(id)
        finally:
            self._leave(slot)

    # ================================================================= PROOF

    def proof(self, p: ProofId) raises BankError -> ProofRow:
        """Read a proof node's row.

        Args:
            p: The proof node.

        Returns:
            Its row.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return ProofRow(s.prf_rule.get(i), UInt32(s.proof_count(i)), NodeId(s.prf_conclusion.get(i)),
                            HSetId(s.prf_hyps.get(i)), DSetId(s.prf_deps.get(i)), CtxId(s.prf_context.get(i)),
                            TheoryId(s.prf_signature.get(i)), TheoryId(s.prf_home.get(i)))
        finally:
            self._leave(slot)

    def proof_rule(self, p: ProofId) raises BankError -> UInt8:
        """Read a proof node's rule, one field: a spilled row costs one load, not the whole row's.

        Args:
            p: The proof node.

        Returns:
            The rule.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return s.prf_rule.get(i)
        finally:
            self._leave(slot)

    def proof_ops_count(self, p: ProofId) raises BankError -> UInt32:
        """Read a proof node's operand count, one field: a spilled row costs one load, not the whole row's.

        Args:
            p: The proof node.

        Returns:
            The operand count.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return UInt32(s.proof_count(i))
        finally:
            self._leave(slot)

    def proof_conclusion_of(self, p: ProofId) raises BankError -> NodeId:
        """Read a proof node's conclusion, one field: a spilled row costs one load, not the whole row's.

        Args:
            p: The proof node.

        Returns:
            The conclusion.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return NodeId(s.prf_conclusion.get(i))
        finally:
            self._leave(slot)

    def proof_hyps(self, p: ProofId) raises BankError -> HSetId:
        """Read a proof node's hypothesis set, one field: a spilled row costs one load, not the whole row's.

        Args:
            p: The proof node.

        Returns:
            The hypothesis set.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return HSetId(s.prf_hyps.get(i))
        finally:
            self._leave(slot)

    def proof_deps(self, p: ProofId) raises BankError -> DSetId:
        """Read a proof node's dependency set, one field: a spilled row costs one load, not the whole row's.

        Args:
            p: The proof node.

        Returns:
            The dependency set.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return DSetId(s.prf_deps.get(i))
        finally:
            self._leave(slot)

    def proof_context(self, p: ProofId) raises BankError -> CtxId:
        """Read a proof node's frame, one field: a spilled row costs one load, not the whole row's.

        Args:
            p: The proof node.

        Returns:
            The frame.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return CtxId(s.prf_context.get(i))
        finally:
            self._leave(slot)

    def proof_signature(self, p: ProofId) raises BankError -> TheoryId:
        """Read a proof node's signature theory, one field: a spilled row costs one load, not the whole row's.

        Args:
            p: The proof node.

        Returns:
            The signature theory.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return TheoryId(s.prf_signature.get(i))
        finally:
            self._leave(slot)

    def proof_home(self, p: ProofId) raises BankError -> TheoryId:
        """Read a proof node's home theory, one field: a spilled row costs one load, not the whole row's.

        Args:
            p: The proof node.

        Returns:
            The home theory.

        Raises:
            BankError: `UNKNOWN_ID` for an id outside the view.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var i = UInt64(p.index)
            return TheoryId(s.prf_home.get(i))
        finally:
            self._leave(slot)

    def proof_operand(self, p: ProofId, i: Int) raises BankError -> UInt32:
        """One operand of a proof node, in its kind's layout.

        Args:
            p: The proof node.
            i: The position.

        Returns:
            The operand.

        Raises:
            BankError: `UNKNOWN_ID` for a node outside the view, `ARITY` for a position out of range.
        """
        var slot = self._enter()
        try:
            self._check(p)
            ref s = self._store[]
            var r = UInt64(p.index)
            if i < 0 or i >= s.proof_count(r):
                raise BankError(BankErrorKind.ARITY, "operand position out of range")
            return s.proof_op(r, i)
        finally:
            self._leave(slot)

    # ================================================================= FACT and ANSWER

    def fact(self, key: FactKey, mut out: FactRow) raises BankError -> Bool:
        """Read the published fact with this key; a check is charged as if no fact existed (Definition LC-18).

        Args:
            key: The (term, signature) pair.
            out: Receives the fact when there is one.

        Returns:
            True when a fact with this key is visible in the view.

        Raises:
            BankError: Never; the signature keeps room for spilled annotations.
        """
        var slot = self._enter()
        try:
            ref s = self._store[]
            var probe = Probe.none()
            var id = s.find_fact(key.term.index, key.signature.index, UInt32(self._facts), probe)
            if id == NONE:
                return False
            var i = UInt64(id)
            out = FactRow(s.fact_term.get(i), s.fact_signature.get(i), s.fact_type.get(i), s.fact_home.get(i),
                          s.fact_scope.get(i), s.fact_locals.get(i), s.fact_sorted_tvars.get(i), s.fact_flags.get(i),
                          s.fact_weight.get(i))
            return True
        finally:
            self._leave(slot)

    def answer(self, key: AnswerKey, mut out: AnswerRow) raises BankError -> Bool:
        """Read the published snapshot answer with this key.

        Args:
            key: (kind, a, b, c).
            out: Receives the answer when there is one.

        Returns:
            True when an answer with this key is visible in the view.

        Raises:
            BankError: Never; the signature keeps room for spilled annotations.
        """
        var slot = self._enter()
        try:
            ref s = self._store[]
            var probe = Probe.none()
            var id = s.find_answer(key.kind, key.a, key.b, key.c, UInt32(self._answers), probe)
            if id == NONE:
                return False
            var i = UInt64(id)
            out = AnswerRow(s.ans_kind.get(i), s.ans_a.get(i), s.ans_b.get(i), s.ans_c.get(i), s.ans_value.get(i),
                            s.ans_flags.get(i), s.ans_weight.get(i))
            return True
        finally:
            self._leave(slot)
