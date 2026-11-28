"""`DagCheckView`: the checker's `CheckView` over `termbank.dag`'s `DagView`.

A thin adapter: each field read is one `DagView` read, and every
`BankError` becomes the `CheckFail` of KC1.9's table (`STORAGE`, `LIMIT`
and `CAPACITY` keep their kinds; any other is `INTERNAL`). Lookups pass
the caller's buffers to `DagView` as spans, without copying, and a hit at
or above the checked row's bound is a miss.

Every read maps to one `DagView` read or answer: heads carry the class
the kernel registered them with, the signature questions are the
`ACU_OPERATORS`, `BINDING`, `CARRIER` and `ENTAILS` answers, and published
facts carry their weight (Definition LC-18).
"""
from std.collections import Dict
from std.memory import ArcPointer

from termbank import BankError, BankErrorKind, Budget
from termbank.dag import (
    ANSWER_ACU_OPERATORS, ANSWER_BINDING, ANSWER_CARRIER, ANSWER_ENTAILS, ANSWER_MEMBER, ANSWER_SIGNATURE,
    ANSWER_WITNESS, AnswerKey, AnswerRow, CoreIds, DagView, CtxId, DSetId, DeclId, FactKey, FactRow, HSetId, HeadId, LocalId,
    NodeId, PoolId, ProofId, SegId, T_DECL, T_LOCAL, TheoryId, DECL_INSTANCE as _DECL_INSTANCE, DECL_CLASS_RELATION as _DECL_CLASS_RELATION,
)

from ..checker_base import (
    CheckFail, Fact, NONE, RefusalKind, fail, DETAIL_ANSWER, DETAIL_BROKEN, DETAIL_BUDGET, DETAIL_DECL_FORM, DETAIL_SCRATCH,
    K_BOUND, K_LOCAL, K_LAMBDA, K_LET, K_APPLY, K_TVAR, K_CONSTANT, K_TYPE_CONSTRUCTOR, K_LITERAL, K_CLASS, K_FOREIGN,
    DECL_TYPE_CONSTRUCTOR, DECL_CONSTANT, DECL_DEFINITION, DECL_ACU_OPERATOR, DECL_LITERAL_KIND, DECL_OVERLOADED_CONSTANT,
    DECL_CLASS, ENTRY_FIX, SortAnswer,
)
from ..checker_base import FactKey as FactKey_
from ..checker_view import CheckView
from ..checker_base import Chunk
from ..checker_chunk import ChunkVerdict, check_chunk
from ..checker_scratch import Scratch


struct PendingSignatures(Copyable, Movable):
    """The signature answers a theory pass has decided and not yet published (KC1.11 item 2; TD1.6).

    Later rows of the same pass read them through the pass's view: the
    `SIGNATURE` of each theory row it decided, and for each signature
    theory it decided the complete `ACU_OPERATORS`, `BINDING` and
    `CARRIER` answers, so that a key it lacks there is "none".
    """

    var signature: Dict[Int, UInt32]
    """Theory → its signature theory."""
    var decided: Dict[Int, Bool]
    """The signature theories whose answers are complete here."""
    var acu: Dict[Int, UInt32]
    """`sig << 32 | constant` → the `DSET` of its ACU declarations."""
    var binding: Dict[Int, UInt32]
    """`sig << 32 | instance` → `kind << 4 | op`."""
    var carrier: Dict[Int, UInt32]
    """`sig << 32 | type` → the literal kind."""

    def __init__(out self):
        """No answers."""
        self.signature = Dict[Int, UInt32]()
        self.decided = Dict[Int, Bool]()
        self.acu = Dict[Int, UInt32]()
        self.binding = Dict[Int, UInt32]()
        self.carrier = Dict[Int, UInt32]()

    def snapshot(self) -> PendingSignatures:
        """A copy, for a producer's mark.

        Returns:
            The copy.
        """
        var out = PendingSignatures()
        out.signature = self.signature.copy()
        out.decided = self.decided.copy()
        out.acu = self.acu.copy()
        out.binding = self.binding.copy()
        out.carrier = self.carrier.copy()
        return out^


def _key(a: UInt32, b: UInt32) -> Int:
    return Int((UInt64(a) << 32) | UInt64(b))


def _empty_answer() -> AnswerRow:
    return AnswerRow(0, NONE, NONE, NONE, NONE, 0, 0)


def _fail(e: BankError) -> CheckFail:
    if e.kind == BankErrorKind.STORAGE:
        return fail(RefusalKind.STORAGE, DETAIL_BROKEN)
    if e.kind == BankErrorKind.LIMIT:
        return fail(RefusalKind.LIMIT, DETAIL_BUDGET)
    if e.kind == BankErrorKind.CAPACITY:
        return fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
    return fail(RefusalKind.INTERNAL, DETAIL_BROKEN)


struct DagCheckView(CheckView, Copyable):
    """A `DagView` read as a `CheckView`."""

    var view: DagView
    """The snapshot."""
    var ids: CoreIds
    """The core prefix's ids, as the bank recorded them."""
    var plain: UInt32
    """For a producer: the signature theory of every theory, one with no ACU declaration and no literal kind;
    `NONE` for the checker."""
    var pending: ArcPointer[PendingSignatures]
    """The theory pass's decided, unpublished signature answers (empty elsewhere); shared by copies."""
    var strict: Bool
    """For the theory pass: `signature_of` answers `NONE` for a theory with neither a pending nor a published
    answer, never `plain` (fail closed); producers keep the plain fallback."""
    var opened: List[UInt32]
    """A producer's opened binders (Rule L1): the types of the locals `opened_base + i`, which no row holds. They let
    the construction engine compute `K(o)` in its scratch without writing a local. Empty for the checker and the
    theory pass, whose locals are all rows."""
    var opened_depth: List[UInt32]
    """Each opened binder's depth, increasing along one opening."""
    var opened_base: UInt32
    """The first opened binder's id: the bank's local count when the view was made."""
    var opened_name: UInt32
    """The name every opened binder carries, a `POOL` row."""
    var opened_frame: UInt32
    """The frame every opened binder answers as its own: one frame, so they lie on one chain."""

    def __init__(out self, view: DagView):
        """Adapt a view.

        Args:
            view: The snapshot.
        """
        self.view = view.copy()
        self.ids = view.core()
        self.plain = NONE
        self.pending = ArcPointer(PendingSignatures())
        self.strict = False
        self.opened = List[UInt32]()
        self.opened_depth = List[UInt32]()
        self.opened_base = view.count[T_LOCAL]()
        self.opened_name = NONE
        self.opened_frame = NONE

    @staticmethod
    def producing(view: DagView, plain: UInt32) -> Self:
        """Adapt a view for a producer, which runs ahead of the theory pass and so cannot wait for its answers.

        Every theory is taken as published, with the signature theory
        `plain`, which has no ACU declaration and no literal kind: so no
        constant has an ACU operator and no instance or type a literal
        binding. The producer may only use it for theories of which this
        holds; the checker verifies its rows against the theory pass's
        answers all the same.

        Args:
            view: The snapshot.
            plain: The signature theory.

        Returns:
            The view.
        """
        var out = Self(view)
        out.plain = plain
        return out^

    def open_local(mut self, type: UInt32, depth: UInt32, name: UInt32, frame: UInt32) -> UInt32:
        """A producer's opened binder: a local of `type` that no row holds, answered by this view alone (Rule L1).

        Its id lies above every row's, and each call gives a new one, so a
        scratch atom of it is never a bank node's and never another opened
        binder's.

        Args:
            type: Its type.
            depth: Its depth.
            name: Its name, a `POOL` row.
            frame: The frame it answers as its own.

        Returns:
            The local's id.
        """
        self.opened.append(type)
        self.opened_depth.append(depth)
        self.opened_name = name
        self.opened_frame = frame
        return self.opened_base + UInt32(len(self.opened) - 1)

    @always_inline
    def _opened(self, l: UInt32) -> Int:
        # The opened binder a local id names, or -1 for a row.
        if len(self.opened) == 0 or l < self.opened_base:
            return -1
        var i = Int(l - self.opened_base)
        return i if i < len(self.opened) else -1

    def _answer(self, kind: UInt8, a: UInt32, b: UInt32, c: UInt32, mut out: AnswerRow) raises CheckFail -> Bool:
        try:
            return self.view.answer(AnswerKey(kind, a, b, c), out)
        except e:
            raise _fail(e)

    def top(self) -> UInt64:
        """See `CheckView`.

        Returns:
            The answer.
        """
        return self.view.top()

    def theory_mark(self) -> UInt64:
        """See `CheckView`.

        Returns:
            The answer.
        """
        return self.view.theory_mark()

    def locate(self, seq: UInt64) raises CheckFail -> UInt64:
        """See `CheckView`.

        Args:
            seq: A sequence number.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            var r = self.view.locate(seq)
            return (UInt64(r.table) << 32) | UInt64(r.index)
        except e:
            raise _fail(e)

    def count(self, table: Int, seq: UInt64) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            table: A table.
            seq: A sequence number.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.counts_at(seq)[table]
        except e:
            raise _fail(e)

    def core(self) -> CoreIds:
        """See `CheckView`.

        Returns:
            The answer.
        """
        return self.ids

    def head_key(self, h: UInt32) raises CheckFail -> UInt64:
        """See `CheckView`.

        Args:
            h: A head.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.head(HeadId(h)).key
        except e:
            raise _fail(e)

    def head_name(self, h: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            h: A head.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.head(HeadId(h)).name.index
        except e:
            raise _fail(e)

    def head_payload(self, h: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`.

        Args:
            h: A head.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.head(HeadId(h)).payload_kind
        except e:
            raise _fail(e)

    def head_binder(self, h: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`.

        Args:
            h: A head.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.head(HeadId(h)).binder
        except e:
            raise _fail(e)

    def head_flags(self, h: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`.

        Args:
            h: A head.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.head(HeadId(h)).flags
        except e:
            raise _fail(e)

    def head_class(self, h: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`: the class registered with the head (`register_head`'s `kind`).

        Args:
            h: A head.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.head_class(HeadId(h))
        except e:
            raise _fail(e)

    def head_decl(self, h: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            h: A head.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.head(HeadId(h)).decl
        except e:
            raise _fail(e)

    def decl_head(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            var h = self.view.head_of(DeclId(d))
            return h.value().index if h else NONE
        except e:
            raise _fail(e)

    def pool_length(self, p: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A pooled string.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return UInt32(self.view.pool_length(PoolId(p)))
        except e:
            raise _fail(e)

    def pool_fnv(self, p: UInt32) raises CheckFail -> UInt64:
        """See `CheckView`.

        Args:
            p: A pooled string.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.pool_fnv(PoolId(p))
        except e:
            raise _fail(e)

    def pool_read(self, p: UInt32, mut out: List[UInt8]) raises CheckFail:
        """See `CheckView`.

        Args:
            p: A pooled string.
            out: The buffer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            self.view.append_bytes(PoolId(p), out)
        except e:
            raise _fail(e)

    def lookup_bytes(self, bytes: List[UInt8], below: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            bytes: The bytes.
            below: The bound.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            var budget = Budget(UInt64.MAX)
            var found = self.view.lookup_bytes(Span(bytes), budget)
            if found and found.value().index < below:
                return found.value().index
            return NONE
        except e:
            raise _fail(e)

    def node_head(self, n: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            n: A node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.node_head(NodeId(n)).index
        except e:
            raise _fail(e)

    def node_payload(self, n: UInt32) raises CheckFail -> UInt64:
        """See `CheckView`.

        Args:
            n: A node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.node_payload(NodeId(n))
        except e:
            raise _fail(e)

    def node_arity(self, n: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            n: A node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return UInt32(self.view.node_arity(NodeId(n)))
        except e:
            raise _fail(e)

    def node_child(self, n: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            n: A node.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.child(NodeId(n), Int(i)).index
        except e:
            raise _fail(e)

    def node_shash(self, n: UInt32) raises CheckFail -> UInt64:
        """See `CheckView`.

        Args:
            n: A node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.node_shash(NodeId(n))
        except e:
            raise _fail(e)

    def node_loose(self, n: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            n: A node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.node_loose(NodeId(n))
        except e:
            raise _fail(e)

    def node_flags(self, n: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`.

        Args:
            n: A node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.node_flags(NodeId(n))
        except e:
            raise _fail(e)

    def lookup_node(self, head: UInt32, payload: UInt64, children: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`; the children are passed in place, as `NodeId`s of the same layout.

        Args:
            head: The head.
            payload: The payload.
            children: The children.
            below: The bound.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            var budget = Budget(UInt64.MAX)
            var span = Span(unsafe_ptr=children.unsafe_ptr().unsafe_bitcast[NodeId](), length=len(children))
            var found = self.view.lookup_node(HeadId(head), payload, span, budget)
            if found and found.value().index < below:
                return found.value().index
            return NONE
        except e:
            raise _fail(e)

    def local_depth(self, l: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            l: A local.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        var o = self._opened(l)
        if o >= 0:
            return self.opened_depth[o]
        try:
            return self.view.local_depth(LocalId(l))
        except e:
            raise _fail(e)

    def local_name(self, l: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            l: A local.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        if self._opened(l) >= 0:
            return self.opened_name
        try:
            return self.view.local(LocalId(l)).name.index
        except e:
            raise _fail(e)

    def local_type(self, l: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            l: A local.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        var o = self._opened(l)
        if o >= 0:
            return self.opened[o]
        try:
            return self.view.local(LocalId(l)).type.index
        except e:
            raise _fail(e)

    def local_frame(self, l: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            l: A local.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        if self._opened(l) >= 0:
            return self.opened_frame
        try:
            var f = self.view.local_frame(LocalId(l))
            return f.value().index if f else NONE
        except e:
            raise _fail(e)

    def ctx_parent(self, c: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            c: A frame.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.context(CtxId(c)).parent.index
        except e:
            raise _fail(e)

    def ctx_theory(self, c: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            c: A frame.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.context(CtxId(c)).theory.index
        except e:
            raise _fail(e)

    def ctx_entry_kind(self, c: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`.

        Args:
            c: A frame.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.context(CtxId(c)).entry_kind
        except e:
            raise _fail(e)

    def ctx_entry(self, c: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            c: A frame.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.context(CtxId(c)).entry
        except e:
            raise _fail(e)

    def ctx_depth(self, c: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            c: A frame.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.context(CtxId(c)).depth
        except e:
            raise _fail(e)

    def ctx_jump(self, c: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            c: A frame.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.context(CtxId(c)).jump.index
        except e:
            raise _fail(e)

    def ctx_sorts(self, c: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            c: A frame.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.context(CtxId(c)).sorts.index
        except e:
            raise _fail(e)

    def ctx_ancestor(self, c: UInt32, depth: UInt32, mut steps: UInt64) raises CheckFail -> UInt32:
        """See `CheckView`: termbank's walk, under one reader epoch.

        Args:
            c: A frame.
            depth: A depth at most the frame's.
            steps: Increased by the links followed.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.ancestor_at(CtxId(c), depth, steps).index
        except e:
            raise _fail(e)

    def hset_count(self, h: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            h: A set.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return UInt32(self.view.hset_count(HSetId(h)))
        except e:
            raise _fail(e)

    def hset_item(self, h: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            h: A set.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.hset_item(HSetId(h), Int(i)).index
        except e:
            raise _fail(e)

    def lookup_hset(self, items: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            items: The items.
            below: The bound.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            var budget = Budget(UInt64.MAX)
            var span = Span(unsafe_ptr=items.unsafe_ptr().unsafe_bitcast[NodeId](), length=len(items))
            var found = self.view.lookup_hset(span, budget)
            if found and found.value().index < below:
                return found.value().index
            return NONE
        except e:
            raise _fail(e)

    def dset_count(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A set.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return UInt32(self.view.dset_count(DSetId(d)))
        except e:
            raise _fail(e)

    def dset_item(self, d: UInt32, i: UInt32) raises CheckFail -> UInt64:
        """See `CheckView`.

        Args:
            d: A set.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.dset_item(DSetId(d), Int(i))
        except e:
            raise _fail(e)

    def lookup_dset(self, items: List[UInt64], below: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            items: The items.
            below: The bound.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            var budget = Budget(UInt64.MAX)
            var found = self.view.lookup_dset(Span(items), budget)
            if found and found.value().index < below:
                return found.value().index
            return NONE
        except e:
            raise _fail(e)

    def theory_count(self, t: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            t: A theory.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return UInt32(self.view.theory_count(TheoryId(t)))
        except e:
            raise _fail(e)

    def theory_entry(self, t: UInt32, i: UInt32) raises CheckFail -> UInt64:
        """See `CheckView`.

        Args:
            t: A theory.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            var e = self.view.theory_entry(TheoryId(t), Int(i))
            return (UInt64(e[0].index) << 32) | UInt64(e[1])
        except e:
            raise _fail(e)

    def lookup_theory(self, entries: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            entries: The entries.
            below: The bound.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            var budget = Budget(UInt64.MAX)
            var found = self.view.lookup_theory(Span(entries), budget)
            if found and found.value().index < below:
                return found.value().index
            return NONE
        except e:
            raise _fail(e)

    def theory_published(self, t: UInt32) -> Bool:
        """See `CheckView`.

        Args:
            t: A theory.

        Returns:
            The answer.
        """
        if self.plain != NONE:
            return True
        return self.view.theory_published(TheoryId(t))

    def signature_of(self, t: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`: the `SIGNATURE` answer.

        Args:
            t: A theory.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        var mine = self.pending[].signature.get(Int(t))
        if mine:
            return mine.value()
        var out = _empty_answer()
        if self._answer(ANSWER_SIGNATURE, t, NONE, NONE, out):
            return out.value
        return self.plain if self.plain != NONE and not self.strict else NONE

    def head_part(self, h: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            h: A head.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return UInt32(self.view.head(HeadId(h)).part)
        except e:
            raise _fail(e)

    def part_head(self, d: UInt32, part: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.
            part: The part.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        if part > UInt32(UInt16.MAX):
            return NONE
        try:
            var h = self.view.head_of(DeclId(d), UInt16(part))
            return h.value().index if h else NONE
        except e:
            raise _fail(e)

    def decl_at(self, seg: UInt32, pos: UInt32) raises CheckFail -> UInt32:
        """Read the declaration at a position of a segment.

        Args:
            seg: The segment.
            pos: The position in it.

        Returns:
            The declaration.

        Raises:
            CheckFail: `MISMATCH` (`DETAIL_DECL_FORM`) when the segment has no declaration there, or a storage
                refusal.
        """
        var found: Optional[DeclId]
        try:
            found = self.view.decl_at(SegId(seg), pos)
        except e:
            raise _fail(e)
        if not found:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        return found.value().index

    def decl_operand_count(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl(DeclId(d)).ops_count
        except e:
            raise _fail(e)

    def decl_operand(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl_operand(DeclId(d), Int(i))
        except e:
            raise _fail(e)

    def decl_kind(self, d: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl_kind(DeclId(d))
        except e:
            raise _fail(e)

    def decl_segment(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl(DeclId(d)).segment.index
        except e:
            raise _fail(e)

    def decl_position(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl(DeclId(d)).position
        except e:
            raise _fail(e)

    def decl_parent(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl(DeclId(d)).parent.index
        except e:
            raise _fail(e)

    def decl_type(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl_type(DeclId(d))
        except e:
            raise _fail(e)

    def decl_params(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl(DeclId(d)).params
        except e:
            raise _fail(e)

    def decl_param(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl_param(DeclId(d), Int(i)).index
        except e:
            raise _fail(e)

    def acu_targs(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.decl(DeclId(d)).ntargs
        except e:
            raise _fail(e)

    def acu_targ(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.instance_type_arg(DeclId(d), Int(i)).index
        except e:
            raise _fail(e)

    def acu_unit(self, d: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.acu_unit(DeclId(d))
        except e:
            raise _fail(e)

    def lit_impl(self, kind: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`.

        Args:
            kind: A literal kind.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.literal(DeclId(kind)).implementation
        except e:
            raise _fail(e)

    def lit_base(self, kind: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            kind: A literal kind.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.literal(DeclId(kind)).base
        except e:
            raise _fail(e)

    def lit_bind(self, kind: UInt32, op: Int) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            kind: A literal kind.
            op: An operation.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.literal_binding(DeclId(kind), op)
        except e:
            raise _fail(e)

    def _sig_answer(self, kind: UInt8, sig: UInt32, b: UInt32) raises CheckFail -> UInt32:
        # A signature answer (TD1.6, "Signature answers"): the pass's own decided answers first, where a missing key
        # is "none"; then a published one, where a missing key is "none" only once the signature theory is
        # published, and `UNREADY` before (fail closed). The producer's plain signature has none.
        if self.plain != NONE and sig == self.plain:
            return NONE
        ref p = self.pending[]
        if Int(sig) in p.decided:
            var found: Optional[UInt32]
            if kind == ANSWER_ACU_OPERATORS:
                found = p.acu.get(_key(sig, b))
            elif kind == ANSWER_BINDING:
                found = p.binding.get(_key(sig, b))
            else:
                found = p.carrier.get(_key(sig, b))
            return found.value() if found else NONE
        var out = _empty_answer()
        if not self._answer(kind, sig, b, NONE, out):
            if not self.view.theory_published(TheoryId(sig)):
                raise fail(RefusalKind.UNREADY, DETAIL_ANSWER)
            return NONE
        return out.value

    def _acu_set(self, sig: UInt32, constant: UInt32) raises CheckFail -> UInt32:
        # The `ACU_OPERATORS` answer: a `DSET` of declaration items.
        return self._sig_answer(ANSWER_ACU_OPERATORS, sig, constant)

    def sig_acu_count(self, sig: UInt32, constant: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`: the `ACU_OPERATORS` answer's size.

        Args:
            sig: A signature theory.
            constant: A constant.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        var d = self._acu_set(sig, constant)
        return 0 if d == NONE else self.dset_count(d)



    def sig_acu(self, sig: UInt32, constant: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`: an item of the `ACU_OPERATORS` answer.

        Args:
            sig: A signature theory.
            constant: A constant.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        return UInt32(self.dset_item(self._acu_set(sig, constant), i) & 0xFFFF_FFFF)

    def sig_binding(self, sig: UInt32, instance: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`: the `BINDING` answer.

        Args:
            sig: A signature theory.
            instance: An instance node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        return self._sig_answer(ANSWER_BINDING, sig, instance)

    def sig_carrier(self, sig: UInt32, type: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`: the `CARRIER` answer.

        Args:
            sig: A signature theory.
            type: A type node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        return self._sig_answer(ANSWER_CARRIER, sig, type)

    def visible(self, theory: UInt32, d: UInt32) raises CheckFail -> Bool:
        """See `CheckView`.

        Args:
            theory: A theory.
            d: A declaration.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.visible(TheoryId(theory), DeclId(d))
        except e:
            raise _fail(e)

    def _sort_answer(self, kind: UInt8, a: UInt32, b: UInt32, c: UInt32) raises CheckFail -> Optional[SortAnswer]:
        var out = _empty_answer()
        if not self._answer(kind, a, b, c, out):
            return None
        return SortAnswer(out.flags & 1 != 0, out.value, out.weight)

    def member(self, theory: UInt32, type: UInt32, sort: UInt32) raises CheckFail -> Optional[SortAnswer]:
        """See `CheckView`: the `MEMBER` answer.

        Args:
            theory: A theory.
            type: A type.
            sort: A sort node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        return self._sort_answer(ANSWER_MEMBER, theory, type, sort)

    def witness(self, theory: UInt32, sort: UInt32) raises CheckFail -> Optional[SortAnswer]:
        """See `CheckView`: the `WITNESS` answer.

        Args:
            theory: A theory.
            sort: A sort node.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        return self._sort_answer(ANSWER_WITNESS, theory, sort, NONE)

    def entails(self, theory: UInt32, sort: UInt32, other: UInt32) raises CheckFail -> Optional[SortAnswer]:
        """See `CheckView`: the `ENTAILS` answer.

        Args:
            theory: A theory.
            sort: A sort node.
            other: Another.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        return self._sort_answer(ANSWER_ENTAILS, theory, sort, other)

    def sort_declarations(self, kind: UInt8, key: UInt32, mut out: List[UInt32]) raises CheckFail:
        """See `CheckView`: one probe of termbank's class summary (`instances_of`, `relations_from`, `all_*`).

        Args:
            kind: `DECL_INSTANCE` or `DECL_CLASS_RELATION`.
            key: The type constructor or subclass, or `NONE`.
            out: Receives the declarations.

        Raises:
            CheckFail: As `CheckView`.
        """
        var found = List[DeclId]()
        try:
            if kind == _DECL_INSTANCE:
                if key == NONE:
                    self.view.all_instances(found)
                else:
                    self.view.instances_of(DeclId(key), found)
            elif kind == _DECL_CLASS_RELATION:
                if key == NONE:
                    self.view.all_relations(found)
                else:
                    self.view.relations_from(DeclId(key), found)
        except e:
            raise _fail(e)
        for d in found:
            out.append(d.index)

    def proof_rule(self, p: UInt32) raises CheckFail -> UInt8:
        """See `CheckView`.

        Args:
            p: A proof row.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_rule(ProofId(p))
        except e:
            raise _fail(e)

    def proof_ops(self, p: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A proof row.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_ops_count(ProofId(p))
        except e:
            raise _fail(e)

    def proof_op(self, p: UInt32, i: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A proof row.
            i: A position.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_operand(ProofId(p), Int(i))
        except e:
            raise _fail(e)

    def proof_conclusion(self, p: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A proof row.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_conclusion_of(ProofId(p)).index
        except e:
            raise _fail(e)

    def proof_hyps(self, p: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A proof row.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_hyps(ProofId(p)).index
        except e:
            raise _fail(e)

    def proof_deps(self, p: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A proof row.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_deps(ProofId(p)).index
        except e:
            raise _fail(e)

    def proof_context(self, p: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A proof row.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_context(ProofId(p)).index
        except e:
            raise _fail(e)

    def proof_signature(self, p: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A proof row.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_signature(ProofId(p)).index
        except e:
            raise _fail(e)

    def proof_home(self, p: UInt32) raises CheckFail -> UInt32:
        """See `CheckView`.

        Args:
            p: A proof row.

        Returns:
            The answer.

        Raises:
            CheckFail: As `CheckView`.
        """
        try:
            return self.view.proof_home(ProofId(p)).index
        except e:
            raise _fail(e)

    def fact(self, node: UInt32, sig: UInt32) raises CheckFail -> Optional[Fact]:
        """See `CheckView`: a published fact, with its weight.

        Args:
            node: A node.
            sig: A signature theory.

        Returns:
            The fact, or None.

        Raises:
            CheckFail: As `CheckView`.
        """
        var out = FactRow(NONE, NONE, NONE, NONE, NONE, NONE, NONE, 0, 0)
        try:
            if not self.view.fact(FactKey(NodeId(node), TheoryId(sig)), out):
                return None
        except e:
            raise _fail(e)
        return Fact(FactKey_(node, sig), 0, out.type, out.home, out.scope, out.sorted_tvars, out.locals, out.flags, out.weight)


def check_dag_chunk(view: DagCheckView, chunk: Chunk, budget: Budget, mut s: Scratch) -> ChunkVerdict:
    """Check a chunk of a `termbank.dag` bank under one reader guard (KC1.9, TD1.10). Never raises.

    The guard is entered once and held until the check returns, so every
    read of the chunk takes the view's fast path instead of entering an
    epoch per call.

    Args:
        view: The view.
        chunk: The rows.
        budget: The chunk's allowance.
        s: A scratch, as `check_chunk` takes it.

    Returns:
        `check_chunk`'s verdict.
    """
    # One epoch for the chunk, owned by the guarded view: it ends when the last copy of that view is dropped.
    var verdict = check_chunk(DagCheckView(view.view.guarded()), chunk, budget, s)
    return verdict^
