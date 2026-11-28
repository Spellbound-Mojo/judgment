"""The bank's one writer: validated, deduplicated appends in commit order.

Every method validates its row and checks capacity before it writes
anything, so a failing call leaves no partial row (G4). References must be
below the referenced table's count (TD1.2), which is exactly the
smaller-sequence condition. Value rows are deduplicated by an index probe
and an exact comparison. Nothing is visible to a view until `publish`.
"""
from std.collections import Array as InlineArray
from std.atomic import Ordering
from std.memory import ArcPointer, Pointer
from fp.effects import ThreadTransferable
from ..budget import Budget
from ..errors import BankError, BankErrorKind
from ..hash import combine, fnv1a64
from ..metadata import _NodeMetadata
from .ids import (
    CtxId, DSetId, DeclId, HSetId, HeadId, LocalId, NONE, NodeId, PoolId, ProofId, SegId, Seq, T_CONTEXT, T_DECL,
    T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF, T_SEGMENT, T_THEORY, TheoryId,
)
from .ids import finish_key
from .kinds import (
    DECL_ACU_OPERATOR, DECL_CLASS, DECL_CLASS_RELATION, DECL_DEFINITION, DECL_INSTANCE, DECL_INSTANCE_DEFINITION,
    DECL_LITERAL_KIND, DECL_OVERLOADED_CONSTANT, DECL_SPECIFICATION, DECL_TYPE_CONSTRUCTOR, ENTRY_ASSUME, ENTRY_FIX,
    ENTRY_NONE, LITERAL_LAWS, LITERAL_OPS, PAYLOAD_IMMEDIATE, PAYLOAD_NONE, PAYLOAD_POOLED, decl_layout,
    layout_letter_table, proof_layout,
)
from .index import Probe
from .store import FORM_RUN, CoreIds, _DagStore
from .view import DagView

comptime _BVAR_LIMIT: UInt64 = 0xFFFFFFFF


@always_inline
def _unknown(what: StaticString, id: UInt32) -> BankError:
    return BankError(BankErrorKind.UNKNOWN_ID, String(what, " ", id, " is not committed"))


comptime INTERN_CHARGE: UInt64 = 1
"""What an intern charges besides one unit per operand of its row."""


def local_hash(s: _DagStore, l: UInt32) raises BankError -> UInt64:
    """A local atom's structural hash: `combine` folded from 0 over the `local` head's key, then its binding depth,
    `fnv1a64` of its name's bytes and its type's structural hash (T1.5).

    Args:
        s: The store that holds the local.
        l: The local.

    Returns:
        The hash.

    Raises:
        BankError: `STORAGE` from reading a row.
    """
    var i = UInt64(l)
    var depth = s.ctx_depth.get(UInt64(s.local_parent.get(i))) + 1
    var h = combine(combine(0, s.head_key.get(UInt64(s.local_head))), UInt64(depth))
    return combine(combine(h, s.pool_fnv.get(UInt64(s.local_name.get(i)))), s.node_shash.get(UInt64(s.local_type.get(i))))


struct DagWriter(Movable, ThreadTransferable):
    """The bank's one writer; `DagBank.writer` makes it once."""

    var _store: ArcPointer[_DagStore]

    def __init__(out self, store: ArcPointer[_DagStore]):
        """Wrap the bank's storage; `DagBank.writer` calls this.

        Args:
            store: The bank's storage.
        """
        self._store = store.copy()

    @always_inline
    def _ref(self, table: Int, id: UInt32, what: StaticString) raises BankError:
        if id >= self._store[].counts[table]:
            raise _unknown(what, id)

    @always_inline
    def _ws_enter(self) -> Int:
        """A workspace's writer reads its parents' memory, which their writers may retire: it enters an epoch per
        call (TD1.10). The base's writer reads only memory it retires itself."""
        ref s = self._store[]
        if not s.ws:
            return -1
        var here = 0
        return s.enter_epoch(UInt64(Int(Pointer(to=here))) >> 6)

    @always_inline
    def _ws_leave(self, slot: Int):
        if slot >= 0:
            self._store[].leave_epoch(slot)

    def count[table: Int](self) -> UInt32:
        """The rows of a table, published or not.

        Parameters:
            table: The table's tag.

        Returns:
            The count.
        """
        return self._store[].counts[table]

    def sequence(self) -> Seq:
        """The next sequence number.

        Returns:
            The rows appended so far, in all sequenced tables.
        """
        return self._store[].seq

    def spill(mut self, hot: UInt64 = 0) raises BankError -> UInt64:
        """Spill the row chunks the verified watermark has passed and free what no reader holds.

        Rows of the last `hot` sequence numbers stay resident: a hot window
        for the rows a producer and checkers still read most. The writer
        also spills by itself, with no hot window, when a row's memory
        charge would pass the bank's share.

        Args:
            hot: The hot window, in sequence numbers; 0 spills everything verified.

        Returns:
            The bytes retired.

        Raises:
            BankError: `STORAGE`, `CAPACITY` or `LIMIT` from the spill file and its cache.
        """
        return self._store[].spill_cold(hot)

    def publish(mut self) -> Seq:
        """Publish every row appended so far.

        Returns:
            The new `committed`.
        """
        return self._store[].publish()

    def view(mut self) -> DagView:
        """Publish every row appended so far, then take the bank's check view.

        The view reads only published rows, as every view does: its `top()`
        is the new `committed`, so the writer can read back what it wrote.

        Returns:
            A view as `DagBank.check_view` gives it.
        """
        _ = self.publish()
        return DagView(self._store, False)

    def set_core(mut self, core: CoreIds) raises BankError:
        """Record the core prefix's ids once, after the bootstrap committed them (TD1.1); views return them from `core()`.

        Args:
            core: The ids.

        Raises:
            BankError: `WORKSPACE` when the core is already recorded; `UNKNOWN_ID` when an id is not committed.
        """
        ref s = self._store[]
        if s.core_set.load[ordering=Ordering.ACQUIRE]() != 0:
            raise BankError(BankErrorKind.WORKSPACE, "the core prefix is already recorded")
        var heads = [core.bvar, core.local, core.tvar, core.app, core.lam, core.let_, core.arrow, core.eq, core.imp, core.forall_, core.type_, core.and_, core.or_]
        for h in heads:
            self._ref(T_HEAD, h, "head")
        self._ref(T_DECL, core.eq_decl, "declaration")
        self._ref(T_DECL, core.propext, "declaration")
        self._ref(T_NODE, core.prop, "node")
        self._ref(T_NODE, core.true_, "node")
        self._ref(T_NODE, core.false_, "node")
        self._ref(T_THEORY, core.root, "theory")
        s.core = core
        s.core_set.store[ordering=Ordering.RELEASE](1)

    # ================================================================= POOL

    def intern_bytes(mut self, data: Span[UInt8, _], mut budget: Budget) raises BankError -> PoolId:
        """Intern a byte string.

        Args:
            data: The bytes, fewer than 2³².
            budget: Charged `INTERN_CHARGE` plus one unit per operand of the row (TD1.10).

        Returns:
            The existing string with these bytes, or a new one.

        Raises:
            BankError: `CAPACITY` or `LIMIT`.
        """
        var slot = self._ws_enter()
        try:
            return self._intern_bytes_raw(data, budget)
        finally:
            self._ws_leave(slot)

    def _intern_bytes_raw(mut self, data: Span[UInt8, _], mut budget: Budget) raises BankError -> PoolId:
        budget.charge(INTERN_CHARGE + UInt64(len(data)))
        ref s = self._store[]
        var fnv = fnv1a64(data)
        var probe = Probe.none()
        var id = s.find_bytes(data, fnv, s.counts[T_POOL], probe)
        if id != NONE:
            return PoolId(id)
        if UInt64(len(data)) > UInt64(UInt32.MAX):
            raise BankError(BankErrorKind.CAPACITY, "a pooled string holds fewer than 2^32 bytes")
        s.check_capacity(T_POOL, 1)
        var start = s.pool_bytes.length()
        if UInt64(len(data)) > s.limits.pool_bytes or start > s.limits.pool_bytes - UInt64(len(data)):
            raise BankError(BankErrorKind.CAPACITY, "pool bytes full")
        s.pool_bytes.reserve(UInt64(len(data)))
        for i in range(len(data)):
            s.pool_bytes.push_reserved(data[i])
        s.pool_start.push(start)
        s.pool_length.push(UInt32(len(data)))
        s.pool_fnv.push(fnv)
        var new = s.counts[T_POOL]
        s.pool_index.insert_probed(probe, new)
        _ = s.note(T_POOL)
        return PoolId(new)

    # ================================================================= HEAD

    def register_head(mut self, name: Span[UInt8, _], arity: UInt32, at_least: Bool, payload_kind: UInt8, binder: UInt8,
                      bvar: Bool, flags: UInt8, decl: DeclId, mut budget: Budget, kind: UInt8 = 0,
                      local: Bool = False, part: UInt16 = 0) raises BankError -> HeadId:
        """Register a new head after T1.3's checks; every registration is a new head.

        Args:
            name: The name's UTF-8 bytes, pooled first.
            arity: `n` of the arity.
            at_least: True for `at_least(n)`, false for `fixed(n)`.
            payload_kind: 0 `NONE`, 1 `IMMEDIATE`, 2 `POOLED`.
            binder: 0 or 1.
            bvar: True for the bound-variable atom.
            flags: Client flags.
            decl: The declaration it is the head of, or `NONE`.
            budget: Charged as `intern_bytes` for the name.
            kind: The class of every node it heads, as the kernel numbers them (term, type, literal, class, a
                structural kind or foreign); stored and returned by `head_class`, never interpreted by storage.
            local: True for the structural `local` head, whose nodes' payloads are `LOCAL` row ids (TD1.2).
            part: Which part of `decl` the head names; 0 without a declaration. One head per (declaration, part).

        Returns:
            The new head.

        Raises:
            BankError: `HEAD` for T1.3's checks 1 to 4, or a `local` head that is not `fixed(0)`, `IMMEDIATE`, without a
                declaration, or not the first; `UNKNOWN_ID` for an uncommitted declaration, `CAPACITY`.
        """
        var slot = self._ws_enter()
        try:
            if local and (at_least or arity != 0 or payload_kind != PAYLOAD_IMMEDIATE or bvar or not decl.is_none()):
                raise BankError(BankErrorKind.HEAD, "the local head is fixed(0), IMMEDIATE, and has no declaration")
            if local and self._store[].local_head != NONE:
                raise BankError(BankErrorKind.HEAD, "a local head is already registered")
            if binder > 1:
                raise BankError(BankErrorKind.HEAD, "binder must be 0 or 1")
            if payload_kind > 2:
                raise BankError(BankErrorKind.HEAD, "unknown payload kind")
            if binder == 1 and arity == 0:
                raise BankError(BankErrorKind.HEAD, "a binder head takes at least one argument")
            if bvar and (at_least or arity != 0 or payload_kind != PAYLOAD_IMMEDIATE or binder != 0):
                raise BankError(BankErrorKind.HEAD, "a bvar head is Fixed(0), IMMEDIATE, and has binder 0")
            if bvar and self._store[].bvar_head != NONE:
                raise BankError(BankErrorKind.HEAD, "a bvar head is already live")
            if not decl.is_none():
                self._ref(T_DECL, decl.index, "declaration")
                var existing = Probe.none()
                if self._store[].find_head_of(decl.index, part, self._store[].counts[T_HEAD], existing) != NONE:
                    raise BankError(BankErrorKind.HEAD, String("declaration ", decl.index, " part ", part, " already has a head"))
            elif part != 0:
                raise BankError(BankErrorKind.HEAD, "a head without a declaration names no part")
            self._store[].check_capacity(T_HEAD, 2)
            var pooled = self._intern_bytes_raw(name, budget)
            ref s = self._store[]
            var new = s.counts[T_HEAD]
            s.head_name.push(pooled.index)
            s.head_key.push(fnv1a64(name))
            s.head_arity.push(arity)
            s.head_arity_kind.push(UInt8(1) if at_least else UInt8(0))
            s.head_payload_kind.push(payload_kind)
            s.head_binder.push(binder)
            s.head_bvar.push(UInt8(1) if bvar else UInt8(0))
            s.head_flags.push(flags)
            s.head_decl.push(decl.index)
            s.head_role.push(kind)
            s.head_part.push(part)
            if bvar:
                s.bvar_head = new
            if not decl.is_none():
                s.head_by_decl.insert(_DagStore.key2(UInt64(decl.index), UInt64(part)), new)
            if local:
                s.local_head = new
            _ = s.note(T_HEAD)
            return HeadId(new)
        finally:
            self._ws_leave(slot)

    # ================================================================= NODE

    def intern_node(mut self, head: HeadId, payload: UInt64, children: Span[NodeId, _], mut budget: Budget) raises BankError -> NodeId:
        """Intern a node, checking, computing and comparing as T1.5 says.

        Args:
            head: A committed head.
            payload: 0 under a `NONE` head; a committed `PoolId`'s index under a `POOLED` one; any value under an `IMMEDIATE` one.
            children: Committed nodes.
            budget: Charged `INTERN_CHARGE` plus one unit per operand of the row (TD1.10).

        Returns:
            The existing node with this content, or a new one.

        Raises:
            BankError: `UNKNOWN_ID`, `ARITY`, `PAYLOAD`, `CAPACITY` or `LIMIT`, checked in that order.
        """
        var slot = self._ws_enter()
        try:
            budget.charge(INTERN_CHARGE + UInt64(len(children)))
            ref s = self._store[]
            var hi = head.index
            if hi >= s.counts[T_HEAD]:
                raise _unknown("head", hi)
            var nodes = s.counts[T_NODE]
            for k in range(len(children)):
                if children[k].index >= nodes:
                    raise _unknown("node", children[k].index)
            var h = UInt64(hi)
            var n = len(children)
            var arity = s.head_arity.get(h)
            var ok = UInt64(n) >= UInt64(arity) if s.head_arity_kind.get(h) == 1 else UInt64(n) == UInt64(arity)
            if not ok:
                raise BankError(BankErrorKind.ARITY, String("head ", hi, " does not take ", n, " children"))
            var kind = s.head_payload_kind.get(h)
            var payload_hash: UInt64 = payload
            if kind == PAYLOAD_NONE:
                if payload != 0:
                    raise BankError(BankErrorKind.PAYLOAD, "a payload under a NONE head must be 0")
            elif kind == PAYLOAD_POOLED:
                if payload >= UInt64(s.counts[T_POOL]):
                    raise BankError(BankErrorKind.PAYLOAD, String("payload ", payload, " is not a committed pooled string"))
                payload_hash = s.pool_fnv.get(payload)
            var is_bvar = s.head_bvar.get(h) == 1
            if is_bvar and payload >= _BVAR_LIMIT:
                raise BankError(BankErrorKind.CAPACITY, String("bvar index ", payload, " is 2^32 - 1 or more"))
            var is_local = hi == s.local_head
            if is_local and payload >= UInt64(s.counts[T_LOCAL]):
                raise BankError(BankErrorKind.UNKNOWN_ID, String("no local has row ", payload))
            var probe = Probe.none()
            var found = s.find_node(hi, payload, children, nodes, probe)
            if found != NONE:
                return NodeId(found)
            s.check_capacity(T_NODE, 1)
            var meta = _NodeMetadata(s.head_key.get(h), payload_hash, n, s.head_flags.get(h), s.head_binder.get(h))
            for k in range(n):
                var c = UInt64(children[k].index)
                meta.add(s.node_shash.get(c), s.node_loose.get(c), s.node_flags.get(c), k == n - 1)
            if is_local:
                # A local atom hashes its head's key and its binding site's content: depth, name and type (T1.5).
                meta.hash = local_hash(s, UInt32(payload))
            if is_bvar:
                meta.loose = UInt32(payload) + 1
            # Packed: a leaf keeps its payload, one or two children sit inline, anything else is an operand run.
            var form: UInt8
            var data: UInt64
            if n == 0:
                form = 0
                data = payload
            elif n <= 2 and payload == 0:
                form = UInt8(n)
                data = UInt64(children[0].index)
                if n == 2:
                    data |= UInt64(children[1].index) << 32
            else:
                var start = s.node_ops.length()
                s.check_operands(start, UInt64(n) + 3)
                s.node_ops.reserve(UInt64(n) + 3)
                s.node_ops.push_reserved(UInt32(n))
                s.node_ops.push_reserved(UInt32(payload & 0xFFFF_FFFF))
                s.node_ops.push_reserved(UInt32(payload >> 32))
                for k in range(n):
                    s.node_ops.push_reserved(children[k].index)
                form = FORM_RUN
                data = start
            s.node_head.push(hi)
            s.node_form.push(form)
            s.node_data.push(data)
            s.node_shash.push(meta.hash)
            s.node_loose.push(meta.loose)
            s.node_flags.push(meta.flags)
            s.node_index.insert_probed(probe, nodes)
            _ = s.note(T_NODE)
            return NodeId(nodes)
        finally:
            self._ws_leave(slot)

    # ================================================================= LOCAL and its fix frame

    def fix(mut self, parent: CtxId, type: NodeId, name: PoolId, sorts: DSetId) raises BankError -> Tuple[LocalId, CtxId]:
        """Fix a local over a frame: return the local with this binding site and its fix frame, or append the
        `LOCAL` row and, as the next row, the frame that fixes it (TD1.7).

        Args:
            parent: The frame the local extends.
            type: Its type, committed.
            name: Its name, committed; never `NONE`.
            sorts: The sorted type variables of the fix frame's context, a `DSET` of tag-6 items.

        Returns:
            The local and its fix frame.

        Raises:
            BankError: `UNKNOWN_ID`; `PAYLOAD` for a local without a name, sorts with another tag, or a present fix
                frame with other sorts; `CAPACITY`.
        """
        var slot = self._ws_enter()
        try:
            self._ref(T_CONTEXT, parent.index, "frame")
            self._ref(T_NODE, type.index, "node")
            if name.is_none():
                raise BankError(BankErrorKind.PAYLOAD, "a local has a name")
            self._ref(T_POOL, name.index, "pooled string")
            self._check_sorts(sorts)
            ref s = self._store[]
            var probe = Probe.none()
            var found = s.find_local(parent.index, type.index, name.index, s.counts[T_LOCAL], probe)
            if found != NONE:
                # The row just after a visible local is its fix frame (TD1.7); a prefix never splits the two.
                var next = s.local_seq.get(UInt64(found)) + 1
                if next >= s.seq or Int(s.log.get(next)) != T_CONTEXT:
                    raise BankError(BankErrorKind.PAYLOAD, "a local whose fix frame does not follow it")
                var f = s.count_at(T_CONTEXT, next)
                if s.ctx_entry_kind.get(UInt64(f)) != ENTRY_FIX or s.ctx_entry.get(UInt64(f)) != found:
                    raise BankError(BankErrorKind.PAYLOAD, "a local whose fix frame does not follow it")
                if s.ctx_sorts.get(UInt64(f)) != sorts.index:
                    raise BankError(BankErrorKind.PAYLOAD, "a fix with other sorts than the present frame's")
                return (LocalId(found), CtxId(f))
            s.check_capacity(T_LOCAL, 1)
            s.check_capacity(T_CONTEXT, 1)
            # Both rows' log entries, so that the local is never written without its frame (G4).
            s.check_sequence(2)
            # Every read before the first push: a spilled column can raise STORAGE, and nothing is written then (G4).
            var theory = s.ctx_theory.get(UInt64(parent.index))
            var shape = self._frame_shape(parent.index)
            var new = s.counts[T_LOCAL]
            s.local_parent.push(parent.index)
            s.local_type.push(type.index)
            s.local_name.push(name.index)
            s.local_seq.push(s.seq)
            s.local_index.insert_probed(probe, new)
            _ = s.note(T_LOCAL)
            var frame = self._push_frame_at(parent.index, theory, ENTRY_FIX, new, sorts.index, shape[0], shape[1])
            return (LocalId(new), CtxId(frame))
        finally:
            self._ws_leave(slot)

    # ================================================================= CONTEXT

    def _frame_shape(self, parent: UInt32) raises BankError -> Tuple[UInt32, UInt32]:
        # A new frame's depth and jump pointer over `parent` (TD1.7); reads only, so a caller does them before pushing.
        ref s = self._store[]
        var new = s.counts[T_CONTEXT]
        if parent == NONE:
            return (UInt32(0), new)
        var p = UInt64(parent)
        var q = UInt64(s.ctx_jump.get(p))
        var dp = s.ctx_depth.get(p)
        var dq = s.ctx_depth.get(q)
        var dqq = s.ctx_depth.get(UInt64(s.ctx_jump.get(q)))
        return (dp + 1, s.ctx_jump.get(q) if dp - dq == dq - dqq else parent)

    def _push_frame(mut self, parent: UInt32, theory: UInt32, kind: UInt8, entry: UInt32, sorts: UInt32) raises BankError -> UInt32:
        var shape = self._frame_shape(parent)
        return self._push_frame_at(parent, theory, kind, entry, sorts, shape[0], shape[1])

    def _push_frame_at(mut self, parent: UInt32, theory: UInt32, kind: UInt8, entry: UInt32, sorts: UInt32,
                       depth: UInt32, jump: UInt32) raises BankError -> UInt32:
        # Pushes only: the frame's reads are `_frame_shape`'s.
        ref s = self._store[]
        var new = s.counts[T_CONTEXT]
        s.ctx_parent.push(parent)
        s.ctx_theory.push(theory)
        s.ctx_entry_kind.push(kind)
        s.ctx_entry.push(entry)
        s.ctx_depth.push(depth)
        s.ctx_jump.push(jump)
        s.ctx_sorts.push(sorts)
        if kind == ENTRY_NONE:
            s.ctx_index.insert(_DagStore.key2(UInt64(parent), UInt64(theory)), new)
        elif kind == ENTRY_ASSUME:
            s.ctx_index.insert(_DagStore.key3(UInt64(parent), UInt64(ENTRY_ASSUME), UInt64(entry)), new)
        _ = s.note(T_CONTEXT)
        return new

    def _check_sorts(self, sorts: DSetId) raises BankError:
        """A frame's `sorts` is a committed `DSET` of tag-6 items."""
        self._ref(T_DSET, sorts.index, "dependency set")
        ref s = self._store[]
        var r = UInt64(sorts.index)
        var start = s.dset_items.get(r)
        for k in range(Int(s.dset_count.get(r))):
            if (s.dset_ops.get(start + UInt64(k)) >> 32) != 6:
                raise BankError(BankErrorKind.PAYLOAD, "a frame's sorts are sorted type variables, tag 6")

    def intern_context(mut self, parent: CtxId, theory: TheoryId, sorts: DSetId) raises BankError -> CtxId:
        """Intern a frame without an entry: the empty frame (row 0, parent `NONE`) or a rebase.

        Args:
            parent: The parent frame, or `NONE` for the empty frame, which must be the first frame.
            theory: The frame's theory.
            sorts: The sorted type variables of its context, a `DSET` of tag-6 items.

        Returns:
            The existing frame with this parent and theory, or a new one.

        Raises:
            BankError: `UNKNOWN_ID`; `PAYLOAD` for a second empty frame, a rebase of a rebase, sorts with another tag,
                or sorts that differ from the existing frame's; `CAPACITY`.
        """
        var slot = self._ws_enter()
        try:
            self._ref(T_THEORY, theory.index, "theory")
            self._check_sorts(sorts)
            ref s = self._store[]
            if parent.is_none():
                if s.counts[T_CONTEXT] != 0:
                    raise BankError(BankErrorKind.PAYLOAD, "only the first frame has no parent")
            else:
                self._ref(T_CONTEXT, parent.index, "frame")
                if parent.index != 0 and s.ctx_entry_kind.get(UInt64(parent.index)) == ENTRY_NONE:
                    raise BankError(BankErrorKind.PAYLOAD, "a frame without an entry never has another as its parent")
                var probe = Probe.none()
                var found = s.find_context(parent.index, theory.index, s.counts[T_CONTEXT], probe)
                if found != NONE:
                    if s.ctx_sorts.get(UInt64(found)) != sorts.index:
                        raise BankError(BankErrorKind.PAYLOAD, "a rebase with other sorts than the existing frame's")
                    return CtxId(found)
            s.check_capacity(T_CONTEXT, 1)
            return CtxId(self._push_frame(parent.index, theory.index, ENTRY_NONE, NONE, sorts.index))
        finally:
            self._ws_leave(slot)

    def assume(mut self, parent: CtxId, proposition: NodeId, sorts: DSetId) raises BankError -> CtxId:
        """Assume a proposition over a frame: return the assume frame with this parent and proposition, or append
        it; its theory is its parent's (TD1.7, Definition LC-7).

        Args:
            parent: The parent frame.
            proposition: The assumption, committed.
            sorts: The sorted type variables of its context, a `DSET` of tag-6 items.

        Returns:
            The assume frame.

        Raises:
            BankError: `UNKNOWN_ID`; `PAYLOAD` for sorts with another tag, or a present frame with other sorts;
                `CAPACITY`.
        """
        var slot = self._ws_enter()
        try:
            self._ref(T_CONTEXT, parent.index, "frame")
            self._ref(T_NODE, proposition.index, "node")
            self._check_sorts(sorts)
            ref s = self._store[]
            var probe = Probe.none()
            var found = s.find_assume(parent.index, proposition.index, s.counts[T_CONTEXT], probe)
            if found != NONE:
                if s.ctx_sorts.get(UInt64(found)) != sorts.index:
                    raise BankError(BankErrorKind.PAYLOAD, "an assumption with other sorts than the present frame's")
                return CtxId(found)
            s.check_capacity(T_CONTEXT, 1)
            var theory = s.ctx_theory.get(UInt64(parent.index))
            return CtxId(self._push_frame(parent.index, theory, ENTRY_ASSUME, proposition.index, sorts.index))
        finally:
            self._ws_leave(slot)

    # ================================================================= HSET and DSET

    def intern_hset(mut self, items: Span[NodeId, _], mut budget: Budget) raises BankError -> HSetId:
        """Intern a hypothesis set.

        Args:
            items: Committed nodes, strictly increasing.
            budget: Charged `INTERN_CHARGE` plus one unit per operand of the row (TD1.10).

        Returns:
            The existing set with these items, or a new one.

        Raises:
            BankError: `UNKNOWN_ID`, `PAYLOAD` for items not strictly increasing, `CAPACITY` or `LIMIT`.
        """
        var slot = self._ws_enter()
        try:
            budget.charge(INTERN_CHARGE + UInt64(len(items)))
            ref s = self._store[]
            var nodes = s.counts[T_NODE]
            for k in range(len(items)):
                if items[k].index >= nodes:
                    raise _unknown("node", items[k].index)
                if k > 0 and items[k].index <= items[k - 1].index:
                    raise BankError(BankErrorKind.PAYLOAD, "set items must be strictly increasing")
            var probe = Probe.none()
            var found = s.find_hset(items, s.counts[T_HSET], probe)
            if found != NONE:
                return HSetId(found)
            s.check_capacity(T_HSET, 1)
            var start = s.hset_ops.length()
            s.check_operands(start, UInt64(len(items)))
            s.hset_ops.reserve(UInt64(len(items)))
            for k in range(len(items)):
                s.hset_ops.push_reserved(items[k].index)
            var new = s.counts[T_HSET]
            s.hset_items.push(start)
            s.hset_count.push(UInt32(len(items)))
            s.hset_index.insert_probed(probe, new)
            _ = s.note(T_HSET)
            return HSetId(new)
        finally:
            self._ws_leave(slot)

    def intern_dset(mut self, items: Span[UInt64, _], mut budget: Budget) raises BankError -> DSetId:
        """Intern a dependency set of `tag << 32 | id` items.

        Args:
            items: Strictly increasing items: tag 1 `DECL`, 2 and 6 `NODE`, 3 `LOCAL`, 4 an assume frame.
            budget: Charged `INTERN_CHARGE` plus one unit per operand of the row (TD1.10).

        Returns:
            The existing set with these items, or a new one.

        Raises:
            BankError: `UNKNOWN_ID`, `PAYLOAD` for an unknown or reserved tag or items not strictly increasing, `CAPACITY` or `LIMIT`.
        """
        var slot = self._ws_enter()
        try:
            budget.charge(INTERN_CHARGE + UInt64(len(items)))
            ref s = self._store[]
            for k in range(len(items)):
                var tag = items[k] >> 32
                var id = UInt32(items[k] & 0xFFFF_FFFF)
                if k > 0 and items[k] <= items[k - 1]:
                    raise BankError(BankErrorKind.PAYLOAD, "set items must be strictly increasing")
                if tag == 1:
                    self._ref(T_DECL, id, "declaration")
                elif tag == 2 or tag == 6:
                    self._ref(T_NODE, id, "node")
                elif tag == 3:
                    self._ref(T_LOCAL, id, "local")
                elif tag == 4:
                    self._ref(T_CONTEXT, id, "frame")
                    if s.ctx_entry_kind.get(UInt64(id)) != ENTRY_ASSUME:
                        raise BankError(BankErrorKind.PAYLOAD, "a hypothesis item names an assume frame")
                else:
                    raise BankError(BankErrorKind.PAYLOAD, String("dependency tag ", tag, " is not admitted"))
            var probe = Probe.none()
            var found = s.find_dset(items, s.counts[T_DSET], probe)
            if found != NONE:
                return DSetId(found)
            s.check_capacity(T_DSET, 1)
            var start = s.dset_ops.length()
            s.check_operands(start, UInt64(len(items)))
            s.dset_ops.reserve(UInt64(len(items)))
            for k in range(len(items)):
                s.dset_ops.push_reserved(items[k])
            var new = s.counts[T_DSET]
            s.dset_items.push(start)
            s.dset_count.push(UInt32(len(items)))
            s.dset_index.insert_probed(probe, new)
            _ = s.note(T_DSET)
            return DSetId(new)
        finally:
            self._ws_leave(slot)

    # ================================================================= SEGMENT and THEORY

    def new_segment(mut self, base: TheoryId) raises BankError -> SegId:
        """Commit a declaration segment that extends a theory.

        Args:
            base: The theory it extends.

        Returns:
            The new segment.

        Raises:
            BankError: `UNKNOWN_ID` or `CAPACITY`.
        """
        var slot = self._ws_enter()
        try:
            self._ref(T_THEORY, base.index, "theory")
            ref s = self._store[]
            s.check_capacity(T_SEGMENT, 1)
            var new = s.counts[T_SEGMENT]
            s.seg_base.push(base.index)
            s.seg_append()
            _ = s.note(T_SEGMENT)
            return SegId(new)
        finally:
            self._ws_leave(slot)

    def intern_theory(mut self, entries: Span[UInt32, _], kind: UInt8, ambient: TheoryId, mut budget: Budget) raises BankError -> TheoryId:
        """Intern a theory: a version vector of (segment, count) pairs, flattened; deduplicated by the vector alone.

        Args:
            entries: Segment, count, …, strictly increasing by segment; each count from 1 to the declarations committed in its segment.
            kind: How it is made: 0 an extension, 1 a merge, 2 a join (Definition LC-12); kept only by a new row.
            ambient: For a join, the stated ambient theory; else `NONE`.
            budget: Charged `INTERN_CHARGE` plus one unit per operand of the row (TD1.10).

        Returns:
            The existing theory with this vector, or a new one.

        Raises:
            BankError: `UNKNOWN_ID`, `PAYLOAD` for an odd length, an unordered vector or a count out of range, `CAPACITY` or `LIMIT`.
        """
        var slot = self._ws_enter()
        try:
            budget.charge(INTERN_CHARGE + UInt64(len(entries)))
            if kind > 2:
                raise BankError(BankErrorKind.PAYLOAD, "a theory's kind is 0, 1 or 2")
            if kind == 2:
                self._ref(T_THEORY, ambient.index, "theory")
            elif not ambient.is_none():
                raise BankError(BankErrorKind.PAYLOAD, "only a join states an ambient theory")
            ref s = self._store[]
            if len(entries) % 2 != 0:
                raise BankError(BankErrorKind.PAYLOAD, "a version vector holds (segment, count) pairs")
            var pairs = len(entries) // 2
            for k in range(pairs):
                var g = entries[2 * k]
                var c = entries[2 * k + 1]
                self._ref(T_SEGMENT, g, "segment")
                if k > 0 and g <= entries[2 * k - 2]:
                    raise BankError(BankErrorKind.PAYLOAD, "version-vector entries must be strictly increasing by segment")
                if c == 0 or c > s.seg_count(g):
                    raise BankError(BankErrorKind.PAYLOAD, String("segment ", g, " has no declaration ", c))
            var probe = Probe.none()
            var found = s.find_theory(entries, s.counts[T_THEORY], probe)
            if found != NONE:
                return TheoryId(found)
            s.check_capacity(T_THEORY, 1)
            var start = s.thy_ops.length()
            s.check_operands(start, UInt64(len(entries)))
            s.thy_ops.reserve(UInt64(len(entries)))
            for k in range(len(entries)):
                s.thy_ops.push_reserved(entries[k])
            var new = s.counts[T_THEORY]
            s.thy_vector.push(start)
            s.thy_count.push(UInt32(pairs))
            s.thy_kind.push(kind)
            s.thy_ambient.push(ambient.index)
            s.thy_index.insert_probed(probe, new)
            _ = s.note(T_THEORY)
            return TheoryId(new)
        finally:
            self._ws_leave(slot)

    # ================================================================= DECL (TD1.7, TD1.9)

    def declare(mut self, kind: UInt8, segment: SegId, parent: TheoryId, ops: Span[UInt32, _]) raises BankError -> DeclId:
        """Commit a fresh declaration at the next position of its segment, with its summary columns and literal binding.

        The operands are the form's fields in ST1.4 order, one `UInt32` each
        (`decl_layout`); a `Proven` declaration ends with its proof node. The
        name column is the form's first `S` field when the form starts with
        one, else `NONE`.

        Args:
            kind: The `DeclKind` code, 0 to 14 except 9 (`FACT`).
            segment: The segment it extends; its position is one more than the segment's last.
            parent: The theory it is declared in.
            ops: The operands.

        Returns:
            The new declaration.

        Raises:
            BankError: `PAYLOAD` for an unknown kind or a code out of range, `ARITY` for operands that do not fit
                the grammar, `UNKNOWN_ID` for an uncommitted reference, `CAPACITY`.
        """
        var slot = self._ws_enter()
        try:
            var layout = decl_layout(kind)
            if layout.byte_length() == 0:
                raise BankError(BankErrorKind.PAYLOAD, String("declaration kind ", kind, " is not a row"))
            self._ref(T_SEGMENT, segment.index, "segment")
            self._ref(T_THEORY, parent.index, "theory")
            self._check_grammar(layout, ops)
            var n = len(ops)
            # Summary columns (TD1.9), computed from the operands by kind.
            var target = NONE
            var targs: UInt32 = 0
            var ntargs: UInt32 = 0
            var params: UInt32 = 0
            var flags: UInt8 = 0
            var name = NONE
            if Int(layout.as_bytes()[0]) == ord("S"):
                name = ops[0]
            if kind == DECL_TYPE_CONSTRUCTOR:
                params = ops[1]
            elif kind == DECL_ACU_OPERATOR:
                target = ops[0]
                targs = 2
                ntargs = ops[1]
                var at = 2 + Int(ntargs)
                flags |= 1
                if ops[at] == 1:
                    flags |= 2
                    at += 1
                at += 3
                if ops[at] == 1:
                    flags |= 4
                if self._store[].decl_kind.get(UInt64(target)) == DECL_OVERLOADED_CONSTANT:
                    flags |= 8
            elif kind == DECL_INSTANCE_DEFINITION or kind == DECL_INSTANCE:
                target = ops[0]
                targs = 2
                ntargs = ops[1]
            elif kind == DECL_CLASS_RELATION:
                target = ops[0]
            elif kind == DECL_DEFINITION:
                params = ops[4]
                if ops[3] != 0:
                    flags |= 16
            elif kind == DECL_LITERAL_KIND or kind == DECL_SPECIFICATION:
                pass
            elif kind == 7:  # type definition: name, abs, rep, then its parameters
                params = ops[3]
            elif kind == DECL_CLASS:  # one type parameter, its α with the empty sort (K2.8); its operands are no count
                params = 1
            else:  # constant, overloaded constant, axiom, Proven: name, statement, then params
                params = ops[2]
                if kind == DECL_OVERLOADED_CONSTANT:
                    flags |= 32
            # A literal kind's binding row (TD1.9): validate its codes before writing.
            var lit = NONE
            var bind = InlineArray[UInt32, LITERAL_OPS](fill=NONE)
            var laws = InlineArray[UInt32, LITERAL_LAWS](fill=NONE)
            var domain = NONE
            var base = NONE
            if kind == DECL_LITERAL_KIND:
                var at = 3
                if ops[at] == 1:
                    domain = ops[at + 1]
                    at += 1
                at += 1
                var nops = Int(ops[at])
                at += 1
                for _ in range(nops):
                    var code = Int(ops[at])
                    if code >= LITERAL_OPS or bind[code] != NONE:
                        raise BankError(BankErrorKind.PAYLOAD, String("literal operation code ", code, " is out of range or repeated"))
                    bind[code] = ops[at + 1]
                    at += 2
                var nlaws = Int(ops[at])
                at += 1
                for _ in range(nlaws):
                    var code = Int(ops[at])
                    if code >= LITERAL_LAWS or laws[code] != NONE:
                        raise BankError(BankErrorKind.PAYLOAD, String("literal law code ", code, " is out of range or repeated"))
                    laws[code] = ops[at + 1]
                    at += 2
                if ops[at] == 1:
                    base = ops[at + 1]
                if ops[1] > 255:
                    raise BankError(BankErrorKind.PAYLOAD, "a literal implementation code is a u8")
            ref s = self._store[]
            s.check_capacity(T_DECL, 1)
            var start = s.decl_operands.length()
            s.check_operands(start, UInt64(n))
            var held = s.seg_count(segment.index)
            if held == NONE - 1:
                raise BankError(BankErrorKind.CAPACITY, "segment full")
            s.decl_operands.reserve(UInt64(n))
            for k in range(n):
                s.decl_operands.push_reserved(ops[k])
            if kind == DECL_LITERAL_KIND:
                lit = s.lit_count
                s.lit_carrier.push(ops[2])
                s.lit_domain.push(domain)
                s.lit_impl.push(UInt8(ops[1]))
                s.lit_base.push(base)
                for c in range(LITERAL_OPS):
                    s.lit_bind.push(bind[c])
                for c in range(LITERAL_LAWS):
                    s.lit_laws.push(laws[c])
                s.lit_count = lit + 1
            var new = s.counts[T_DECL]
            var position = held + 1
            s.decl_kind.push(kind)
            s.decl_segment.push(segment.index)
            s.decl_position.push(position)
            s.decl_parent.push(parent.index)
            s.decl_name.push(name)
            s.decl_ops.push(start)
            s.decl_ops_count.push(UInt32(n))
            s.s_target.push(target)
            s.s_targs.push(targs)
            s.s_ntargs.push(ntargs)
            s.s_params.push(params)
            s.s_flags.push(flags)
            s.s_lit.push(lit)
            if name != NONE:
                s.decl_by_name.insert(_DagStore.key2(UInt64(segment.index), UInt64(name)), new)
            s.decl_by_position.insert(_DagStore.key2(UInt64(segment.index), UInt64(position)), new)
            if kind == DECL_INSTANCE or kind == DECL_CLASS_RELATION:
                # Operand 0: the instance's type constructor, the relation's subclass (K2.8).
                s.decl_by_class.insert(_DagStore.key_class(kind, ops[0]), new)
                s.decl_by_kind.insert(_DagStore.key_class(kind, NONE), new)
            s.seg_set(segment.index, position)
            _ = s.note(T_DECL)
            return DeclId(new)
        finally:
            self._ws_leave(slot)

    # ================================================================= PROOF

    def _check_layout(self, rule: UInt8, ops: Span[UInt32, _]) raises BankError:
        var layout = proof_layout(rule)
        if layout.byte_length() == 0:
            raise BankError(BankErrorKind.ARITY, String("proof kind ", rule, " is unassigned or not admitted"))
        self._check_grammar(layout, ops)

    def _check_grammar(self, layout: StaticString, ops: Span[UInt32, _]) raises BankError:
        """Check operands against a layout: their count and shape (`ARITY`) and their references (`UNKNOWN_ID`).

        `*` reads a count and `?` a flag of 0 or 1; the letters up to the next `;` then occur that many times.
        """
        var text = layout.as_bytes()
        var at = 0
        var i = 0
        while i < len(text):
            var letter = Int(text[i])
            if letter == ord("*") or letter == ord("?"):
                if at >= len(ops):
                    raise BankError(BankErrorKind.ARITY, "operands end before a count or flag")
                var n = Int(ops[at])
                if letter == ord("?") and n > 1:
                    raise BankError(BankErrorKind.ARITY, "an optional's flag is 0 or 1")
                at += 1
                var group = i + 1
                var stop = group
                while stop < len(text) and Int(text[stop]) != ord(";"):
                    stop += 1
                var width = stop - group
                if n > (len(ops) - at) // max(width, 1):
                    raise BankError(BankErrorKind.ARITY, "a repeated group runs past the operands")
                for _ in range(n):
                    for j in range(group, stop):
                        self._check_operand(text[j], ops[at])
                        at += 1
                i = stop + 1
                continue
            if at >= len(ops):
                raise BankError(BankErrorKind.ARITY, "too few operands for the layout")
            self._check_operand(text[i], ops[at])
            at += 1
            i += 1
        if at != len(ops):
            raise BankError(BankErrorKind.ARITY, "too many operands for the layout")

    def _check_operand(self, letter_byte: UInt8, value: UInt32) raises BankError:
        var table = layout_letter_table(Int(letter_byte))
        if table == T_PROOF:
            self._ref(T_PROOF, value, "proof node")
        elif table == T_NODE:
            self._ref(T_NODE, value, "node")
        elif table == T_DECL:
            self._ref(T_DECL, value, "declaration")
        elif table == T_LOCAL:
            self._ref(T_LOCAL, value, "local")
        elif table == T_POOL:
            self._ref(T_POOL, value, "pooled string")
        elif table == T_CONTEXT:
            self._ref(T_CONTEXT, value, "frame")
            if Int(letter_byte) == ord("H") and self._store[].ctx_entry_kind.get(UInt64(value)) != ENTRY_ASSUME:
                raise BankError(BankErrorKind.ARITY, "a hypothesis operand names an assume frame")

    def intern_proof(mut self, rule: UInt8, ops: Span[UInt32, _], conclusion: NodeId, hyps: HSetId, deps: DSetId,
                     context: CtxId, signature: TheoryId, home: TheoryId, mut budget: Budget) raises BankError -> ProofId:
        """Intern a proof node, deduplicated by all its fields.

        Args:
            rule: The node kind.
            ops: The operands, in the kind's layout.
            conclusion: The stored conclusion.
            hyps: The stored hypothesis set.
            deps: The stored dependency set.
            context: The context.
            signature: The signature theory.
            home: The home theory.
            budget: Charged `INTERN_CHARGE` plus one unit per operand of the row (TD1.10).

        Returns:
            The existing node with these fields, or a new one.

        Raises:
            BankError: `ARITY` for an unassigned kind or operands that do not fit its layout, `UNKNOWN_ID`, `CAPACITY` or `LIMIT`.
        """
        var slot = self._ws_enter()
        try:
            budget.charge(INTERN_CHARGE + UInt64(len(ops)))
            self._check_layout(rule, ops)
            self._ref(T_NODE, conclusion.index, "node")
            self._ref(T_HSET, hyps.index, "hypothesis set")
            self._ref(T_DSET, deps.index, "dependency set")
            self._ref(T_CONTEXT, context.index, "frame")
            self._ref(T_THEORY, signature.index, "theory")
            self._ref(T_THEORY, home.index, "theory")
            var fields = InlineArray[UInt32, 6](fill=0)
            fields[0] = conclusion.index
            fields[1] = hyps.index
            fields[2] = deps.index
            fields[3] = context.index
            fields[4] = signature.index
            fields[5] = home.index
            ref s = self._store[]
            var probe = Probe.none()
            var found = s.find_proof(rule, ops, fields, s.counts[T_PROOF], probe)
            if found != NONE:
                return ProofId(found)
            s.check_capacity(T_PROOF, 1)
            var form: UInt8
            var data: UInt64 = 0
            if len(ops) <= 2:
                form = UInt8(len(ops))
                if len(ops) >= 1:
                    data = UInt64(ops[0])
                if len(ops) == 2:
                    data |= UInt64(ops[1]) << 32
            else:
                var start = s.prf_operands.length()
                s.check_operands(start, UInt64(len(ops)) + 1)
                s.prf_operands.reserve(UInt64(len(ops)) + 1)
                s.prf_operands.push_reserved(UInt32(len(ops)))
                for k in range(len(ops)):
                    s.prf_operands.push_reserved(ops[k])
                form = FORM_RUN
                data = start
            var new = s.counts[T_PROOF]
            s.prf_rule.push(rule)
            s.prf_form.push(form)
            s.prf_data.push(data)
            s.prf_conclusion.push(conclusion.index)
            s.prf_hyps.push(hyps.index)
            s.prf_deps.push(deps.index)
            s.prf_context.push(context.index)
            s.prf_signature.push(signature.index)
            s.prf_home.push(home.index)
            s.prf_index.insert_probed(probe, new)
            _ = s.note(T_PROOF)
            return ProofId(new)
        finally:
            self._ws_leave(slot)
