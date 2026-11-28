"""Workspaces: overlays on a frozen prefix that nest, truncate to marks and commit with a translation.

A workspace has the same tables, columns and indexes as the base. Its
columns read the parent's below the prefix and its own above it, so its
ids and sequence numbers continue the prefix's (`Column.overlay`). Its
indexes start at the prefix's counts and never merge into runs, so a
truncation can delete their slots by backward shift. A lookup searches the
parent below the prefix's counts, then the workspace's own index, so a row
is deduplicated against the whole visible store (Definition LC-19).

The converter does not use workspaces.
"""
from std.atomic import Ordering
from std.collections import Array as InlineArray
from std.memory import ArcPointer, Pointer
from std.time import perf_counter_ns
from fp.effects import ThreadTransferable
from ..errors import BankError, BankErrorKind
from ..hash import mix64
from ..budget import Budget
from .marks import add_annotations, submit_verdict
from .ids import (
    CtxId, DSetId, DeclId, HSetId, HeadId, LocalId, NONE, NodeId, PoolId, RowId, SegId, Seq, TABLES,
    T_CONTEXT, T_DECL, T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF, T_SEGMENT, T_THEORY, TheoryId,
)
from .kinds import (
    ANSWER_BINDING, ENTRY_ASSUME, ENTRY_FIX, ENTRY_NONE, PAYLOAD_POOLED, decl_layout, dependency_tag_table, operand_tables,
    proof_layout,
)
from .index import Probe
from .store import Prefix, WorkspaceMark, _DagStore, answer_tables
from .verdict import Verdict
from .view import AnswerRow, DagView, FactRow
from .writer import DagWriter


struct Translation(Movable):
    """A committed workspace's ids in its target: the identity below its prefix, and each own row's target id (G6)."""

    var _prefix: InlineArray[UInt32, TABLES]
    var _ids: List[List[UInt32]]

    def __init__(out self, prefix: InlineArray[UInt32, TABLES]):
        """An empty translation over a prefix.

        Args:
            prefix: The prefix's table counts.
        """
        self._prefix = prefix.copy()
        self._ids = List[List[UInt32]](capacity=TABLES)
        for _ in range(TABLES):
            self._ids.append(List[UInt32]())

    def index(self, table: Int, id: UInt32) -> UInt32:
        """The target id of a row of the workspace.

        Args:
            table: The row's table.
            id: Its id in the workspace, or `NONE`.

        Returns:
            Its id in the target; `NONE` for `NONE`.
        """
        if id == NONE or id < self._prefix[table]:
            return id
        return self._ids[table][Int(id - self._prefix[table])]

    def map[t: Int](self, id: RowId[t]) -> RowId[t]:
        """The target id of a row of the workspace, typed.

        Parameters:
            t: The table.

        Args:
            id: Its id in the workspace.

        Returns:
            Its id in the target; the identity below the prefix.
        """
        return RowId[t](self.index(t, id.index))

    def add(mut self, table: Int, target: UInt32):
        """Record the next own row's target id.

        Args:
            table: Its table.
            target: Its id in the target.
        """
        self._ids[table].append(target)


def _translate_layout(layout: StaticString, mut ops: List[UInt32], tr: Translation):
    """Map the references among operands that fit `layout`, in place; counts and flags stay."""
    var tables = operand_tables(layout, ops)
    for i in range(len(ops)):
        if tables[i] >= 0:
            ops[i] = tr.index(tables[i], ops[i])


def _workspace(message: String) -> BankError:
    return BankError(BankErrorKind.WORKSPACE, message)


def count_child(store: ArcPointer[_DagStore]) -> UInt64:
    """Count a child made over a store, under the writers' mutex; the count never decreases (TD1.12(4)).

    Args:
        store: The parent's storage.

    Returns:
        The count, this child included.
    """
    ref s = store[]
    s.lock()
    s.children_made += 1
    var n = s.children_made
    s.unlock()
    return n


struct Workspace(Movable, ThreadTransferable):
    """An overlay on a frozen prefix of the base or of a parent workspace.

    Its rows are appended through `writer()`, checked against `view()`, and
    advance its own marks through `submit`. `mark` and `truncate` drop what
    came after a mark; `child` nests; `commit` deduplicates the rows into
    the parent and returns the id translation; dropping it discards it.
    """

    var _store: ArcPointer[_DagStore]
    var _parent: ArcPointer[_DagStore]
    var _pending: List[Verdict]
    var _writer: DagWriter
    var _live: Bool

    def __init__(out self, parent: ArcPointer[_DagStore], prefix: Prefix, made: UInt64) raises BankError:
        """Make a workspace over `prefix` of `parent`; `DagBank.workspace` and `child` call it.

        Args:
            parent: The parent's storage.
            prefix: The parent rows it lies over.
            made: The parent's count of children made, this one included.

        Raises:
            BankError: `LIMIT` when the parent's memory share cannot hold its first allocations.
        """
        var token = mix64(UInt64(perf_counter_ns()) ^ 0x5DA6_0002 ^ made)
        var limits = parent[].limits.copy()
        self._store = ArcPointer(_DagStore(token, limits, "", True))
        self._store[].token = token ^ UInt64(Int(Pointer(to=self._store[])))
        var p = prefix.copy()
        parent[].trim_prefix(p)
        self._store[].make_workspace(parent, p)
        self._parent = parent.copy()
        self._pending = List[Verdict]()
        self._writer = DagWriter(self._store)
        self._live = True
        if parent[].ws:
            parent[].add_child(1)

    def __deinit__(deinit self):
        """Discard the workspace: free it and close it in its parent (TD1.12(8))."""
        if self._live and self._parent[].ws:
            # With children still open, the parent stays blocked until the last of them closes (TD1.12(8)).
            self._store[].close_in_parent()

    def discard(var self):
        """Free the workspace and its rows; nothing else changes (TD1.12(8))."""
        _ = self^

    def writer(mut self) -> ref [self._writer] DagWriter:
        """The workspace's one writer: the same commit methods as the base's (`intern_*` and the rest).

        Returns:
            The writer, borrowed from the workspace.
        """
        return self._writer

    def view(self) -> DagView:
        """A view up to the workspace's appended rows, with its watermark as the citable bound: for its checks.

        Returns:
            The view; it must not be read after a truncation (TD1.12(5)).
        """
        return DagView(self._store, False)

    def verified_view(self) -> DagView:
        """A view that stops at the workspace's watermark.

        Returns:
            The view.
        """
        return DagView(self._store, True)

    def generation(self) -> UInt32:
        """The workspace's truncation count.

        Returns:
            The generation that views and verdicts made now carry.
        """
        return self._store[].generation

    def watermark(self) -> Seq:
        """The workspace's verified watermark.

        Returns:
            Every row below it passed its local check.
        """
        return self._store[].watermark

    def theory_mark(self) -> Seq:
        """The workspace's theory mark.

        Returns:
            Declaration and theory rows below it are decided.
        """
        return self._store[].theory_mark

    def committed(self) -> Seq:
        """The workspace's published sequence number.

        Returns:
            `committed`.
        """
        return self._store[].committed.load[ordering=Ordering.ACQUIRE]()

    def prefix_seq(self) -> Seq:
        """The end of the prefix the workspace lies over.

        Returns:
            Its first own sequence number.
        """
        return self._store[].prefix.seq

    def open_children(self) -> Int:
        """Its children not yet committed or discarded (a dropped child is discarded); `commit` refuses while any is.

        Returns:
            The count.
        """
        return self._store[].children()

    def resident_bytes(self) -> UInt64:
        """The workspace's own resident bytes, chunk slack included.

        Returns:
            Bytes.
        """
        return self._store[].resident_bytes()

    def memory_limit(self) -> UInt64:
        """Return the byte limit of this workspace's own tracked allocations.

        Returns:
            The allowance; `UInt64.MAX` means unlimited.
        """
        return self._store[].meter[1]

    def charged_bytes(self) -> UInt64:
        """Return this workspace's charged bytes, excluding its parent and checker scratch.

        Returns:
            Accounted storage, including retained chunk capacity.
        """
        return self._store[].charged_bytes()

    def set_memory_limit(mut self, bytes: UInt64) raises BankError:
        """Change this workspace's allocation limit without freeing or discarding rows.

        Args:
            bytes: New tracked-storage allowance; `UInt64.MAX` removes the limit.

        Raises:
            BankError: `WORKSPACE` for a closed workspace or an open child; `LIMIT` when existing charges exceed
                `bytes`. A refusal leaves the limit unchanged. Future children inherit the remaining allowance.
        """
        if not self._live or self.open_children() != 0:
            raise _workspace("changing memory limits requires a live workspace without open children")
        ref s = self._store[]
        if bytes < s.meter[0]:
            raise BankError(BankErrorKind.LIMIT, "the requested limit is below the workspace's charged bytes")
        s.meter[1] = bytes
        s.limits.memory_bytes = bytes

    def child(mut self) raises BankError -> Workspace:
        """A workspace over this one's verified rows (TD1.12(2)); it raises this workspace's count of children made
        (TD1.12(4)). Creating it charges nothing and cannot fail.

        Returns:
            The child; it sees this workspace's rows below its watermark as they are now.

        Raises:
            BankError: Never at this revision (see `make_workspace`).
        """
        ref s = self._store[]
        var made = count_child(self._store)
        return Workspace(self._store, s.prefix_of(), made)

    def mark(self) -> WorkspaceMark:
        """The state `truncate` returns to.

        Returns:
            The mark.
        """
        return self._store[].take_mark()

    def truncate(mut self, mark: WorkspaceMark) raises BankError:
        """Drop everything above the mark and advance the generation (TD1.12(4)).

        Args:
            mark: A mark of this workspace that no later truncation passed below.

        With children open, the mark must have been taken after each of them was made: no child was made since the
        mark (its count of children made is the current one, which no truncation lowers). Every open child then lies
        over rows below the mark, which the truncation keeps, so what the children read is unchanged (LC-R7(1)) and
        they can still commit (TD1.12(6)). The coordinator drives the parent and its children (CG4): no child reads while the parent
        truncates.

        Raises:
            BankError: `WORKSPACE`, changing nothing, for a mark taken before an open child was made, or a mark it
                does not allow; `STORAGE` from reading a dropped row's key.
        """
        ref s = self._store[]
        if s.children() != 0 and mark.children_made != s.children_made:
            raise _workspace("a workspace cannot be truncated below a mark taken before an open child was made")
        if not s.mark_valid(mark):
            raise _workspace("the mark is not one of this workspace's, or a truncation passed below it")
        var i = 0
        while i < len(self._pending):
            if self._pending[i]._end > mark.seq:
                _ = self._pending.pop(i)
            else:
                i += 1
        s.truncate_to(mark)

    def submit(mut self, var verdict: Verdict) raises BankError -> Seq:
        """Hand a verdict computed against a view of this workspace to its marks (TD1.12(3), TD1.5).

        Args:
            verdict: The verdict.

        Returns:
            The verdict's mark afterwards.

        Raises:
            BankError: `VERDICT` for a verdict of another workspace or generation, and as `DagBank.submit`.
        """
        var here = 0
        var slot = self._store[].enter_epoch(UInt64(Int(Pointer(to=here))) >> 6)
        try:
            var mark = submit_verdict(self._store, self._pending, verdict^, self._store[].generation)
            self._store[].leave_epoch(slot)
            return mark
        except e:
            self._store[].leave_epoch(slot)
            raise e^

    # ================================================================= commit (TD1.12(6))

    def _check_commit(self, target: UInt64) raises BankError:
        ref s = self._store[]
        if target != UInt64(Int(Pointer(to=self._parent[]))):
            raise _workspace("a workspace commits only into its parent")
        if s.children() != 0:
            raise _workspace("a workspace with an open child cannot commit")
        if s.watermark != s.seq or s.theory_mark < s.seq or s.committed.load[ordering=Ordering.ACQUIRE]() != s.seq:
            raise _workspace("a workspace commits only when every row is published and verified, and decided by the theory pass")

    def _replay(self, mut tw: DagWriter, mut tr: Translation, mut budget: Budget, mut undo: List[UInt32]) raises BankError:
        """Append the workspace's own rows to the target in sequence order, each reference translated, each value
        row deduplicated by the target's interning (TD1.12(6), steps 1 to 3)."""
        ref s = self._store[]
        var p = s.prefix.copy()
        var next = InlineArray[UInt32, TABLES](fill=0)
        for t in range(TABLES):
            next[t] = p.counts[t]
        var bytes = List[UInt8]()
        var ids = List[NodeId]()
        var ops = List[UInt32]()
        var items = List[UInt64]()
        var nodes = List[NodeId]()
        # A `LOCAL` row and the fix frame just after it map or append together, as one `fix` (TD1.7).
        var fixed = False
        for q in range(p.seq, s.seq):
            var t = Int(s.log.get_resident(q))
            var i = UInt64(next[t])
            next[t] += 1
            if t == T_POOL:
                bytes.clear()
                var start = s.pool_start.get(i)
                for k in range(Int(s.pool_length.get(i))):
                    bytes.append(s.pool_bytes.get(start + UInt64(k)))
                tr.add(t, tw.intern_bytes(Span(bytes), budget).index)
            elif t == T_HEAD:
                bytes.clear()
                var name = UInt64(s.head_name.get(i))
                var start = s.pool_start.get(name)
                for k in range(Int(s.pool_length.get(name))):
                    bytes.append(s.pool_bytes.get(start + UInt64(k)))
                var decl = tr.index(T_DECL, s.head_decl.get(i))
                var part = s.head_part.get(i)
                var is_local = UInt32(i) == s.local_head
                var is_bvar = s.head_bvar.get(i) == 1
                ref target = tw._store[]
                var existing = NONE
                if decl != NONE:
                    var probe = Probe.none()
                    existing = target.find_head_of(decl, part, target.counts[T_HEAD], probe)
                elif is_local:
                    existing = target.local_head
                elif is_bvar:
                    existing = target.bvar_head
                if existing != NONE:
                    # Heads are not deduplicated, but one per (declaration, part) and one local and bvar head each:
                    # a sibling's commit may have registered it first. An equal head is that head.
                    var e = UInt64(existing)
                    if not (target.head_arity.get(e) == s.head_arity.get(i) and target.head_arity_kind.get(e) == s.head_arity_kind.get(i)
                            and target.head_payload_kind.get(e) == s.head_payload_kind.get(i) and target.head_binder.get(e) == s.head_binder.get(i)
                            and target.head_bvar.get(e) == s.head_bvar.get(i) and target.head_flags.get(e) == s.head_flags.get(i)
                            and target.head_role.get(e) == s.head_role.get(i) and target.same_bytes(target.head_name.get(e), Span(bytes))):
                        raise _workspace(String("head ", i, " conflicts with a head the target registered since the prefix"))
                    tr.add(t, existing)
                    continue
                var h = tw.register_head(Span(bytes), s.head_arity.get(i), s.head_arity_kind.get(i) == 1, s.head_payload_kind.get(i),
                                         s.head_binder.get(i), is_bvar, s.head_flags.get(i), DeclId(decl), budget, s.head_role.get(i),
                                         is_local, part)
                tr.add(t, h.index)
            elif t == T_NODE:
                var head = s.node_head.get(i)
                var payload = s.node_payload(i)
                if s.head_payload_kind.get(UInt64(head)) == PAYLOAD_POOLED:
                    payload = UInt64(tr.index(T_POOL, UInt32(payload)))
                elif head == s.local_head:
                    payload = UInt64(tr.index(T_LOCAL, UInt32(payload)))
                nodes.clear()
                for k in range(s.node_arity(i)):
                    nodes.append(NodeId(tr.index(T_NODE, s.node_child(i, k))))
                tr.add(t, tw.intern_node(HeadId(tr.index(T_HEAD, head)), payload, Span(nodes), budget).index)
            elif t == T_LOCAL:
                var f = UInt64(next[T_CONTEXT])
                var pair = tw.fix(CtxId(tr.index(T_CONTEXT, s.local_parent.get(i))), NodeId(tr.index(T_NODE, s.local_type.get(i))),
                                  PoolId(tr.index(T_POOL, s.local_name.get(i))), DSetId(tr.index(T_DSET, s.ctx_sorts.get(f))))
                tr.add(t, pair[0].index)
                tr.add(T_CONTEXT, pair[1].index)
                fixed = True
            elif t == T_CONTEXT:
                if fixed:
                    # The fix frame of the local just before it, mapped with it.
                    fixed = False
                    continue
                var kind = s.ctx_entry_kind.get(i)
                var parent = CtxId(tr.index(T_CONTEXT, s.ctx_parent.get(i)))
                var sorts = DSetId(tr.index(T_DSET, s.ctx_sorts.get(i)))
                var c: CtxId
                if kind == ENTRY_NONE:
                    c = tw.intern_context(parent, TheoryId(tr.index(T_THEORY, s.ctx_theory.get(i))), sorts)
                else:
                    c = tw.assume(parent, NodeId(tr.index(T_NODE, s.ctx_entry.get(i))), sorts)
                tr.add(t, c.index)
            elif t == T_HSET:
                ops.clear()
                var start = s.hset_items.get(i)
                for k in range(Int(s.hset_count.get(i))):
                    ops.append(tr.index(T_NODE, s.hset_ops.get(start + UInt64(k))))
                sort(ops)
                ids.clear()
                for k in range(len(ops)):
                    ids.append(NodeId(ops[k]))
                tr.add(t, tw.intern_hset(Span(ids), budget).index)
            elif t == T_DSET:
                items.clear()
                var start = s.dset_items.get(i)
                for k in range(Int(s.dset_count.get(i))):
                    var item = s.dset_ops.get(start + UInt64(k))
                    var tag = item >> 32
                    items.append((tag << 32) | UInt64(tr.index(dependency_tag_table(tag), UInt32(item & 0xFFFF_FFFF))))
                sort(items)
                tr.add(t, tw.intern_dset(Span(items), budget).index)
            elif t == T_SEGMENT:
                tr.add(t, tw.new_segment(TheoryId(tr.index(T_THEORY, s.seg_base.get(i)))).index)
            elif t == T_DECL:
                var kind = s.decl_kind.get(i)
                ops.clear()
                var start = s.decl_ops.get(i)
                for k in range(Int(s.decl_ops_count.get(i))):
                    ops.append(s.decl_operands.get(start + UInt64(k)))
                _translate_layout(decl_layout(kind), ops, tr)
                var g = tr.index(T_SEGMENT, s.decl_segment.get(i))
                undo.append(g)
                var d = tw.declare(kind, SegId(g), TheoryId(tr.index(T_THEORY, s.decl_parent.get(i))), Span(ops))
                if tw._store[].decl_position.get(UInt64(d.index)) != s.decl_position.get(i):
                    # The target's segment gained declarations since the prefix: positions, and so version vectors
                    # and parents, would change meaning. The coordinator orders such commits otherwise.
                    raise _workspace(String("declaration ", i, " would move from position ", s.decl_position.get(i), " in its segment"))
                tr.add(t, d.index)
            elif t == T_THEORY:
                ops.clear()
                var start = s.thy_vector.get(i)
                for k in range(Int(s.thy_count.get(i))):
                    var g = s.thy_ops.get(start + UInt64(2 * k))
                    var c = s.thy_ops.get(start + UInt64(2 * k + 1))
                    # A count names the declaration at that position; an own declaration's position may differ in the target.
                    var probe = Probe.none()
                    var d = s.find_decl_at(g, c, s.counts[T_DECL], probe)
                    if d != NONE and d >= p.counts[T_DECL]:
                        c = tw._store[].decl_position.get(UInt64(tr.index(T_DECL, d)))
                    ops.append(tr.index(T_SEGMENT, g))
                    ops.append(c)
                var ambient = TheoryId(tr.index(T_THEORY, s.thy_ambient.get(i)))
                tr.add(t, tw.intern_theory(Span(ops), s.thy_kind.get(i), ambient, budget).index)
            else:
                ops.clear()
                for k in range(s.proof_count(i)):
                    ops.append(s.proof_op(i, k))
                var rule = s.prf_rule.get(i)
                _translate_layout(proof_layout(rule), ops, tr)
                var pr = tw.intern_proof(rule, Span(ops), NodeId(tr.index(T_NODE, s.prf_conclusion.get(i))),
                                         HSetId(tr.index(T_HSET, s.prf_hyps.get(i))), DSetId(tr.index(T_DSET, s.prf_deps.get(i))),
                                         CtxId(tr.index(T_CONTEXT, s.prf_context.get(i))), TheoryId(tr.index(T_THEORY, s.prf_signature.get(i))),
                                         TheoryId(tr.index(T_THEORY, s.prf_home.get(i))), budget)
                tr.add(t, pr.index)

    def _annotations(self, tr: Translation, mut facts: List[FactRow], mut answers: List[AnswerRow]) raises BankError:
        """The workspace's own facts and answers, re-keyed by the translation (TD1.12(6))."""
        ref s = self._store[]
        for f in range(Int(s.prefix.facts), Int(s.fact_count)):
            var i = UInt64(f)
            facts.append(FactRow(tr.index(T_NODE, s.fact_term.get(i)), tr.index(T_THEORY, s.fact_signature.get(i)),
                                 tr.index(T_NODE, s.fact_type.get(i)), tr.index(T_THEORY, s.fact_home.get(i)),
                                 tr.index(T_CONTEXT, s.fact_scope.get(i)), tr.index(T_DSET, s.fact_locals.get(i)),
                                 tr.index(T_DSET, s.fact_sorted_tvars.get(i)), s.fact_flags.get(i),
                                 s.fact_weight.get(i)))
        for a in range(Int(s.prefix.answers), Int(s.ans_count)):
            var i = UInt64(a)
            var kind = s.ans_kind.get(i)
            var tables = answer_tables(kind)
            var fields = InlineArray[UInt32, 4](fill=NONE)
            fields[0] = s.ans_a.get(i)
            fields[1] = s.ans_b.get(i)
            fields[2] = s.ans_c.get(i)
            fields[3] = s.ans_value.get(i)
            for k in range(4):
                if tables[k] >= 0:
                    fields[k] = tr.index(tables[k], fields[k])
            if kind == ANSWER_BINDING and fields[3] != NONE:
                fields[3] = (tr.index(T_DECL, fields[3] >> 4) << 4) | (fields[3] & 15)
            answers.append(AnswerRow(kind, fields[0], fields[1], fields[2], fields[3], s.ans_flags.get(i), s.ans_weight.get(i)))

    def _into(self, target: ArcPointer[_DagStore], mut tw: DagWriter, base: Bool, mut budget: Budget) raises BankError -> Translation:
        """Replay, re-key and publish once; on failure roll the target back to its state at the start (TD1.12(6)).

        The whole call is inside a reader epoch, since it reads parents' memory other writers may retire, and the
        target's index merges are held, so that a rollback only reopens segments and never undoes a merge."""
        ref ts = target[]
        var m = ts.take_mark()
        var segments = len(ts.seg_decls)
        var tr = Translation(self._store[].prefix.counts)
        var undo = List[UInt32]()
        var locked = False
        var facts_before = ts.fact_count
        var answers_before = ts.ans_count
        var here = 0
        var slot = self._store[].enter_epoch(UInt64(Int(Pointer(to=here))) >> 6)
        ts.hold_merges()
        try:
            ref s = self._store[]
            for t in range(TABLES):
                if s.counts[t] > s.prefix.counts[t]:
                    ts.check_capacity(t, UInt64(s.counts[t] - s.prefix.counts[t]))
            self._replay(tw, tr, budget, undo)
            var facts = List[FactRow]()
            var answers = List[AnswerRow]()
            self._annotations(tr, facts, answers)
            if len(facts) > 0 or len(answers) > 0:
                ts.lock()
                locked = True
                facts_before = ts.fact_count
                answers_before = ts.ans_count
                ts.ensure_annotations(len(facts), len(answers))
                add_annotations(target, facts, answers, ts.counts.copy())
            # Rows first, then the record with the new annotation counts, so no view sees a fact before its rows.
            _ = tw.publish()
            if locked:
                try:
                    ts.push_record()  # its room was reserved by ensure_annotations: it cannot fail
                except:
                    pass
                ts.unlock()
            ts.release_merges()
            self._store[].leave_epoch(slot)
            return tr^
        except e:
            if locked:
                ts.restore_annotations(facts_before, answers_before)
                ts.unlock()
            if base or ts.children() > 1:
                # Restore the counts; the stale index slots are harmless (TD1.13) and no open sibling's lookup
                # sees slots move. Declarations appended to existing segments raised their counts: recount them.
                ts.restore_rows(m, segments)
                for k in range(len(undo)):
                    var g = Int(undo[k])
                    if g < len(ts.seg_decls):
                        ts.seg_decls[g] = _recount(ts, UInt32(g))
            else:
                ts.truncate_to(m, False)
            ts.release_merges()
            self._store[].leave_epoch(slot)
            raise e^

    def commit(var self, mut target: DagWriter, mut budget: Budget) raises BankError -> Translation:
        """Commit into the base: append the rows, deduplicated, re-key the facts and answers, publish once (TD1.12(6)).

        The appended rows lie above the base's marks until checks run in the base pass them: a commit rechecks.

        Args:
            target: The base's writer; the workspace's parent must be the base.
            budget: Charged by each row's interning.

        Returns:
            The id translation: the identity below the prefix.

        Raises:
            BankError: `WORKSPACE`, changing nothing, for another target, an open child, or rows not all verified and
                decided; on any later failure the base is rolled back to its state before the commit and the error raised.
        """
        self._check_commit(UInt64(Int(Pointer(to=target._store[]))))
        var store = target._store.copy()
        var tr = self._into(store, target, True, budget)
        return tr^

    def commit(var self, mut target: Workspace, mut budget: Budget) raises BankError -> Translation:
        """Commit into the parent workspace, as `commit` into the base does; a failure truncates the target back.

        Args:
            target: The parent workspace.
            budget: Charged by each row's interning.

        Returns:
            The id translation.

        Raises:
            BankError: As the base `commit`. A truncation of the parent while this workspace was open is no bar:
                item 4 lets one go only to a mark taken after this workspace was made, which keeps its prefix.
        """
        self._check_commit(UInt64(Int(Pointer(to=target._store[]))))
        var store = target._store.copy()
        var tr = self._into(store, target._writer, False, budget)
        return tr^


def _recount(s: _DagStore, g: UInt32) raises BankError -> UInt32:
    """A base segment's declaration count from its declarations below the count."""
    var probe = Probe.none()
    var n = s.counts[T_DECL]
    var c: UInt32 = 0
    while s.find_decl_at(g, c + 1, n, probe) != NONE:
        c += 1
    return c
