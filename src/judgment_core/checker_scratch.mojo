"""The checker's pooled scratch arena.

A `Scratch` holds every temporary of a check in bump areas: rebuilt nodes
and their operand column, a byte pool for rebuilt literals, scratch sets
and theory vectors, explicit stacks, memo tables, the fact log and the
refusal log. Every reference into an area is an index, checked against
the area before use (CG3, G5). An area grows by doubling only when a push
does not fit, and never beyond `ScratchLimits.max_bytes`: a row that would
need more is refused with `CAPACITY`. `reset` and `truncate` keep every
area's capacity, so a warmed scratch allocates nothing per row (KC1.13).

Memo tables use open addressing over exact keys and are cleared in O(1)
by a generation stamp (KC1.3, item 5). The row memo is cleared whenever a
row's temporaries are truncated, so no memo entry outlives the scratch
nodes it names.
"""
from fp.adt import GraphScratch
from fp.effects import ThreadTransferable

from .checker_base import (
    Answer, CheckFail, Fact, Info, Ref, Refusal, RefusalKind, NONE, DETAIL_SCRATCH, DETAIL_BUDGET, fail,
)


@always_inline
def charge_steps(mut steps: UInt64, mut charged: UInt64, n: UInt64) raises CheckFail:
    """Charge units of work against a step counter pair (G3, KC1.10).

    Args:
        steps: The units still allowed.
        charged: The units charged since the last reset.
        n: The units to charge.

    Raises:
        CheckFail: `LIMIT` when `n` exceeds `steps`.
    """
    if n > steps:
        charged += steps
        steps = 0
        raise fail(RefusalKind.LIMIT, DETAIL_BUDGET)
    steps -= n
    charged += n


@fieldwise_init
struct ScratchLimits(ImplicitlyCopyable, TrivialRegisterPassable):
    """A scratch's first and greatest size."""

    var initial_bytes: UInt64
    """The size a new scratch reserves."""
    var max_bytes: UInt64
    """The size no scratch exceeds."""


@fieldwise_init
struct SNode(ImplicitlyCopyable, TrivialRegisterPassable):
    """A scratch node: the shape of a DAG node, with children that are references (KC1.8, item 2)."""

    var head: UInt32
    """Its head."""
    var arity: UInt32
    """Its child count."""
    var start: UInt32
    """Its first child in the scratch operand column."""
    var loose: UInt32
    """Its loose bound."""
    var payload: UInt64
    """Its payload: a `POOL` row, or a scratch byte string when `spooled`."""
    var shash: UInt64
    """Its structural hash."""
    var flags: UInt8
    """Its flags."""
    var spooled: UInt8
    """1 when the payload is a scratch byte string."""


@fieldwise_init
struct ScratchMark(ImplicitlyCopyable, TrivialRegisterPassable):
    """The extents of a scratch's areas at one moment."""

    var nodes: Int
    """Scratch nodes."""
    var ops: Int
    """Scratch operands."""
    var spans: Int
    """Scratch byte strings."""
    var bytes: Int
    """Scratch bytes."""
    var sets: Int
    """Scratch sets."""
    var set_words: Int
    """Sealed scratch set items."""
    var facts: Int
    """Fact-log entries."""
    var answers: Int
    """Answer-log entries."""
    var infos: Int
    """Scratch infos."""


def _mix(a: UInt64, b: UInt64) -> UInt64:
    # SplitMix64's finalizer over both keys; independent of the `weak_hash` build, since the
    # memo decides by exact keys and its hash affects only speed.
    var z = a * 0x9E3779B97F4A7C15 + b
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
    z = (z ^ (z >> 27)) * 0x94D049BB133111EB
    return z ^ (z >> 31)


struct MemoTable(Movable, Sized):
    """An open-addressing map from exact pairs of words to a word, cleared in O(1) (KC1.3, item 5)."""

    var _a: List[UInt64]
    var _b: List[UInt64]
    var _v: List[UInt64]
    var _stamp: List[UInt32]
    var _gen: UInt32
    var _used: Int

    def __init__(out self, slots: Int):
        """Make an empty table.

        Args:
            slots: A power of two.
        """
        self._a = List[UInt64](length=slots, fill=0)
        self._b = List[UInt64](length=slots, fill=0)
        self._v = List[UInt64](length=slots, fill=0)
        self._stamp = List[UInt32](length=slots, fill=0)
        self._gen = 1
        self._used = 0

    def clear(mut self):
        """Empty the table, keeping its capacity."""
        self._gen += 1
        self._used = 0
        if self._gen == 0:
            for i in range(len(self._stamp)):
                self._stamp[i] = 0
            self._gen = 1

    def __len__(self) -> Int:
        """Count the entries.

        Returns:
            The count.
        """
        return self._used

    def get(self, a: UInt64, b: UInt64) -> UInt64:
        """Find a key's value.

        Args:
            a: The key's first word.
            b: Its second word.

        Returns:
            The value, or `UInt64.MAX` when absent.
        """
        var mask = len(self._a) - 1
        var i = Int(_mix(a, b)) & mask
        while self._stamp[i] == self._gen:
            if self._a[i] == a and self._b[i] == b:
                return self._v[i]
            i = (i + 1) & mask
        return UInt64.MAX

    def put(mut self, a: UInt64, b: UInt64, v: UInt64):
        """Set a key's value.

        Args:
            a: The key's first word.
            b: Its second word.
            v: The value, not `UInt64.MAX`.
        """
        if (self._used + 1) * 3 > len(self._a) * 2:
            self._grow()
        var mask = len(self._a) - 1
        var i = Int(_mix(a, b)) & mask
        while self._stamp[i] == self._gen:
            if self._a[i] == a and self._b[i] == b:
                self._v[i] = v
                return
            i = (i + 1) & mask
        self._stamp[i] = self._gen
        self._a[i] = a
        self._b[i] = b
        self._v[i] = v
        self._used += 1

    def _grow(mut self):
        var n = len(self._a)
        var a = List[UInt64](length=2 * n, fill=0)
        var b = List[UInt64](length=2 * n, fill=0)
        var v = List[UInt64](length=2 * n, fill=0)
        var st = List[UInt32](length=2 * n, fill=0)
        swap(a, self._a)
        swap(b, self._b)
        swap(v, self._v)
        swap(st, self._stamp)
        var gen = self._gen
        self._gen = 1
        self._used = 0
        for i in range(n):
            if st[i] == gen:
                self.put(a[i], b[i], v[i])

    def bytes(self) -> UInt64:
        """Measure the table.

        Returns:
            Its bytes.
        """
        return UInt64(len(self._a)) * 28


@fieldwise_init
struct Frame(ImplicitlyCopyable, TrivialRegisterPassable):
    """One step of the construction engine's explicit stack (G2)."""

    var kind: UInt8
    """The step: visit, build, memo, β or apply."""
    var job: UInt32
    """The job it belongs to."""
    var node: Ref
    """The node."""
    var depth: UInt32
    """The binder depth."""
    var count: UInt32
    """The children or arguments it consumes."""


@fieldwise_init
struct Job(ImplicitlyCopyable, TrivialRegisterPassable):
    """A rebuild the engine runs: its kind and its parameters."""

    var kind: UInt8
    """The job's kind."""
    var value: Ref
    """`INSTANTIATE`'s value."""
    var local: UInt64
    """`ABSTRACT`'s local, a `LOCAL` row."""
    var amount: UInt32
    """`SHIFT`'s amount."""
    var map_start: UInt32
    """Where the job's substitution pairs start in the scratch word stack."""
    var map_count: UInt32
    """How many pairs: type variables first, then locals."""
    var type_pairs: UInt32
    """How many of the pairs replace type variables."""


struct Scratch(Movable, ThreadTransferable):
    """A pooled arena that holds every temporary of a check (KC1.3); moved, never copied."""

    var limits: ScratchLimits
    """Its limits."""
    var temporary_bytes: UInt64
    """Live workspace reserved by scoped computations outside the pooled areas."""
    var nodes: List[SNode]
    """Rebuilt nodes."""
    var ops: List[Ref]
    """Their children."""
    var _slots: List[UInt32]
    var _slot_stamp: List[UInt32]
    var _slot_gen: UInt32
    var _slot_used: Int
    var spans: List[UInt64]
    """Scratch byte strings: `start << 32 | length`."""
    var span_fnv: List[UInt64]
    """Their `fnv1a64`."""
    var _span_heads: Dict[UInt64, Int]
    var _span_next: List[Int]
    var bytes: List[UInt8]
    """Their bytes."""
    var sets: List[UInt64]
    """Scratch sets and theory vectors: `start << 32 | count` into `set_words`."""
    var set_words: List[UInt64]
    """A stack of words for set and vector computations."""
    var sealed: List[UInt64]
    """The items of sealed scratch sets and vectors."""
    var infos: List[Info]
    """What the checker has established about nodes, in scratch."""
    var memo: MemoTable
    """The row memo: engine results and infos, cleared with each truncation."""
    var chunk: MemoTable
    """The chunk memo of facts that passing rows established (KC1.3, item 6)."""
    var facts: List[Fact]
    """The fact log."""
    var indexed_facts: Int
    """Leading fact-log entries already indexed by the constructor in this scratch's chunk memo."""
    var answers: List[Answer]
    """The answer log: per-type snapshot answers the checks established (Definition LC-13)."""
    var answer_sets: List[List[UInt64]]
    """The item sets of computed answers that no `DSET` row holds yet, for a producer to intern (`checker_answers`)."""
    var refusals: List[Refusal]
    """The refusal log."""
    var frames: List[Frame]
    """The engine's step stack."""
    var values: List[Ref]
    """The engine's value stack."""
    var jobs: List[Job]
    """The engine's jobs."""
    var map_index: MemoTable
    """Exact substitution keys by twice the job id, plus one for locals; rule validation uses the high-bit namespace."""
    var graph_visit_scratch: GraphScratch[UInt8]
    """Reusable generation-stamped visited set for non-reentrant leaf DAG traversals."""
    var refs: List[Ref]
    """A stack of references for callers' temporaries."""
    var sort_buffer: List[UInt64]
    """Reusable merge and word-sort storage, empty between sorts."""
    var envs: List[UInt64]
    """Binder environments: parent, type, depth and ancestor jump; environment 0 is empty."""
    var comp: UInt64
    """A counter that names each standalone computation, so that its memo entries are its own."""
    var words: List[UInt64]
    """A stack of words for callers' temporaries."""
    var ids: List[UInt32]
    """A buffer for the children of a lookup."""
    var wbuf: List[UInt64]
    """A buffer for the items of a set or theory lookup."""
    var lit: List[UInt8]
    """A buffer for literal encodings."""
    var steps: UInt64
    """The units still allowed."""
    var charged: UInt64
    """The units charged since the last reset."""
    var below_node: UInt32
    """Lookups find nodes below this id: the checked row's bound (KC1.2, item 6)."""
    var below_pool: UInt32
    """Lookups find pooled strings below this id."""
    var below_hset: UInt32
    """Lookups find hypothesis sets below this id."""
    var below_dset: UInt32
    """Lookups find dependency sets below this id."""
    var below_theory: UInt32
    """Lookups find theories below this id."""
    var below_local: UInt32
    """Lookups find locals below this id."""
    var row: UInt64
    """The row being checked."""
    var produce: Bool
    """Produce mode: the rules compute a row's stored fields into the `out_*` areas instead of comparing them."""
    var out_ops: List[UInt32]
    """Produce mode: the row's operands, in its kind's layout."""
    var out_conclusion: UInt64
    """Produce mode: the conclusion, possibly a scratch node."""
    var out_hyps: List[UInt64]
    """Produce mode: Γ, sorted and deduplicated node references."""
    var out_locals: List[UInt64]
    """Produce mode: V, sorted tagged local items."""
    var out_deps: List[UInt64]
    """Produce mode: the dependency set, sorted tagged items."""
    var out_home: UInt64
    """Produce mode: the home, a theory reference."""
    var out_site_entry: UInt32
    """Produce mode, a natural-deduction row: its site's entry frame (Definition LC-9)."""
    var out_site_theory: UInt64
    """Produce mode, a natural-deduction row: its site's theory; the site is the entry frame rebased to it."""

    def __init__(out self, limits: ScratchLimits):
        """Make a scratch.

        Args:
            limits: Its limits.
        """
        self.limits = limits
        self.temporary_bytes = 0
        # The first sizes cover a typical chunk's high-water mark, so a new scratch
        # reserves each area once instead of growing it from empty (KC1.13).
        var n = 256
        self.nodes = List[SNode](capacity=n)
        self.ops = List[Ref](capacity=2 * n)
        self._slots = List[UInt32](length=2 * n, fill=0)
        self._slot_stamp = List[UInt32](length=2 * n, fill=0)
        self._slot_gen = 1
        self._slot_used = 0
        self.spans = List[UInt64]()
        self.span_fnv = List[UInt64]()
        self._span_heads = Dict[UInt64, Int]()
        self._span_next = List[Int]()
        self.bytes = List[UInt8]()
        self.sets = List[UInt64](capacity=64)
        self.set_words = List[UInt64](capacity=128)
        self.sealed = List[UInt64](capacity=128)
        self.infos = List[Info](capacity=64)
        self.memo = MemoTable(2 * n)
        self.chunk = MemoTable(8 * n)
        self.facts = List[Fact](capacity=4 * n)
        self.indexed_facts = 0
        self.answers = List[Answer]()
        self.answer_sets = List[List[UInt64]]()
        self.refusals = List[Refusal]()
        self.frames = List[Frame](capacity=n)
        self.values = List[Ref](capacity=n)
        self.jobs = List[Job](capacity=64)
        self.map_index = MemoTable(2 * n)
        self.graph_visit_scratch = GraphScratch[UInt8]()
        self.refs = List[Ref](capacity=n)
        self.sort_buffer = List[UInt64]()
        self.envs = List[UInt64](capacity=n)
        self.comp = 0
        self.words = List[UInt64](capacity=n)
        self.ids = List[UInt32](capacity=64)
        self.wbuf = List[UInt64](capacity=64)
        self.lit = List[UInt8]()
        self.steps = UInt64.MAX
        self.charged = 0
        self.below_node = 0
        self.below_pool = 0
        self.below_hset = 0
        self.below_dset = 0
        self.below_theory = 0
        self.below_local = 0
        self.row = 0
        self.produce = False
        self.out_ops = List[UInt32]()
        self.out_conclusion = 0
        self.out_hyps = List[UInt64]()
        self.out_locals = List[UInt64]()
        self.out_deps = List[UInt64]()
        self.out_home = 0
        self.out_site_entry = 0
        self.out_site_theory = 0

    def reset(mut self):
        """Empty every area, keeping the capacity (KC1.3, item 2)."""
        self.temporary_bytes = 0
        self.nodes.clear()
        self.ops.clear()
        self._clear_slots()
        self.spans.clear()
        self.span_fnv.clear()
        self._span_heads.clear()
        self._span_next.clear()
        self.bytes.clear()
        self.sets.clear()
        self.set_words.clear()
        self.sealed.clear()
        self.infos.clear()
        self.memo.clear()
        self.chunk.clear()
        self.facts.clear()
        self.indexed_facts = 0
        self.answers.clear()
        self.answer_sets.clear()
        self.refusals.clear()
        self.frames.clear()
        self.values.clear()
        self.jobs.clear()
        self.map_index.clear()
        self.graph_visit_scratch.clear()
        self.refs.clear()
        self.sort_buffer.clear()
        self.envs.clear()
        self.comp = 0
        self.words.clear()
        self.charged = 0
        self.produce = False
        self.out_ops.clear()
        self.out_hyps.clear()
        self.out_locals.clear()
        self.out_deps.clear()

    def mark(self) -> ScratchMark:
        """Record the areas' extents.

        Returns:
            The mark.
        """
        return ScratchMark(
            len(self.nodes), len(self.ops), len(self.spans), len(self.bytes), len(self.sets), len(self.sealed),
            len(self.facts), len(self.answers), len(self.infos),
        )

    def truncate(mut self, m: ScratchMark):
        """Drop everything allocated after a mark, and clear the row memo and the stacks.

        Args:
            m: A mark of this scratch, taken since its last reset.
        """
        self.temporary_bytes = 0
        self.nodes.shrink(m.nodes)
        self.ops.shrink(m.ops)
        # Restore bucket heads before a truncated span id can be reused.
        for i in range(len(self.spans) - 1, m.spans - 1, -1):
            var previous = self._span_next[i]
            if previous < 0:
                _ = self._span_heads.pop(self.span_fnv[i], -1)
            else:
                self._span_heads[self.span_fnv[i]] = previous
        self._span_next.shrink(m.spans)
        self.spans.shrink(m.spans)
        self.span_fnv.shrink(m.spans)
        self.bytes.shrink(m.bytes)
        self.sets.shrink(m.sets)
        self.sealed.shrink(m.set_words)
        self.set_words.clear()
        self.facts.shrink(m.facts)
        if self.indexed_facts > m.facts:
            self.chunk.clear()
            self.indexed_facts = 0
        self.answers.shrink(m.answers)
        self.infos.shrink(m.infos)
        self.memo.clear()
        if m.nodes == 0:
            self._clear_slots()
        self.frames.clear()
        self.values.clear()
        self.jobs.clear()
        self.map_index.clear()
        self.graph_visit_scratch.clear()
        self.refs.clear()
        self.sort_buffer.clear()
        self.envs.clear()
        self.words.clear()

    def _used_bytes(self) -> UInt64:
        var n = UInt64(len(self.nodes)) * 40 + UInt64(len(self.ops)) * 8 + UInt64(self._slot_used) * 16
        n += UInt64(len(self.bytes)) + UInt64(len(self.set_words) + len(self.sealed)) * 8 + UInt64(len(self.sets)) * 8
        n += UInt64(len(self.infos)) * 56 + UInt64(len(self.memo)) * 42 + UInt64(len(self.chunk)) * 42
        n += UInt64(len(self.facts)) * 56 + UInt64(len(self.frames)) * 32 + UInt64(len(self.values)) * 8
        n += UInt64(len(self.refs)) * 8 + UInt64(len(self.words)) * 8
        n += UInt64(len(self.sort_buffer)) * 8
        n += UInt64(len(self.envs)) * 8
        n += UInt64(len(self.spans)) * 24 + UInt64(len(self._span_heads)) * 32
        n += UInt64(len(self.map_index)) * 42
        n += UInt64(len(self.graph_visit_scratch)) * 60
        return n + self.temporary_bytes

    def graph_visit_budget(self, extra_per_visit: UInt64 = 0) raises CheckFail -> UInt64:
        """Maximum distinct nodes a leaf graph walk may visit within `ScratchLimits.max_bytes` (G4).

        Args:
            extra_per_visit: Extra bytes per visited node (for example, 8 when appending to `words`).

        Returns:
            The maximum allowed visit count before refusing with `CAPACITY`.

        Raises:
            CheckFail: `CAPACITY` when the scratch is already over its limit.
        """
        var used = self._used_bytes()
        if used > self.limits.max_bytes:
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
        var per = UInt64(60) + extra_per_visit
        return (self.limits.max_bytes - used) // per

    def room(self, extra: UInt64 = 0) raises CheckFail:
        """Refuse when the areas in use exceed `max_bytes` (KC1.3, item 3).

        Args:
            extra: Additional temporary storage owned by the current computation.

        Raises:
            CheckFail: `CAPACITY`.
        """
        var used = self._used_bytes()
        if used > self.limits.max_bytes or extra > self.limits.max_bytes - used:
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)

    def reserve_temporary(mut self, bytes: UInt64) raises CheckFail:
        """Reserve bounded temporary workspace, restored by its computation on every exit.

        Args:
            bytes: Additional workspace, including its index and container overhead.

        Raises:
            CheckFail: `CAPACITY` when the reservation exceeds the scratch limit.
        """
        self.room(bytes)
        self.temporary_bytes += bytes

    @always_inline
    def charge(mut self, n: UInt64) raises CheckFail:
        """Charge units of work (G3, KC1.10).

        Args:
            n: The units.

        Raises:
            CheckFail: `LIMIT` when they exceed what remains.
        """
        charge_steps(self.steps, self.charged, n)

    # ------------------------------------------------------------- node interning

    def _clear_slots(mut self):
        self._slot_gen += 1
        self._slot_used = 0
        if self._slot_gen == 0:
            for i in range(len(self._slot_stamp)):
                self._slot_stamp[i] = 0
            self._slot_gen = 1

    def find_node(self, key: UInt64, head: UInt32, payload: UInt64, spooled: UInt8, start: Int) -> Int:
        """Find the scratch node with this content.

        Args:
            key: The content's key (`scratch_key`).
            head: Its head.
            payload: Its payload.
            spooled: Whether the payload is a scratch byte string.
            start: Its children are `refs[start:]`.

        Returns:
            The node's index, or -1.
        """
        var mask = len(self._slots) - 1
        var i = Int(_mix(key, 0)) & mask
        while self._slot_stamp[i] == self._slot_gen:
            var c = Int(self._slots[i]) - 1
            if c < len(self.nodes):
                ref n = self.nodes[c]
                if n.head == head and n.payload == payload and n.spooled == spooled and Int(n.arity) == len(self.refs) - start:
                    var same = True
                    for k in range(Int(n.arity)):
                        if self.ops[Int(n.start) + k] != self.refs[start + k]:
                            same = False
                            break
                    if same:
                        return c
            i = (i + 1) & mask
        return -1

    def add_node(mut self, key: UInt64, node: SNode, start: Int) raises CheckFail -> Int:
        """Append a scratch node and index it; the caller has found no equal node.

        Args:
            key: The content's key.
            node: The node; its `start` and `arity` are set here.
            start: Its children are `refs[start:]`.

        Returns:
            Its index.

        Raises:
            CheckFail: `CAPACITY`.
        """
        var count = len(self.refs) - start
        if UInt64(len(self.ops)) + UInt64(count) >= UInt64(UInt32.MAX) or len(self.nodes) >= Int(Int32.MAX):
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
        var n = node
        n.start = UInt32(len(self.ops))
        n.arity = UInt32(count)
        for k in range(count):
            self.ops.append(self.refs[start + k])
        var index = len(self.nodes)
        self.nodes.append(n)
        if (self._slot_used + 1) * 4 > len(self._slots) * 3:
            self._grow_slots()
        self._insert_slot(key, index)
        self.room()
        return index

    def _insert_slot(mut self, key: UInt64, index: Int):
        var mask = len(self._slots) - 1
        var i = Int(_mix(key, 0)) & mask
        while self._slot_stamp[i] == self._slot_gen and Int(self._slots[i]) - 1 < len(self.nodes):
            i = (i + 1) & mask
        if self._slot_stamp[i] != self._slot_gen:
            self._slot_used += 1
        self._slot_stamp[i] = self._slot_gen
        self._slots[i] = UInt32(index + 1)

    def _grow_slots(mut self):
        var n = len(self._slots)
        var old = List[UInt32](length=2 * n, fill=0)
        var old_stamp = List[UInt32](length=2 * n, fill=0)
        swap(old, self._slots)
        swap(old_stamp, self._slot_stamp)
        var gen = self._slot_gen
        self._slot_gen = 1
        self._slot_used = 0
        for i in range(n):
            if old_stamp[i] == gen:
                var c = Int(old[i]) - 1
                if c < len(self.nodes):
                    self._insert_slot(self._node_key(c), c)

    def _node_key(self, c: Int) -> UInt64:
        ref n = self.nodes[c]
        return scratch_key(n.head, n.payload, n.spooled, Span(self.ops)[Int(n.start) : Int(n.start + n.arity)])

    # -------------------------------------------------------------- byte strings

    def add_span(mut self, fnv: UInt64) raises CheckFail -> UInt64:
        """Append the bytes of `lit` as a scratch byte string, or find an equal one.

        Args:
            fnv: Their `fnv1a64`.

        Returns:
            Its index.

        Raises:
            CheckFail: `CAPACITY`.
        """
        var i = self._span_heads.get(fnv, -1)
        while i >= 0:
            if Int(self.spans[i] & 0xFFFF_FFFF) == len(self.lit):
                var start = Int(self.spans[i] >> 32)
                var same = True
                for k in range(len(self.lit)):
                    if self.bytes[start + k] != self.lit[k]:
                        same = False
                        break
                if same:
                    return UInt64(i)
            i = self._span_next[i]
        var start = len(self.bytes)
        if UInt64(start) + UInt64(len(self.lit)) > UInt64(UInt32.MAX) or UInt64(len(self.spans)) >= UInt64(UInt32.MAX):
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
        self.room(UInt64(len(self.lit)) + 56)
        for k in range(len(self.lit)):
            self.bytes.append(self.lit[k])
        self.spans.append((UInt64(start) << 32) | UInt64(len(self.lit)))
        self.span_fnv.append(fnv)
        self._span_next.append(self._span_heads.get(fnv, -1))
        self._span_heads[fnv] = len(self.spans) - 1
        self.room()
        return UInt64(len(self.spans) - 1)

    # ------------------------------------------------------------- sets and vectors

    def add_set(mut self, start: Int) raises CheckFail -> UInt64:
        """Seal the words pushed on `set_words` since `start` as a scratch set or vector, and pop them.

        Args:
            start: Where its items start in `set_words`.

        Returns:
            Its index.

        Raises:
            CheckFail: `CAPACITY`.
        """
        var at = len(self.sealed)
        for i in range(start, len(self.set_words)):
            self.sealed.append(self.set_words[i])
        self.sets.append((UInt64(at) << 32) | UInt64(len(self.set_words) - start))
        self.set_words.shrink(start)
        self.room()
        return UInt64(len(self.sets) - 1)

    def set_start(self, i: Int) -> Int:
        """Read where a scratch set's items start.

        Args:
            i: The set's index.

        Returns:
            The position in `sealed`.
        """
        return Int(self.sets[i] >> 32)

    def set_count(self, i: Int) -> Int:
        """Read a scratch set's item count.

        Args:
            i: The set's index.

        Returns:
            The count.
        """
        return Int(self.sets[i] & 0xFFFF_FFFF)


def scratch_key(head: UInt32, payload: UInt64, spooled: UInt8, children: Span[Ref, _]) -> UInt64:
    """Fold a scratch node's content into the key of the scratch's own index.

    Args:
        head: Its head.
        payload: Its payload.
        spooled: Whether the payload is a scratch byte string.
        children: Its children.

    Returns:
        The key.
    """
    var h = _mix(UInt64(head), payload ^ (UInt64(spooled) << 62))
    for c in children:
        h = _mix(h, c)
    return h
