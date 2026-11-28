"""The shared storage of one bank: every table's columns, the log, the index segments and the watermark records.

One `_DagStore` lives in one heap box behind an `ArcPointer`, created once
and never re-boxed (TD1.13). The writer appends rows; readers read only
what a publication counter covers (TD1.3, TD1.4). The fields that readers
use are columns and indexes, whose storage never moves; the writer-side
counters are never read by a view.
"""
from std.atomic import Atomic, Ordering
from std.collections import Array as InlineArray
from ..budget import Budget
from ..errors import BankError, BankErrorKind
from .column import charge, Bytes, Col8, Col16, Col32, Col64, Column, Ops32, Ops64
from .ids import (
    DagLimits, NONE, TABLES, T_ANSWER, T_CONTEXT, T_DECL, T_DSET, T_FACT, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL,
    T_PROOF, T_SEGMENT, T_THEORY, finish_key, fold,
)
from std.memory import ArcPointer, Pointer
from .index import KeySource, Probe, SegmentIndex, _MAX_SEGMENTS
from .kinds import (
    ANSWER_ACU_OPERATORS, ANSWER_AFTER, ANSWER_BINDING, ANSWER_CARRIER, ANSWER_CLOSURE, ANSWER_ENTAILS, ANSWER_INCLUDES,
    ANSWER_JOIN, ANSWER_MEMBER, ANSWER_SIGNATURE, ANSWER_WITNESS, DECL_CLASS_RELATION, DECL_INSTANCE, ENTRY_ASSUME, LITERAL_LAWS, LITERAL_OPS,
)
from .spill import SpillFile


comptime _WS_SEGMENTS = 300
"""Index segments laid out in a workspace: from 2⁸ ids doubling to `segment_rows`, then that many each."""
comptime _PUB = 8
"""Published lengths: the seven operand columns, then the literal count."""
comptime _PUB_LITS = 7
comptime _OPS = 7
"""Operand columns: the pool's bytes and six operand runs."""
comptime _TRUNC = 4
"""Words per truncation record."""
comptime _K_POOL_INDEX = 0
comptime _K_HEAD_BY_DECL = 1
comptime _K_NODE_INDEX = 2
comptime _K_LOCAL_INDEX = 3
comptime _K_CTX_INDEX = 4
comptime _K_HSET_INDEX = 5
comptime _K_DSET_INDEX = 6
comptime _K_DECL_BY_NAME = 7
comptime _K_DECL_BY_POSITION = 8
comptime _K_DECL_BY_CLASS = 9
comptime _K_DECL_BY_KIND = 10
comptime _K_THY_INDEX = 11
comptime _K_PRF_INDEX = 12
comptime _K_FACT_INDEX = 13
comptime _K_ANS_INDEX = 14
comptime _INDEXES = 15
"""The indexes, `_K_` codes 0 to 14, in field order; the first `_ROW_INDEXES` index the sequenced tables."""
comptime _ROW_INDEXES = 13
"""The indexes of the sequenced tables; `_K_FACT_INDEX` and `_K_ANS_INDEX` follow."""
comptime _INDEX_TABLE: InlineArray[Int, _INDEXES] = [
    T_POOL, T_HEAD, T_NODE, T_LOCAL, T_CONTEXT, T_HSET, T_DSET, T_DECL, T_DECL, T_DECL, T_DECL, T_THEORY, T_PROOF, T_FACT, T_ANSWER,
]
"""The table each index holds rows of, by `_K_` code."""


struct Prefix(Copyable):
    """The parent rows a workspace lies over (TD1.12(1)): their sequence, counts, operand lengths at or above
    theirs, and annotation counts."""

    var seq: UInt64
    """The prefix's sequence number: rows below it."""
    var counts: InlineArray[UInt32, TABLES]
    """Each table's rows below it."""
    var lengths: InlineArray[UInt64, _PUB]
    """The operand columns' lengths and the literal count, as published: at least the prefix's."""
    var facts: UInt64
    """The verified facts visible."""
    var answers: UInt64
    """The verified answers visible."""

    def __init__(out self):
        """An empty prefix."""
        self.seq = 0
        self.counts = InlineArray[UInt32, TABLES](fill=0)
        self.lengths = InlineArray[UInt64, _PUB](fill=0)
        self.facts = 0
        self.answers = 0


struct WorkspaceMark(Copyable):
    """A workspace's state that `truncate` returns to (TD1.12(4))."""

    var token: UInt64
    """The workspace it belongs to."""
    var generation: UInt32
    """The generation when it was taken."""
    var seq: UInt64
    """The sequence number."""
    var counts: InlineArray[UInt32, TABLES]
    """Each table's count."""
    var big: InlineArray[UInt32, TABLES]
    """The counts at the last 2¹⁶ checkpoint."""
    var lengths: InlineArray[UInt64, _PUB]
    """The operand lengths and the literal count."""
    var cp_big: UInt64
    """The large checkpoints' length."""
    var cp_small: UInt64
    """The small checkpoints' length."""
    var cp_ops: UInt64
    """The operand checkpoints' length."""
    var records: UInt64
    """The watermark records."""
    var watermark: UInt64
    """The watermark."""
    var theory_mark: UInt64
    """The theory mark."""
    var refused: Bool
    """Whether the watermark stopped for good."""
    var refusal_seq: UInt64
    """Where it stopped."""
    var refusal_code: UInt32
    """Its refusal code."""
    var theory_refused: Bool
    """Whether the theory mark stopped for good."""
    var theory_refusal_seq: UInt64
    """Where it stopped."""
    var theory_refusal_code: UInt32
    """Its refusal code."""
    var facts: UInt32
    """The verified facts."""
    var answers: UInt32
    """The verified answers."""
    var children_made: UInt64
    """The children the workspace had made."""
    var bvar_head: UInt32
    """The bound-variable head, or `NONE`."""
    var local_head: UInt32
    """The local head, or `NONE`."""

    def __init__(out self):
        """An empty mark; `take_mark` fills it."""
        self.token = 0
        self.generation = 0
        self.seq = 0
        self.counts = InlineArray[UInt32, TABLES](fill=0)
        self.big = InlineArray[UInt32, TABLES](fill=0)
        self.lengths = InlineArray[UInt64, _PUB](fill=0)
        self.cp_big = 0
        self.cp_small = 0
        self.cp_ops = 0
        self.records = 0
        self.watermark = 0
        self.theory_mark = 0
        self.refused = False
        self.refusal_seq = 0
        self.refusal_code = 0
        self.theory_refused = False
        self.theory_refusal_seq = 0
        self.theory_refusal_code = 0
        self.facts = 0
        self.answers = 0
        self.children_made = 0
        self.bvar_head = NONE
        self.local_head = NONE



@always_inline
def _below(id: UInt32, count: UInt32) -> Bool:
    return id == NONE or id < count


def answer_tables(kind: UInt8) -> InlineArray[Int, 4]:
    """The tables of an answer's `a`, `b`, `c` and `value` by kind (TD1.6); -1 for a raw field. A `BINDING`
    value packs a declaration as `kind << 4 | op` and is mapped by its caller.

    Args:
        kind: The answer kind.

    Returns:
        Four table tags or -1.
    """
    var out = InlineArray[Int, 4](fill=-1)
    if kind == ANSWER_SIGNATURE:
        out[0] = T_THEORY
        out[3] = T_THEORY
    elif kind == ANSWER_AFTER:
        out[0] = T_DECL
        out[3] = T_THEORY
    elif kind == ANSWER_JOIN:
        out[0] = T_THEORY
        out[1] = T_THEORY
        out[3] = T_THEORY
    elif kind == ANSWER_INCLUDES:
        out[0] = T_THEORY
        out[1] = T_THEORY
    elif kind == ANSWER_CLOSURE:
        out[0] = T_DECL
        out[3] = T_DSET
    elif kind == ANSWER_MEMBER:
        out[0] = T_THEORY
        out[1] = T_NODE
        out[2] = T_NODE
        out[3] = T_DSET
    elif kind == ANSWER_WITNESS:
        out[0] = T_THEORY
        out[1] = T_NODE
        out[3] = T_DSET
    elif kind == ANSWER_ACU_OPERATORS:
        out[0] = T_THEORY
        out[1] = T_DECL
        out[3] = T_DSET
    elif kind == ANSWER_BINDING:
        out[0] = T_THEORY
        out[1] = T_NODE
    elif kind == ANSWER_CARRIER:
        out[0] = T_THEORY
        out[1] = T_NODE
        out[3] = T_DECL
    elif kind == ANSWER_ENTAILS:
        out[0] = T_THEORY
        out[1] = T_NODE
        out[2] = T_NODE
        out[3] = T_DSET
    return out^


@fieldwise_init
struct _Keys(KeySource, ImplicitlyCopyable):
    """The key of a row of one index, read from a store's rows."""

    var store: UInt64
    var which: Int

    def key_of(self, id: UInt32) raises BankError -> UInt64:
        """The row's key.

        Args:
            id: The row.

        Returns:
            Its key.

        Raises:
            BankError: `STORAGE` from reading the row.
        """
        return Pointer[_DagStore, MutUntrackedOrigin](unsafe_from_address=Int(self.store))[].row_key(self.which, id)


@fieldwise_init
struct CoreIds(ImplicitlyCopyable, TrivialRegisterPassable):
    """The rows of the core prefix that checks name directly (TD1.1, item 5; K1.4)."""

    var bvar: UInt32
    """The `bvar` head."""
    var local: UInt32
    """The `local` head."""
    var tvar: UInt32
    """The `tvar` head."""
    var app: UInt32
    """The `app` head."""
    var lam: UInt32
    """The `lam` head."""
    var let_: UInt32
    """The `let` head."""
    var arrow: UInt32
    """The arrow's head."""
    var eq: UInt32
    """The head of `eq`."""
    var imp: UInt32
    """The head of `imp`."""
    var forall_: UInt32
    """The head of `forall`."""
    var eq_decl: UInt32
    """The declaration of `eq`."""
    var propext: UInt32
    """The declaration of the axiom `propext`."""
    var prop: UInt32
    """The node of the type `Prop`."""
    var true_: UInt32
    """The node of `True`."""
    var false_: UInt32
    """The node of `False`."""
    var root: UInt32
    """The root theory."""
    var type_: UInt32
    """The head of `TYPE` (Definition Y-7): `ofClass` concludes `of_class_c(TYPE[τ])`."""
    var and_: UInt32
    """The head of `and`: the natural-deduction rules of ∧ build and read it."""
    var or_: UInt32
    """The head of `or`: the natural-deduction rules of ∨ build and read it."""

    @staticmethod
    def none() -> Self:
        """Ids not yet recorded: all `NONE`.

        Returns:
            The ids.
        """
        return Self(NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE, NONE)


comptime DECL_LIMIT: UInt64 = (UInt64(1) << 28) - 1
"""The most `DECL` rows: a declaration id fits the 28 bits of a `BINDING` answer's `kind << 4 | op`."""

comptime FORM_RUN: UInt8 = 255
"""A packed row whose variable part lies in an operand run."""

comptime RECORD = 5
"""Entries per watermark record."""

comptime Log = Column[DType.uint8, 16, 16]
"""The log of table tags, one per sequence number, with room for 2⁴⁰."""


@always_inline
def _unknown(what: StaticString, id: UInt64) -> BankError:
    return BankError(BankErrorKind.UNKNOWN_ID, String(what, " ", id, " is not below its table's count"))


struct _DagStore(Movable):
    """Every column, index and counter of one bank."""

    # ---------------------------------------------------------------- identity and publication
    var token: UInt64
    """The bank's identity token, distinct for every bank in a process."""
    var limits: DagLimits
    var index_capacity: UInt64
    """The ids an index can hold; the annotation tables are held to it."""
    var table_caps: InlineArray[UInt64, TABLES]
    """Each table's index capacity: `index_capacity` in the base, the prefix's count plus a workspace's span in one."""
    var committed: Atomic[UInt64]
    """The published sequence number: every row below it can be read."""
    var seq: UInt64
    """The writer's next sequence number."""
    var writer_taken: Bool

    # ---------------------------------------------------------------- the log and its checkpoints (TD1.1)
    var log: Log
    var cp_big: Col64
    """Every 2¹⁶ sequence numbers, the eleven table counts below it."""
    var cp_small: Col16
    """Every 2⁸ sequence numbers, the eleven counts' offsets from the previous 2¹⁶ checkpoint."""
    var cp_ops: Col64
    """At each 2⁸-row checkpoint, the seven operand columns' lengths: below them, operands belong to rows below it."""
    var counts: InlineArray[UInt32, TABLES]
    """The writer's table counts below `seq`."""
    var big: InlineArray[UInt32, TABLES]
    """The counts at the last 2¹⁶ checkpoint."""

    # ---------------------------------------------------------------- the watermark (TD1.5)
    var wm: Col64
    """Watermark records of 40 B: watermark, theory mark, FACT count, ANSWER count, flags (bit 0: the theory pass stopped)."""
    var wm_count: Atomic[UInt64]
    """The published record count."""
    var watermark: UInt64
    """The submitter's watermark; equal to the last record's."""
    var refused: Bool
    var refusal_seq: UInt64
    var refusal_code: UInt32
    var theory_mark: UInt64
    """Declaration and theory rows below it are decided by the theory pass (THEORY verdicts)."""
    var annotation_fault: Int
    """Test-only fault injection: when at least 0, `add_annotations` raises `STORAGE` before appending its
    annotation at that position (facts, then answers), once; -1 otherwise."""
    var theory_refused: Bool
    var theory_refusal_seq: UInt64
    var theory_refusal_code: UInt32

    # ---------------------------------------------------------------- POOL
    var pool_start: Col64
    var pool_length: Col32
    var pool_fnv: Col64
    var pool_bytes: Bytes
    var pool_index: SegmentIndex

    # ---------------------------------------------------------------- HEAD
    var head_name: Col32
    var head_key: Col64
    var head_arity: Col32
    var head_arity_kind: Col8
    var head_payload_kind: Col8
    var head_binder: Col8
    var head_bvar: Col8
    var head_flags: Col8
    var head_decl: Col32
    var head_role: Col8
    """The class of the nodes it heads, as the kernel numbers them; opaque to storage."""
    var head_part: Col16
    """Which part of its declaration the head names (a type definition's constructor, `abs` and `rep`, ...)."""
    var head_by_decl: SegmentIndex
    """Heads with a declaration, keyed by `fold(decl, part)`."""
    var bvar_head: UInt32

    # ---------------------------------------------------------------- NODE
    var node_head: Col32
    var node_form: Col8
    """0: a leaf, `data` its payload; 1 or 2: that many children inline in `data`, payload 0; `FORM_RUN`: `data`
    starts a run in `node_ops` of (arity, payload low, payload high, children…)."""
    var node_data: Col64
    var node_shash: Col64
    var node_loose: Col32
    var node_flags: Col8
    var node_ops: Ops32
    var node_index: SegmentIndex

    # ---------------------------------------------------------------- LOCAL
    var local_parent: Col32
    var local_type: Col32
    var local_name: Col32
    var local_seq: Col64
    """Each local's sequence number: its fix frame is the row just after it."""
    var local_index: SegmentIndex
    var children_made: UInt64
    """The children this workspace has made; a truncation never lowers it (TD1.12(4))."""
    var local_head: UInt32
    """The structural `local` head, whose nodes' payloads are `LOCAL` row ids (TD1.2), or `NONE`."""

    # ---------------------------------------------------------------- CONTEXT
    var ctx_parent: Col32
    var ctx_theory: Col32
    var ctx_entry_kind: Col8
    var ctx_entry: Col32
    var ctx_depth: Col32
    var ctx_jump: Col32
    var ctx_sorts: Col32
    var ctx_index: SegmentIndex

    # ---------------------------------------------------------------- HSET and DSET
    var hset_items: Col64
    var hset_count: Col32
    var hset_ops: Ops32
    var hset_index: SegmentIndex
    var dset_items: Col64
    var dset_count: Col32
    var dset_ops: Ops64
    var dset_index: SegmentIndex

    # ---------------------------------------------------------------- DECL and LITBIND (TD1.7, TD1.9)
    var decl_kind: Col8
    var decl_segment: Col32
    var decl_position: Col32
    var decl_parent: Col32
    var decl_name: Col32
    var decl_ops: Col64
    var decl_ops_count: Col32
    var s_target: Col32
    var s_targs: Col32
    var s_ntargs: Col32
    var s_params: Col32
    var s_flags: Col8
    var s_lit: Col32
    var decl_operands: Ops32
    var decl_by_name: SegmentIndex
    """Named declarations, keyed by `fold(segment, name)`."""
    var decl_by_position: SegmentIndex
    """Declarations keyed by `fold(segment, position)`: the generators of `THEORY` entries."""
    var decl_by_class: SegmentIndex
    """Instances by type constructor and class relations by subclass (TD1.10): key `key2(kind, operand 0)`."""
    var decl_by_kind: SegmentIndex
    """Instances and class relations by kind alone (TD1.10): key `key2(kind, NONE)`, every one of a kind."""
    var lit_carrier: Col32
    var lit_domain: Col32
    var lit_impl: Col8
    var lit_base: Col32
    var lit_bind: Col32
    """Twelve entries per `LITBIND` row: the node bound to each `LiteralOp` code, or `NONE`."""
    var lit_laws: Col32
    """Thirty-two entries per `LITBIND` row: the law cited for each `LiteralLaw` code, or `NONE`."""
    var lit_count: UInt32

    # ---------------------------------------------------------------- SEGMENT and THEORY
    var seg_base: Col32
    var seg_decls: List[UInt32]
    """The writer's count of declarations committed in each segment; `DECL` advances it."""
    var thy_vector: Col64
    var thy_count: Col32
    var thy_kind: Col8
    var thy_ambient: Col32
    var thy_ops: Ops32
    var thy_index: SegmentIndex

    # ---------------------------------------------------------------- PROOF
    var prf_rule: Col8
    var prf_form: Col8
    """0, 1 or 2: that many operands inline in `prf_data`; `FORM_RUN`: `prf_data` starts a run in `prf_operands` of
    (count, operands…)."""
    var prf_data: Col64
    var prf_conclusion: Col32
    var prf_hyps: Col32
    var prf_deps: Col32
    var prf_context: Col32
    var prf_signature: Col32
    var prf_home: Col32
    var prf_operands: Ops32
    var prf_index: SegmentIndex

    # ---------------------------------------------------------------- FACT and ANSWER (annotations)
    var fact_term: Col32
    var fact_signature: Col32
    var fact_type: Col32
    var fact_home: Col32
    var fact_scope: Col32
    var fact_sorted_tvars: Col32
    var fact_locals: Col32
    var fact_flags: Col8
    var fact_weight: Col64
    var fact_index: SegmentIndex
    var fact_count: UInt32
    var ans_kind: Col8
    var ans_a: Col32
    var ans_b: Col32
    var ans_c: Col32
    var ans_value: Col32
    var ans_flags: Col8
    var ans_weight: Col64
    var ans_index: SegmentIndex
    var ans_count: UInt32

    # ---------------------------------------------------------------- memory (TD1.11)
    var meter: List[UInt64]
    """Two words: the bytes charged by every column, index segment, filter and run, and the bank's share."""
    var meter_ptr: Pointer[UInt64, MutUntrackedOrigin]

    # ---------------------------------------------------------------- the core prefix
    var core: CoreIds
    var core_set: Atomic[UInt64]

    # ---------------------------------------------------------------- reader epochs (TD1.10)
    var epoch_slots: List[UInt64]
    """Word 0: the global epoch, which the writer advances when it retires memory; then one slot per reader, 0 when
    clear, else the announced epoch plus 1; never reallocated."""
    var epoch_ptr: Pointer[UInt64, MutUntrackedOrigin]

    # ---------------------------------------------------------------- out-of-core (TD1.11)
    var spill: ArcPointer[SpillFile]
    var ws: Bool
    """Whether this store is a workspace."""
    var parent_addr: UInt64
    """A workspace's parent storage, or 0."""
    var keep: Optional[ArcPointer[_DagStore]]
    """Keeps a workspace's parent alive."""
    var prefix: Prefix
    """The parent rows a workspace lies over."""
    var generation: UInt32
    """A workspace's truncation count."""
    var truncations: List[UInt64]
    """Each truncation's target, by generation: sequence, facts, answers and records (`_TRUNC` words)."""
    var pub: List[UInt64]
    """Operand lengths and the literal count at the last `publish`, read by a new workspace."""
    var pub_ptr: Pointer[UInt64, MutUntrackedOrigin]
    var wlock: List[UInt64]
    """The writers' mutex word: the writer and workspace creation share the count of children made."""
    var wlock_ptr: Pointer[UInt64, MutUntrackedOrigin]
    """The spill file and frame cache, in a box whose address columns keep."""

    def __init__(out self, token: UInt64, limits: DagLimits, spill_path: String, ws: Bool = False) raises BankError:
        var c0 = limits.workspace_first_segment_rows if ws else limits.first_segment_rows
        var cm = limits.segment_rows
        var gs = limits.segment_growth_shift
        # The epoch table first: the indexes keep its address. Word 0 is the global epoch, then the reader slots.
        var ns = Int(max(limits.reader_slots, 1))
        var epochs = List[UInt64](length=ns + 1, fill=0)
        var ep = epochs.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self.token = token
        self.limits = limits.copy()
        self.index_capacity = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws).capacity()
        self.table_caps = InlineArray[UInt64, TABLES](fill=self.index_capacity)
        self.committed = Atomic[UInt64](0)
        self.seq = 0
        self.writer_taken = False
        self.log = Log(ws)
        self.cp_big = Col64(ws)
        self.cp_small = Col16(ws)
        self.cp_ops = Col64(ws)
        self.counts = InlineArray[UInt32, TABLES](fill=0)
        self.big = InlineArray[UInt32, TABLES](fill=0)
        self.wm = Col64(ws)
        self.wm_count = Atomic[UInt64](0)
        self.watermark = 0
        self.refused = False
        self.refusal_seq = 0
        self.refusal_code = 0
        self.theory_mark = 0
        self.theory_refused = False
        self.annotation_fault = -1
        self.theory_refusal_seq = 0
        self.theory_refusal_code = 0
        self.pool_start = Col64(ws)
        self.pool_length = Col32(ws)
        self.pool_fnv = Col64(ws)
        self.pool_bytes = Bytes(ws)
        self.pool_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.head_name = Col32(ws)
        self.head_key = Col64(ws)
        self.head_arity = Col32(ws)
        self.head_arity_kind = Col8(ws)
        self.head_payload_kind = Col8(ws)
        self.head_binder = Col8(ws)
        self.head_bvar = Col8(ws)
        self.head_flags = Col8(ws)
        self.head_decl = Col32(ws)
        self.head_role = Col8(ws)
        self.head_part = Col16(ws)
        self.head_by_decl = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.bvar_head = NONE
        self.node_head = Col32(ws)
        self.node_form = Col8(ws)
        self.node_data = Col64(ws)
        self.node_shash = Col64(ws)
        self.node_loose = Col32(ws)
        self.node_flags = Col8(ws)
        self.node_ops = Ops32(ws)
        self.node_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.local_parent = Col32(ws)
        self.local_type = Col32(ws)
        self.local_name = Col32(ws)
        self.local_seq = Col64(ws)
        self.local_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.children_made = 0
        self.local_head = NONE
        self.ctx_parent = Col32(ws)
        self.ctx_theory = Col32(ws)
        self.ctx_entry_kind = Col8(ws)
        self.ctx_entry = Col32(ws)
        self.ctx_depth = Col32(ws)
        self.ctx_jump = Col32(ws)
        self.ctx_sorts = Col32(ws)
        self.ctx_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.hset_items = Col64(ws)
        self.hset_count = Col32(ws)
        self.hset_ops = Ops32(ws)
        self.hset_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.dset_items = Col64(ws)
        self.dset_count = Col32(ws)
        self.dset_ops = Ops64(ws)
        self.dset_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.decl_kind = Col8(ws)
        self.decl_segment = Col32(ws)
        self.decl_position = Col32(ws)
        self.decl_parent = Col32(ws)
        self.decl_name = Col32(ws)
        self.decl_ops = Col64(ws)
        self.decl_ops_count = Col32(ws)
        self.s_target = Col32(ws)
        self.s_targs = Col32(ws)
        self.s_ntargs = Col32(ws)
        self.s_params = Col32(ws)
        self.s_flags = Col8(ws)
        self.s_lit = Col32(ws)
        self.decl_operands = Ops32(ws)
        self.decl_by_name = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.decl_by_position = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.decl_by_class = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.decl_by_kind = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.lit_carrier = Col32(ws)
        self.lit_domain = Col32(ws)
        self.lit_impl = Col8(ws)
        self.lit_base = Col32(ws)
        self.lit_bind = Col32(ws)
        self.lit_laws = Col32(ws)
        self.lit_count = 0
        self.seg_base = Col32(ws)
        self.seg_decls = List[UInt32]()
        self.thy_vector = Col64(ws)
        self.thy_count = Col32(ws)
        self.thy_kind = Col8(ws)
        self.thy_ambient = Col32(ws)
        self.thy_ops = Ops32(ws)
        self.thy_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.prf_rule = Col8(ws)
        self.prf_form = Col8(ws)
        self.prf_data = Col64(ws)
        self.prf_conclusion = Col32(ws)
        self.prf_hyps = Col32(ws)
        self.prf_deps = Col32(ws)
        self.prf_context = Col32(ws)
        self.prf_signature = Col32(ws)
        self.prf_home = Col32(ws)
        self.prf_operands = Ops32(ws)
        self.prf_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.fact_term = Col32(ws)
        self.fact_signature = Col32(ws)
        self.fact_type = Col32(ws)
        self.fact_home = Col32(ws)
        self.fact_scope = Col32(ws)
        self.fact_sorted_tvars = Col32(ws)
        self.fact_locals = Col32(ws)
        self.fact_flags = Col8(ws)
        self.fact_weight = Col64(ws)
        self.fact_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.fact_count = 0
        self.ans_kind = Col8(ws)
        self.ans_a = Col32(ws)
        self.ans_b = Col32(ws)
        self.ans_c = Col32(ws)
        self.ans_value = Col32(ws)
        self.ans_flags = Col8(ws)
        self.ans_weight = Col64(ws)
        self.ans_index = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS if ws else _MAX_SEGMENTS, not ws)
        self.ans_count = 0
        self.spill = ArcPointer(SpillFile(spill_path, limits.cache_bytes))
        self.meter = List[UInt64](length=2, fill=0)
        self.meter[1] = limits.memory_bytes
        self.meter_ptr = self.meter.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        var mp = self.meter_ptr
        self.log.bind_meter(mp)
        self.cp_big.bind_meter(mp)
        self.cp_small.bind_meter(mp)
        self.cp_ops.bind_meter(mp)
        self.wm.bind_meter(mp)
        self.pool_start.bind_meter(mp)
        self.pool_length.bind_meter(mp)
        self.pool_fnv.bind_meter(mp)
        self.pool_bytes.bind_meter(mp)
        self.head_name.bind_meter(mp)
        self.head_key.bind_meter(mp)
        self.head_arity.bind_meter(mp)
        self.head_arity_kind.bind_meter(mp)
        self.head_payload_kind.bind_meter(mp)
        self.head_binder.bind_meter(mp)
        self.head_bvar.bind_meter(mp)
        self.head_flags.bind_meter(mp)
        self.head_decl.bind_meter(mp)
        self.head_role.bind_meter(mp)
        self.head_part.bind_meter(mp)
        self.node_head.bind_meter(mp)
        self.node_form.bind_meter(mp)
        self.node_data.bind_meter(mp)
        self.node_shash.bind_meter(mp)
        self.node_loose.bind_meter(mp)
        self.node_flags.bind_meter(mp)
        self.node_ops.bind_meter(mp)
        self.local_parent.bind_meter(mp)
        self.local_type.bind_meter(mp)
        self.local_name.bind_meter(mp)
        self.local_seq.bind_meter(mp)
        self.ctx_parent.bind_meter(mp)
        self.ctx_theory.bind_meter(mp)
        self.ctx_entry_kind.bind_meter(mp)
        self.ctx_entry.bind_meter(mp)
        self.ctx_depth.bind_meter(mp)
        self.ctx_jump.bind_meter(mp)
        self.ctx_sorts.bind_meter(mp)
        self.hset_items.bind_meter(mp)
        self.hset_count.bind_meter(mp)
        self.hset_ops.bind_meter(mp)
        self.dset_items.bind_meter(mp)
        self.dset_count.bind_meter(mp)
        self.dset_ops.bind_meter(mp)
        self.decl_kind.bind_meter(mp)
        self.decl_segment.bind_meter(mp)
        self.decl_position.bind_meter(mp)
        self.decl_parent.bind_meter(mp)
        self.decl_name.bind_meter(mp)
        self.decl_ops.bind_meter(mp)
        self.decl_ops_count.bind_meter(mp)
        self.s_target.bind_meter(mp)
        self.s_targs.bind_meter(mp)
        self.s_ntargs.bind_meter(mp)
        self.s_params.bind_meter(mp)
        self.s_flags.bind_meter(mp)
        self.s_lit.bind_meter(mp)
        self.decl_operands.bind_meter(mp)
        self.lit_carrier.bind_meter(mp)
        self.lit_domain.bind_meter(mp)
        self.lit_impl.bind_meter(mp)
        self.lit_base.bind_meter(mp)
        self.lit_bind.bind_meter(mp)
        self.lit_laws.bind_meter(mp)
        self.seg_base.bind_meter(mp)
        self.thy_vector.bind_meter(mp)
        self.thy_count.bind_meter(mp)
        self.thy_kind.bind_meter(mp)
        self.thy_ambient.bind_meter(mp)
        self.thy_ops.bind_meter(mp)
        self.prf_rule.bind_meter(mp)
        self.prf_form.bind_meter(mp)
        self.prf_data.bind_meter(mp)
        self.prf_conclusion.bind_meter(mp)
        self.prf_hyps.bind_meter(mp)
        self.prf_deps.bind_meter(mp)
        self.prf_context.bind_meter(mp)
        self.prf_signature.bind_meter(mp)
        self.prf_home.bind_meter(mp)
        self.prf_operands.bind_meter(mp)
        self.fact_term.bind_meter(mp)
        self.fact_signature.bind_meter(mp)
        self.fact_type.bind_meter(mp)
        self.fact_home.bind_meter(mp)
        self.fact_scope.bind_meter(mp)
        self.fact_sorted_tvars.bind_meter(mp)
        self.fact_locals.bind_meter(mp)
        self.fact_flags.bind_meter(mp)
        self.fact_weight.bind_meter(mp)
        self.ans_kind.bind_meter(mp)
        self.ans_a.bind_meter(mp)
        self.ans_b.bind_meter(mp)
        self.ans_c.bind_meter(mp)
        self.ans_value.bind_meter(mp)
        self.ans_flags.bind_meter(mp)
        self.ans_weight.bind_meter(mp)
        var sp = UInt64(Int(Pointer(to=self.spill[])))
        self.fact_term.bind_spill(sp)
        self.fact_signature.bind_spill(sp)
        self.fact_type.bind_spill(sp)
        self.fact_home.bind_spill(sp)
        self.fact_scope.bind_spill(sp)
        self.fact_sorted_tvars.bind_spill(sp)
        self.fact_locals.bind_spill(sp)
        self.fact_flags.bind_spill(sp)
        self.fact_weight.bind_spill(sp)
        self.ans_kind.bind_spill(sp)
        self.ans_a.bind_spill(sp)
        self.ans_b.bind_spill(sp)
        self.ans_c.bind_spill(sp)
        self.ans_value.bind_spill(sp)
        self.ans_flags.bind_spill(sp)
        self.ans_weight.bind_spill(sp)
        self.pool_bytes.bind_spill(sp)
        self.node_ops.bind_spill(sp)
        self.hset_ops.bind_spill(sp)
        self.dset_ops.bind_spill(sp)
        self.decl_operands.bind_spill(sp)
        self.thy_ops.bind_spill(sp)
        self.prf_operands.bind_spill(sp)
        self.pool_start.bind_spill(sp)
        self.pool_length.bind_spill(sp)
        self.pool_fnv.bind_spill(sp)
        self.head_name.bind_spill(sp)
        self.head_key.bind_spill(sp)
        self.head_arity.bind_spill(sp)
        self.head_arity_kind.bind_spill(sp)
        self.head_payload_kind.bind_spill(sp)
        self.head_binder.bind_spill(sp)
        self.head_bvar.bind_spill(sp)
        self.head_flags.bind_spill(sp)
        self.head_decl.bind_spill(sp)
        self.head_role.bind_spill(sp)
        self.head_part.bind_spill(sp)
        self.node_head.bind_spill(sp)
        self.node_form.bind_spill(sp)
        self.node_data.bind_spill(sp)
        self.node_shash.bind_spill(sp)
        self.node_loose.bind_spill(sp)
        self.node_flags.bind_spill(sp)
        self.local_parent.bind_spill(sp)
        self.local_type.bind_spill(sp)
        self.local_name.bind_spill(sp)
        self.local_seq.bind_spill(sp)
        self.ctx_parent.bind_spill(sp)
        self.ctx_theory.bind_spill(sp)
        self.ctx_entry_kind.bind_spill(sp)
        self.ctx_entry.bind_spill(sp)
        self.ctx_depth.bind_spill(sp)
        self.ctx_jump.bind_spill(sp)
        self.ctx_sorts.bind_spill(sp)
        self.hset_items.bind_spill(sp)
        self.hset_count.bind_spill(sp)
        self.dset_items.bind_spill(sp)
        self.dset_count.bind_spill(sp)
        self.decl_kind.bind_spill(sp)
        self.decl_segment.bind_spill(sp)
        self.decl_position.bind_spill(sp)
        self.decl_parent.bind_spill(sp)
        self.decl_name.bind_spill(sp)
        self.decl_ops.bind_spill(sp)
        self.decl_ops_count.bind_spill(sp)
        self.s_target.bind_spill(sp)
        self.s_targs.bind_spill(sp)
        self.s_ntargs.bind_spill(sp)
        self.s_params.bind_spill(sp)
        self.s_flags.bind_spill(sp)
        self.s_lit.bind_spill(sp)
        self.lit_carrier.bind_spill(sp)
        self.lit_domain.bind_spill(sp)
        self.lit_impl.bind_spill(sp)
        self.lit_base.bind_spill(sp)
        self.lit_bind.bind_spill(sp)
        self.lit_laws.bind_spill(sp)
        self.seg_base.bind_spill(sp)
        self.thy_vector.bind_spill(sp)
        self.thy_count.bind_spill(sp)
        self.thy_kind.bind_spill(sp)
        self.thy_ambient.bind_spill(sp)
        self.prf_rule.bind_spill(sp)
        self.prf_form.bind_spill(sp)
        self.prf_data.bind_spill(sp)
        self.prf_conclusion.bind_spill(sp)
        self.prf_hyps.bind_spill(sp)
        self.prf_deps.bind_spill(sp)
        self.prf_context.bind_spill(sp)
        self.prf_signature.bind_spill(sp)
        self.prf_home.bind_spill(sp)
        self.core = CoreIds.none()
        self.core_set = Atomic[UInt64](0)
        self.ws = False
        self.parent_addr = 0
        self.keep = None
        self.prefix = Prefix()
        self.generation = 0
        self.truncations = List[UInt64]()
        self.pub = List[UInt64](length=_PUB, fill=0)
        self.pub_ptr = self.pub.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self.wlock = List[UInt64](length=3, fill=0)
        self.wlock_ptr = self.wlock.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin]()
        self.epoch_slots = epochs^
        self.epoch_ptr = ep
        # The indexes' meter and spill file, once every field is set.
        comptime for k in range(_INDEXES):
            self._index[k]().bind_meter(mp)
            self._index[k]().bind_spill(sp)
        # The checkpoint at sequence number 0 and the first watermark record (0, 0, 0).
        if not ws:
            self._checkpoint()
            for _ in range(RECORD):
                self.wm.push(0)
            self.wm_count.store[ordering=Ordering.RELEASE](1)

    # ================================================================= the log (TD1.1)

    def _checkpoint(mut self) raises BankError:
        """Record the counts below `seq`, a multiple of 2⁸."""
        if (self.seq & 0xFFFF) == 0:
            for t in range(TABLES):
                self.cp_big.push(UInt64(self.counts[t]))
                self.big[t] = self.counts[t]
        for t in range(TABLES):
            self.cp_small.push(UInt16(self.counts[t] - self.big[t]))
        self.cp_ops.push(self.pool_bytes.length())
        self.cp_ops.push(self.node_ops.length())
        self.cp_ops.push(self.hset_ops.length())
        self.cp_ops.push(self.dset_ops.length())
        self.cp_ops.push(self.decl_operands.length())
        self.cp_ops.push(self.thy_ops.length())
        self.cp_ops.push(self.prf_operands.length())

    def ensure_annotations(mut self, facts: Int, answers: Int) raises BankError:
        """Allocate, and charge, the chunks and index segments that `facts` facts, `answers` answers and one record need,
        before any of them is written."""
        if facts > 0:
            self.fact_term.reserve(UInt64(facts))
            self.fact_signature.reserve(UInt64(facts))
            self.fact_type.reserve(UInt64(facts))
            self.fact_home.reserve(UInt64(facts))
            self.fact_scope.reserve(UInt64(facts))
            self.fact_sorted_tvars.reserve(UInt64(facts))
            self.fact_locals.reserve(UInt64(facts))
            self.fact_flags.reserve(UInt64(facts))
            self.fact_weight.reserve(UInt64(facts))
            self.fact_index.reserve_to(self.fact_count + UInt32(facts) - 1)
        if answers > 0:
            self.ans_kind.reserve(UInt64(answers))
            self.ans_a.reserve(UInt64(answers))
            self.ans_b.reserve(UInt64(answers))
            self.ans_c.reserve(UInt64(answers))
            self.ans_value.reserve(UInt64(answers))
            self.ans_flags.reserve(UInt64(answers))
            self.ans_weight.reserve(UInt64(answers))
            self.ans_index.reserve_to(self.ans_count + UInt32(answers) - 1)
        self.wm.reserve(UInt64(RECORD))

    def spill_cold(mut self, hot: UInt64 = 0) raises BankError -> UInt64:
        """Spill the full chunks of every table's row columns that lie wholly below the verified watermark, retire
        them through the epochs, and free what no reader can hold (TD1.11). Only the writer calls it.

        Args:
            hot: The hot window: rows of the last `hot` sequence numbers stay resident even when verified, and facts
                and answers recorded since the watermark passed the window's start.

        Returns:
            The bytes retired.

        Raises:
            BankError: `STORAGE` or `CAPACITY` from the spill file; `LIMIT` when the frame cache cannot be charged.
        """
        if not self.spill[].enabled():
            return 0
        if not self.spill[].frames_allocated():
            charge(self.meter_ptr, self.spill[].frame_bytes())
            self.spill[].ensure_frames()
        # The cold bound: the watermark, or the start of the hot window when that is lower.
        var cold = self.watermark
        if hot > 0:
            cold = min(cold, self.seq - min(self.seq, hot))
        var bound = self.counts_at(cold)
        # LITBIND rows below the watermark: the literal kinds among the verified declarations.
        var lits: UInt32 = 0
        for d in range(Int(bound[T_DECL])):
            if self.s_lit.get(UInt64(d)) != NONE:
                lits = self.s_lit.get(UInt64(d)) + 1
        # The writers' mutex from before the epoch is read until every retirement is labelled: the writer and
        # `submit` (under the mutex) are the only threads that advance the epoch, so none advances it between the
        # read and a retirement labelled with it, and no reader that holds a retired chunk is missed (TD1.10).
        self.lock()
        var freed: UInt64 = 0
        try:
            var epoch = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self.epoch_ptr)
            freed += self.pool_start.spill_chunks(UInt64(bound[0]), epoch)
            freed += self.pool_length.spill_chunks(UInt64(bound[0]), epoch)
            freed += self.pool_fnv.spill_chunks(UInt64(bound[0]), epoch)
            freed += self.head_name.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_key.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_arity.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_arity_kind.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_payload_kind.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_binder.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_bvar.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_flags.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_decl.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_role.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.head_part.spill_chunks(UInt64(bound[1]), epoch)
            freed += self.node_head.spill_chunks(UInt64(bound[2]), epoch)
            freed += self.node_form.spill_chunks(UInt64(bound[2]), epoch)
            freed += self.node_data.spill_chunks(UInt64(bound[2]), epoch)
            freed += self.node_shash.spill_chunks(UInt64(bound[2]), epoch)
            freed += self.node_loose.spill_chunks(UInt64(bound[2]), epoch)
            freed += self.node_flags.spill_chunks(UInt64(bound[2]), epoch)
            freed += self.local_parent.spill_chunks(UInt64(bound[3]), epoch)
            freed += self.local_type.spill_chunks(UInt64(bound[3]), epoch)
            freed += self.local_name.spill_chunks(UInt64(bound[3]), epoch)
            freed += self.local_seq.spill_chunks(UInt64(bound[3]), epoch)
            freed += self.ctx_parent.spill_chunks(UInt64(bound[4]), epoch)
            freed += self.ctx_theory.spill_chunks(UInt64(bound[4]), epoch)
            freed += self.ctx_entry_kind.spill_chunks(UInt64(bound[4]), epoch)
            freed += self.ctx_entry.spill_chunks(UInt64(bound[4]), epoch)
            freed += self.ctx_depth.spill_chunks(UInt64(bound[4]), epoch)
            freed += self.ctx_jump.spill_chunks(UInt64(bound[4]), epoch)
            freed += self.ctx_sorts.spill_chunks(UInt64(bound[4]), epoch)
            freed += self.hset_items.spill_chunks(UInt64(bound[5]), epoch)
            freed += self.hset_count.spill_chunks(UInt64(bound[5]), epoch)
            freed += self.dset_items.spill_chunks(UInt64(bound[6]), epoch)
            freed += self.dset_count.spill_chunks(UInt64(bound[6]), epoch)
            freed += self.decl_kind.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.decl_segment.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.decl_position.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.decl_parent.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.decl_name.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.decl_ops.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.decl_ops_count.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.s_target.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.s_targs.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.s_ntargs.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.s_params.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.s_flags.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.s_lit.spill_chunks(UInt64(bound[8]), epoch)
            freed += self.lit_carrier.spill_chunks(UInt64(lits), epoch)
            freed += self.lit_domain.spill_chunks(UInt64(lits), epoch)
            freed += self.lit_impl.spill_chunks(UInt64(lits), epoch)
            freed += self.lit_base.spill_chunks(UInt64(lits), epoch)
            freed += self.lit_bind.spill_chunks(UInt64(lits) * UInt64(LITERAL_OPS), epoch)
            freed += self.lit_laws.spill_chunks(UInt64(lits) * UInt64(LITERAL_LAWS), epoch)
            freed += self.seg_base.spill_chunks(UInt64(bound[7]), epoch)
            freed += self.thy_vector.spill_chunks(UInt64(bound[9]), epoch)
            freed += self.thy_count.spill_chunks(UInt64(bound[9]), epoch)
            freed += self.thy_kind.spill_chunks(UInt64(bound[9]), epoch)
            freed += self.thy_ambient.spill_chunks(UInt64(bound[9]), epoch)
            freed += self.prf_rule.spill_chunks(UInt64(bound[10]), epoch)
            freed += self.prf_form.spill_chunks(UInt64(bound[10]), epoch)
            freed += self.prf_data.spill_chunks(UInt64(bound[10]), epoch)
            freed += self.prf_conclusion.spill_chunks(UInt64(bound[10]), epoch)
            freed += self.prf_hyps.spill_chunks(UInt64(bound[10]), epoch)
            freed += self.prf_deps.spill_chunks(UInt64(bound[10]), epoch)
            freed += self.prf_context.spill_chunks(UInt64(bound[10]), epoch)
            freed += self.prf_signature.spill_chunks(UInt64(bound[10]), epoch)
            freed += self.prf_home.spill_chunks(UInt64(bound[10]), epoch)
            # Operands and pool bytes below the last checkpoint at or below the watermark belong to verified rows.
            var cp = (cold >> 8) * UInt64(_OPS)
            freed += self.pool_bytes.spill_chunks(self.cp_ops.get_resident(cp + 0), epoch)
            freed += self.node_ops.spill_chunks(self.cp_ops.get_resident(cp + 1), epoch)
            freed += self.hset_ops.spill_chunks(self.cp_ops.get_resident(cp + 2), epoch)
            freed += self.dset_ops.spill_chunks(self.cp_ops.get_resident(cp + 3), epoch)
            freed += self.decl_operands.spill_chunks(self.cp_ops.get_resident(cp + 4), epoch)
            freed += self.thy_ops.spill_chunks(self.cp_ops.get_resident(cp + 5), epoch)
            freed += self.prf_operands.spill_chunks(self.cp_ops.get_resident(cp + 6), epoch)
            # Facts and answers below the published record's counts never change; `submit` appends to the same
            # columns, under the mutex held here (TD1.4).
            var last = self.wm_count.load[ordering=Ordering.ACQUIRE]() - 1
            if cold < self.watermark:
                # The hot window covers facts and answers too: the counts of the last record at or below `cold`.
                var lo: UInt64 = 0
                var hi = last
                while lo < hi:
                    var mid = (lo + hi + 1) >> 1
                    if self.wm.get_resident(mid * UInt64(RECORD)) <= cold:
                        lo = mid
                    else:
                        hi = mid - 1
                last = lo
            var r = last * UInt64(RECORD)
            var nf = self.wm.get_resident(r + 2)
            var na = self.wm.get_resident(r + 3)
            freed += self.fact_term.spill_chunks(nf, epoch)
            freed += self.fact_signature.spill_chunks(nf, epoch)
            freed += self.fact_type.spill_chunks(nf, epoch)
            freed += self.fact_home.spill_chunks(nf, epoch)
            freed += self.fact_scope.spill_chunks(nf, epoch)
            freed += self.fact_sorted_tvars.spill_chunks(nf, epoch)
            freed += self.fact_locals.spill_chunks(nf, epoch)
            freed += self.fact_flags.spill_chunks(nf, epoch)
            freed += self.fact_weight.spill_chunks(nf, epoch)
            freed += self.ans_kind.spill_chunks(na, epoch)
            freed += self.ans_a.spill_chunks(na, epoch)
            freed += self.ans_b.spill_chunks(na, epoch)
            freed += self.ans_c.spill_chunks(na, epoch)
            freed += self.ans_value.spill_chunks(na, epoch)
            freed += self.ans_flags.spill_chunks(na, epoch)
            freed += self.ans_weight.spill_chunks(na, epoch)
            _ = Atomic[UInt64].fetch_add(self.epoch_ptr, 1)
            self.reclaim_columns()  # under the mutex too: it credits the memory meter that `submit` charges
            # Cold index runs (TD1.11), after the columns' chunks are retired: each index publishes its own run set
            # and retires what it replaces with the epoch it advances from. Best effort: when the memory share
            # refuses an index's fences, the rest stay resident, and what the columns freed still counts.
            try:
                comptime for k in range(_ROW_INDEXES):
                    comptime t = _INDEX_TABLE[k]
                    freed += self._index[k]().spill_runs(UInt64(bound[t]))
                freed += self.fact_index.spill_runs(nf)
                freed += self.ans_index.spill_runs(na)
            except e:
                if e.kind != BankErrorKind.LIMIT:
                    raise e^
        except e:
            self.unlock()
            raise e^
        self.unlock()
        return freed

    def reclaim_all(mut self):
        """Free every spilled chunk and retired index array that no reader slot can still hold."""
        self.lock()
        self.reclaim_columns()
        self.unlock()
        comptime for k in range(_INDEXES):
            self._index[k]().reclaim()

    def reclaim_columns(mut self):
        """Free spilled chunks that every reader slot has moved past."""
        var oldest = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self.epoch_ptr)
        for i in range(1, Int(max(self.limits.reader_slots, 1)) + 1):
            var e = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self.epoch_ptr.unsafe_offset(i))
            if e != 0 and e - 1 < oldest:
                oldest = e - 1
        self.pool_bytes.reclaim(oldest)
        self.node_ops.reclaim(oldest)
        self.hset_ops.reclaim(oldest)
        self.dset_ops.reclaim(oldest)
        self.decl_operands.reclaim(oldest)
        self.thy_ops.reclaim(oldest)
        self.prf_operands.reclaim(oldest)
        self.fact_term.reclaim(oldest)
        self.fact_signature.reclaim(oldest)
        self.fact_type.reclaim(oldest)
        self.fact_home.reclaim(oldest)
        self.fact_scope.reclaim(oldest)
        self.fact_sorted_tvars.reclaim(oldest)
        self.fact_locals.reclaim(oldest)
        self.fact_flags.reclaim(oldest)
        self.fact_weight.reclaim(oldest)
        self.ans_kind.reclaim(oldest)
        self.ans_a.reclaim(oldest)
        self.ans_b.reclaim(oldest)
        self.ans_c.reclaim(oldest)
        self.ans_value.reclaim(oldest)
        self.ans_flags.reclaim(oldest)
        self.ans_weight.reclaim(oldest)
        self.pool_start.reclaim(oldest)
        self.pool_length.reclaim(oldest)
        self.pool_fnv.reclaim(oldest)
        self.head_name.reclaim(oldest)
        self.head_key.reclaim(oldest)
        self.head_arity.reclaim(oldest)
        self.head_arity_kind.reclaim(oldest)
        self.head_payload_kind.reclaim(oldest)
        self.head_binder.reclaim(oldest)
        self.head_bvar.reclaim(oldest)
        self.head_flags.reclaim(oldest)
        self.head_decl.reclaim(oldest)
        self.head_role.reclaim(oldest)
        self.head_part.reclaim(oldest)
        self.node_head.reclaim(oldest)
        self.node_form.reclaim(oldest)
        self.node_data.reclaim(oldest)
        self.node_shash.reclaim(oldest)
        self.node_loose.reclaim(oldest)
        self.node_flags.reclaim(oldest)
        self.local_parent.reclaim(oldest)
        self.local_type.reclaim(oldest)
        self.local_name.reclaim(oldest)
        self.local_seq.reclaim(oldest)
        self.ctx_parent.reclaim(oldest)
        self.ctx_theory.reclaim(oldest)
        self.ctx_entry_kind.reclaim(oldest)
        self.ctx_entry.reclaim(oldest)
        self.ctx_depth.reclaim(oldest)
        self.ctx_jump.reclaim(oldest)
        self.ctx_sorts.reclaim(oldest)
        self.hset_items.reclaim(oldest)
        self.hset_count.reclaim(oldest)
        self.dset_items.reclaim(oldest)
        self.dset_count.reclaim(oldest)
        self.decl_kind.reclaim(oldest)
        self.decl_segment.reclaim(oldest)
        self.decl_position.reclaim(oldest)
        self.decl_parent.reclaim(oldest)
        self.decl_name.reclaim(oldest)
        self.decl_ops.reclaim(oldest)
        self.decl_ops_count.reclaim(oldest)
        self.s_target.reclaim(oldest)
        self.s_targs.reclaim(oldest)
        self.s_ntargs.reclaim(oldest)
        self.s_params.reclaim(oldest)
        self.s_flags.reclaim(oldest)
        self.s_lit.reclaim(oldest)
        self.lit_carrier.reclaim(oldest)
        self.lit_domain.reclaim(oldest)
        self.lit_impl.reclaim(oldest)
        self.lit_base.reclaim(oldest)
        self.lit_bind.reclaim(oldest)
        self.lit_laws.reclaim(oldest)
        self.seg_base.reclaim(oldest)
        self.thy_vector.reclaim(oldest)
        self.thy_count.reclaim(oldest)
        self.thy_kind.reclaim(oldest)
        self.thy_ambient.reclaim(oldest)
        self.prf_rule.reclaim(oldest)
        self.prf_form.reclaim(oldest)
        self.prf_data.reclaim(oldest)
        self.prf_conclusion.reclaim(oldest)
        self.prf_hyps.reclaim(oldest)
        self.prf_deps.reclaim(oldest)
        self.prf_context.reclaim(oldest)
        self.prf_signature.reclaim(oldest)
        self.prf_home.reclaim(oldest)

    def _ensure_room(mut self, table: Int) raises BankError:
        """Allocate, and charge, every chunk and index segment one more row of `table` needs, before any of it is
        written, so that a `LIMIT` never leaves a partial row (G4)."""
        self.log.reserve(1)
        self.cp_small.reserve(UInt64(TABLES))
        self.cp_ops.reserve(UInt64(_OPS))
        self.cp_big.reserve(UInt64(TABLES))
        if table == 0:
            self.pool_start.reserve(1)
            self.pool_length.reserve(1)
            self.pool_fnv.reserve(1)
            self.pool_index.prepare(self.counts[table])
        elif table == 1:
            self.head_name.reserve(1)
            self.head_key.reserve(1)
            self.head_arity.reserve(1)
            self.head_arity_kind.reserve(1)
            self.head_payload_kind.reserve(1)
            self.head_binder.reserve(1)
            self.head_bvar.reserve(1)
            self.head_flags.reserve(1)
            self.head_decl.reserve(1)
            self.head_role.reserve(1)
            self.head_part.reserve(1)
            self.head_by_decl.prepare(self.counts[table])
        elif table == 2:
            self.node_head.reserve(1)
            self.node_form.reserve(1)
            self.node_data.reserve(1)
            self.node_shash.reserve(1)
            self.node_loose.reserve(1)
            self.node_flags.reserve(1)
            self.node_index.prepare(self.counts[table])
        elif table == 3:
            self.local_parent.reserve(1)
            self.local_type.reserve(1)
            self.local_name.reserve(1)
            self.local_seq.reserve(1)
            self.local_index.prepare(self.counts[table])
        elif table == 4:
            self.ctx_parent.reserve(1)
            self.ctx_theory.reserve(1)
            self.ctx_entry_kind.reserve(1)
            self.ctx_entry.reserve(1)
            self.ctx_depth.reserve(1)
            self.ctx_jump.reserve(1)
            self.ctx_sorts.reserve(1)
            self.ctx_index.prepare(self.counts[table])
        elif table == 5:
            self.hset_items.reserve(1)
            self.hset_count.reserve(1)
            self.hset_index.prepare(self.counts[table])
        elif table == 6:
            self.dset_items.reserve(1)
            self.dset_count.reserve(1)
            self.dset_index.prepare(self.counts[table])
        elif table == 7:
            self.seg_base.reserve(1)
        elif table == 8:
            self.decl_kind.reserve(1)
            self.decl_segment.reserve(1)
            self.decl_position.reserve(1)
            self.decl_parent.reserve(1)
            self.decl_name.reserve(1)
            self.decl_ops.reserve(1)
            self.decl_ops_count.reserve(1)
            self.s_target.reserve(1)
            self.s_targs.reserve(1)
            self.s_ntargs.reserve(1)
            self.s_params.reserve(1)
            self.s_flags.reserve(1)
            self.s_lit.reserve(1)
            self.lit_carrier.reserve(1)
            self.lit_domain.reserve(1)
            self.lit_impl.reserve(1)
            self.lit_base.reserve(1)
            self.lit_bind.reserve(UInt64(LITERAL_OPS))
            self.lit_laws.reserve(UInt64(LITERAL_LAWS))
            self.decl_by_name.prepare(self.counts[table])
            self.decl_by_position.prepare(self.counts[table])
            self.decl_by_class.prepare(self.counts[table])
            self.decl_by_kind.prepare(self.counts[table])
        elif table == 9:
            self.thy_vector.reserve(1)
            self.thy_count.reserve(1)
            self.thy_kind.reserve(1)
            self.thy_ambient.reserve(1)
            self.thy_index.prepare(self.counts[table])
        elif table == 10:
            self.prf_rule.reserve(1)
            self.prf_form.reserve(1)
            self.prf_data.reserve(1)
            self.prf_conclusion.reserve(1)
            self.prf_hyps.reserve(1)
            self.prf_deps.reserve(1)
            self.prf_context.reserve(1)
            self.prf_signature.reserve(1)
            self.prf_home.reserve(1)
            self.prf_index.prepare(self.counts[table])

    def check_capacity(mut self, table: Int, n: UInt64) raises BankError:
        """Refuse with `CAPACITY` unless `n` more rows fit `table` and the sequence.

        Args:
            table: The table's tag.
            n: The rows to come.

        Raises:
            BankError: When a check of the call fails.
        """
        var limit = min(min(UInt64(self.limits.rows[table]), UInt64(NONE)), self.table_caps[table])
        if table == T_DECL:
            limit = min(limit, DECL_LIMIT)
        if UInt64(self.counts[table]) + n > limit:
            raise BankError(BankErrorKind.CAPACITY, String("table ", table, " is full at ", self.counts[table], " rows"))
        if self.seq + n > Log.LIMIT:
            raise BankError(BankErrorKind.CAPACITY, "the commit sequence is full")
        try:
            self._ensure_room(table)
        except e:
            # Out of memory: spill what the watermark has passed, free it, and try once more (TD1.11).
            if e.kind != BankErrorKind.LIMIT or not self.spill[].enabled():
                raise e^
            _ = self.spill_cold()
            self._ensure_room(table)

    def check_sequence(mut self, n: UInt64) raises BankError:
        """Refuse with `CAPACITY` unless `n` more rows fit the sequence, and allocate their log entries, so that a call
        that commits several rows writes all of them or none (G4).

        Args:
            n: The rows to come.

        Raises:
            BankError: When a check of the call fails.
        """
        if self.seq + n > Log.LIMIT:
            raise BankError(BankErrorKind.CAPACITY, "the commit sequence is full")
        try:
            self.log.reserve(n)
        except e:
            if e.kind != BankErrorKind.LIMIT or not self.spill[].enabled():
                raise e^
            _ = self.spill_cold()
            self.log.reserve(n)

    def trim_prefix(self, mut p: Prefix) raises BankError:
        """End a child's prefix before a `LOCAL` row whose fix frame lies above it, so that the prefix never splits a
        local from its frame (TD1.7).

        Args:
            p: The prefix, of this store's rows.

        Raises:
            BankError: `STORAGE` from reading the log.
        """
        if p.seq > 0 and Int(self.log.get(p.seq - 1)) == T_LOCAL:
            p.seq -= 1
            p.counts[T_LOCAL] -= 1

    def check_operands(self, used: UInt64, n: UInt64) raises BankError:
        """Refuse with `CAPACITY` unless `n` more entries fit an operand column holding `used`.

        Args:
            used: The column's entries.
            n: The entries to come.

        Raises:
            BankError: When a check of the call fails.
        """
        if n > self.limits.operands or used > self.limits.operands - n:
            raise BankError(BankErrorKind.CAPACITY, String("operand column full at ", used, " entries"))

    def note(mut self, table: Int) raises BankError -> UInt32:
        """Give the row just written to `table` the next sequence number; capacity was checked.

        Args:
            table: The row's table.

        Returns:
            The row's id.

        Raises:
            BankError: When a check of the call fails.
        """
        var id = self.counts[table]
        self.log.push(UInt8(table))
        self.counts[table] = id + 1
        self.seq += 1
        if (self.seq & 0xFF) == 0:
            self._checkpoint()
        return id

    def counts_at(self, s: UInt64) -> InlineArray[UInt32, TABLES]:
        """Count each table's rows below `s`, which is at most the published or the writer's sequence.

        Args:
            s: A sequence number.

        Returns:
            The eleven counts.
        """
        var out = InlineArray[UInt32, TABLES](fill=0)
        var k = s >> 8
        var b = s >> 16
        for t in range(TABLES):
            out[t] = UInt32(self.cp_big.get_resident(b * UInt64(TABLES) + UInt64(t))) + UInt32(self.cp_small.get_resident(k * UInt64(TABLES) + UInt64(t)))
        var i = k << 8
        if s > i and self.log.contiguous():
            # A checkpoint block lies in one chunk of the log (2⁸ divides its 2¹⁶ entries): read it in place.
            var p = self.log.resident_ptr(i)
            for j in range(Int(s - i)):
                out[Int(p[unsafe_offset=j])] += 1
            return out^
        while i < s:
            var tag = Int(self.log.get_resident(i))
            out[tag] += 1
            i += 1
        return out^

    def count_at(self, table: Int, s: UInt64) -> UInt32:
        """Count the rows of one table below `s`.

        Args:
            table: The table's tag.
            s: A sequence number.

        Returns:
            The count.
        """
        var k = s >> 8
        var n = UInt32(self.cp_big.get_resident((s >> 16) * UInt64(TABLES) + UInt64(table))) + UInt32(self.cp_small.get_resident(k * UInt64(TABLES) + UInt64(table)))
        var i = k << 8
        if s > i and self.log.contiguous():
            # A checkpoint block lies in one chunk of the log (2⁸ divides its 2¹⁶ entries): read it in place.
            var p = self.log.resident_ptr(i)
            var t = UInt8(table)
            for j in range(Int(s - i)):
                n += UInt32(Int(p[unsafe_offset=j] == t))
            return n
        while i < s:
            if Int(self.log.get_resident(i)) == table:
                n += 1
            i += 1
        return n

    # ================================================================= exact comparisons (TD1.10)

    def same_bytes(self, id: UInt32, data: Span[UInt8, _]) raises BankError -> Bool:
        if Int(self.pool_length.get(UInt64(id))) != len(data):
            return False
        var start = self.pool_start.get(UInt64(id))
        for i in range(len(data)):
            if self.pool_bytes.get(start + UInt64(i)) != data[i]:
                return False
        return True

    # ================================================================= packed rows (TD1.7)

    @always_inline
    def node_arity(self, i: UInt64) raises BankError -> Int:
        var f = self.node_form.get(i)
        if f != FORM_RUN:
            return Int(f)
        return Int(self.node_ops.get(self.node_data.get(i)))

    @always_inline
    def node_payload(self, i: UInt64) raises BankError -> UInt64:
        var f = self.node_form.get(i)
        if f == 0:
            return self.node_data.get(i)
        if f != FORM_RUN:
            return 0
        var at = self.node_data.get(i)
        return UInt64(self.node_ops.get(at + 1)) | (UInt64(self.node_ops.get(at + 2)) << 32)

    @always_inline
    def node_child(self, i: UInt64, k: Int) raises BankError -> UInt32:
        var f = self.node_form.get(i)
        if f == FORM_RUN:
            return self.node_ops.get(self.node_data.get(i) + 3 + UInt64(k))
        var d = self.node_data.get(i)
        return UInt32(d & 0xFFFF_FFFF) if k == 0 else UInt32(d >> 32)

    @always_inline
    def proof_count(self, i: UInt64) raises BankError -> Int:
        var f = self.prf_form.get(i)
        if f != FORM_RUN:
            return Int(f)
        return Int(self.prf_operands.get(self.prf_data.get(i)))

    @always_inline
    def proof_op(self, i: UInt64, k: Int) raises BankError -> UInt32:
        var f = self.prf_form.get(i)
        if f == FORM_RUN:
            return self.prf_operands.get(self.prf_data.get(i) + 1 + UInt64(k))
        var d = self.prf_data.get(i)
        return UInt32(d & 0xFFFF_FFFF) if k == 0 else UInt32(d >> 32)

    def same_node[E: Intable & ImplicitlyCopyable](self, id: UInt32, head: UInt32, payload: UInt64, children: Span[E, _]) raises BankError -> Bool:
        var i = UInt64(id)
        if self.node_head.get(i) != head or self.node_arity(i) != len(children) or self.node_payload(i) != payload:
            return False
        for k in range(len(children)):
            if self.node_child(i, k) != UInt32(Int(children[k])):
                return False
        return True

    def same_hset[E: Intable & ImplicitlyCopyable](self, id: UInt32, items: Span[E, _]) raises BankError -> Bool:
        if Int(self.hset_count.get(UInt64(id))) != len(items):
            return False
        var start = self.hset_items.get(UInt64(id))
        for k in range(len(items)):
            if self.hset_ops.get(start + UInt64(k)) != UInt32(Int(items[k])):
                return False
        return True

    def same_dset(self, id: UInt32, items: Span[UInt64, _]) raises BankError -> Bool:
        if Int(self.dset_count.get(UInt64(id))) != len(items):
            return False
        var start = self.dset_items.get(UInt64(id))
        for k in range(len(items)):
            if self.dset_ops.get(start + UInt64(k)) != items[k]:
                return False
        return True

    def same_theory(self, id: UInt32, entries: Span[UInt32, _]) raises BankError -> Bool:
        if 2 * Int(self.thy_count.get(UInt64(id))) != len(entries):
            return False
        var start = self.thy_vector.get(UInt64(id))
        for k in range(len(entries)):
            if self.thy_ops.get(start + UInt64(k)) != entries[k]:
                return False
        return True

    def same_proof(self, id: UInt32, rule: UInt8, ops: Span[UInt32, _], fields: InlineArray[UInt32, 6]) raises BankError -> Bool:
        var i = UInt64(id)
        if self.prf_rule.get(i) != rule or self.proof_count(i) != len(ops):
            return False
        if (self.prf_conclusion.get(i) != fields[0] or self.prf_hyps.get(i) != fields[1] or self.prf_deps.get(i) != fields[2]
                or self.prf_context.get(i) != fields[3] or self.prf_signature.get(i) != fields[4] or self.prf_home.get(i) != fields[5]):
            return False
        for k in range(len(ops)):
            if self.proof_op(i, k) != ops[k]:
                return False
        return True

    # ================================================================= keys (TD1.10)

    @staticmethod
    def key_bytes(fnv: UInt64) -> UInt64:
        return finish_key(fold(0, fnv))

    @staticmethod
    def key_node[E: Intable & ImplicitlyCopyable](head: UInt32, payload: UInt64, children: Span[E, _]) -> UInt64:
        var h = fold(fold(fold(0, UInt64(head)), payload), UInt64(len(children)))
        for k in range(len(children)):
            h = fold(h, UInt64(Int(children[k])))
        return finish_key(h)

    @staticmethod
    def key_items32[E: Intable & ImplicitlyCopyable](items: Span[E, _], count: Int) -> UInt64:
        var h = fold(0, UInt64(count))
        for k in range(len(items)):
            h = fold(h, UInt64(Int(items[k])))
        return finish_key(h)

    @staticmethod
    def key_items64(items: Span[UInt64, _]) -> UInt64:
        var h = fold(0, UInt64(len(items)))
        for k in range(len(items)):
            h = fold(h, items[k])
        return finish_key(h)

    @staticmethod
    def key_proof(rule: UInt8, ops: Span[UInt32, _], fields: InlineArray[UInt32, 6]) -> UInt64:
        var h = fold(0, UInt64(rule))
        for k in range(6):
            h = fold(h, UInt64(fields[k]))
        h = fold(h, UInt64(len(ops)))
        for k in range(len(ops)):
            h = fold(h, UInt64(ops[k]))
        return finish_key(h)

    @staticmethod
    def key1(a: UInt64) -> UInt64:
        return finish_key(fold(0, a))

    @staticmethod
    def key2(a: UInt64, b: UInt64) -> UInt64:
        return finish_key(fold(fold(0, a), b))

    @staticmethod
    def key3(a: UInt64, b: UInt64, c: UInt64) -> UInt64:
        return finish_key(fold(fold(fold(0, a), b), c))

    @staticmethod
    def key4(a: UInt64, b: UInt64, c: UInt64, d: UInt64) -> UInt64:
        return finish_key(fold(fold(fold(fold(0, a), b), c), d))

    # ================================================================= lookups among ids below a count

    def find_bytes(self, data: Span[UInt8, _], fnv: UInt64, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_bytes(data, fnv, min(count, self.prefix.counts[T_POOL]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.pool_index.start(Self.key_bytes(fnv), UInt64(count))
        while True:
            var id = self.pool_index.next(p, UInt64(count))
            if id == NONE or self.same_bytes(id, data):
                return id

    def find_node[E: Intable & ImplicitlyCopyable](self, head: UInt32, payload: UInt64, children: Span[E, _], count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_node(head, payload, children, min(count, self.prefix.counts[T_NODE]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.node_index.start(Self.key_node(head, payload, children), UInt64(count))
        while True:
            var id = self.node_index.next(p, UInt64(count))
            if id == NONE or self.same_node(id, head, payload, children):
                return id

    def find_local(self, parent: UInt32, type: UInt32, name: UInt32, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_local(parent, type, name, min(count, self.prefix.counts[T_LOCAL]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.local_index.start(Self.key3(UInt64(parent), UInt64(type), UInt64(name)), UInt64(count))
        while True:
            var id = self.local_index.next(p, UInt64(count))
            if id == NONE:
                return id
            var i = UInt64(id)
            if self.local_parent.get(i) == parent and self.local_type.get(i) == type and self.local_name.get(i) == name:
                return id

    def find_context(self, parent: UInt32, theory: UInt32, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_context(parent, theory, min(count, self.prefix.counts[T_CONTEXT]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.ctx_index.start(Self.key2(UInt64(parent), UInt64(theory)), UInt64(count))
        while True:
            var id = self.ctx_index.next(p, UInt64(count))
            if id == NONE:
                return id
            var i = UInt64(id)
            if self.ctx_entry_kind.get(i) == 0 and self.ctx_parent.get(i) == parent and self.ctx_theory.get(i) == theory:
                return id

    def find_assume(self, parent: UInt32, proposition: UInt32, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_assume(parent, proposition, min(count, self.prefix.counts[T_CONTEXT]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.ctx_index.start(Self.key3(UInt64(parent), UInt64(ENTRY_ASSUME), UInt64(proposition)), UInt64(count))
        while True:
            var id = self.ctx_index.next(p, UInt64(count))
            if id == NONE:
                return id
            var i = UInt64(id)
            if (self.ctx_entry_kind.get(i) == ENTRY_ASSUME and self.ctx_parent.get(i) == parent
                    and self.ctx_entry.get(i) == proposition):
                return id

    def find_hset[E: Intable & ImplicitlyCopyable](self, items: Span[E, _], count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_hset(items, min(count, self.prefix.counts[T_HSET]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.hset_index.start(Self.key_items32(items, len(items)), UInt64(count))
        while True:
            var id = self.hset_index.next(p, UInt64(count))
            if id == NONE or self.same_hset(id, items):
                return id

    def find_dset(self, items: Span[UInt64, _], count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_dset(items, min(count, self.prefix.counts[T_DSET]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.dset_index.start(Self.key_items64(items), UInt64(count))
        while True:
            var id = self.dset_index.next(p, UInt64(count))
            if id == NONE or self.same_dset(id, items):
                return id

    def find_theory(self, entries: Span[UInt32, _], count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_theory(entries, min(count, self.prefix.counts[T_THEORY]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.thy_index.start(Self.key_items32(entries, len(entries) // 2), UInt64(count))
        while True:
            var id = self.thy_index.next(p, UInt64(count))
            if id == NONE or self.same_theory(id, entries):
                return id

    def find_proof(self, rule: UInt8, ops: Span[UInt32, _], fields: InlineArray[UInt32, 6], count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_proof(rule, ops, fields, min(count, self.prefix.counts[T_PROOF]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.prf_index.start(Self.key_proof(rule, ops, fields), UInt64(count))
        while True:
            var id = self.prf_index.next(p, UInt64(count))
            if id == NONE or self.same_proof(id, rule, ops, fields):
                return id

    def find_fact(self, term: UInt32, signature: UInt32, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_fact(term, signature, min(count, UInt32(self.prefix.facts)), q)
            if r != NONE and self.parent()[].fact_within(r, self.prefix.counts):
                p = Probe.none()
                return r
        p = self.fact_index.start(Self.key2(UInt64(term), UInt64(signature)), UInt64(count))
        while True:
            var id = self.fact_index.next(p, UInt64(count))
            if id == NONE or (self.fact_term.get(UInt64(id)) == term and self.fact_signature.get(UInt64(id)) == signature):
                return id

    def find_head_of(self, decl: UInt32, part: UInt16, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        """The head of part `part` of declaration `decl`, among heads below `count`, or `NONE`."""
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_head_of(decl, part, min(count, self.prefix.counts[T_HEAD]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.head_by_decl.start(Self.key2(UInt64(decl), UInt64(part)), UInt64(count))
        while True:
            var id = self.head_by_decl.next(p, UInt64(count))
            if id == NONE or (self.head_decl.get(UInt64(id)) == decl and self.head_part.get(UInt64(id)) == part):
                return id

    def find_decl(self, segment: UInt32, name: UInt32, max_position: UInt32, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        """The smallest declaration id of `segment` named `name` with position at most `max_position`, among ids below `count`, or `NONE`."""
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_decl(segment, name, max_position, min(count, self.prefix.counts[T_DECL]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.decl_by_name.start(Self.key2(UInt64(segment), UInt64(name)), UInt64(count))
        var best = NONE
        while True:
            var id = self.decl_by_name.next(p, UInt64(count))
            if id == NONE:
                return best
            var i = UInt64(id)
            if (self.decl_segment.get(i) == segment and self.decl_name.get(i) == name
                    and self.decl_position.get(i) <= max_position and id < best):
                best = id

    def find_decl_at(self, segment: UInt32, position: UInt32, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        """The declaration at `position` of `segment`, among ids below `count`, or `NONE`."""
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_decl_at(segment, position, min(count, self.prefix.counts[T_DECL]), q)
            if r != NONE:
                p = Probe.none()
                return r
        p = self.decl_by_position.start(Self.key2(UInt64(segment), UInt64(position)), UInt64(count))
        while True:
            var id = self.decl_by_position.next(p, UInt64(count))
            if id == NONE or (self.decl_segment.get(UInt64(id)) == segment and self.decl_position.get(UInt64(id)) == position):
                return id

    @staticmethod
    @always_inline
    def key_class(kind: UInt8, operand: UInt32) -> UInt64:
        """`decl_by_class`'s key: a declaration's kind and its operand 0; with `NONE`, `decl_by_kind`'s."""
        return Self.key2(UInt64(kind), UInt64(operand))

    def collect_class_decls(self, kind: UInt8, operand: UInt32, count: UInt32, mut out: List[UInt32],
                            mut budget: Budget) raises BankError:
        """Read the finite class index with charged visits, output growth and ordering comparisons."""
        budget.charge(1)
        if self.ws:
            self.parent()[].collect_class_decls(kind, operand, min(count, self.prefix.counts[T_DECL]), out, budget)
        var start = len(out)
        if operand == NONE:
            var p = self.decl_by_kind.start(Self.key_class(kind, NONE), UInt64(count))
            while True:
                budget.charge(1)
                var id = self.decl_by_kind.next(p, UInt64(count))
                if id == NONE:
                    break
                if self.decl_kind.get(UInt64(id)) == kind:
                    budget.charge(1)
                    out.append(id)
        else:
            var p = self.decl_by_class.start(Self.key_class(kind, operand), UInt64(count))
            while True:
                budget.charge(1)
                var id = self.decl_by_class.next(p, UInt64(count))
                if id == NONE:
                    break
                var i = UInt64(id)
                if self.decl_kind.get(i) == kind and self.decl_operands.get(UInt64(self.decl_ops.get(i))) == operand:
                    budget.charge(1)
                    out.append(id)
        # Candidates come newest segment first: put this store's in commit order.
        for a in range(start + 1, len(out)):
            budget.charge(1)
            var x = out[a]
            var b = a
            while b > start:
                budget.charge(1)
                if out[b - 1] <= x:
                    break
                out[b] = out[b - 1]
                b -= 1
            out[b] = x

    def find_answer(self, kind: UInt8, a: UInt32, b: UInt32, c: UInt32, count: UInt32, mut p: Probe) raises BankError -> UInt32:
        if self.ws:
            var q = Probe.none()
            var r = self.parent()[].find_answer(kind, a, b, c, min(count, UInt32(self.prefix.answers)), q)
            if r != NONE and self.parent()[].answer_within(r, self.prefix.counts):
                p = Probe.none()
                return r
        p = self.ans_index.start(Self.key4(UInt64(kind), UInt64(a), UInt64(b), UInt64(c)), UInt64(count))
        while True:
            var id = self.ans_index.next(p, UInt64(count))
            if id == NONE:
                return id
            var i = UInt64(id)
            if self.ans_kind.get(i) == kind and self.ans_a.get(i) == a and self.ans_b.get(i) == b and self.ans_c.get(i) == c:
                return id

    # ================================================================= workspaces (TD1.12)

    def make_workspace(mut self, parent: ArcPointer[_DagStore], prefix: Prefix) raises BankError:
        """Turn this fresh store into a workspace over `prefix` of `parent`: its columns read the parent's below the
        prefix, and its ids and sequence numbers continue the prefix's.

        Args:
            parent: The parent's storage: the base or a workspace.
            prefix: The parent's rows the workspace lies over.

        Raises:
            BankError: Never at this revision: making a workspace allocates nothing it charges (TD1.12(4)).
        """
        ref p = parent[]
        self.ws = True
        self.parent_addr = UInt64(Int(Pointer(to=parent[])))
        self.keep = Optional(parent.copy())
        self.prefix = prefix.copy()
        self.epoch_ptr = p.epoch_ptr
        self.meter[1] = p.meter[1] - min(p.meter[0], p.meter[1])
        var c0 = self.limits.workspace_first_segment_rows
        var cm = self.limits.segment_rows
        var gs = self.limits.segment_growth_shift
        var ep = self.epoch_ptr
        var ns = Int(max(self.limits.reader_slots, 1))
        var span = SegmentIndex(c0, cm, gs, ep, ns, 0, _WS_SEGMENTS, False).capacity()
        self.index_capacity = UInt64.MAX
        var s0 = prefix.seq
        # Fresh log, checkpoints and records: the parent's below the prefix, the workspace's own above.
        self.log = Log(True)
        self.cp_big = Col64(True)
        self.cp_small = Col16(True)
        self.cp_ops = Col64(True)
        self.wm = Col64(True)
        self.log.overlay(UInt64(Int(Pointer(to=p.log))), s0)
        self.cp_small.overlay(UInt64(Int(Pointer(to=p.cp_small))), ((s0 >> 8) + 1) * UInt64(TABLES))
        self.cp_ops.overlay(UInt64(Int(Pointer(to=p.cp_ops))), ((s0 >> 8) + 1) * UInt64(_OPS))
        self.cp_big.overlay(UInt64(Int(Pointer(to=p.cp_big))), ((s0 >> 16) + 1) * UInt64(TABLES))
        self.wm.overlay(0, 0)
        for t in range(TABLES):
            self.counts[t] = prefix.counts[t]
        self.big = p.counts_at((s0 >> 16) << 16)
        self.seq = s0
        self.committed.store[ordering=Ordering.RELEASE](s0)
        self.pool_start.overlay(UInt64(Int(Pointer(to=p.pool_start))), UInt64(prefix.counts[T_POOL]))
        self.pool_length.overlay(UInt64(Int(Pointer(to=p.pool_length))), UInt64(prefix.counts[T_POOL]))
        self.pool_fnv.overlay(UInt64(Int(Pointer(to=p.pool_fnv))), UInt64(prefix.counts[T_POOL]))
        self.head_name.overlay(UInt64(Int(Pointer(to=p.head_name))), UInt64(prefix.counts[T_HEAD]))
        self.head_key.overlay(UInt64(Int(Pointer(to=p.head_key))), UInt64(prefix.counts[T_HEAD]))
        self.head_arity.overlay(UInt64(Int(Pointer(to=p.head_arity))), UInt64(prefix.counts[T_HEAD]))
        self.head_arity_kind.overlay(UInt64(Int(Pointer(to=p.head_arity_kind))), UInt64(prefix.counts[T_HEAD]))
        self.head_payload_kind.overlay(UInt64(Int(Pointer(to=p.head_payload_kind))), UInt64(prefix.counts[T_HEAD]))
        self.head_binder.overlay(UInt64(Int(Pointer(to=p.head_binder))), UInt64(prefix.counts[T_HEAD]))
        self.head_bvar.overlay(UInt64(Int(Pointer(to=p.head_bvar))), UInt64(prefix.counts[T_HEAD]))
        self.head_flags.overlay(UInt64(Int(Pointer(to=p.head_flags))), UInt64(prefix.counts[T_HEAD]))
        self.head_decl.overlay(UInt64(Int(Pointer(to=p.head_decl))), UInt64(prefix.counts[T_HEAD]))
        self.head_role.overlay(UInt64(Int(Pointer(to=p.head_role))), UInt64(prefix.counts[T_HEAD]))
        self.head_part.overlay(UInt64(Int(Pointer(to=p.head_part))), UInt64(prefix.counts[T_HEAD]))
        self.node_head.overlay(UInt64(Int(Pointer(to=p.node_head))), UInt64(prefix.counts[T_NODE]))
        self.node_form.overlay(UInt64(Int(Pointer(to=p.node_form))), UInt64(prefix.counts[T_NODE]))
        self.node_data.overlay(UInt64(Int(Pointer(to=p.node_data))), UInt64(prefix.counts[T_NODE]))
        self.node_shash.overlay(UInt64(Int(Pointer(to=p.node_shash))), UInt64(prefix.counts[T_NODE]))
        self.node_loose.overlay(UInt64(Int(Pointer(to=p.node_loose))), UInt64(prefix.counts[T_NODE]))
        self.node_flags.overlay(UInt64(Int(Pointer(to=p.node_flags))), UInt64(prefix.counts[T_NODE]))
        self.local_parent.overlay(UInt64(Int(Pointer(to=p.local_parent))), UInt64(prefix.counts[T_LOCAL]))
        self.local_type.overlay(UInt64(Int(Pointer(to=p.local_type))), UInt64(prefix.counts[T_LOCAL]))
        self.local_name.overlay(UInt64(Int(Pointer(to=p.local_name))), UInt64(prefix.counts[T_LOCAL]))
        self.local_seq.overlay(UInt64(Int(Pointer(to=p.local_seq))), UInt64(prefix.counts[T_LOCAL]))
        self.ctx_parent.overlay(UInt64(Int(Pointer(to=p.ctx_parent))), UInt64(prefix.counts[T_CONTEXT]))
        self.ctx_theory.overlay(UInt64(Int(Pointer(to=p.ctx_theory))), UInt64(prefix.counts[T_CONTEXT]))
        self.ctx_entry_kind.overlay(UInt64(Int(Pointer(to=p.ctx_entry_kind))), UInt64(prefix.counts[T_CONTEXT]))
        self.ctx_entry.overlay(UInt64(Int(Pointer(to=p.ctx_entry))), UInt64(prefix.counts[T_CONTEXT]))
        self.ctx_depth.overlay(UInt64(Int(Pointer(to=p.ctx_depth))), UInt64(prefix.counts[T_CONTEXT]))
        self.ctx_jump.overlay(UInt64(Int(Pointer(to=p.ctx_jump))), UInt64(prefix.counts[T_CONTEXT]))
        self.ctx_sorts.overlay(UInt64(Int(Pointer(to=p.ctx_sorts))), UInt64(prefix.counts[T_CONTEXT]))
        self.hset_items.overlay(UInt64(Int(Pointer(to=p.hset_items))), UInt64(prefix.counts[T_HSET]))
        self.hset_count.overlay(UInt64(Int(Pointer(to=p.hset_count))), UInt64(prefix.counts[T_HSET]))
        self.dset_items.overlay(UInt64(Int(Pointer(to=p.dset_items))), UInt64(prefix.counts[T_DSET]))
        self.dset_count.overlay(UInt64(Int(Pointer(to=p.dset_count))), UInt64(prefix.counts[T_DSET]))
        self.seg_base.overlay(UInt64(Int(Pointer(to=p.seg_base))), UInt64(prefix.counts[T_SEGMENT]))
        self.decl_kind.overlay(UInt64(Int(Pointer(to=p.decl_kind))), UInt64(prefix.counts[T_DECL]))
        self.decl_segment.overlay(UInt64(Int(Pointer(to=p.decl_segment))), UInt64(prefix.counts[T_DECL]))
        self.decl_position.overlay(UInt64(Int(Pointer(to=p.decl_position))), UInt64(prefix.counts[T_DECL]))
        self.decl_parent.overlay(UInt64(Int(Pointer(to=p.decl_parent))), UInt64(prefix.counts[T_DECL]))
        self.decl_name.overlay(UInt64(Int(Pointer(to=p.decl_name))), UInt64(prefix.counts[T_DECL]))
        self.decl_ops.overlay(UInt64(Int(Pointer(to=p.decl_ops))), UInt64(prefix.counts[T_DECL]))
        self.decl_ops_count.overlay(UInt64(Int(Pointer(to=p.decl_ops_count))), UInt64(prefix.counts[T_DECL]))
        self.s_target.overlay(UInt64(Int(Pointer(to=p.s_target))), UInt64(prefix.counts[T_DECL]))
        self.s_targs.overlay(UInt64(Int(Pointer(to=p.s_targs))), UInt64(prefix.counts[T_DECL]))
        self.s_ntargs.overlay(UInt64(Int(Pointer(to=p.s_ntargs))), UInt64(prefix.counts[T_DECL]))
        self.s_params.overlay(UInt64(Int(Pointer(to=p.s_params))), UInt64(prefix.counts[T_DECL]))
        self.s_flags.overlay(UInt64(Int(Pointer(to=p.s_flags))), UInt64(prefix.counts[T_DECL]))
        self.s_lit.overlay(UInt64(Int(Pointer(to=p.s_lit))), UInt64(prefix.counts[T_DECL]))
        self.thy_vector.overlay(UInt64(Int(Pointer(to=p.thy_vector))), UInt64(prefix.counts[T_THEORY]))
        self.thy_count.overlay(UInt64(Int(Pointer(to=p.thy_count))), UInt64(prefix.counts[T_THEORY]))
        self.thy_kind.overlay(UInt64(Int(Pointer(to=p.thy_kind))), UInt64(prefix.counts[T_THEORY]))
        self.thy_ambient.overlay(UInt64(Int(Pointer(to=p.thy_ambient))), UInt64(prefix.counts[T_THEORY]))
        self.prf_rule.overlay(UInt64(Int(Pointer(to=p.prf_rule))), UInt64(prefix.counts[T_PROOF]))
        self.prf_form.overlay(UInt64(Int(Pointer(to=p.prf_form))), UInt64(prefix.counts[T_PROOF]))
        self.prf_data.overlay(UInt64(Int(Pointer(to=p.prf_data))), UInt64(prefix.counts[T_PROOF]))
        self.prf_conclusion.overlay(UInt64(Int(Pointer(to=p.prf_conclusion))), UInt64(prefix.counts[T_PROOF]))
        self.prf_hyps.overlay(UInt64(Int(Pointer(to=p.prf_hyps))), UInt64(prefix.counts[T_PROOF]))
        self.prf_deps.overlay(UInt64(Int(Pointer(to=p.prf_deps))), UInt64(prefix.counts[T_PROOF]))
        self.prf_context.overlay(UInt64(Int(Pointer(to=p.prf_context))), UInt64(prefix.counts[T_PROOF]))
        self.prf_signature.overlay(UInt64(Int(Pointer(to=p.prf_signature))), UInt64(prefix.counts[T_PROOF]))
        self.prf_home.overlay(UInt64(Int(Pointer(to=p.prf_home))), UInt64(prefix.counts[T_PROOF]))
        self.pool_bytes.overlay(UInt64(Int(Pointer(to=p.pool_bytes))), prefix.lengths[0])
        self.node_ops.overlay(UInt64(Int(Pointer(to=p.node_ops))), prefix.lengths[1])
        self.hset_ops.overlay(UInt64(Int(Pointer(to=p.hset_ops))), prefix.lengths[2])
        self.dset_ops.overlay(UInt64(Int(Pointer(to=p.dset_ops))), prefix.lengths[3])
        self.decl_operands.overlay(UInt64(Int(Pointer(to=p.decl_operands))), prefix.lengths[4])
        self.thy_ops.overlay(UInt64(Int(Pointer(to=p.thy_ops))), prefix.lengths[5])
        self.prf_operands.overlay(UInt64(Int(Pointer(to=p.prf_operands))), prefix.lengths[6])
        self.lit_count = UInt32(prefix.lengths[_PUB_LITS])
        self.lit_carrier.overlay(UInt64(Int(Pointer(to=p.lit_carrier))), prefix.lengths[_PUB_LITS] * 1)
        self.lit_domain.overlay(UInt64(Int(Pointer(to=p.lit_domain))), prefix.lengths[_PUB_LITS] * 1)
        self.lit_impl.overlay(UInt64(Int(Pointer(to=p.lit_impl))), prefix.lengths[_PUB_LITS] * 1)
        self.lit_base.overlay(UInt64(Int(Pointer(to=p.lit_base))), prefix.lengths[_PUB_LITS] * 1)
        self.lit_bind.overlay(UInt64(Int(Pointer(to=p.lit_bind))), prefix.lengths[_PUB_LITS] * UInt64(LITERAL_OPS))
        self.lit_laws.overlay(UInt64(Int(Pointer(to=p.lit_laws))), prefix.lengths[_PUB_LITS] * UInt64(LITERAL_LAWS))
        self.fact_term.overlay(UInt64(Int(Pointer(to=p.fact_term))), prefix.facts)
        self.fact_signature.overlay(UInt64(Int(Pointer(to=p.fact_signature))), prefix.facts)
        self.fact_type.overlay(UInt64(Int(Pointer(to=p.fact_type))), prefix.facts)
        self.fact_home.overlay(UInt64(Int(Pointer(to=p.fact_home))), prefix.facts)
        self.fact_scope.overlay(UInt64(Int(Pointer(to=p.fact_scope))), prefix.facts)
        self.fact_sorted_tvars.overlay(UInt64(Int(Pointer(to=p.fact_sorted_tvars))), prefix.facts)
        self.fact_locals.overlay(UInt64(Int(Pointer(to=p.fact_locals))), prefix.facts)
        self.fact_flags.overlay(UInt64(Int(Pointer(to=p.fact_flags))), prefix.facts)
        self.fact_weight.overlay(UInt64(Int(Pointer(to=p.fact_weight))), prefix.facts)
        self.ans_kind.overlay(UInt64(Int(Pointer(to=p.ans_kind))), prefix.answers)
        self.ans_a.overlay(UInt64(Int(Pointer(to=p.ans_a))), prefix.answers)
        self.ans_b.overlay(UInt64(Int(Pointer(to=p.ans_b))), prefix.answers)
        self.ans_c.overlay(UInt64(Int(Pointer(to=p.ans_c))), prefix.answers)
        self.ans_value.overlay(UInt64(Int(Pointer(to=p.ans_value))), prefix.answers)
        self.ans_flags.overlay(UInt64(Int(Pointer(to=p.ans_flags))), prefix.answers)
        self.ans_weight.overlay(UInt64(Int(Pointer(to=p.ans_weight))), prefix.answers)
        self.fact_count = UInt32(prefix.facts)
        self.ans_count = UInt32(prefix.answers)
        self.pool_index = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_POOL]), _WS_SEGMENTS, False)
        self.table_caps[T_POOL] = UInt64(prefix.counts[T_POOL]) + span
        self.head_by_decl = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_HEAD]), _WS_SEGMENTS, False)
        self.table_caps[T_HEAD] = UInt64(prefix.counts[T_HEAD]) + span
        self.node_index = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_NODE]), _WS_SEGMENTS, False)
        self.table_caps[T_NODE] = UInt64(prefix.counts[T_NODE]) + span
        self.local_index = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_LOCAL]), _WS_SEGMENTS, False)
        self.table_caps[T_LOCAL] = UInt64(prefix.counts[T_LOCAL]) + span
        self.ctx_index = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_CONTEXT]), _WS_SEGMENTS, False)
        self.table_caps[T_CONTEXT] = UInt64(prefix.counts[T_CONTEXT]) + span
        self.hset_index = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_HSET]), _WS_SEGMENTS, False)
        self.table_caps[T_HSET] = UInt64(prefix.counts[T_HSET]) + span
        self.dset_index = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_DSET]), _WS_SEGMENTS, False)
        self.table_caps[T_DSET] = UInt64(prefix.counts[T_DSET]) + span
        self.decl_by_name = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_DECL]), _WS_SEGMENTS, False)
        self.table_caps[T_DECL] = UInt64(prefix.counts[T_DECL]) + span
        self.decl_by_position = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_DECL]), _WS_SEGMENTS, False)
        self.decl_by_class = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_DECL]), _WS_SEGMENTS, False)
        self.decl_by_kind = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_DECL]), _WS_SEGMENTS, False)
        self.table_caps[T_DECL] = UInt64(prefix.counts[T_DECL]) + span
        self.thy_index = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_THEORY]), _WS_SEGMENTS, False)
        self.table_caps[T_THEORY] = UInt64(prefix.counts[T_THEORY]) + span
        self.prf_index = SegmentIndex(c0, cm, gs, ep, ns, UInt64(prefix.counts[T_PROOF]), _WS_SEGMENTS, False)
        self.table_caps[T_PROOF] = UInt64(prefix.counts[T_PROOF]) + span
        self.table_caps[T_SEGMENT] = UInt64(prefix.counts[T_SEGMENT]) + span
        self.fact_index = SegmentIndex(c0, cm, gs, ep, ns, prefix.facts, _WS_SEGMENTS, False)
        self.ans_index = SegmentIndex(c0, cm, gs, ep, ns, prefix.answers, _WS_SEGMENTS, False)
        self.index_capacity = min(prefix.facts, prefix.answers) + span
        var mp = self.meter_ptr
        self.log.bind_meter(mp)
        self.cp_big.bind_meter(mp)
        self.cp_small.bind_meter(mp)
        self.cp_ops.bind_meter(mp)
        self.wm.bind_meter(mp)
        comptime for k in range(_INDEXES):
            self._index[k]().bind_meter(mp)
        self.children_made = 0
        # The structural heads count only when the prefix holds them (a parent may register them above it).
        self.bvar_head = p.bvar_head if p.bvar_head < prefix.counts[T_HEAD] else NONE
        self.local_head = p.local_head if p.local_head < prefix.counts[T_HEAD] else NONE
        if p.core_set.load[ordering=Ordering.ACQUIRE]() != 0:
            self.core = p.core
            self.core_set.store[ordering=Ordering.RELEASE](1)
        # Both marks start at the prefix's end (TD1.12(1)): the prefix is verified, and a check passes a declaration
        # or theory row only below the theory mark, so the prefix holds no undecided one. The workspace's own theory
        # pass has not stopped.
        self.watermark = s0
        self.theory_mark = s0
        self.theory_refused = False
        self.annotation_fault = -1
        self.wm_count.store[ordering=Ordering.RELEASE](0)
        self.push_record()

    def seg_count(self, g: UInt32) raises BankError -> UInt32:
        """The declarations committed in segment `g`; a workspace finds them by the positions, which run from 1.

        Args:
            g: A segment below the count.

        Returns:
            Its declaration count.

        Raises:
            BankError: `STORAGE` from reading a row.
        """
        if not self.ws:
            return self.seg_decls[Int(g)]
        var probe = Probe.none()
        var n = self.counts[T_DECL]
        if self.find_decl_at(g, 1, n, probe) == NONE:
            return 0
        var lo: UInt32 = 1
        var step: UInt32 = 1
        while lo + step < NONE - 1 and self.find_decl_at(g, lo + step, n, probe) != NONE:
            lo += step
            step *= 2
        var hi = lo + step  # absent
        while hi - lo > 1:
            var mid = lo + (hi - lo) // 2
            if self.find_decl_at(g, mid, n, probe) != NONE:
                lo = mid
            else:
                hi = mid
        return lo

    def lock(self):
        """Take the writers' mutex, spinning; no reader takes it."""
        while True:
            var expected: UInt64 = 0
            if Atomic[UInt64].compare_exchange(self.wlock_ptr, expected, 1):
                return

    def unlock(self):
        """Release the writers' mutex."""
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.wlock_ptr, 0)

    def children(self) -> Int:
        """A workspace's children not yet committed or discarded (word 1 of the writers' mutex list).

        Returns:
            The count.
        """
        return Int(Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self.wlock_ptr.unsafe_offset(1)))

    def add_child(self, delta: Int):
        """Count a child opened (+1) or closed (−1); when the last child of a discarded workspace closes, close
        that workspace in its own parent.

        Args:
            delta: +1 or −1.
        """
        var old = Atomic[UInt64].fetch_add(self.wlock_ptr.unsafe_offset(1), UInt64(1) if delta > 0 else UInt64.MAX)
        if delta < 0 and old == 1:
            self._release_parent()

    def close_in_parent(self):
        """A workspace is discarded or committed: close it in its parent now, or when its last open child closes."""
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.wlock_ptr.unsafe_offset(2), 1)
        if self.children() == 0:
            self._release_parent()

    def _release_parent(self):
        var expected: UInt64 = 1
        if Atomic[UInt64].compare_exchange(self.wlock_ptr.unsafe_offset(2), expected, 0):
            self.parent()[].add_child(-1)

    def seg_append(mut self):
        """Start a new segment's declaration count."""
        if not self.ws:
            self.seg_decls.append(0)

    def seg_set(mut self, g: UInt32, count: UInt32):
        """Record segment `g`'s declaration count.

        Args:
            g: The segment.
            count: Its new count.
        """
        if not self.ws:
            self.seg_decls[Int(g)] = count

    def take_mark(self) -> WorkspaceMark:
        """The state a truncation returns to (TD1.12(4)).

        Returns:
            The mark.
        """
        var m = WorkspaceMark()
        m.token = self.token
        m.generation = self.generation
        m.seq = self.seq
        for t in range(TABLES):
            m.counts[t] = self.counts[t]
            m.big[t] = self.big[t]
        m.lengths[0] = self.pool_bytes.length()
        m.lengths[1] = self.node_ops.length()
        m.lengths[2] = self.hset_ops.length()
        m.lengths[3] = self.dset_ops.length()
        m.lengths[4] = self.decl_operands.length()
        m.lengths[5] = self.thy_ops.length()
        m.lengths[6] = self.prf_operands.length()
        m.lengths[_PUB_LITS] = UInt64(self.lit_count)
        m.cp_big = self.cp_big.length()
        m.cp_small = self.cp_small.length()
        m.cp_ops = self.cp_ops.length()
        m.records = self.wm_count.load[ordering=Ordering.RELAXED]()
        m.watermark = self.watermark
        m.theory_mark = self.theory_mark
        m.refused = self.refused
        m.refusal_seq = self.refusal_seq
        m.refusal_code = self.refusal_code
        m.theory_refused = self.theory_refused
        m.theory_refusal_seq = self.theory_refusal_seq
        m.theory_refusal_code = self.theory_refusal_code
        m.facts = self.fact_count
        m.answers = self.ans_count
        m.children_made = self.children_made
        m.bvar_head = self.bvar_head
        m.local_head = self.local_head
        return m^

    def truncate_to(mut self, m: WorkspaceMark, bump: Bool = True) raises BankError:
        """Drop everything above the mark: index entries by backward shift, then rows, annotations, records and
        the structural heads; then advance the generation (TD1.12(4)). Only the workspace's coordinator calls it, with no reader.

        Args:
            m: A mark of this workspace that no later truncation passed below.
            bump: False for a failed commit's rollback, whose rows no view saw: the generation stays.

        Raises:
            BankError: `STORAGE` from reading a row's key; `CAPACITY`, before anything changes, when the generation
                cannot advance (a wrapped generation would make stale handles and verdicts current again, G4).
        """
        if bump and self.generation == UInt32.MAX:
            raise BankError(BankErrorKind.CAPACITY, "the workspace generation is exhausted")
        var addr = UInt64(Int(Pointer(to=self)))
        comptime for k in range(_ROW_INDEXES):
            comptime t = _INDEX_TABLE[k]
            self._index[k]().truncate(m.counts[t], self.counts[t], _Keys(addr, k))
        self.fact_index.truncate(m.facts, self.fact_count, _Keys(addr, _K_FACT_INDEX))
        self.ans_index.truncate(m.answers, self.ans_count, _Keys(addr, _K_ANS_INDEX))
        self._truncate_rows(m)
        self._truncate_annotations(m.facts, m.answers)
        self.log.truncate(m.seq)
        self.cp_big.truncate(m.cp_big)
        self.cp_small.truncate(m.cp_small)
        self.cp_ops.truncate(m.cp_ops)
        self.wm.truncate(m.records * UInt64(RECORD))
        self.wm_count.store[ordering=Ordering.RELEASE](m.records)
        self.seq = m.seq
        for t in range(TABLES):
            self.counts[t] = m.counts[t]
            self.big[t] = m.big[t]
        self.lit_count = UInt32(m.lengths[_PUB_LITS])
        self.watermark = m.watermark
        self.theory_mark = m.theory_mark
        self.refused = m.refused
        self.refusal_seq = m.refusal_seq
        self.refusal_code = m.refusal_code
        self.theory_refused = m.theory_refused
        self.theory_refusal_seq = m.theory_refusal_seq
        self.theory_refusal_code = m.theory_refusal_code
        self.fact_count = m.facts
        self.ans_count = m.answers
        self.bvar_head = m.bvar_head
        self.local_head = m.local_head
        self.committed.store[ordering=Ordering.RELEASE](min(self.committed.load[ordering=Ordering.RELAXED](), m.seq))
        if bump:
            self.truncations.append(m.seq)
            self.truncations.append(UInt64(m.facts))
            self.truncations.append(UInt64(m.answers))
            self.truncations.append(m.records)
            self.generation += 1

    def fact_within(self, id: UInt32, counts: InlineArray[UInt32, TABLES]) raises BankError -> Bool:
        """Whether every row a stored fact names lies below `counts`: a workspace sees a parent's fact only then.

        Args:
            id: The fact.
            counts: A prefix's counts.

        Returns:
            True when it does.

        Raises:
            BankError: `STORAGE` from a spilled block.
        """
        var i = UInt64(id)
        return (_below(self.fact_term.get(i), counts[T_NODE]) and _below(self.fact_signature.get(i), counts[T_THEORY])
                and _below(self.fact_type.get(i), counts[T_NODE]) and _below(self.fact_home.get(i), counts[T_THEORY])
                and _below(self.fact_scope.get(i), counts[T_CONTEXT]) and _below(self.fact_locals.get(i), counts[T_DSET])
                and _below(self.fact_sorted_tvars.get(i), counts[T_DSET]))

    def answer_within(self, id: UInt32, counts: InlineArray[UInt32, TABLES]) raises BankError -> Bool:
        """Whether every row a stored answer names lies below `counts` (its kind's tables, TD1.6).

        Args:
            id: The answer.
            counts: A prefix's counts.

        Returns:
            True when it does.

        Raises:
            BankError: `STORAGE` from a spilled block.
        """
        var i = UInt64(id)
        var kind = self.ans_kind.get(i)
        var tables = answer_tables(kind)
        var fields = InlineArray[UInt32, 4](fill=NONE)
        fields[0] = self.ans_a.get(i)
        fields[1] = self.ans_b.get(i)
        fields[2] = self.ans_c.get(i)
        fields[3] = self.ans_value.get(i)
        if kind == ANSWER_BINDING and fields[3] != NONE:
            fields[3] = fields[3] >> 4
            tables[3] = T_DECL
        for k in range(4):
            if tables[k] >= 0 and not _below(fields[k], counts[tables[k]]):
                return False
        return True

    @always_inline
    def _index[k: Int](ref self) -> ref [
        self.pool_index, self.head_by_decl, self.node_index, self.local_index, self.ctx_index, self.hset_index,
        self.dset_index, self.decl_by_name, self.decl_by_position, self.decl_by_class, self.decl_by_kind,
        self.thy_index, self.prf_index, self.fact_index, self.ans_index,
    ] SegmentIndex:
        """The index of `_K_` code `k`, resolved at compile time."""
        comptime if k == _K_POOL_INDEX:
            return self.pool_index
        elif k == _K_HEAD_BY_DECL:
            return self.head_by_decl
        elif k == _K_NODE_INDEX:
            return self.node_index
        elif k == _K_LOCAL_INDEX:
            return self.local_index
        elif k == _K_CTX_INDEX:
            return self.ctx_index
        elif k == _K_HSET_INDEX:
            return self.hset_index
        elif k == _K_DSET_INDEX:
            return self.dset_index
        elif k == _K_DECL_BY_NAME:
            return self.decl_by_name
        elif k == _K_DECL_BY_POSITION:
            return self.decl_by_position
        elif k == _K_DECL_BY_CLASS:
            return self.decl_by_class
        elif k == _K_DECL_BY_KIND:
            return self.decl_by_kind
        elif k == _K_THY_INDEX:
            return self.thy_index
        elif k == _K_PRF_INDEX:
            return self.prf_index
        elif k == _K_FACT_INDEX:
            return self.fact_index
        else:
            comptime assert k == _K_ANS_INDEX, "not an index code"
            return self.ans_index

    def full_probes(self) -> UInt64:
        """Probes, over every index, that found a segment without an empty slot (debug; 0 when healthy).

        Returns:
            The count.
        """
        var n: UInt64 = 0
        comptime for k in range(_INDEXES):
            n += self._index[k]().full_probes()
        return n

    def hold_merges(mut self):
        """Defer index merges while a commit into the base may roll back (TD1.12(6))."""
        comptime for k in range(_INDEXES):
            self._index[k]().hold()

    def release_merges(mut self):
        """Allow index merges again; the caller does not hold the writers' mutex."""
        comptime for k in range(_ROW_INDEXES):
            self._index[k]().release()
        # `submit` inserts into and merges the fact and answer indexes under the writers' mutex.
        self.lock()
        self.fact_index.release()
        self.ans_index.release()
        self.unlock()

    def _truncate_rows(mut self, m: WorkspaceMark):
        # The sequenced tables' columns and operand columns, to the mark's counts and lengths.
        self.pool_start.truncate(UInt64(m.counts[T_POOL]))
        self.pool_length.truncate(UInt64(m.counts[T_POOL]))
        self.pool_fnv.truncate(UInt64(m.counts[T_POOL]))
        self.head_name.truncate(UInt64(m.counts[T_HEAD]))
        self.head_key.truncate(UInt64(m.counts[T_HEAD]))
        self.head_arity.truncate(UInt64(m.counts[T_HEAD]))
        self.head_arity_kind.truncate(UInt64(m.counts[T_HEAD]))
        self.head_payload_kind.truncate(UInt64(m.counts[T_HEAD]))
        self.head_binder.truncate(UInt64(m.counts[T_HEAD]))
        self.head_bvar.truncate(UInt64(m.counts[T_HEAD]))
        self.head_flags.truncate(UInt64(m.counts[T_HEAD]))
        self.head_decl.truncate(UInt64(m.counts[T_HEAD]))
        self.head_role.truncate(UInt64(m.counts[T_HEAD]))
        self.head_part.truncate(UInt64(m.counts[T_HEAD]))
        self.node_head.truncate(UInt64(m.counts[T_NODE]))
        self.node_form.truncate(UInt64(m.counts[T_NODE]))
        self.node_data.truncate(UInt64(m.counts[T_NODE]))
        self.node_shash.truncate(UInt64(m.counts[T_NODE]))
        self.node_loose.truncate(UInt64(m.counts[T_NODE]))
        self.node_flags.truncate(UInt64(m.counts[T_NODE]))
        self.local_parent.truncate(UInt64(m.counts[T_LOCAL]))
        self.local_type.truncate(UInt64(m.counts[T_LOCAL]))
        self.local_name.truncate(UInt64(m.counts[T_LOCAL]))
        self.local_seq.truncate(UInt64(m.counts[T_LOCAL]))
        self.ctx_parent.truncate(UInt64(m.counts[T_CONTEXT]))
        self.ctx_theory.truncate(UInt64(m.counts[T_CONTEXT]))
        self.ctx_entry_kind.truncate(UInt64(m.counts[T_CONTEXT]))
        self.ctx_entry.truncate(UInt64(m.counts[T_CONTEXT]))
        self.ctx_depth.truncate(UInt64(m.counts[T_CONTEXT]))
        self.ctx_jump.truncate(UInt64(m.counts[T_CONTEXT]))
        self.ctx_sorts.truncate(UInt64(m.counts[T_CONTEXT]))
        self.hset_items.truncate(UInt64(m.counts[T_HSET]))
        self.hset_count.truncate(UInt64(m.counts[T_HSET]))
        self.dset_items.truncate(UInt64(m.counts[T_DSET]))
        self.dset_count.truncate(UInt64(m.counts[T_DSET]))
        self.seg_base.truncate(UInt64(m.counts[T_SEGMENT]))
        self.decl_kind.truncate(UInt64(m.counts[T_DECL]))
        self.decl_segment.truncate(UInt64(m.counts[T_DECL]))
        self.decl_position.truncate(UInt64(m.counts[T_DECL]))
        self.decl_parent.truncate(UInt64(m.counts[T_DECL]))
        self.decl_name.truncate(UInt64(m.counts[T_DECL]))
        self.decl_ops.truncate(UInt64(m.counts[T_DECL]))
        self.decl_ops_count.truncate(UInt64(m.counts[T_DECL]))
        self.s_target.truncate(UInt64(m.counts[T_DECL]))
        self.s_targs.truncate(UInt64(m.counts[T_DECL]))
        self.s_ntargs.truncate(UInt64(m.counts[T_DECL]))
        self.s_params.truncate(UInt64(m.counts[T_DECL]))
        self.s_flags.truncate(UInt64(m.counts[T_DECL]))
        self.s_lit.truncate(UInt64(m.counts[T_DECL]))
        self.thy_vector.truncate(UInt64(m.counts[T_THEORY]))
        self.thy_count.truncate(UInt64(m.counts[T_THEORY]))
        self.thy_kind.truncate(UInt64(m.counts[T_THEORY]))
        self.thy_ambient.truncate(UInt64(m.counts[T_THEORY]))
        self.prf_rule.truncate(UInt64(m.counts[T_PROOF]))
        self.prf_form.truncate(UInt64(m.counts[T_PROOF]))
        self.prf_data.truncate(UInt64(m.counts[T_PROOF]))
        self.prf_conclusion.truncate(UInt64(m.counts[T_PROOF]))
        self.prf_hyps.truncate(UInt64(m.counts[T_PROOF]))
        self.prf_deps.truncate(UInt64(m.counts[T_PROOF]))
        self.prf_context.truncate(UInt64(m.counts[T_PROOF]))
        self.prf_signature.truncate(UInt64(m.counts[T_PROOF]))
        self.prf_home.truncate(UInt64(m.counts[T_PROOF]))
        self.pool_bytes.truncate(m.lengths[0])
        self.node_ops.truncate(m.lengths[1])
        self.hset_ops.truncate(m.lengths[2])
        self.dset_ops.truncate(m.lengths[3])
        self.decl_operands.truncate(m.lengths[4])
        self.thy_ops.truncate(m.lengths[5])
        self.prf_operands.truncate(m.lengths[6])
        self.lit_carrier.truncate(m.lengths[_PUB_LITS] * 1)
        self.lit_domain.truncate(m.lengths[_PUB_LITS] * 1)
        self.lit_impl.truncate(m.lengths[_PUB_LITS] * 1)
        self.lit_base.truncate(m.lengths[_PUB_LITS] * 1)
        self.lit_bind.truncate(m.lengths[_PUB_LITS] * UInt64(LITERAL_OPS))
        self.lit_laws.truncate(m.lengths[_PUB_LITS] * UInt64(LITERAL_LAWS))

    def _truncate_annotations(mut self, facts: UInt32, answers: UInt32):
        # The fact and answer columns, to these counts.
        self.fact_term.truncate(UInt64(facts))
        self.fact_signature.truncate(UInt64(facts))
        self.fact_type.truncate(UInt64(facts))
        self.fact_home.truncate(UInt64(facts))
        self.fact_scope.truncate(UInt64(facts))
        self.fact_sorted_tvars.truncate(UInt64(facts))
        self.fact_locals.truncate(UInt64(facts))
        self.fact_flags.truncate(UInt64(facts))
        self.fact_weight.truncate(UInt64(facts))
        self.ans_kind.truncate(UInt64(answers))
        self.ans_a.truncate(UInt64(answers))
        self.ans_b.truncate(UInt64(answers))
        self.ans_c.truncate(UInt64(answers))
        self.ans_value.truncate(UInt64(answers))
        self.ans_flags.truncate(UInt64(answers))
        self.ans_weight.truncate(UInt64(answers))

    def restore_rows(mut self, m: WorkspaceMark, segments: Int):
        """Roll the sequenced tables back to a mark after a failed commit into the base, before any publication
        (TD1.12(6)): counts, columns, the log and checkpoints; index slots stay, stale and harmless (TD1.13).

        Args:
            m: The mark taken when the commit began.
            segments: The segment count then; later segments' declaration counts are dropped.
        """
        self._truncate_rows(m)
        self.log.truncate(m.seq)
        self.cp_big.truncate(m.cp_big)
        self.cp_small.truncate(m.cp_small)
        self.cp_ops.truncate(m.cp_ops)
        comptime for k in range(_ROW_INDEXES):
            comptime t = _INDEX_TABLE[k]
            self._index[k]().rollback(m.counts[t])
        self.seq = m.seq
        for t in range(TABLES):
            self.counts[t] = m.counts[t]
            self.big[t] = m.big[t]
        self.lit_count = UInt32(m.lengths[_PUB_LITS])
        self.bvar_head = m.bvar_head
        self.local_head = m.local_head
        if not self.ws:
            while len(self.seg_decls) > segments:
                _ = self.seg_decls.pop()

    def restore_annotations(mut self, facts: UInt32, answers: UInt32):
        """Drop the facts and answers above these counts, which no record has published.

        Args:
            facts: The fact count to return to.
            answers: The answer count to return to.
        """
        self._truncate_annotations(facts, answers)
        self.fact_index.rollback(facts)
        self.ans_index.rollback(answers)
        self.fact_count = facts
        self.ans_count = answers

    def mark_valid(self, m: WorkspaceMark) -> Bool:
        """Whether a truncation may return to `m`: a mark of this workspace whose state is still intact, that is,
        at or below the current state, and at or below the target of every truncation since it was taken, in the
        sequence, both annotation counts and the records.

        Args:
            m: The mark.

        Returns:
            True when it may.
        """
        if m.token != self.token or Int(m.generation) * _TRUNC > len(self.truncations):
            return False
        if m.seq > self.seq or m.facts > self.fact_count or m.answers > self.ans_count or m.records > self.wm_count.load[ordering=Ordering.RELAXED]():
            return False
        for g in range(Int(m.generation), len(self.truncations) // _TRUNC):
            var t = g * _TRUNC
            if (self.truncations[t] < m.seq or self.truncations[t + 1] < UInt64(m.facts) or self.truncations[t + 2] < UInt64(m.answers)
                    or self.truncations[t + 3] < m.records):
                return False
        return True

    def row_key(self, which: Int, id: UInt32) raises BankError -> UInt64:
        """The key under which index `which` holds row `id`, recomputed from the row.

        Args:
            which: One of the `_K_` index codes.
            id: The row.

        Returns:
            The key.

        Raises:
            BankError: `STORAGE` from reading a row.
        """
        var i = UInt64(id)
        if which == _K_POOL_INDEX:
            return Self.key_bytes(self.pool_fnv.get(i))
        if which == _K_HEAD_BY_DECL:
            return Self.key2(UInt64(self.head_decl.get(i)), UInt64(self.head_part.get(i)))
        if which == _K_NODE_INDEX:
            var n = self.node_arity(i)
            var h = fold(fold(fold(0, UInt64(self.node_head.get(i))), self.node_payload(i)), UInt64(n))
            for k in range(n):
                h = fold(h, UInt64(self.node_child(i, k)))
            return finish_key(h)
        if which == _K_LOCAL_INDEX:
            return Self.key3(UInt64(self.local_parent.get(i)), UInt64(self.local_type.get(i)), UInt64(self.local_name.get(i)))
        if which == _K_CTX_INDEX:
            # Frames without an entry and assume frames; a fix frame is found through its local and has no entry.
            if self.ctx_entry_kind.get(i) == ENTRY_ASSUME:
                return Self.key3(UInt64(self.ctx_parent.get(i)), UInt64(ENTRY_ASSUME), UInt64(self.ctx_entry.get(i)))
            return Self.key2(UInt64(self.ctx_parent.get(i)), UInt64(self.ctx_theory.get(i)))
        if which == _K_HSET_INDEX:
            var n = self.hset_count.get(i)
            var at = self.hset_items.get(i)
            var h = fold(0, UInt64(n))
            for k in range(Int(n)):
                h = fold(h, UInt64(self.hset_ops.get(at + UInt64(k))))
            return finish_key(h)
        if which == _K_DSET_INDEX:
            var n = self.dset_count.get(i)
            var at = self.dset_items.get(i)
            var h = fold(0, UInt64(n))
            for k in range(Int(n)):
                h = fold(h, self.dset_ops.get(at + UInt64(k)))
            return finish_key(h)
        if which == _K_DECL_BY_NAME:
            return Self.key2(UInt64(self.decl_segment.get(i)), UInt64(self.decl_name.get(i)))
        if which == _K_DECL_BY_POSITION:
            return Self.key2(UInt64(self.decl_segment.get(i)), UInt64(self.decl_position.get(i)))
        if which == _K_DECL_BY_CLASS:
            # An unindexed declaration's key finds no slot of its id: truncation passes over it.
            var kind = self.decl_kind.get(i)
            if kind != DECL_INSTANCE and kind != DECL_CLASS_RELATION:
                return Self.key_class(kind, 0)
            return Self.key_class(kind, self.decl_operands.get(UInt64(self.decl_ops.get(i))))
        if which == _K_DECL_BY_KIND:
            return Self.key_class(self.decl_kind.get(i), NONE)
        if which == _K_THY_INDEX:
            var n = self.thy_count.get(i)
            var at = self.thy_vector.get(i)
            var h = fold(0, UInt64(n))
            for k in range(2 * Int(n)):
                h = fold(h, UInt64(self.thy_ops.get(at + UInt64(k))))
            return finish_key(h)
        if which == _K_PRF_INDEX:
            var h = fold(0, UInt64(self.prf_rule.get(i)))
            h = fold(h, UInt64(self.prf_conclusion.get(i)))
            h = fold(h, UInt64(self.prf_hyps.get(i)))
            h = fold(h, UInt64(self.prf_deps.get(i)))
            h = fold(h, UInt64(self.prf_context.get(i)))
            h = fold(h, UInt64(self.prf_signature.get(i)))
            h = fold(h, UInt64(self.prf_home.get(i)))
            var n = self.proof_count(i)
            h = fold(h, UInt64(n))
            for k in range(n):
                h = fold(h, UInt64(self.proof_op(i, k)))
            return finish_key(h)
        if which == _K_FACT_INDEX:
            return Self.key2(UInt64(self.fact_term.get(i)), UInt64(self.fact_signature.get(i)))
        return Self.key4(UInt64(self.ans_kind.get(i)), UInt64(self.ans_a.get(i)), UInt64(self.ans_b.get(i)), UInt64(self.ans_c.get(i)))

    def parent(self) -> Pointer[_DagStore, MutUntrackedOrigin]:
        """The parent's storage of a workspace.

        Returns:
            Its address.
        """
        return Pointer[_DagStore, MutUntrackedOrigin](unsafe_from_address=Int(self.parent_addr))

    def prefix_of(self) -> Prefix:
        """This store's verified rows as a child's prefix: the counts, operand lengths and annotations at the watermark.

        Returns:
            The prefix.
        """
        var out = Prefix()
        out.seq = self.watermark
        out.counts = self.counts_at(self.watermark)
        for k in range(_PUB):
            out.lengths[k] = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self.pub_ptr.unsafe_offset(k))
        var records = self.wm_count.load[ordering=Ordering.ACQUIRE]()
        var r = (records - 1) * UInt64(RECORD)
        out.facts = self.wm.get_resident(r + 2)
        out.answers = self.wm.get_resident(r + 3)
        return out^

    # ================================================================= publication

    def publish(mut self) -> UInt64:
        """Release-store the writer's sequence as `committed`.

        Returns:
            The published sequence number.
        """
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.pub_ptr.unsafe_offset(0), self.pool_bytes.length())
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.pub_ptr.unsafe_offset(1), self.node_ops.length())
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.pub_ptr.unsafe_offset(2), self.hset_ops.length())
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.pub_ptr.unsafe_offset(3), self.dset_ops.length())
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.pub_ptr.unsafe_offset(4), self.decl_operands.length())
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.pub_ptr.unsafe_offset(5), self.thy_ops.length())
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.pub_ptr.unsafe_offset(6), self.prf_operands.length())
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.pub_ptr.unsafe_offset(_PUB_LITS), UInt64(self.lit_count))
        self.committed.store[ordering=Ordering.RELEASE](self.seq)
        return self.seq

    def bytes_by_table(self) -> InlineArray[UInt64, 32]:
        """Resident bytes by group: entries 0 to 10 the sequenced tables' columns, 11 `FACT`, 12 `ANSWER`, 13 the log and
        its checkpoints, 14 the watermark records; entries 16 + t the indexes of the same groups.

        Returns:
            The bytes.
        """
        var out = InlineArray[UInt64, 32](fill=0)
        out[13] += self.log.bytes()
        out[13] += self.cp_big.bytes()
        out[13] += self.cp_small.bytes()
        out[13] += self.cp_ops.bytes()
        out[14] += self.wm.bytes()
        out[0] += self.pool_start.bytes()
        out[0] += self.pool_length.bytes()
        out[0] += self.pool_fnv.bytes()
        out[0] += self.pool_bytes.bytes()
        out[1] += self.head_name.bytes()
        out[1] += self.head_key.bytes()
        out[1] += self.head_arity.bytes()
        out[1] += self.head_arity_kind.bytes()
        out[1] += self.head_payload_kind.bytes()
        out[1] += self.head_binder.bytes()
        out[1] += self.head_bvar.bytes()
        out[1] += self.head_flags.bytes()
        out[1] += self.head_decl.bytes()
        out[1] += self.head_role.bytes()
        out[1] += self.head_part.bytes()
        out[2] += self.node_head.bytes()
        out[2] += self.node_form.bytes()
        out[2] += self.node_data.bytes()
        out[2] += self.node_shash.bytes()
        out[2] += self.node_loose.bytes()
        out[2] += self.node_flags.bytes()
        out[2] += self.node_ops.bytes()
        out[3] += self.local_parent.bytes()
        out[3] += self.local_type.bytes()
        out[3] += self.local_name.bytes()
        out[3] += self.local_seq.bytes()
        out[4] += self.ctx_parent.bytes()
        out[4] += self.ctx_theory.bytes()
        out[4] += self.ctx_entry_kind.bytes()
        out[4] += self.ctx_entry.bytes()
        out[4] += self.ctx_depth.bytes()
        out[4] += self.ctx_jump.bytes()
        out[4] += self.ctx_sorts.bytes()
        out[5] += self.hset_items.bytes()
        out[5] += self.hset_count.bytes()
        out[5] += self.hset_ops.bytes()
        out[6] += self.dset_items.bytes()
        out[6] += self.dset_count.bytes()
        out[6] += self.dset_ops.bytes()
        out[8] += self.decl_kind.bytes()
        out[8] += self.decl_segment.bytes()
        out[8] += self.decl_position.bytes()
        out[8] += self.decl_parent.bytes()
        out[8] += self.decl_name.bytes()
        out[8] += self.decl_ops.bytes()
        out[8] += self.decl_ops_count.bytes()
        out[8] += self.s_target.bytes()
        out[8] += self.s_targs.bytes()
        out[8] += self.s_ntargs.bytes()
        out[8] += self.s_params.bytes()
        out[8] += self.s_flags.bytes()
        out[8] += self.s_lit.bytes()
        out[8] += self.decl_operands.bytes()
        out[8] += self.lit_carrier.bytes()
        out[8] += self.lit_domain.bytes()
        out[8] += self.lit_impl.bytes()
        out[8] += self.lit_base.bytes()
        out[8] += self.lit_bind.bytes()
        out[8] += self.lit_laws.bytes()
        out[7] += self.seg_base.bytes()
        out[9] += self.thy_vector.bytes()
        out[9] += self.thy_count.bytes()
        out[9] += self.thy_kind.bytes()
        out[9] += self.thy_ambient.bytes()
        out[9] += self.thy_ops.bytes()
        out[10] += self.prf_rule.bytes()
        out[10] += self.prf_form.bytes()
        out[10] += self.prf_data.bytes()
        out[10] += self.prf_conclusion.bytes()
        out[10] += self.prf_hyps.bytes()
        out[10] += self.prf_deps.bytes()
        out[10] += self.prf_context.bytes()
        out[10] += self.prf_signature.bytes()
        out[10] += self.prf_home.bytes()
        out[10] += self.prf_operands.bytes()
        out[11] += self.fact_term.bytes()
        out[11] += self.fact_signature.bytes()
        out[11] += self.fact_type.bytes()
        out[11] += self.fact_home.bytes()
        out[11] += self.fact_scope.bytes()
        out[11] += self.fact_sorted_tvars.bytes()
        out[11] += self.fact_locals.bytes()
        out[11] += self.fact_flags.bytes()
        out[11] += self.fact_weight.bytes()
        out[12] += self.ans_kind.bytes()
        out[12] += self.ans_a.bytes()
        out[12] += self.ans_b.bytes()
        out[12] += self.ans_c.bytes()
        out[12] += self.ans_value.bytes()
        out[12] += self.ans_flags.bytes()
        out[12] += self.ans_weight.bytes()
        comptime for k in range(_INDEXES):
            comptime t = _INDEX_TABLE[k]
            out[16 + t] += self._index[k]().bytes()
        return out^

    def charged_bytes(self) -> UInt64:
        """The bytes charged to the bank's memory share.

        Returns:
            The meter's count.
        """
        return self.meter[0]

    def resident_bytes(self) -> UInt64:
        """The bytes of every allocated chunk, directory and index segment, slack included.

        Returns:
            Resident bytes: the sum of `bytes_by_table`.
        """
        var total: UInt64 = 0
        for b in self.bytes_by_table():
            total += b
        return total

    # ================================================================= reader epochs (TD1.10)

    def enter_epoch(self, hint: UInt64 = 0) -> Int:
        """Claim a clear reader slot with the current epoch, by compare-and-swap (a full fence), starting at a slot
        chosen by `hint`; wait while all are taken. Return the slot."""
        var n = Int(max(self.limits.reader_slots, 1))
        var first = Int(hint % UInt64(n))
        while True:
            for j in range(n):
                var i = 1 + (first + j) % n
                var expected: UInt64 = 0
                var e = Atomic[UInt64].load[ordering=Ordering.ACQUIRE](self.epoch_ptr) + 1
                if Atomic[UInt64].compare_exchange(self.epoch_ptr.unsafe_offset(i), expected, e):
                    return i

    def leave_epoch(self, slot: Int):
        """Clear a reader slot."""
        Atomic[UInt64].store[ordering=Ordering.RELEASE](self.epoch_ptr.unsafe_offset(slot), 0)

    # ================================================================= marks by verdict kind

    def mark(self, theory: Bool) -> UInt64:
        """The watermark, or the theory mark."""
        return self.theory_mark if theory else self.watermark

    def is_refused(self, theory: Bool) -> Bool:
        """Whether that mark stopped at a refused row."""
        return self.theory_refused if theory else self.refused

    def refuse(mut self, theory: Bool, seq: UInt64, code: UInt32):
        """Stop that mark at a refused row for good."""
        if theory:
            self.theory_refused = True
            self.theory_refusal_seq = seq
            self.theory_refusal_code = code
        else:
            self.refused = True
            self.refusal_seq = seq
            self.refusal_code = code

    def publish_record(mut self, theory: Bool, mark: UInt64) raises BankError:
        """Advance a mark and publish a record of both marks, both annotation counts and the flags."""
        if theory:
            self.theory_mark = mark
        else:
            self.watermark = mark
        self.push_record()

    def push_record(mut self) raises BankError:
        """Publish a record of the current marks, counts and flags."""
        self.wm.push(self.watermark)
        self.wm.push(self.theory_mark)
        self.wm.push(UInt64(self.fact_count))
        self.wm.push(UInt64(self.ans_count))
        self.wm.push(UInt64(1) if self.theory_refused else UInt64(0))
        var records = self.wm_count.load[ordering=Ordering.RELAXED]()
        self.wm_count.store[ordering=Ordering.RELEASE](records + 1)
