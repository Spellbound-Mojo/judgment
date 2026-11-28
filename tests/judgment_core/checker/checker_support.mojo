"""A tiny in-memory DAG bank and view for the checker's tests (KC1.2).

`MemBank` keeps the tables of TD1.7 as plain lists, with the commit
sequence, exact deduplication of value rows, and the snapshot answers the
checker asks for, as dictionaries a test fills in. `MemView` implements
`CheckView` over an `ArcPointer` to a bank. Test code may allocate freely;
none of this is a model of `termbank.dag`'s storage, only of its answers.

The `termbank.dag` fixtures at the end intern names and arrows, run the
theory pass, commit a constructor's step, and build the integers of the
literal-kind tests.

`TestTheory` builds the logic core and a small theory: a type `nat`, a
constant `add` that is ACU with unit `zero`, a literal kind `natlit` over
`nat` bound to `zero`, `one` and `add`, a comparison `lt`, constants `f`,
`g`, `c` and `d`, and two locals.
"""
from std.collections import Dict
from std.memory import ArcPointer

from apn_mojo import Integer
from termbank import combine, fnv1a64

from judgment_core.literals import encode
from judgment_core.literal_values import LiteralImpl, LiteralValue

from judgment_core.checker_base import (
    CheckFail, Fact, NONE, RefusalKind, fail, DETAIL_BROKEN,
    T_POOL, T_HEAD, T_NODE, T_LOCAL, T_CONTEXT, T_HSET, T_DSET, T_SEGMENT, T_DECL, T_THEORY, T_PROOF,
    K_BOUND, K_LOCAL, K_LAMBDA, K_LET, K_APPLY, K_TVAR, K_CONSTANT, K_TYPE_CONSTRUCTOR, K_LITERAL, K_CLASS, K_FOREIGN,
    PAYLOAD_NONE, PAYLOAD_IMMEDIATE, PAYLOAD_POOLED, LOCAL_FLAG, TVAR_FLAG,
    DECL_TYPE_CONSTRUCTOR, DECL_CONSTANT, DECL_AXIOM, DECL_ACU_OPERATOR, DECL_LITERAL_KIND, DECL_DEFINITION,
    DECL_PROVEN, DETAIL_LAYOUT, DECL_TYPE_DEFINITION, DECL_SPECIFICATION, DECL_CLASS, DECL_INSTANCE,
    ENTRY_NONE, ENTRY_FIX, ENTRY_ASSUME, DEP_DECL, DEP_LOCAL, dep_item, SortAnswer,
)
from judgment_core.checker_view import CheckView
from judgment_core.checker_base import Refusal
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView
from judgment_core.checker.theory import check_theory
from termbank import Budget
from termbank.dag import CoreIds, CtxId, DSetId, DagBank, DagWriter, HSetId, HeadId, NodeId, TheoryId


def _key(a: UInt64, b: UInt64 = 0, c: UInt64 = 0) -> String:
    return String(a, ":", b, ":", c)


def _list_key(tag: Int, items: List[UInt64]) -> String:
    var s = String(tag, "|")
    for x in items:
        s += String(x, ",")
    return s


struct MemBank(Movable):
    """The tables, the sequence and the answers of a test bank."""

    var log: List[UInt64]
    var pool: List[List[UInt8]]
    var pool_index: Dict[String, Int]
    var h_name: List[UInt32]
    var h_key: List[UInt64]
    var h_payload: List[UInt8]
    var h_binder: List[UInt8]
    var h_flags: List[UInt8]
    var h_class: List[UInt8]
    var h_decl: List[UInt32]
    var n_head: List[UInt32]
    var n_payload: List[UInt64]
    var n_children: List[List[UInt32]]
    var n_shash: List[UInt64]
    var n_loose: List[UInt32]
    var n_flags: List[UInt8]
    var node_index: Dict[String, Int]
    var l_name: List[UInt32]
    var l_type: List[UInt32]
    var l_frame: List[UInt32]
    var c_parent: List[UInt32]
    var c_theory: List[UInt32]
    var c_kind: List[UInt8]
    var c_entry: List[UInt32]
    var c_depth: List[UInt32]
    var c_jump: List[UInt32]
    var c_sorts: List[UInt32]
    var hsets: List[List[UInt64]]
    var hset_index: Dict[String, Int]
    var dsets: List[List[UInt64]]
    var dset_index: Dict[String, Int]
    var theories: List[List[UInt64]]
    var theory_index: Dict[String, Int]
    var segments: Int
    var d_kind: List[UInt8]
    var d_segment: List[UInt32]
    var d_position: List[UInt32]
    var d_parent: List[UInt32]
    var d_type: List[UInt32]
    var d_params: List[List[UInt32]]
    var d_targs: List[List[UInt32]]
    var d_unit: List[UInt32]
    var d_head: List[UInt32]
    var d_impl: List[UInt8]
    var d_base: List[UInt32]
    var d_bind: List[List[UInt32]]
    var d_ops: List[List[UInt32]]
    var p_rule: List[UInt8]
    var p_ops: List[List[UInt32]]
    var p_conclusion: List[UInt32]
    var p_hyps: List[UInt32]
    var p_deps: List[UInt32]
    var p_context: List[UInt32]
    var p_signature: List[UInt32]
    var p_home: List[UInt32]
    var sig_of: Dict[Int, Int]
    var sig_acus: Dict[String, List[UInt32]]
    var sig_bindings: Dict[String, Int]
    var sig_carriers: Dict[String, Int]
    var part_heads: Dict[String, Int]
    var head_parts: Dict[String, Int]
    var members: Dict[String, UInt64]
    var witnesses: Dict[String, UInt64]
    var entailments: Dict[String, UInt64]
    var facts: Dict[String, Fact]
    var core: CoreIds

    def __init__(out self):
        self.log = List[UInt64]()
        self.pool = List[List[UInt8]]()
        self.pool_index = Dict[String, Int]()
        self.h_name = List[UInt32]()
        self.h_key = List[UInt64]()
        self.h_payload = List[UInt8]()
        self.h_binder = List[UInt8]()
        self.h_flags = List[UInt8]()
        self.h_class = List[UInt8]()
        self.h_decl = List[UInt32]()
        self.n_head = List[UInt32]()
        self.n_payload = List[UInt64]()
        self.n_children = List[List[UInt32]]()
        self.n_shash = List[UInt64]()
        self.n_loose = List[UInt32]()
        self.n_flags = List[UInt8]()
        self.node_index = Dict[String, Int]()
        self.l_name = List[UInt32]()
        self.l_type = List[UInt32]()
        self.l_frame = List[UInt32]()
        self.c_parent = List[UInt32]()
        self.c_theory = List[UInt32]()
        self.c_kind = List[UInt8]()
        self.c_entry = List[UInt32]()
        self.c_depth = List[UInt32]()
        self.c_jump = List[UInt32]()
        self.c_sorts = List[UInt32]()
        self.hsets = List[List[UInt64]]()
        self.hset_index = Dict[String, Int]()
        self.dsets = List[List[UInt64]]()
        self.dset_index = Dict[String, Int]()
        self.theories = List[List[UInt64]]()
        self.theory_index = Dict[String, Int]()
        self.segments = 0
        self.d_kind = List[UInt8]()
        self.d_segment = List[UInt32]()
        self.d_position = List[UInt32]()
        self.d_parent = List[UInt32]()
        self.d_type = List[UInt32]()
        self.d_params = List[List[UInt32]]()
        self.d_targs = List[List[UInt32]]()
        self.d_unit = List[UInt32]()
        self.d_head = List[UInt32]()
        self.d_impl = List[UInt8]()
        self.d_base = List[UInt32]()
        self.d_bind = List[List[UInt32]]()
        self.d_ops = List[List[UInt32]]()
        self.p_rule = List[UInt8]()
        self.p_ops = List[List[UInt32]]()
        self.p_conclusion = List[UInt32]()
        self.p_hyps = List[UInt32]()
        self.p_deps = List[UInt32]()
        self.p_context = List[UInt32]()
        self.p_signature = List[UInt32]()
        self.p_home = List[UInt32]()
        self.sig_of = Dict[Int, Int]()
        self.sig_acus = Dict[String, List[UInt32]]()
        self.sig_bindings = Dict[String, Int]()
        self.sig_carriers = Dict[String, Int]()
        self.part_heads = Dict[String, Int]()
        self.head_parts = Dict[String, Int]()
        self.members = Dict[String, UInt64]()
        self.witnesses = Dict[String, UInt64]()
        self.entailments = Dict[String, UInt64]()
        self.facts = Dict[String, Fact]()
        self.core = CoreIds.none()

    def _seq(mut self, table: Int, id: Int):
        self.log.append((UInt64(table) << 32) | UInt64(id))

    def top(self) -> UInt64:
        return UInt64(len(self.log))

    # ------------------------------------------------------------ value rows

    def bytes(mut self, data: List[UInt8]) -> UInt32:
        var k = String("")
        for b in data:
            k += String(Int(b), ".")
        var found = self.pool_index.get(k)
        if found:
            return UInt32(found.value())
        var id = len(self.pool)
        self.pool.append(data.copy())
        self.pool_index[k] = id
        self._seq(T_POOL, id)
        return UInt32(id)

    def name(mut self, text: String) -> UInt32:
        var data = List[UInt8]()
        for b in text.as_bytes():
            data.append(b)
        return self.bytes(data)

    def head(mut self, name: String, payload: UInt8, binder: UInt8, flags: UInt8, cls: UInt8, decl: UInt32) -> UInt32:
        var id = len(self.h_name)
        var p = self.name(name)
        self.h_name.append(p)
        self.h_key.append(fnv1a64(Span(self.pool[Int(p)])))
        self.h_payload.append(payload)
        self.h_binder.append(binder)
        self.h_flags.append(flags)
        self.h_class.append(cls)
        self.h_decl.append(decl)
        self._seq(T_HEAD, id)
        return UInt32(id)

    def node(mut self, head: UInt32, payload: UInt64, children: List[UInt32]) -> UInt32:
        var k = String(head, "/", payload, "/")
        for c in children:
            k += String(c, ",")
        var found = self.node_index.get(k)
        if found:
            return UInt32(found.value())
        var id = len(self.n_head)
        var ph: UInt64 = 0
        if self.h_payload[Int(head)] == PAYLOAD_IMMEDIATE:
            ph = payload
        elif self.h_payload[Int(head)] == PAYLOAD_POOLED:
            ph = fnv1a64(Span(self.pool[Int(payload)]))
        var h = combine(combine(combine(0, self.h_key[Int(head)]), ph), UInt64(len(children)))
        if head == self.core.local:
            # A local atom: the head's key, then the binding depth, the name's hash and the type's hash (T1.5).
            var l = Int(payload)
            var depth = self.c_depth[Int(self.l_frame[l])] if self.l_frame[l] != NONE else 0
            h = combine(combine(combine(combine(0, self.h_key[Int(head)]), UInt64(depth)), fnv1a64(Span(self.pool[Int(self.l_name[l])]))),
                        self.n_shash[Int(self.l_type[l])])
        var flags = self.h_flags[Int(head)]
        var binder = UInt32(self.h_binder[Int(head)])
        var loose: UInt32 = 0
        for i in range(len(children)):
            var c = Int(children[i])
            h = combine(h, self.n_shash[c])
            flags |= self.n_flags[c]
            var bound = self.n_loose[c]
            if i == len(children) - 1:
                bound = bound - binder if bound >= binder else 0
            loose = max(loose, bound)
        if head == self.core.bvar:
            loose = UInt32(payload) + 1
        self.n_head.append(head)
        self.n_payload.append(payload)
        self.n_children.append(children.copy())
        self.n_shash.append(h)
        self.n_loose.append(loose)
        self.n_flags.append(flags)
        self.node_index[k] = id
        self._seq(T_NODE, id)
        return UInt32(id)

    def leaf(mut self, head: UInt32, payload: UInt64 = 0) -> UInt32:
        return self.node(head, payload, List[UInt32]())

    def hset(mut self, var items: List[UInt64]) -> UInt32:
        sort(items)
        var k = _list_key(0, items)
        var found = self.hset_index.get(k)
        if found:
            return UInt32(found.value())
        var id = len(self.hsets)
        self.hsets.append(items^)
        self.hset_index[k] = id
        self._seq(T_HSET, id)
        return UInt32(id)

    def dset(mut self, var items: List[UInt64]) -> UInt32:
        sort(items)
        var k = _list_key(0, items)
        var found = self.dset_index.get(k)
        if found:
            return UInt32(found.value())
        var id = len(self.dsets)
        self.dsets.append(items^)
        self.dset_index[k] = id
        self._seq(T_DSET, id)
        return UInt32(id)

    def theory(mut self, var entries: List[UInt64]) -> UInt32:
        sort(entries)
        var k = _list_key(0, entries)
        var found = self.theory_index.get(k)
        if found:
            return UInt32(found.value())
        var id = len(self.theories)
        self.theories.append(entries^)
        self.theory_index[k] = id
        self._seq(T_THEORY, id)
        return UInt32(id)

    def segment(mut self) -> UInt32:
        var id = self.segments
        self.segments += 1
        self._seq(T_SEGMENT, id)
        return UInt32(id)

    def decl(mut self, kind: UInt8, segment: UInt32, position: UInt32, parent: UInt32) -> UInt32:
        var id = len(self.d_kind)
        self.d_kind.append(kind)
        self.d_segment.append(segment)
        self.d_position.append(position)
        self.d_parent.append(parent)
        self.d_type.append(NONE)
        self.d_params.append(List[UInt32]())
        self.d_targs.append(List[UInt32]())
        self.d_unit.append(NONE)
        self.d_head.append(NONE)
        self.d_impl.append(0)
        self.d_base.append(NONE)
        self.d_bind.append(List[UInt32](length=12, fill=NONE))
        self.d_ops.append(List[UInt32]())
        self._seq(T_DECL, id)
        return UInt32(id)

    def local(mut self, name: String, type: UInt32) -> UInt32:
        var pooled = self.bytes(List[UInt8](name.as_bytes()))
        var id = len(self.l_name)
        self.l_name.append(pooled)
        self.l_type.append(type)
        self.l_frame.append(NONE)
        self._seq(T_LOCAL, id)
        return UInt32(id)

    def frame(mut self, parent: UInt32, theory: UInt32, kind: UInt8, entry: UInt32, sorts: UInt32 = NONE) -> UInt32:
        var stored = sorts if sorts != NONE else self.dset(List[UInt64]())
        var id = len(self.c_parent)
        var depth: UInt32 = 0
        var jump = UInt32(id)
        if parent != NONE:
            depth = self.c_depth[Int(parent)] + 1
            var q = self.c_jump[Int(parent)]
            if self.c_depth[Int(parent)] - self.c_depth[Int(q)] == self.c_depth[Int(q)] - self.c_depth[Int(self.c_jump[Int(q)])]:
                jump = self.c_jump[Int(q)]
            else:
                jump = parent
        self.c_parent.append(parent)
        self.c_theory.append(theory)
        self.c_kind.append(kind)
        self.c_entry.append(entry)
        self.c_depth.append(depth)
        self.c_jump.append(jump)
        self.c_sorts.append(stored)
        if kind == ENTRY_FIX:
            self.l_frame[Int(entry)] = UInt32(id)
        self._seq(T_CONTEXT, id)
        return UInt32(id)

    def proof(mut self, rule: UInt8, ops: List[UInt32], conclusion: UInt32, hyps: UInt32, deps: UInt32, context: UInt32,
              signature: UInt32, home: UInt32) -> UInt32:
        var id = len(self.p_rule)
        self.p_rule.append(rule)
        self.p_ops.append(ops.copy())
        self.p_conclusion.append(conclusion)
        self.p_hyps.append(hyps)
        self.p_deps.append(deps)
        self.p_context.append(context)
        self.p_signature.append(signature)
        self.p_home.append(home)
        self._seq(T_PROOF, id)
        return UInt32(id)

    def count(self, table: Int, seq: UInt64) -> UInt32:
        var n: UInt32 = 0
        for i in range(min(Int(seq), len(self.log))):
            if Int(self.log[i] >> 32) == table:
                n += 1
        return n

    def seq_of(self, table: Int, id: UInt32) -> UInt64:
        for i in range(len(self.log)):
            if self.log[i] == (UInt64(table) << 32) | UInt64(id):
                return UInt64(i)
        return UInt64.MAX



def _sort_answer(found: Optional[UInt64]) -> Optional[SortAnswer]:
    # An injected answer: bit 32 the verdict, the low 32 bits its DSET; weight 0.
    if not found:
        return None
    var x = found.value()
    return SortAnswer(x & (UInt64(1) << 32) != 0, UInt32(x & 0xFFFF_FFFF), 0)

@fieldwise_init
struct MemView(CheckView):
    """A view of a `MemBank` up to a sequence number."""

    var bank: ArcPointer[MemBank]
    var bound: UInt64

    def top(self) -> UInt64:
        return self.bound

    def theory_mark(self) -> UInt64:
        return self.bound

    def locate(self, seq: UInt64) raises CheckFail -> UInt64:
        if seq >= self.bound:
            raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
        return self.bank[].log[Int(seq)]

    def count(self, table: Int, seq: UInt64) raises CheckFail -> UInt32:
        return self.bank[].count(table, seq)

    def core(self) -> CoreIds:
        return self.bank[].core

    def head_key(self, h: UInt32) raises CheckFail -> UInt64:
        return self.bank[].h_key[Int(h)]

    def head_name(self, h: UInt32) raises CheckFail -> UInt32:
        return self.bank[].h_name[Int(h)]

    def head_payload(self, h: UInt32) raises CheckFail -> UInt8:
        return self.bank[].h_payload[Int(h)]

    def head_binder(self, h: UInt32) raises CheckFail -> UInt8:
        return self.bank[].h_binder[Int(h)]

    def head_flags(self, h: UInt32) raises CheckFail -> UInt8:
        return self.bank[].h_flags[Int(h)]

    def head_class(self, h: UInt32) raises CheckFail -> UInt8:
        return self.bank[].h_class[Int(h)]

    def head_decl(self, h: UInt32) raises CheckFail -> UInt32:
        return self.bank[].h_decl[Int(h)]

    def decl_head(self, d: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_head[Int(d)]

    def head_part(self, h: UInt32) raises CheckFail -> UInt32:
        var found = self.bank[].head_parts.get(_key(UInt64(h)))
        return UInt32(found.value()) if found else 0

    def part_head(self, d: UInt32, part: UInt32) raises CheckFail -> UInt32:
        if part == 0:
            return self.bank[].d_head[Int(d)]
        var found = self.bank[].part_heads.get(_key(UInt64(d), UInt64(part)))
        return UInt32(found.value()) if found else NONE

    def pool_length(self, p: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].pool[Int(p)]))

    def pool_fnv(self, p: UInt32) raises CheckFail -> UInt64:
        return fnv1a64(Span(self.bank[].pool[Int(p)]))

    def pool_read(self, p: UInt32, mut out: List[UInt8]) raises CheckFail:
        for b in self.bank[].pool[Int(p)]:
            out.append(b)

    def lookup_bytes(self, bytes: List[UInt8], below: UInt32) raises CheckFail -> UInt32:
        var k = String("")
        for b in bytes:
            k += String(Int(b), ".")
        var found = self.bank[].pool_index.get(k)
        if found and found.value() < Int(below):
            return UInt32(found.value())
        return NONE

    def node_head(self, n: UInt32) raises CheckFail -> UInt32:
        return self.bank[].n_head[Int(n)]

    def node_payload(self, n: UInt32) raises CheckFail -> UInt64:
        return self.bank[].n_payload[Int(n)]

    def node_arity(self, n: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].n_children[Int(n)]))

    def node_child(self, n: UInt32, i: UInt32) raises CheckFail -> UInt32:
        return self.bank[].n_children[Int(n)][Int(i)]

    def node_shash(self, n: UInt32) raises CheckFail -> UInt64:
        return self.bank[].n_shash[Int(n)]

    def node_loose(self, n: UInt32) raises CheckFail -> UInt32:
        return self.bank[].n_loose[Int(n)]

    def node_flags(self, n: UInt32) raises CheckFail -> UInt8:
        return self.bank[].n_flags[Int(n)]

    def lookup_node(self, head: UInt32, payload: UInt64, children: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        var k = String(head, "/", payload, "/")
        for c in children:
            k += String(c, ",")
        var found = self.bank[].node_index.get(k)
        if found and found.value() < Int(below):
            return UInt32(found.value())
        return NONE

    def local_depth(self, l: UInt32) raises CheckFail -> UInt32:
        var f = self.bank[].l_frame[Int(l)]
        return self.bank[].c_depth[Int(f)] if f != NONE else 0

    def local_name(self, l: UInt32) raises CheckFail -> UInt32:
        return self.bank[].l_name[Int(l)]

    def local_type(self, l: UInt32) raises CheckFail -> UInt32:
        return self.bank[].l_type[Int(l)]

    def local_frame(self, l: UInt32) raises CheckFail -> UInt32:
        return self.bank[].l_frame[Int(l)]

    def ctx_parent(self, c: UInt32) raises CheckFail -> UInt32:
        return self.bank[].c_parent[Int(c)]

    def ctx_theory(self, c: UInt32) raises CheckFail -> UInt32:
        return self.bank[].c_theory[Int(c)]

    def ctx_entry_kind(self, c: UInt32) raises CheckFail -> UInt8:
        return self.bank[].c_kind[Int(c)]

    def ctx_entry(self, c: UInt32) raises CheckFail -> UInt32:
        return self.bank[].c_entry[Int(c)]

    def ctx_depth(self, c: UInt32) raises CheckFail -> UInt32:
        return self.bank[].c_depth[Int(c)]

    def ctx_jump(self, c: UInt32) raises CheckFail -> UInt32:
        return self.bank[].c_jump[Int(c)]

    def ctx_sorts(self, c: UInt32) raises CheckFail -> UInt32:
        return self.bank[].c_sorts[Int(c)]

    def ctx_ancestor(self, c: UInt32, depth: UInt32, mut steps: UInt64) raises CheckFail -> UInt32:
        var f = c
        while self.bank[].c_depth[Int(f)] > depth:
            steps += 1
            var j = self.bank[].c_jump[Int(f)]
            f = j if self.bank[].c_depth[Int(j)] >= depth else self.bank[].c_parent[Int(f)]
        return f

    def hset_count(self, h: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].hsets[Int(h)]))

    def hset_item(self, h: UInt32, i: UInt32) raises CheckFail -> UInt32:
        return UInt32(self.bank[].hsets[Int(h)][Int(i)])

    def lookup_hset(self, items: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        var wide = List[UInt64]()
        for x in items:
            wide.append(UInt64(x))
        var found = self.bank[].hset_index.get(_list_key(0, wide))
        if found and found.value() < Int(below):
            return UInt32(found.value())
        return NONE

    def dset_count(self, d: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].dsets[Int(d)]))

    def dset_item(self, d: UInt32, i: UInt32) raises CheckFail -> UInt64:
        return self.bank[].dsets[Int(d)][Int(i)]

    def lookup_dset(self, items: List[UInt64], below: UInt32) raises CheckFail -> UInt32:
        var found = self.bank[].dset_index.get(_list_key(0, items))
        if found and found.value() < Int(below):
            return UInt32(found.value())
        return NONE

    def theory_count(self, t: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].theories[Int(t)]))

    def theory_entry(self, t: UInt32, i: UInt32) raises CheckFail -> UInt64:
        return self.bank[].theories[Int(t)][Int(i)]

    def lookup_theory(self, entries: List[UInt32], below: UInt32) raises CheckFail -> UInt32:
        var wide = List[UInt64]()
        for i in range(0, len(entries), 2):
            wide.append((UInt64(entries[i]) << 32) | UInt64(entries[i + 1]))
        var found = self.bank[].theory_index.get(_list_key(0, wide))
        if found and found.value() < Int(below):
            return UInt32(found.value())
        return NONE

    def theory_published(self, t: UInt32) -> Bool:
        return True

    def signature_of(self, t: UInt32) raises CheckFail -> UInt32:
        var found = self.bank[].sig_of.get(Int(t))
        return UInt32(found.value()) if found else NONE

    def decl_kind(self, d: UInt32) raises CheckFail -> UInt8:
        return self.bank[].d_kind[Int(d)]

    def sort_declarations(self, kind: UInt8, key: UInt32, mut out: List[UInt32]) raises CheckFail:
        for d in range(len(self.bank[].d_kind)):
            if self.bank[].d_kind[d] == kind and (key == NONE or self.bank[].d_ops[d][0] == key):
                out.append(UInt32(d))

    def decl_operand_count(self, d: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].d_ops[Int(d)]))

    def decl_operand(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        if Int(i) >= len(self.bank[].d_ops[Int(d)]):
            raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
        return self.bank[].d_ops[Int(d)][Int(i)]

    def decl_segment(self, d: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_segment[Int(d)]

    def decl_position(self, d: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_position[Int(d)]

    def decl_parent(self, d: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_parent[Int(d)]

    def decl_type(self, d: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_type[Int(d)]

    def decl_params(self, d: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].d_params[Int(d)]))

    def decl_param(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_params[Int(d)][Int(i)]

    def acu_targs(self, d: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].d_targs[Int(d)]))

    def acu_targ(self, d: UInt32, i: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_targs[Int(d)][Int(i)]

    def acu_unit(self, d: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_unit[Int(d)]

    def lit_impl(self, kind: UInt32) raises CheckFail -> UInt8:
        return self.bank[].d_impl[Int(kind)]

    def lit_base(self, kind: UInt32) raises CheckFail -> UInt32:
        return self.bank[].d_base[Int(kind)]

    def lit_bind(self, kind: UInt32, op: Int) raises CheckFail -> UInt32:
        return self.bank[].d_bind[Int(kind)][op]

    def sig_acu_count(self, sig: UInt32, constant: UInt32) raises CheckFail -> UInt32:
        var found = self.bank[].sig_acus.get(_key(UInt64(sig), UInt64(constant)))
        return UInt32(len(found.value())) if found else 0

    def sig_acu(self, sig: UInt32, constant: UInt32, i: UInt32) raises CheckFail -> UInt32:
        var found = self.bank[].sig_acus.get(_key(UInt64(sig), UInt64(constant)))
        return found.value()[Int(i)]

    def sig_binding(self, sig: UInt32, instance: UInt32) raises CheckFail -> UInt32:
        var found = self.bank[].sig_bindings.get(_key(UInt64(sig), UInt64(instance)))
        return UInt32(found.value()) if found else NONE

    def sig_carrier(self, sig: UInt32, type: UInt32) raises CheckFail -> UInt32:
        var found = self.bank[].sig_carriers.get(_key(UInt64(sig), UInt64(type)))
        return UInt32(found.value()) if found else NONE

    def visible(self, theory: UInt32, d: UInt32) raises CheckFail -> Bool:
        ref b = self.bank[]
        for e in b.theories[Int(theory)]:
            if UInt32(e >> 32) == b.d_segment[Int(d)]:
                return UInt32(e & 0xFFFF_FFFF) >= b.d_position[Int(d)]
        return False

    def member(self, theory: UInt32, type: UInt32, sort: UInt32) raises CheckFail -> Optional[SortAnswer]:
        return _sort_answer(self.bank[].members.get(_key(UInt64(theory), UInt64(type), UInt64(sort))))

    def witness(self, theory: UInt32, sort: UInt32) raises CheckFail -> Optional[SortAnswer]:
        return _sort_answer(self.bank[].witnesses.get(_key(UInt64(theory), UInt64(sort))))

    def entails(self, theory: UInt32, sort: UInt32, other: UInt32) raises CheckFail -> Optional[SortAnswer]:
        return _sort_answer(self.bank[].entailments.get(_key(UInt64(theory), UInt64(sort), UInt64(other))))

    def proof_rule(self, p: UInt32) raises CheckFail -> UInt8:
        return self.bank[].p_rule[Int(p)]

    def proof_ops(self, p: UInt32) raises CheckFail -> UInt32:
        return UInt32(len(self.bank[].p_ops[Int(p)]))

    def proof_op(self, p: UInt32, i: UInt32) raises CheckFail -> UInt32:
        return self.bank[].p_ops[Int(p)][Int(i)]

    def proof_conclusion(self, p: UInt32) raises CheckFail -> UInt32:
        return self.bank[].p_conclusion[Int(p)]

    def proof_hyps(self, p: UInt32) raises CheckFail -> UInt32:
        return self.bank[].p_hyps[Int(p)]

    def proof_deps(self, p: UInt32) raises CheckFail -> UInt32:
        return self.bank[].p_deps[Int(p)]

    def proof_context(self, p: UInt32) raises CheckFail -> UInt32:
        return self.bank[].p_context[Int(p)]

    def proof_signature(self, p: UInt32) raises CheckFail -> UInt32:
        return self.bank[].p_signature[Int(p)]

    def proof_home(self, p: UInt32) raises CheckFail -> UInt32:
        return self.bank[].p_home[Int(p)]

    def fact(self, node: UInt32, sig: UInt32) raises CheckFail -> Optional[Fact]:
        var found = self.bank[].facts.get(_key(UInt64(node), UInt64(sig)))
        if found:
            return found.value()
        return None


def _bytes_of(text: String) -> List[UInt8]:
    var data = List[UInt8]()
    for b in text.as_bytes():
        data.append(b)
    return data^


struct World(Movable):
    """The logic core and a small theory in a test bank, with the ids tests name."""

    var bank: ArcPointer[MemBank]
    var root_segment: UInt32
    var segment: UInt32
    var root: UInt32
    var thy: UInt32
    var prop: UInt32
    var nat: UInt32
    var alpha: UInt32
    var nat_head: UInt32
    var zero: UInt32
    var one: UInt32
    var add: UInt32
    var add_head: UInt32
    var f: UInt32
    var g: UInt32
    var c: UInt32
    var d: UInt32
    var lt: UInt32
    var p: UInt32
    var natlit: UInt32
    var natlit_head: UInt32
    var acu: UInt32
    var add_decl: UInt32
    var lt_decl: UInt32
    var true_: UInt32
    var false_: UInt32
    var eq_head: UInt32
    var forall_head: UInt32
    var and_head: UInt32
    var or_head: UInt32
    var lam: UInt32
    var app: UInt32
    var local_head: UInt32
    var empty_frame: UInt32
    var base_frame: UInt32
    var x_local: UInt32
    var y_local: UInt32
    var x: UInt32
    var y: UInt32
    var x_frame: UInt32
    var y_frame: UInt32
    var core_count: UInt32
    var thy_count: UInt32
    var ax_d: UInt32
    var k_d: UInt32
    var k: UInt32
    var thm_d: UInt32
    var td_d: UInt32
    var td_fact3: UInt32
    var td_fact4: UInt32
    var spec_d: UInt32
    var spec_fact: UInt32
    var cls_d: UInt32
    var nat_inst: UInt32
    var nat_class: UInt32
    var cls_fact: UInt32

    def __init__(out self) raises:
        self.bank = ArcPointer(MemBank())
        ref b = self.bank[]
        var bvar = b.head("bvar", PAYLOAD_IMMEDIATE, 0, 0, K_BOUND, NONE)
        b.core.bvar = bvar
        self.local_head = b.head("local", PAYLOAD_IMMEDIATE, 0, LOCAL_FLAG, K_LOCAL, NONE)
        b.core.local = self.local_head
        var tvar = b.head("tvar", PAYLOAD_POOLED, 0, TVAR_FLAG, K_TVAR, NONE)
        b.core.tvar = tvar
        self.app = b.head("app", PAYLOAD_NONE, 0, 0, K_APPLY, NONE)
        b.core.app = self.app
        self.lam = b.head("lam", PAYLOAD_NONE, 1, 0, K_LAMBDA, NONE)
        b.core.lam = self.lam
        b.core.let_ = b.head("let", PAYLOAD_NONE, 1, 0, K_LET, NONE)
        # The root theory's segment and the core declarations.
        self.root_segment = b.segment()
        var empty_theory = b.theory(List[UInt64]())
        var pos: UInt32 = 0

        pos += 1
        var prop_d = b.decl(DECL_TYPE_CONSTRUCTOR, self.root_segment, pos, empty_theory)
        var prop_h = b.head("type:Prop", PAYLOAD_NONE, 0, 0, K_TYPE_CONSTRUCTOR, prop_d)
        b.d_head[Int(prop_d)] = prop_h
        self.prop = b.leaf(prop_h)

        pos += 1
        var arrow_d = b.decl(DECL_TYPE_CONSTRUCTOR, self.root_segment, pos, empty_theory)
        var arrow_h = b.head("arrow", PAYLOAD_NONE, 0, 0, K_TYPE_CONSTRUCTOR, arrow_d)
        b.d_head[Int(arrow_d)] = arrow_h
        b.core.arrow = arrow_h
        var alpha_name = b.name("a")
        self.alpha = b.node(tvar, UInt64(alpha_name), List[UInt32]())
        var beta = b.node(tvar, UInt64(b.name("b")), List[UInt32]())
        b.d_params[Int(arrow_d)].append(self.alpha)
        b.d_params[Int(arrow_d)].append(beta)

        pos += 1
        var true_d = b.decl(DECL_CONSTANT, self.root_segment, pos, empty_theory)
        var true_h = b.head("const:True", PAYLOAD_NONE, 0, 0, K_CONSTANT, true_d)
        b.d_head[Int(true_d)] = true_h
        b.d_type[Int(true_d)] = self.prop
        self.true_ = b.leaf(true_h)

        pos += 1
        var false_d = b.decl(DECL_CONSTANT, self.root_segment, pos, empty_theory)
        var false_h = b.head("const:False", PAYLOAD_NONE, 0, 0, K_CONSTANT, false_d)
        b.d_head[Int(false_d)] = false_h
        b.d_type[Int(false_d)] = self.prop
        self.false_ = b.leaf(false_h)

        pos += 1
        var eq_d = b.decl(DECL_CONSTANT, self.root_segment, pos, empty_theory)
        self.eq_head = b.head("const:eq", PAYLOAD_NONE, 0, 0, K_CONSTANT, eq_d)
        b.d_head[Int(eq_d)] = self.eq_head
        b.d_params[Int(eq_d)].append(self.alpha)
        var a_prop = b.node(arrow_h, 0, [self.alpha, self.prop])
        b.d_type[Int(eq_d)] = b.node(arrow_h, 0, [self.alpha, a_prop])

        pos += 1
        var imp_d = b.decl(DECL_CONSTANT, self.root_segment, pos, empty_theory)
        var imp_h = b.head("const:imp", PAYLOAD_NONE, 0, 0, K_CONSTANT, imp_d)
        b.d_head[Int(imp_d)] = imp_h
        var pp = b.node(arrow_h, 0, [self.prop, self.prop])
        b.d_type[Int(imp_d)] = b.node(arrow_h, 0, [self.prop, pp])

        pos += 1
        var forall_d = b.decl(DECL_CONSTANT, self.root_segment, pos, empty_theory)
        self.forall_head = b.head("const:forall", PAYLOAD_NONE, 0, 0, K_CONSTANT, forall_d)
        b.d_head[Int(forall_d)] = self.forall_head
        b.d_params[Int(forall_d)].append(self.alpha)
        b.d_type[Int(forall_d)] = b.node(arrow_h, 0, [a_prop, self.prop])

        pos += 1
        var propext_d = b.decl(DECL_AXIOM, self.root_segment, pos, empty_theory)

        pos += 1
        var and_d = b.decl(DECL_CONSTANT, self.root_segment, pos, empty_theory)
        self.and_head = b.head("const:and", PAYLOAD_NONE, 0, 0, K_CONSTANT, and_d)
        b.d_head[Int(and_d)] = self.and_head
        b.d_type[Int(and_d)] = b.node(arrow_h, 0, [self.prop, pp])

        pos += 1
        var or_d = b.decl(DECL_CONSTANT, self.root_segment, pos, empty_theory)
        self.or_head = b.head("const:or", PAYLOAD_NONE, 0, 0, K_CONSTANT, or_d)
        b.d_head[Int(or_d)] = self.or_head
        b.d_type[Int(or_d)] = b.node(arrow_h, 0, [self.prop, pp])
        self.core_count = pos
        self.root = b.theory([(UInt64(self.root_segment) << 32) | UInt64(pos)])
        b.sig_of[Int(self.root)] = Int(self.root)
        b.core = CoreIds(
            bvar, self.local_head, tvar, self.app, self.lam, b.core.let_, arrow_h, self.eq_head, imp_h, self.forall_head,
            eq_d, propext_d, self.prop, self.true_, self.false_, self.root, NONE, self.and_head, self.or_head,
        )

        # The test theory's segment.
        self.segment = b.segment()
        var s1 = self.segment
        var p1: UInt32 = 0
        p1 += 1
        var nat_d = b.decl(DECL_TYPE_CONSTRUCTOR, s1, p1, self.root)
        self.nat_head = b.head("type:nat", PAYLOAD_NONE, 0, 0, K_TYPE_CONSTRUCTOR, nat_d)
        b.d_head[Int(nat_d)] = self.nat_head
        self.nat = b.leaf(self.nat_head)
        var nn = b.node(arrow_h, 0, [self.nat, self.nat])
        var nnn = b.node(arrow_h, 0, [self.nat, nn])
        var np = b.node(arrow_h, 0, [self.nat, self.prop])
        var nnp = b.node(arrow_h, 0, [self.nat, np])

        p1 += 1
        var zero_d = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var zero_h = b.head("const:zero", PAYLOAD_NONE, 0, 0, K_CONSTANT, zero_d)
        b.d_head[Int(zero_d)] = zero_h
        b.d_type[Int(zero_d)] = self.nat
        self.zero = b.leaf(zero_h)

        p1 += 1
        var one_d = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var one_h = b.head("const:one", PAYLOAD_NONE, 0, 0, K_CONSTANT, one_d)
        b.d_head[Int(one_d)] = one_h
        b.d_type[Int(one_d)] = self.nat
        self.one = b.leaf(one_h)

        p1 += 1
        self.add_decl = b.decl(DECL_CONSTANT, s1, p1, self.root)
        self.add_head = b.head("const:add", PAYLOAD_NONE, 0, 0, K_CONSTANT, self.add_decl)
        b.d_head[Int(self.add_decl)] = self.add_head
        b.d_type[Int(self.add_decl)] = nnn
        self.add = b.leaf(self.add_head)

        p1 += 1
        var f_d = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var f_h = b.head("const:f", PAYLOAD_NONE, 0, 0, K_CONSTANT, f_d)
        b.d_head[Int(f_d)] = f_h
        b.d_type[Int(f_d)] = nn
        self.f = b.leaf(f_h)

        p1 += 1
        var g_d = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var g_h = b.head("const:g", PAYLOAD_NONE, 0, 0, K_CONSTANT, g_d)
        b.d_head[Int(g_d)] = g_h
        b.d_type[Int(g_d)] = nn
        self.g = b.leaf(g_h)

        p1 += 1
        var c_d = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var c_h = b.head("const:c", PAYLOAD_NONE, 0, 0, K_CONSTANT, c_d)
        b.d_head[Int(c_d)] = c_h
        b.d_type[Int(c_d)] = self.nat
        self.c = b.leaf(c_h)

        p1 += 1
        var d_d = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var d_h = b.head("const:d", PAYLOAD_NONE, 0, 0, K_CONSTANT, d_d)
        b.d_head[Int(d_d)] = d_h
        b.d_type[Int(d_d)] = self.nat
        self.d = b.leaf(d_h)

        p1 += 1
        self.lt_decl = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var lt_h = b.head("const:lt", PAYLOAD_NONE, 0, 0, K_CONSTANT, self.lt_decl)
        b.d_head[Int(self.lt_decl)] = lt_h
        b.d_type[Int(self.lt_decl)] = nnp
        self.lt = b.leaf(lt_h)

        p1 += 1
        var p_d = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var p_h = b.head("const:P", PAYLOAD_NONE, 0, 0, K_CONSTANT, p_d)
        b.d_head[Int(p_d)] = p_h
        b.d_type[Int(p_d)] = np
        self.p = b.leaf(p_h)

        p1 += 1
        self.acu = b.decl(DECL_ACU_OPERATOR, s1, p1, self.root)
        b.d_type[Int(self.acu)] = self.nat
        b.d_unit[Int(self.acu)] = self.zero

        p1 += 1
        self.natlit = b.decl(DECL_LITERAL_KIND, s1, p1, self.root)
        self.natlit_head = b.head("lit:nat", PAYLOAD_POOLED, 0, 0, K_LITERAL, self.natlit)
        b.d_head[Int(self.natlit)] = self.natlit_head
        b.d_type[Int(self.natlit)] = self.nat
        b.d_impl[Int(self.natlit)] = 1
        b.d_bind[Int(self.natlit)][0] = self.zero
        b.d_bind[Int(self.natlit)][1] = self.one
        b.d_bind[Int(self.natlit)][2] = self.add
        b.d_bind[Int(self.natlit)][8] = self.lt
        # Declarations used as sequents (Definition Q-17): the axiom ∀x:nat. Eq(c, d) → P x, the opaque definition
        # k := c, and a `Proven` statement Eq(c, c) whose proof a test sets.
        var b0 = b.leaf(bvar, 0)
        var cd = b.node(self.eq_head, 0, [self.nat, self.c, self.d])
        var ax_body = b.node(self.lam, 0, [self.nat, b.node(imp_h, 0, [cd, b.node(p_h, 0, [b0])])])
        var ax_stmt = b.node(self.forall_head, 0, [self.nat, ax_body])
        p1 += 1
        self.ax_d = b.decl(DECL_AXIOM, s1, p1, self.root)
        b.d_ops[Int(self.ax_d)] = [b.name("ax"), ax_stmt, 0]
        p1 += 1
        self.k_d = b.decl(DECL_DEFINITION, s1, p1, self.root)
        var k_h = b.head("const:k", PAYLOAD_NONE, 0, 0, K_CONSTANT, self.k_d)
        b.d_head[Int(self.k_d)] = k_h
        b.d_type[Int(self.k_d)] = self.nat
        b.d_ops[Int(self.k_d)] = [b.name("k"), self.nat, self.c, 0, 0]
        self.k = b.leaf(k_h)
        p1 += 1
        self.thm_d = b.decl(DECL_PROVEN, s1, p1, self.root)
        b.d_ops[Int(self.thm_d)] = [b.name("thm"), b.node(self.eq_head, 0, [self.nat, self.c, self.c]), 0, NONE]
        # A type definition T of nat by P, with abs : nat → T and rep : T → nat, and its two facts; a specification of
        # s by a witness of ∀v:nat. Eq(v, c) → P v, and its fact P s.
        p1 += 1
        self.td_d = b.decl(DECL_TYPE_DEFINITION, s1, p1, self.root)
        var t_h = b.head("type:T", PAYLOAD_NONE, 0, 0, K_TYPE_CONSTRUCTOR, self.td_d)
        var abs_h = b.head("const:absT", PAYLOAD_NONE, 0, 0, K_CONSTANT, self.td_d)
        var rep_h = b.head("const:repT", PAYLOAD_NONE, 0, 0, K_CONSTANT, self.td_d)
        b.d_head[Int(self.td_d)] = t_h
        b.part_heads[_key(UInt64(self.td_d), 1)] = Int(abs_h)
        b.part_heads[_key(UInt64(self.td_d), 2)] = Int(rep_h)
        b.head_parts[_key(UInt64(abs_h))] = 1
        b.head_parts[_key(UInt64(rep_h))] = 2
        b.d_ops[Int(self.td_d)] = [b.name("T"), b.name("absT"), b.name("repT"), 0, self.p, self.thm_d]
        var tt = b.node(t_h, 0, List[UInt32]())
        var rep0 = b.node(rep_h, 0, [b0])
        var abs_rep = b.node(abs_h, 0, [rep0])
        self.td_fact3 = b.node(self.forall_head, 0, [tt, b.node(self.lam, 0, [tt, b.node(self.eq_head, 0, [tt, abs_rep, b0])])])
        var rep_abs = b.node(rep_h, 0, [b.node(abs_h, 0, [b0])])
        var inner = b.node(self.eq_head, 0, [self.nat, rep_abs, b0])
        var p0 = b.node(p_h, 0, [b0])
        var f4 = b.node(self.eq_head, 0, [self.prop, p0, inner])
        self.td_fact4 = b.node(self.forall_head, 0, [self.nat, b.node(self.lam, 0, [self.nat, f4])])
        p1 += 1
        var w_d = b.decl(DECL_PROVEN, s1, p1, self.root)
        var vc = b.node(self.eq_head, 0, [self.nat, b0, self.c])
        var w_stmt = b.node(self.forall_head, 0, [self.nat, b.node(self.lam, 0, [self.nat, b.node(imp_h, 0, [vc, p0])])])
        b.d_ops[Int(w_d)] = [b.name("w"), w_stmt, 0, NONE]
        p1 += 1
        self.spec_d = b.decl(DECL_SPECIFICATION, s1, p1, self.root)
        var s_h = b.head("const:s", PAYLOAD_NONE, 0, 0, K_CONSTANT, self.spec_d)
        b.part_heads[_key(UInt64(self.spec_d), 1)] = Int(s_h)
        b.head_parts[_key(UInt64(s_h))] = 1
        b.d_ops[Int(self.spec_d)] = [1, b.name("s"), w_d]
        self.spec_fact = b.node(p_h, 0, [b.node(s_h, 0, List[UInt32]())])
        # itself, TYPE[α] : itself(α), and a class C with nat : {C}; of_class_C(TYPE[nat]).
        p1 += 1
        var itself_d = b.decl(DECL_TYPE_CONSTRUCTOR, s1, p1, self.root)
        var itself_h = b.head("type:itself", PAYLOAD_NONE, 0, 0, K_TYPE_CONSTRUCTOR, itself_d)
        b.d_head[Int(itself_d)] = itself_h
        p1 += 1
        var type_d = b.decl(DECL_CONSTANT, s1, p1, self.root)
        var type_h = b.head("const:TYPE", PAYLOAD_NONE, 0, 0, K_CONSTANT, type_d)
        b.d_head[Int(type_d)] = type_h
        b.d_type[Int(type_d)] = b.node(itself_h, 0, [self.alpha])
        b.d_params[Int(type_d)].append(self.alpha)
        b.core.type_ = type_h
        p1 += 1
        self.cls_d = b.decl(DECL_CLASS, s1, p1, self.root)
        var cls_h = b.head("class:C", PAYLOAD_NONE, 0, 0, K_CLASS, self.cls_d)
        var of_h = b.head("const:of_class_C", PAYLOAD_NONE, 0, 0, K_CONSTANT, self.cls_d)
        b.d_head[Int(self.cls_d)] = cls_h
        b.part_heads[_key(UInt64(self.cls_d), 1)] = Int(of_h)
        b.head_parts[_key(UInt64(of_h))] = 1
        b.d_ops[Int(self.cls_d)] = [b.name("C"), 0, 0, self.true_]
        var sort_c = b.node(tvar, UInt64(b.name("")), [b.node(cls_h, 0, List[UInt32]())])
        self.nat_class = sort_c
        # nat :: C, witnessed by w (its statement is not read here): nat : {C} by descent (Definition Y-9).
        p1 += 1
        self.nat_inst = b.decl(DECL_INSTANCE, s1, p1, self.root)
        b.d_ops[Int(self.nat_inst)] = [nat_d, 0, self.cls_d, w_d]
        var type_nat = b.node(type_h, 0, [self.nat])
        self.cls_fact = b.node(of_h, 0, [self.nat, type_nat])
        self.thy_count = p1
        self.thy = b.theory([(UInt64(self.root_segment) << 32) | UInt64(self.core_count), (UInt64(s1) << 32) | UInt64(p1)])
        b.sig_of[Int(self.thy)] = Int(self.thy)
        b.sig_acus[_key(UInt64(self.thy), UInt64(self.add_decl))] = [self.acu]
        b.sig_bindings[_key(UInt64(self.thy), UInt64(self.add))] = Int((self.natlit << 4) | 2)
        b.sig_bindings[_key(UInt64(self.thy), UInt64(self.lt))] = Int((self.natlit << 4) | 8)
        b.sig_carriers[_key(UInt64(self.thy), UInt64(self.nat))] = Int(self.natlit)

        # Contexts: the empty frame, a rebase to the theory, and two fixed locals.
        self.empty_frame = b.frame(NONE, self.root, ENTRY_NONE, NONE)
        self.base_frame = b.frame(self.empty_frame, self.thy, ENTRY_NONE, NONE)
        self.x_local = b.local("x", self.nat)
        self.x_frame = b.frame(self.base_frame, self.thy, ENTRY_FIX, self.x_local)
        self.y_local = b.local("y", self.nat)
        self.y_frame = b.frame(self.x_frame, self.thy, ENTRY_FIX, self.y_local)
        self.x = b.leaf(self.local_head, UInt64(self.x_local))
        self.y = b.leaf(self.local_head, UInt64(self.y_local))

    def view(self) -> MemView:
        return MemView(self.bank, self.bank[].top())

    def n(mut self, head: UInt32, children: List[UInt32]) -> UInt32:
        return self.bank[].node(head, 0, children)

    def spine(mut self, constant: UInt32, args: List[UInt32]) -> UInt32:
        # A constant's spine: `constant` is its instance node (no type arguments in this theory, except `eq`).
        var children = List[UInt32]()
        for c in self.bank[].n_children[Int(constant)]:
            children.append(c)
        for a in args:
            children.append(a)
        return self.bank[].node(self.bank[].n_head[Int(constant)], 0, children)

    def eq(mut self, type: UInt32, a: UInt32, b: UInt32) -> UInt32:
        return self.bank[].node(self.eq_head, 0, [type, a, b])

    def lit(mut self, value: Int) raises -> UInt32:
        var bytes = encode(LiteralImpl.EXACT_INTEGER, LiteralValue(Integer(value)))
        var p = self.bank[].bytes(bytes)
        return self.bank[].node(self.natlit_head, UInt64(p), List[UInt32]())


# ----------------------------------------------------------------------------- termbank.dag fixtures

def _name(mut w: ArcPointer[DagWriter], text: String) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return UInt64(w[].intern_bytes(text.as_bytes(), b).index)


def _arrow(mut w: ArcPointer[DagWriter], a: UInt64, r: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var arrow = w[].view().core().arrow
    return UInt64(w[].intern_node(HeadId(arrow), 0, Span([NodeId(UInt32(a)), NodeId(UInt32(r))]), b).index)


def _arrow(mut c: Constructor, mut w: ArcPointer[DagWriter], a: UInt64, b_: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var args: List[UInt64] = [a, b_]
    return c.type_application(c.type_operator(_name(w, "->"), b), Span(args), b)


def _theory(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises -> Optional[Refusal]:
    var dv = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
    var stop = tv.stop
    if not stop:
        _ = bank.submit(tv^.take())
    return stop


def _commit(mut c: Constructor, mut w: ArcPointer[DagWriter], rule: UInt8, ops: List[UInt64]) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var f = c.conclusion(rule, Span(ops), b)
    var narrow = List[UInt32]()
    for o in ops:
        narrow.append(UInt32(o))
    return UInt64(w[].intern_proof(rule, Span(narrow), NodeId(f.conclusion), HSetId(f.hyps), DSetId(f.deps),
                                   CtxId(f.context), TheoryId(f.signature), TheoryId(f.home), b).index)


# The integers of the literal-kind tests: `int` with the constants a kind binds and the connectives its laws use.
struct _Int(Movable):
    var int_t: UInt64
    var prop: UInt64
    var zero: UInt64
    var one: UInt64
    var add: UInt64
    var mul: UInt64
    var neg: UInt64
    var lt: UInt64
    var le: UInt64
    var eq: UInt64
    var imp: UInt64
    var or_: UInt64
    var not_: UInt64
    var iff: UInt64
    var inv: UInt64

    def __init__(out self, mut c: Constructor, mut w: ArcPointer[DagWriter]) raises:
        var b = Budget(UInt64.MAX)
        self.int_t = c.type_application(c.type_operator(_name(w, "int"), b), List[UInt64](), b)
        self.prop = UInt64(w[].view().core().prop)
        var i_i = _arrow(w, self.int_t, self.int_t)
        var i_i_i = _arrow(w, self.int_t, i_i)
        var i_i_p = _arrow(w, self.int_t, _arrow(w, self.int_t, self.prop))
        var p_p_p = _arrow(w, self.prop, _arrow(w, self.prop, self.prop))
        self.zero = c.constant_term(c.constant(_name(w, "zero"), b), self.int_t, b)
        self.one = c.constant_term(c.constant(_name(w, "one"), b), self.int_t, b)
        self.add = c.constant_term(c.constant(_name(w, "add"), b), i_i_i, b)
        self.mul = c.constant_term(c.constant(_name(w, "mul"), b), i_i_i, b)
        self.neg = c.constant_term(c.constant(_name(w, "neg"), b), i_i, b)
        self.lt = c.constant_term(c.constant(_name(w, "lt"), b), i_i_p, b)
        self.le = c.constant_term(c.constant(_name(w, "le"), b), i_i_p, b)
        self.eq = c.constant_term(UInt64(w[].view().core().eq), i_i_p, b)
        self.imp = c.constant_term(c.constant(_name(w, "Data.Bool.==>"), b), p_p_p, b)
        self.or_ = c.constant_term(c.constant(_name(w, "Data.Bool.\\/"), b), p_p_p, b)
        self.not_ = c.constant_term(c.constant(_name(w, "Data.Bool.~"), b), _arrow(w, self.prop, self.prop), b)
        self.iff = c.constant_term(c.constant(_name(w, "core.iff"), b), p_p_p, b)
        self.inv = c.constant_term(c.constant(_name(w, "inv"), b), i_i, b)


def _ap(mut c: Constructor, f: UInt64, args: List[UInt64]) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var t = f
    for a in args:
        t = c.application(t, a, b)
    return t


def _all(mut c: Constructor, mut w: ArcPointer[DagWriter], z: _Int, x: UInt64, body: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var core = w[].view().core()
    var all = c.constant_term(UInt64(core.forall_), _arrow(w, _arrow(w, z.int_t, z.prop), z.prop), b)
    return c.application(all, c.abstraction(x, body, b), b)


def _decl(w: ArcPointer[DagWriter], node: UInt64) raises -> UInt32:
    var v = DagCheckView(w[].view())
    return v.head_decl(v.node_head(UInt32(node)))


def _laws(mut c: Constructor, mut w: ArcPointer[DagWriter], z: _Int, tag: String, rational: Bool = False) raises -> List[Tuple[UInt32, UInt32]]:
    # R6, R7, O1–O7 for a kind with no domain, by law number.
    var b = Budget(UInt64.MAX)
    var xx = c.variable(_name(w, "x"), z.int_t, b)
    var xy = c.variable(_name(w, "y"), z.int_t, b)
    var xw = c.variable(_name(w, "w"), z.int_t, b)
    var x = c.variable_term(xx, b)
    var y = c.variable_term(xy, b)
    var u = c.variable_term(xw, b)

    var stmts = List[Tuple[Int, UInt64]]()
    stmts.append((5, _all(c, w, z, xx, _ap(c, z.eq, [_ap(c, z.add, [x, _ap(c, z.neg, [x])]), z.zero]))))
    stmts.append((6, _all(c, w, z, xx, _all(c, w, z, xy, _all(c, w, z, xw, _ap(c, z.eq, [
        _ap(c, z.mul, [x, _ap(c, z.add, [y, u])]),
        _ap(c, z.add, [_ap(c, z.mul, [x, y]), _ap(c, z.mul, [x, u])])]))))))
    stmts.append((7, _all(c, w, z, xx, _ap(c, z.not_, [_ap(c, z.lt, [x, x])]))))
    stmts.append((8, _all(c, w, z, xx, _all(c, w, z, xy, _all(c, w, z, xw, _ap(c, z.imp, [_ap(c, z.lt, [x, y]),
        _ap(c, z.imp, [_ap(c, z.lt, [y, u]), _ap(c, z.lt, [x, u])])]))))))
    stmts.append((9, _all(c, w, z, xx, _all(c, w, z, xy, _ap(c, z.or_, [_ap(c, z.lt, [x, y]),
        _ap(c, z.or_, [_ap(c, z.eq, [x, y]), _ap(c, z.lt, [y, x])])])))))
    stmts.append((10, _all(c, w, z, xx, _all(c, w, z, xy, _all(c, w, z, xw, _ap(c, z.imp, [_ap(c, z.lt, [x, y]),
        _ap(c, z.lt, [_ap(c, z.add, [x, u]), _ap(c, z.add, [y, u])])]))))))
    stmts.append((11, _all(c, w, z, xx, _all(c, w, z, xy, _ap(c, z.imp, [_ap(c, z.lt, [z.zero, x]),
        _ap(c, z.imp, [_ap(c, z.lt, [z.zero, y]), _ap(c, z.lt, [z.zero, _ap(c, z.mul, [x, y])])])])))))
    stmts.append((12, _ap(c, z.lt, [z.zero, z.one])))
    stmts.append((13, _all(c, w, z, xx, _all(c, w, z, xy, _ap(c, z.iff, [_ap(c, z.le, [x, y]),
        _ap(c, z.or_, [_ap(c, z.lt, [x, y]), _ap(c, z.eq, [x, y])])])))))
    if rational:
        # F2: ∀x. ¬(x = 0) → x · inv(x) = 1.
        stmts.append((15, _all(c, w, z, xx, _ap(c, z.imp, [_ap(c, z.not_, [_ap(c, z.eq, [x, z.zero])]),
            _ap(c, z.eq, [_ap(c, z.mul, [x, _ap(c, z.inv, [x])]), z.one])]))))
    var out = List[Tuple[UInt32, UInt32]]()
    for st in stmts:
        var d = c.axiom_named(_name(w, String(tag, ".law", st[0])), st[1], b).index
        out.append((UInt32(st[0]), d))
    return out^
