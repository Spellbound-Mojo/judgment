"""Reading and building nodes through a view and a scratch (KC1.8, items 2 to 5).

A reference names a node of the view or a scratch node (`checker_base`).
The readers here answer a field of either. `make_node` is the checker's
sink of the construction engine: it maps a node whose children are all
rows of the view to the view's id by one read-only lookup, bounded by the
checked row, and otherwise finds or appends an equal scratch node. A node
with a scratch child is never a row of the view, because the DAG is
closed under subterms. So every reference the engine holds is canonical:
two references are equal exactly when their terms are, and the engine
compares terms by reference (G15).

The structural hash, loose bound and flags of a scratch node are computed
by termbank's fold (T1.5), so a scratch node and an equal stored node have
equal hashes. `compare_refs` decides the structural order (T1.6) through
references.
"""
from std.memory import Pointer

from fp.adt import GraphVisitor, dag_visit_memoized
from termbank import combine, fnv1a64

from .checker_base import (
    CheckFail, DETAIL_SCRATCH, NONE, NO_REF, Ref, RefusalKind, is_scratch, scratch_index, scratch_ref, fail,
    PAYLOAD_IMMEDIATE, PAYLOAD_POOLED, DETAIL_BROKEN, K_BOUND, K_TVAR, K_TYPE_CONSTRUCTOR, K_CLASS,
)
from .checker_graph import _RefGraphView, _ref_class
from .checker_view import CheckView
from .checker_scratch import Scratch, SNode, charge_steps, scratch_key


@always_inline
def t_head[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> UInt32:
    """Read a node's head.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        The head.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(r):
        return s.nodes[scratch_index(r)].head
    return v.node_head(UInt32(r))


@always_inline
def t_arity[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> Int:
    """Read a node's child count.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        The count.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(r):
        return Int(s.nodes[scratch_index(r)].arity)
    return Int(v.node_arity(UInt32(r)))


@always_inline
def t_child[V: CheckView](v: V, s: Scratch, r: Ref, i: Int) raises CheckFail -> Ref:
    """Read one child of a node.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.
        i: A position below its arity.

    Returns:
        The child.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(r):
        return s.ops[Int(s.nodes[scratch_index(r)].start) + i]
    return Ref(v.node_child(UInt32(r), UInt32(i)))


@always_inline
def t_payload[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> UInt64:
    """Read a node's payload; under a pooled head of a scratch node, possibly a scratch byte string (`t_spooled`).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        The payload.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(r):
        return s.nodes[scratch_index(r)].payload
    return v.node_payload(UInt32(r))


@always_inline
def t_spooled(s: Scratch, r: Ref) -> UInt8:
    """Decide whether a node's payload is a scratch byte string.

    Args:
        s: The scratch.
        r: A reference.

    Returns:
        1 when it is.
    """
    if is_scratch(r):
        return s.nodes[scratch_index(r)].spooled
    return 0


@always_inline
def t_shash[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> UInt64:
    """Read a node's structural hash.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        The hash.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(r):
        return s.nodes[scratch_index(r)].shash
    return v.node_shash(UInt32(r))


@always_inline
def t_loose[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> UInt32:
    """Read a node's loose bound.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        The bound.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(r):
        return s.nodes[scratch_index(r)].loose
    return v.node_loose(UInt32(r))


@always_inline
def t_flags[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> UInt8:
    """Read a node's flags.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        The flags.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(r):
        return s.nodes[scratch_index(r)].flags
    return v.node_flags(UInt32(r))


@always_inline
def t_class[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> UInt8:
    """Classify a node by its head (`K_*`).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        The kind.

    Raises:
        CheckFail: `STORAGE`.
    """
    return v.head_class(t_head(v, s, r))


@always_inline
def t_decl[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> UInt32:
    """Read the declaration of a node's head.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        The declaration, or `NONE`.

    Raises:
        CheckFail: `STORAGE`.
    """
    return v.head_decl(t_head(v, s, r))


def is_type_ref[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> Bool:
    """Decide whether a node is a type: a type variable or a type constructor's node.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A reference.

    Returns:
        True for a type.

    Raises:
        CheckFail: `STORAGE`.
    """
    var c = t_class(v, s, r)
    return c == K_TVAR or c == K_TYPE_CONSTRUCTOR


def local_of(s: Scratch, payload: UInt64) -> UInt32:
    """The local a `local` atom's payload names, when it lies below the checked row.

    Args:
        s: The scratch, whose `below_local` bounds the row's locals.
        payload: The atom's payload, a `LOCAL` row id.

    Returns:
        The local, or `NONE`.
    """
    return UInt32(payload) if payload < UInt64(s.below_local) else NONE


def payload_hash[V: CheckView](v: V, s: Scratch, head: UInt32, payload: UInt64, spooled: UInt8) raises CheckFail -> UInt64:
    """Give a payload's hash: the payload, the bytes' `fnv1a64`, or 0; a local atom's binding depth.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        head: The head.
        payload: The payload.
        spooled: Whether it is a scratch byte string.

    Returns:
        The hash.

    Raises:
        CheckFail: `STORAGE`.
    """
    var kind = v.head_payload(head)
    if kind == PAYLOAD_IMMEDIATE:
        if head == v.core().local:
            return UInt64(v.local_depth(UInt32(payload)))
        return payload
    if kind == PAYLOAD_POOLED:
        if spooled != 0:
            return s.span_fnv[Int(payload)]
        return v.pool_fnv(UInt32(payload & 0xFFFF_FFFF))
    return 0


def make_node[V: CheckView](v: V, mut s: Scratch, head: UInt32, payload: UInt64, spooled: UInt8, start: Int) raises CheckFail -> Ref:
    """Find or make the node with this content, and pop its children from `s.refs` (KC1.8, items 2 and 4).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        head: The head.
        payload: The payload.
        spooled: Whether the payload is a scratch byte string.
        start: The children are `s.refs[start:]`; they are popped.

    Returns:
        The view's node when one below the checked row has this content, else a scratch node.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    s.charge(1)
    var count = len(s.refs) - start
    var all_dag = spooled == 0
    if all_dag:
        for k in range(count):
            if is_scratch(s.refs[start + k]):
                all_dag = False
                break
    if all_dag:
        s.ids.clear()
        for k in range(count):
            s.ids.append(UInt32(s.refs[start + k]))
        var found = v.lookup_node(head, payload, s.ids, s.below_node)
        if found != NONE:
            s.refs.shrink(start)
            return Ref(found)
    var key = scratch_key(head, payload, spooled, Span(s.refs)[start:])
    var at = s.find_node(key, head, payload, spooled, start)
    if at >= 0:
        s.refs.shrink(start)
        return scratch_ref(at)
    # T1.5's metadata, as `_NodeMetadata` folds it.
    var binder = UInt32(v.head_binder(head))
    var h = combine(combine(combine(0, v.head_key(head)), payload_hash(v, s, head, payload, spooled)), UInt64(count))
    var flags = v.head_flags(head)
    var loose: UInt32 = 0
    for k in range(count):
        var c = s.refs[start + k]
        h = combine(h, t_shash(v, s, c))
        flags |= t_flags(v, s, c)
        var bound = t_loose(v, s, c)
        if k == count - 1:
            bound = bound - binder if bound >= binder else 0
        loose = max(loose, bound)
    if head == v.core().bvar:
        if payload >= UInt64(UInt32.MAX - 1):
            raise fail(RefusalKind.CAPACITY, DETAIL_BROKEN)
        loose = UInt32(payload) + 1
    elif head == v.core().local:
        # A local atom hashes its head's key and its binding site's content: depth, name and type (T1.5).
        var l = UInt32(payload)
        h = combine(combine(combine(combine(0, v.head_key(head)), UInt64(v.local_depth(l))), v.pool_fnv(v.local_name(l))),
                    t_shash(v, s, Ref(v.local_type(l))))
    var index = s.add_node(key, SNode(head, 0, 0, loose, payload, h, flags, spooled), start)
    s.refs.shrink(start)
    return scratch_ref(index)


def make_leaf[V: CheckView](v: V, mut s: Scratch, head: UInt32, payload: UInt64) raises CheckFail -> Ref:
    """Find or make a node without children.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        head: The head.
        payload: The payload, not a scratch byte string.

    Returns:
        The node.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    return make_node(v, s, head, payload, 0, len(s.refs))


def make_bvar[V: CheckView](v: V, mut s: Scratch, index: Int) raises CheckFail -> Ref:
    """Find or make a bound variable.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        index: Its de Bruijn index.

    Returns:
        The node.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    return make_leaf(v, s, v.core().bvar, UInt64(index))


def make_pooled_leaf[V: CheckView](v: V, mut s: Scratch, head: UInt32) raises CheckFail -> Ref:
    """Find or make a node without children whose payload is the bytes in `s.lit` (a literal atom).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        head: A pooled head.

    Returns:
        The node; its payload is the view's pooled string when there is one.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    var p = v.lookup_bytes(s.lit, s.below_pool)
    if p != NONE:
        return make_node(v, s, head, UInt64(p), 0, len(s.refs))
    var fnv = fnv1a64(Span(s.lit))
    var span = s.add_span(fnv)
    return make_node(v, s, head, span, 1, len(s.refs))


def read_payload_bytes[V: CheckView](v: V, mut s: Scratch, r: Ref) raises CheckFail:
    """Replace `s.lit` with a pooled node's bytes.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        r: A node under a pooled head.

    Raises:
        CheckFail: `STORAGE`.
    """
    s.lit.clear()
    _append_payload_bytes(v, s, r)


def _append_payload_bytes[V: CheckView](v: V, mut s: Scratch, r: Ref) raises CheckFail:
    var payload = t_payload(v, s, r)
    if t_spooled(s, r) != 0:
        var span = s.spans[Int(payload)]
        var start = Int(span >> 32)
        for k in range(Int(span & 0xFFFF_FFFF)):
            s.lit.append(s.bytes[start + k])
        return
    v.pool_read(UInt32(payload & 0xFFFF_FFFF), s.lit)


# ----------------------------------------------------------- the structural order


def _compare_u64(a: UInt64, b: UInt64) -> Int:
    if a == b:
        return 0
    return -1 if a < b else 1


def _compare_buffers(s: Scratch, split: Int) -> Int:
    # `s.lit[:split]` against `s.lit[split:]`, as unsigned bytes, a proper prefix first.
    var n = split
    var m = len(s.lit) - split
    for k in range(min(n, m)):
        var x = s.lit[k]
        var y = s.lit[split + k]
        if x != y:
            return -1 if x < y else 1
    return _compare_u64(UInt64(n), UInt64(m))


def _compare_names[V: CheckView](v: V, mut s: Scratch, ha: UInt32, hb: UInt32) raises CheckFail -> Int:
    s.lit.clear()
    v.pool_read(v.head_name(ha), s.lit)
    var split = len(s.lit)
    v.pool_read(v.head_name(hb), s.lit)
    return _compare_buffers(s, split)


def _pooled_length[V: CheckView](v: V, s: Scratch, r: Ref) raises CheckFail -> Int:
    var payload = t_payload(v, s, r)
    if t_spooled(s, r) != 0:
        return Int(s.spans[Int(payload)] & 0xFFFF_FFFF)
    return Int(v.pool_length(UInt32(payload & 0xFFFF_FFFF)))


def _compare_bytes[V: CheckView](v: V, mut s: Scratch, x: Ref, y: Ref) raises CheckFail -> Int:
    var local = v.core().local
    if t_head(v, s, x) == local and t_head(v, s, y) == local:
        # A local atom's payload bytes are its name's (T1.6, step 3).
        s.lit.clear()
        v.pool_read(v.local_name(UInt32(t_payload(v, s, x))), s.lit)
        var split = len(s.lit)
        v.pool_read(v.local_name(UInt32(t_payload(v, s, y))), s.lit)
        return _compare_buffers(s, split)
    var px = v.head_payload(t_head(v, s, x)) == PAYLOAD_POOLED
    var py = v.head_payload(t_head(v, s, y)) == PAYLOAD_POOLED
    if px and py:
        # `s.lit` holds y's bytes, then x's: the comparison of y with x, negated.
        read_payload_bytes(v, s, y)
        var split = len(s.lit)
        _append_payload_bytes(v, s, x)
        return -_compare_buffers(s, split)
    if px:
        return 0 if _pooled_length(v, s, x) == 0 else 1
    if py:
        return 0 if _pooled_length(v, s, y) == 0 else -1
    return 0


def _compare_content[V: CheckView](v: V, mut s: Scratch, x: Ref, y: Ref) raises CheckFail -> Int:
    var c = _compare_u64(t_shash(v, s, x), t_shash(v, s, y))
    if c != 0:
        return c
    var hx = t_head(v, s, x)
    var hy = t_head(v, s, y)
    c = _compare_u64(v.head_key(hx), v.head_key(hy))
    if c != 0:
        return c
    c = _compare_names(v, s, hx, hy)
    if c != 0:
        return c
    c = _compare_u64(
        payload_hash(v, s, hx, t_payload(v, s, x), t_spooled(s, x)), payload_hash(v, s, hy, t_payload(v, s, y), t_spooled(s, y))
    )
    if c != 0:
        return c
    c = _compare_bytes(v, s, x, y)
    if c != 0:
        return c
    return _compare_u64(UInt64(t_arity(v, s, x)), UInt64(t_arity(v, s, y)))


def compare_refs[V: CheckView](v: V, mut s: Scratch, a: Ref, b: Ref) raises CheckFail -> Int:
    """Compare two nodes by the structural order, iteratively.

    Termination (G2): every descent selects an earlier child pair. One unit
    is charged per pair visited and per equal child skipped, as termbank
    charges (G3).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        a: A reference.
        b: Another.

    Returns:
        -1, 0 or 1.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`; `INTERNAL` when two distinct references compare equal.
    """
    var x = a
    var y = b
    while True:
        s.charge(1)
        if x == y:
            return 0
        var c = _compare_content(v, s, x, y)
        if c != 0:
            return c
        var count = t_arity(v, s, x)
        var descended = False
        for i in range(count):
            var cx = t_child(v, s, x, i)
            var cy = t_child(v, s, y, i)
            if cx != cy:
                x = cx
                y = cy
                descended = True
                break
            s.charge(1)
        if descended:
            continue
        var h = _compare_u64(UInt64(t_head(v, s, x)), UInt64(t_head(v, s, y)))
        if h == 0 and t_head(v, s, x) == v.core().local:
            # Two locals that tie on hash, depth and name lie on different chains: their rows decide (T1.6, step 5).
            h = _compare_u64(t_payload(v, s, x), t_payload(v, s, y))
        if h == 0:
            raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
        return h


def precedes[V: CheckView](v: V, mut s: Scratch, a: Ref, b: Ref) raises CheckFail -> Bool:
    """Decide whether `a` comes strictly before `b` in the structural order.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        a: A reference.
        b: Another.

    Returns:
        True when `a` comes first.

    Raises:
        CheckFail: `LIMIT`; `STORAGE`; `INTERNAL`.
    """
    var ka = t_shash(v, s, a)
    var kb = t_shash(v, s, b)
    if ka != kb:
        s.charge(1)
        return ka < kb
    return compare_refs(v, s, a, b) < 0


def sort_refs[V: CheckView](v: V, mut s: Scratch, start: Int) raises CheckFail:
    """Sort the suffix by T1.6, retaining duplicates, with iterative natural merges.

    Already ordered runs, including flattened canonical ACU spines, are merged
    in pairs. For n references in r runs this takes O(n log(r + 1)) comparisons
    and moves, with a reusable n-word buffer. Comparisons and moves are charged.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        start: The first item.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`; `INTERNAL`.
    """
    var end = len(s.refs)
    if end - start < 2:
        return
    while True:
        s.sort_buffer.clear()
        var lo = start
        while lo < end:
            var mid = lo + 1
            while mid < end and not precedes(v, s, s.refs[mid], s.refs[mid - 1]):
                mid += 1
            if lo == start and mid == end:
                return
            if lo == start:
                s.room(UInt64(end - start) * 8)
            var hi = mid
            if hi < end:
                hi += 1
                while hi < end and not precedes(v, s, s.refs[hi], s.refs[hi - 1]):
                    hi += 1
            var i = lo
            var j = mid
            s.charge(UInt64(hi - lo))
            for _ in range(lo, hi):
                if j == hi or (i < mid and not precedes(v, s, s.refs[j], s.refs[i])):
                    s.sort_buffer.append(s.refs[i])
                    i += 1
                else:
                    s.sort_buffer.append(s.refs[j])
                    j += 1
            s.room()
            lo = hi
        s.charge(UInt64(end - start))
        for i in range(len(s.sort_buffer)):
            s.refs[start + i] = s.sort_buffer[i]


struct _TypeParamsVisitor[V: CheckView, vo: ImmOrigin, no: ImmOrigin, so: MutOrigin, co: MutOrigin, wo: MutOrigin](
    GraphVisitor
):
    comptime Node = Ref
    comptime Error = CheckFail

    var v: Pointer[Self.V, Self.vo]
    var nodes: Pointer[List[SNode], Self.no]
    var steps: Pointer[UInt64, Self.so]
    var charged: Pointer[UInt64, Self.co]
    var words: Pointer[List[UInt64], Self.wo]
    var visited: UInt64
    var max_visits: UInt64

    @always_inline
    def __init__(
        out self,
        ref [Self.vo] v: Self.V,
        ref [Self.no] nodes: List[SNode],
        ref [Self.so] steps: UInt64,
        ref [Self.co] charged: UInt64,
        ref [Self.wo] words: List[UInt64],
        max_visits: UInt64,
    ):
        self.v = Pointer(to=v)
        self.nodes = Pointer(to=nodes)
        self.steps = Pointer(to=steps)
        self.charged = Pointer(to=charged)
        self.words = Pointer(to=words)
        self.visited = 0
        self.max_visits = max_visits

    @always_inline
    def visit(mut self, node: Ref) raises CheckFail -> Bool:
        self.visited += 1
        if self.visited > self.max_visits:
            raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
        charge_steps(self.steps[], self.charged[], 1)
        if _ref_class(self.v[], self.nodes[], node) == K_TVAR:
            self.words[].append(node)
            return False
        return True


def type_params[V: CheckView](v: V, mut s: Scratch, t: Ref) raises CheckFail -> Int:
    """Push a node's type variables on `s.words` in order of first occurrence (Definition S-3).

    The walk is left to right and pre-order over the node's explicit
    syntax: binder types, the type arguments of constant instances, and
    every argument. It does not enter a local's type or a type variable's
    sort atoms. A shared node is entered once: its variables have already
    occurred. One unit is charged per node entered.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: A node.

    Returns:
        How many type variables were pushed.

    Raises:
        CheckFail: `LIMIT`; `CAPACITY`; `STORAGE`.
    """
    var first = len(s.words)
    var max_visits = s.graph_visit_budget(extra_per_visit=8)
    var graph = _RefGraphView(v, s.nodes, s.ops)
    var visitor = _TypeParamsVisitor(v, s.nodes, s.steps, s.charged, s.words, max_visits)
    try:
        dag_visit_memoized(graph, t, visitor, s.graph_visit_scratch)
        s.room()
    except e:
        s.words.shrink(first)
        s.graph_visit_scratch.clear()
        raise e
    s.graph_visit_scratch.clear()
    return len(s.words) - first
