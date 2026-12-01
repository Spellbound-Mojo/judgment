"""Read-only `fp.adt.GraphView` adapters over `CheckView` and `Scratch` node columns.

This module is a checking module (KC1.1): it reads only `CheckView` and the
immutable node/operand columns of `Scratch`, never reaching `DagWriter` or
`Workspace`. Keeping the adapters parameterized over disjoint borrows of
`Scratch.nodes` and `Scratch.ops` lets visitors and fold handlers mutably
borrow other `Scratch` areas (`steps`, `charged`, `words`, `memo`,
`graph_visit_scratch`) without aliasing conflicts.
"""
from std.memory import Pointer

from fp.adt import GraphView

from .checker_base import (
    CheckFail,
    K_TVAR,
    K_TYPE_CONSTRUCTOR,
    Ref,
    is_scratch,
    scratch_index,
)
from .checker_scratch import SNode
from .checker_view import CheckView


@always_inline
def _ref_head[V: CheckView](v: V, nodes: List[SNode], r: Ref) raises CheckFail -> UInt32:
    """Read a node's head from either the view or the scratch node column."""
    if is_scratch(r):
        return nodes[scratch_index(r)].head
    return v.node_head(UInt32(r))


@always_inline
def _ref_class[V: CheckView](v: V, nodes: List[SNode], r: Ref) raises CheckFail -> UInt8:
    """Classify a node by its head (`K_*`) from either the view or scratch."""
    return v.head_class(_ref_head(v, nodes, r))


@always_inline
def _ref_loose[V: CheckView](v: V, nodes: List[SNode], r: Ref) raises CheckFail -> UInt32:
    """Read a node's loose bound from either the view or scratch."""
    if is_scratch(r):
        return nodes[scratch_index(r)].loose
    return v.node_loose(UInt32(r))


@always_inline
def _ref_is_type[V: CheckView](v: V, nodes: List[SNode], r: Ref) raises CheckFail -> Bool:
    """Decide whether a node is a type from either the view or scratch."""
    var c = _ref_class(v, nodes, r)
    return c == K_TVAR or c == K_TYPE_CONSTRUCTOR


struct _RefGraphView[V: CheckView, vo: ImmOrigin, no: ImmOrigin, oo: ImmOrigin](GraphView):
    """Read-only `GraphView` over `Ref` handles spanning a `CheckView` and `Scratch`."""

    comptime Node = Ref
    comptime Error = CheckFail

    var v: Pointer[Self.V, Self.vo]
    var nodes: Pointer[List[SNode], Self.no]
    var ops: Pointer[List[Ref], Self.oo]

    @always_inline
    def __init__(
        out self,
        ref [Self.vo] v: Self.V,
        ref [Self.no] nodes: List[SNode],
        ref [Self.oo] ops: List[Ref],
    ):
        self.v = Pointer(to=v)
        self.nodes = Pointer(to=nodes)
        self.ops = Pointer(to=ops)

    @always_inline
    def node_key(self, node: Ref) -> UInt64:
        return node

    @always_inline
    def child_count(self, node: Ref) raises CheckFail -> Int:
        if is_scratch(node):
            return Int(self.nodes[][scratch_index(node)].arity)
        return Int(self.v[].node_arity(UInt32(node)))

    @always_inline
    def child(self, node: Ref, index: Int) raises CheckFail -> Ref:
        if is_scratch(node):
            return self.ops[][Int(self.nodes[][scratch_index(node)].start) + index]
        return Ref(self.v[].node_child(UInt32(node), UInt32(index)))


struct _BankRefGraphView[V: CheckView, vo: ImmOrigin](GraphView):
    """Read-only `GraphView` over bank-resident `Ref` handles (`not is_scratch`)."""

    comptime Node = Ref
    comptime Error = CheckFail

    var v: Pointer[Self.V, Self.vo]

    @always_inline
    def __init__(out self, ref [Self.vo] v: Self.V):
        self.v = Pointer(to=v)

    @always_inline
    def node_key(self, node: Ref) -> UInt64:
        return node

    @always_inline
    def child_count(self, node: Ref) raises CheckFail -> Int:
        return Int(self.v[].node_arity(UInt32(node)))

    @always_inline
    def child(self, node: Ref, index: Int) raises CheckFail -> Ref:
        return Ref(self.v[].node_child(UInt32(node), UInt32(index)))


struct _ScratchRefGraphView[no: ImmOrigin, oo: ImmOrigin, reverse: Bool = False](GraphView):
    """Read-only `GraphView` descending only through `Scratch` nodes (`is_scratch`)."""

    comptime Node = Ref
    comptime Error = Never

    var nodes: Pointer[List[SNode], Self.no]
    var ops: Pointer[List[Ref], Self.oo]

    @always_inline
    def __init__(out self, ref [Self.no] nodes: List[SNode], ref [Self.oo] ops: List[Ref]):
        self.nodes = Pointer(to=nodes)
        self.ops = Pointer(to=ops)

    @always_inline
    def node_key(self, node: Ref) -> UInt64:
        return node

    @always_inline
    def child_count(self, node: Ref) -> Int:
        if is_scratch(node):
            return Int(self.nodes[][scratch_index(node)].arity)
        return 0

    @always_inline
    def child(self, node: Ref, index: Int) -> Ref:
        var n = self.nodes[][scratch_index(node)]
        comptime if Self.reverse:
            return self.ops[][Int(n.start) + Int(n.arity) - 1 - index]
        return self.ops[][Int(n.start) + index]
