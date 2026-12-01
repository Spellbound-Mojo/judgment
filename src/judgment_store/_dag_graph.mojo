"""Shared `fp.adt.GraphView` adapters over `termbank.dag` read views for `judgment_store`.

Holding `DagView` or `DagCheckView` by value (an `ArcPointer` snapshot) keeps
graph reads disjoint from mutable writer/engine state when handlers intern new
nodes into the append-only bank.
"""
from fp.adt import GraphView
from judgment_core import CheckFail, DagCheckView
from termbank import BankError
from termbank.dag import DagView, NodeId

from .errors import StoreError


struct _BankDagNodeGraph(GraphView):
    """Read-only `GraphView` over committed `DagView` nodes raising `BankError`."""

    comptime Node = UInt32
    comptime Error = BankError

    var view: DagView

    @always_inline
    def __init__(out self, view: DagView):
        self.view = view.copy()

    @always_inline
    def node_key(self, node: UInt32) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: UInt32) raises BankError -> Int:
        return Int(self.view.node(NodeId(node)).arity)

    @always_inline
    def child(self, node: UInt32, index: Int) raises BankError -> UInt32:
        return self.view.child(NodeId(node), index).index


struct _StoreDagNodeGraph(GraphView):
    """Read-only `GraphView` over committed `DagView` nodes (`NodeId.index`)."""

    comptime Node = UInt32
    comptime Error = StoreError

    var view: DagView

    @always_inline
    def __init__(out self, view: DagView):
        self.view = view.copy()

    @always_inline
    def node_key(self, node: UInt32) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: UInt32) raises StoreError -> Int:
        return Int(self.view.node(NodeId(node)).arity)

    @always_inline
    def child(self, node: UInt32, index: Int) raises StoreError -> UInt32:
        return self.view.child(NodeId(node), index).index


struct _CheckViewNodeGraph(GraphView):
    """Read-only `GraphView` over `DagCheckView` nodes (`NodeId.index`)."""

    comptime Node = UInt32
    comptime Error = StoreError

    var view: DagCheckView

    @always_inline
    def __init__(out self, view: DagCheckView):
        self.view = view.copy()

    @always_inline
    def node_key(self, node: UInt32) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: UInt32) raises StoreError -> Int:
        return Int(self.view.node_arity(node))

    @always_inline
    def child(self, node: UInt32, index: Int) raises StoreError -> UInt32:
        return self.view.node_child(node, UInt32(index))


struct _SuperclassGraph(GraphView):
    """Read-only `GraphView` over `DECL_CLASS` superclass operands in `DagCheckView`."""

    comptime Node = UInt32
    comptime Error = CheckFail

    var view: DagCheckView

    @always_inline
    def __init__(out self, view: DagCheckView):
        self.view = view.copy()

    @always_inline
    def node_key(self, node: UInt32) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: UInt32) raises CheckFail -> Int:
        return Int(self.view.decl_operand(node, 1))

    @always_inline
    def child(self, node: UInt32, index: Int) raises CheckFail -> UInt32:
        return self.view.decl_operand(node, UInt32(2 + index))
