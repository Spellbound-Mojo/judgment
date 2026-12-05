"""Exhaustive alternatives and a finite, immutable, shared tree."""
import fp
from fp.adt import Cases, Choice, Data, Node, Value
from std.testing import assert_equal


@fieldwise_init
struct Waiting(Copyable):
    pass


@fieldwise_init
struct Ready(Copyable):
    var value: Int


struct Status(Data):
    comptime Layer[R: Value] = Cases[Waiting, Ready]


def waiting_value(status: Waiting) -> Int:
    return 0


def ready_value(status: Ready) -> Int:
    return status.value


@fieldwise_init
struct Leaf(Copyable, Equatable):
    var value: Int


@fieldwise_init
struct Branch[R: Value](Movable):
    var left: Self.R
    var right: Self.R


struct Tree(Data):
    comptime Layer[R: Value] = Cases[Leaf, Branch[R]]


comptime TreeNode = Node[Tree]


def leaf_total(leaf: Leaf) -> Int:
    return leaf.value


def branch_total(branch: Branch[Int]) -> Int:
    # Recursive fields arrive as computed results, not mutable child pointers.
    return branch.left + branch.right


def total(tree: TreeNode) -> Int:
    return fp.match(tree, leaf_total, branch_total)


def main() raises:
    var waiting: Choice[Status] = Waiting()
    var ready: Choice[Status] = Ready(7)
    assert_equal(fp.match(waiting, waiting_value, ready_value), 0)
    assert_equal(fp.match(ready, waiting_value, ready_value), 7)

    var shared: TreeNode = Leaf(3)
    var pair: TreeNode = Branch(shared, shared)
    assert_equal(total(pair), 6)
    assert_equal(total(shared), 3)

    # Construction uses existing children. Matching manages its own work stack.
    var deep: TreeNode = Leaf(0)
    var one: TreeNode = Leaf(1)
    for _ in range(4096):
        deep = Branch(deep, one)
    assert_equal(total(deep), 4096)
