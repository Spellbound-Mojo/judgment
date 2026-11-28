"""Limits and the budget of a literal operation (K1.1, G3).

A `Call` is the budget of the literal operations: a termbank `Budget` of
`steps` that every input-dependent loop charges, and a ceiling of `nodes`
new nodes. Exhausting either raises `LIMIT`. The checker runs literal
operations on a `Call` whose budget is its scratch's remaining steps and
charges the check for what they spent (`checker_engine`). `Limits` is an
exported value type: only `Call`'s constructor takes one.
"""
from termbank import Budget

from .errors import KernelError


@fieldwise_init
struct Limits(Equatable, ImplicitlyCopyable, Writable):
    """The limits of one `Call`."""

    var steps: UInt64
    """Steps a call may take; every input-dependent loop charges them (G3)."""
    var nodes: UInt64
    """New nodes a call may add."""

    def __init__(out self):
        """Make the default limits: the largest values the types allow."""
        self.steps = UInt64.MAX
        self.nodes = UInt64.MAX

    def __eq__(self, other: Self) -> Bool:
        """Compare two limits.

        Args:
            other: The limits to compare with.

        Returns:
            True when both fields are equal.
        """
        return self.steps == other.steps and self.nodes == other.nodes

    def write_to(self, mut writer: Some[Writer]):
        """Write the limits.

        Args:
            writer: The writer to write to.
        """
        writer.write("Limits(steps=", self.steps, ", nodes=", self.nodes, ")")


struct Call(Movable):
    """The budget of one public call, and the bank size when it started."""

    var budget: Budget
    """The steps left."""
    var nodes_at_start: Int
    """The number of bank nodes when the call started."""
    var node_limit: UInt64
    """How many new nodes the call may add."""

    def __init__(out self, limits: Limits, nodes_at_start: Int):
        """Start a call.

        Args:
            limits: The call's limits.
            nodes_at_start: The node count now.
        """
        self.budget = Budget(limits.steps)
        self.nodes_at_start = nodes_at_start
        self.node_limit = limits.nodes

    @always_inline
    def charge(mut self, n: Int) raises KernelError:
        """Take `n` steps.

        Args:
            n: The steps.

        Raises:
            KernelError: `LIMIT` when the budget runs out.
        """
        self.budget.charge(UInt64(n))
