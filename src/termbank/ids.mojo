"""The id of a node.

A `TermId` is an index into the bank's node table and a generation field
that `termbank.dag` leaves 0. Proof-DAG rows have their own
references (TD1.1, TD1.2).
"""
from std.hash import Hasher


@fieldwise_init
struct TermId(Equatable, Hashable, ImplicitlyCopyable, Writable):
    """The id of a node: its index in the bank and its generation."""

    var index: UInt32
    """The node's position in its table."""
    var generation: UInt32
    """The generation component of the id; `termbank.dag` leaves it 0."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two ids field by field.

        Args:
            other: The id to compare with.

        Returns:
            True when both the index and the generation are equal.
        """
        return self.index == other.index and self.generation == other.generation

    def __hash__[H: Hasher](self, mut hasher: H):
        """Hash the index and the generation.

        Parameters:
            H: The hasher type.

        Args:
            hasher: The hasher to update.
        """
        self.index.__hash__(hasher)
        self.generation.__hash__(hasher)

    def write_to(self, mut writer: Some[Writer]):
        """Write the id as `t<index>@<generation>`.

        Args:
            writer: The writer to write to.
        """
        writer.write("t", self.index, "@", self.generation)
