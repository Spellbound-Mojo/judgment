"""The payload a syntax selection records per row; kernel-free."""


trait _SyntaxPayload(Copyable, Deinitable):
    """A selection payload that receives its row's child indices."""

    def set_children(mut self, children: List[Int]):
        """Record the row's child indices."""
        ...
