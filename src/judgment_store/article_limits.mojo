"""Caller-selected resource bounds for checked OpenTheory imports."""


struct ArticleLimits(ImplicitlyCopyable):
    """Bound article allocations independently of the shared work budget."""
    var bytes: Int
    """Maximum complete input length in bytes; defaults to 16 MiB."""
    var token_bytes: Int
    """Maximum token length in bytes; defaults to 1 MiB."""
    var objects: Int
    """Maximum size of each object table, including variables and theorems; defaults to one million."""
    var stack: Int
    """Maximum number of live stack entries; defaults to 65,536."""
    var dictionary: Int
    """Maximum number of live dictionary entries; defaults to 65,536."""
    var term_nodes: Int
    """Maximum nodes in semantic term traversals; defaults to one million."""

    def __init__(out self, bytes: Int = 16777216, token_bytes: Int = 1048576,
                 objects: Int = 1000000, stack: Int = 65536,
                 dictionary: Int = 65536, term_nodes: Int = 1000000):
        """Configure bounds that the reader validates before processing input.

        Args:
            bytes: Nonnegative maximum input length.
            token_bytes: Nonnegative maximum token length.
            objects: Nonnegative maximum count per object table.
            stack: Nonnegative maximum live stack size.
            dictionary: Nonnegative maximum live dictionary size.
            term_nodes: Nonnegative maximum semantic term size.
        """
        self.bytes = bytes
        self.token_bytes = token_bytes
        self.objects = objects
        self.stack = stack
        self.dictionary = dictionary
        self.term_nodes = term_nodes
