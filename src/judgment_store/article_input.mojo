"""Bounded, rewindable inputs for the ordinary checked OpenTheory importer."""
from termbank import Budget
from .errors import StoreError


trait ArticleInput(Movable):
    """Supply owned, complete-line UTF-8 chunks under the importer's budget.

    The importer reads two passes and compares their complete byte identities.
    Input implementations own their resources, charge input-dependent work,
    and return at most four MiB per chunk. They confer no proof authority.
    """

    def reset(mut self, mut budget: Budget) raises StoreError:
        """Rewind to the first byte, charging input work to `budget`.

        Args:
            budget: Allowance for validating and repositioning the source.

        Raises:
            StoreError: Unusable input, IO failure, or exhausted work.
        """
        ...

    def next(mut self, mut budget: Budget) raises StoreError -> Optional[String]:
        """Return a nonempty newline-terminated chunk, or None at EOF.

        Args:
            budget: Allowance for input-dependent read and copy work.

        Returns:
            Owned complete-line UTF-8 bytes, or None at EOF.

        Raises:
            StoreError: Malformed input, IO failure, or exhausted resources.
        """
        ...

    def finish(mut self) raises StoreError:
        """Release input resources before semantic publication.

        Cleanup is idempotent and does not need remaining work allowance.
        A cleanup error on successful input makes the entire import fail.
        Resource-free inputs may use this default implementation.

        Raises:
            StoreError: An implementation could not release its resources.
        """
        pass


trait SeekableArticleInput(ArticleInput):
    """Own an article source that can resume at a complete-line cursor.

    Positioning confers neither content authentication nor proof authority.
    The caller must authenticate skipped input and reconstruct proof state.
    """

    def seek(mut self, offset: Int, mut budget: Budget) raises StoreError:
        """Position at zero, EOF, or an interior offset immediately after LF.

        Validate bounds and the pinned source before changing the cursor.
        Implementations retain ownership through any joined read-ahead cleanup.
        reset still rewinds to absolute zero. Closed/failed sources refuse;
        a failed seek closes the source, and finish remains idempotent.

        Args:
            offset: Global byte position at zero, EOF, or a complete-line cut.
            budget: Allowance for source and boundary validation.

        Raises:
            StoreError: Invalid position, unusable input, IO failure, or
                exhausted work.
        """
        ...
