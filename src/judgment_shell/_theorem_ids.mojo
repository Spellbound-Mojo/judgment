"""Stable identifiers shared by the theorem store and discrimination index."""


@fieldwise_init
struct TheoremId(ImplicitlyCopyable):
    """Identify a theorem by its stable slot in its originating store."""
    var index: Int
    """The zero-based, store-local position."""
