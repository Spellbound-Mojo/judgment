"""The adaptive precision schedule shared by the numeric evaluators (Algorithm N-4); kernel-free."""


def _next_precision(bits: Int, maximum: Int) -> Int:
    """The next working precision: doubled, capped at `maximum`."""
    return maximum if bits > maximum // 2 else min(maximum, 2 * bits)
