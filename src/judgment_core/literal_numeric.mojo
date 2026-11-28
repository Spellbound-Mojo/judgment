"""Shared literal arithmetic cost units and bounded machine-integer conversion."""
from apn_mojo import Integer

from .codec import apn_error
from .errors import KernelError


def literal_words(length: Int) -> Int:
    """Compute the literal cost unit, including one word at exact byte multiples.

    Args:
        length: A nonnegative encoded byte length or size bound.

    Returns:
        `length // 8 + 1`, preserving the literal operations' budget model.
    """
    return length // 8 + 1


def bounded_int(value: Integer, magnitude_limit: Int) raises KernelError -> Optional[Int]:
    """Convert an integer only when its magnitude is within the caller's bound.

    Args:
        value: The exact integer to convert.
        magnitude_limit: An inclusive nonnegative bound, at most `Int.MAX`.

    Returns:
        The machine integer, or None outside the symmetric interval.

    Raises:
        KernelError: `INTERNAL` when apn_mojo fails after the bounds check.
    """
    if value > magnitude_limit or value < -magnitude_limit:
        return None
    try:
        return Int(value)
    except e:
        raise apn_error(e)
