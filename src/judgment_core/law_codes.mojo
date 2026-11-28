"""Literal laws' numbers (Definitions C-5 and C-5P): `law_code` and `law_of`, apart from the laws' statements.

The numbering needs no kernel: a session that names a law by its number (the checker's literal rows, the DAG
session's literal kinds) imports it from here and nothing of the kernel's state.
"""
from .inspect import LiteralLaw


comptime LAW_COUNT = 32
"""How many literal laws there are: the sum of the family sizes."""


def law_code(law: LiteralLaw) -> Int:
    """Number a literal law: R1–R7 are 0–6, O1–O7 are 7–13, F1–F2 14–15, E1–E4 16–19, P1–P4 20–23, Q1–Q8 24–31.

    Args:
        law: The law.

    Returns:
        Its number, or -1 for a law that does not exist.
    """
    var sizes = _family_sizes()
    var f = Int(law.family)
    var n = Int(law.number)
    if f >= len(sizes) or n < 1 or n > sizes[f]:
        return -1
    var start = 0
    for i in range(f):
        start += sizes[i]
    return start + n - 1


def law_of(code: Int) -> LiteralLaw:
    """Give the law with a number (`law_code`).

    Args:
        code: A number below `LAW_COUNT`.

    Returns:
        The law.
    """
    var sizes = _family_sizes()
    var number = code
    var f = 0
    while f + 1 < len(sizes) and number >= sizes[f]:
        number -= sizes[f]
        f += 1
    return LiteralLaw(UInt8(f), UInt8(number + 1))


def _family_sizes() -> List[Int]:
    """Give how many laws each family has, in family order: R, O, F, E, P (Definition C-5), Q (Definition C-5P); they sum to `LAW_COUNT`.

    Returns:
        The sizes.
    """
    return [7, 7, 2, 4, 4, 8]
