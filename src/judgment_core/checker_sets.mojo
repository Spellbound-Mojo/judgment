"""The checker's lowest readers of theory vectors and dependency sets, a row's or a scratch one's.

Split from `checker_facts` so that `checker_answers`, which the canonical
engine reads for per-type membership, need not import it (no module cycle).
`checker_facts` re-exports them.
"""
from .checker_base import CheckFail, SCRATCH_BIT, is_scratch
from .checker_view import CheckView
from .checker_scratch import Scratch


def th_count[V: CheckView](v: V, s: Scratch, t: UInt64) raises CheckFail -> Int:
    """Read a theory's vector length.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: A theory reference: a `THEORY` row, or a scratch vector.

    Returns:
        The entry count.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(t):
        return s.set_count(Int(t & ~SCRATCH_BIT))
    return Int(v.theory_count(UInt32(t)))


def th_entry[V: CheckView](v: V, s: Scratch, t: UInt64, i: Int) raises CheckFail -> UInt64:
    """Read a theory's vector entry.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        t: A theory reference.
        i: A position.

    Returns:
        `segment << 32 | count`.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(t):
        return s.sealed[s.set_start(Int(t & ~SCRATCH_BIT)) + i]
    return v.theory_entry(UInt32(t), UInt32(i))


def dset_count[V: CheckView](v: V, s: Scratch, d: UInt64) raises CheckFail -> Int:
    """Read a dependency set's size.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        d: A set reference.

    Returns:
        The count.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(d):
        return s.set_count(Int(d & ~SCRATCH_BIT))
    return Int(v.dset_count(UInt32(d)))


def dset_item[V: CheckView](v: V, s: Scratch, d: UInt64, i: Int) raises CheckFail -> UInt64:
    """Read a dependency set's item.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        d: A set reference.
        i: A position.

    Returns:
        The item.

    Raises:
        CheckFail: `STORAGE`.
    """
    if is_scratch(d):
        return s.sealed[s.set_start(Int(d & ~SCRATCH_BIT)) + i]
    return v.dset_item(UInt32(d), UInt32(i))
