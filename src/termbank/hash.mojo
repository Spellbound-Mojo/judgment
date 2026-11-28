"""The hash functions of the structural hash and the hash indices.

Their constants, with the structural order of T1.6, are a versioned format:
canonical forms, and so stored proofs and bundles, depend on them.
"""
from std.sys import get_defined_string

comptime TERMBANK_FORMAT: UInt32 = 2
"""The format version of the hash constants and the structural order."""


def fnv1a64(data: Span[UInt8, _]) -> UInt64:
    """Hash bytes with 64-bit FNV-1a.

    Args:
        data: The bytes to hash.

    Returns:
        The FNV-1a hash, computed modulo 2⁶⁴.
    """
    var h: UInt64 = 0xCBF29CE484222325
    for i in range(len(data)):
        h = (h ^ UInt64(data[i])) * 0x100000001B3
    return h


def mix64(z: UInt64) -> UInt64:
    """Scramble 64 bits with SplitMix64's finalizer.

    In the `weak_hash` test build it returns 0, so that every structural hash
    and every hash-index probe collides.

    Args:
        z: The value to scramble.

    Returns:
        The scrambled value, computed modulo 2⁶⁴.
    """
    comptime if get_defined_string["TEST_VARIANT", ""]() == "weak_hash":
        return 0
    else:
        var x = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
        x = (x ^ (x >> 27)) * 0x94D049BB133111EB
        return x ^ (x >> 31)


def combine(h: UInt64, x: UInt64) -> UInt64:
    """Fold a value into a running hash.

    Args:
        h: The running hash.
        x: The value to fold in.

    Returns:
        `mix64(h ^ (x + 0x9e3779b97f4a7c15 + (h << 6) + (h >> 2)))`, modulo 2⁶⁴.
    """
    return mix64(h ^ (x + 0x9E3779B97F4A7C15 + (h << 6) + (h >> 2)))
