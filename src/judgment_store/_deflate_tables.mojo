"""Internal RFC 1951 constants shared by the raw DEFLATE encoder and decoder.

The tables are those of RFC 1951 section 3.2.5 (length and distance codes) and
section 3.2.7 (the permuted order of code-length code lengths).
"""
from .errors import _charge as _charge_store

from std.collections import Array as InlineArray
from termbank import Budget
from .errors import StoreError, StoreErrorKind


comptime _MAX_BITS = 15
"""The longest literal/length or distance code (RFC 1951 section 3.2.7)."""
comptime _MAX_CODE_LENGTH_BITS = 7
"""The longest code-length code, a three-bit field (RFC 1951 section 3.2.7)."""
comptime _LITERALS = 286
"""Literal/length symbols that may carry data: 0..285."""
comptime _DISTANCES = 30
"""Distance symbols that may carry data: 0..29."""
comptime _END_OF_BLOCK = 256
"""The literal/length symbol that ends a block."""
comptime _WINDOW = 32768
"""The largest back-reference distance."""
comptime _MAX_MATCH = 258
"""The longest back-reference."""
comptime _MIN_MATCH = 3
"""The shortest back-reference."""
comptime _STORED_MAX = 65535
"""The most bytes in one stored block."""


def _length_base() -> InlineArray[Int, 29]:
    return [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]


def _length_extra() -> InlineArray[Int, 29]:
    return [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]


def _distance_base() -> InlineArray[Int, 30]:
    return [
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769,
        1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
    ]


def _distance_extra() -> InlineArray[Int, 30]:
    return [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]


def _code_length_order() -> InlineArray[Int, 19]:
    return [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def _fixed_literal_length(symbol: Int) -> Int:
    """The fixed-Huffman code length of a literal/length symbol 0..287 (RFC 1951 section 3.2.6)."""
    if symbol < 144:
        return 8
    if symbol < 256:
        return 9
    if symbol < 280:
        return 7
    return 8


def _reverse_bits(code: Int, length: Int) -> Int:
    """Reverse the low `length` bits: Huffman codes are packed most significant bit first."""
    var result = 0
    var value = code
    for _ in range(length):
        result = (result << 1) | (value & 1)
        value >>= 1
    return result


comptime _charge = _charge_store[True]
