"""Internal byte primitives shared by the Store's readers and writers.

The cores here only scan bytes and report a status; each caller turns a
status into its own `StoreError` kind, message, and offset, and charges its
own budget.
"""


@always_inline
def _varint_size(value: UInt64) -> Int:
    """The bytes of a minimal LEB128 varint."""
    var n = 1
    var v = value >> 7
    while v != 0:
        n += 1
        v >>= 7
    return n


@always_inline
def _put_varint(mut out: List[UInt8], value: UInt64):
    """Append a minimal LEB128 varint."""
    var v = value
    while v >= 0x80:
        out.append(UInt8(v & 0x7F) | 0x80)
        v >>= 7
    out.append(UInt8(v))


@fieldwise_init
struct _Varint(ImplicitlyCopyable):
    """The result of `_decode_varint`: a status, the value, and where decoding stopped."""

    comptime OK = 0
    """A minimal varint within the width."""
    comptime TRUNCATED = 1
    """The input ended before the last byte."""
    comptime WIDE = 2
    """The encoding holds more bits than the width allows."""
    comptime NON_MINIMAL = 3
    """A multi-byte encoding whose last byte is zero."""

    var status: Int
    """One of the statuses above."""
    var value: UInt64
    """The value read, for `OK`."""
    var end: Int
    """For `OK`, the position after the varint; for `TRUNCATED`, the position where input ran out."""


def _decode_varint[bits: Int](data: Span[UInt8, _], start: Int, end: Int) -> _Varint:
    """Decode a minimal unsigned LEB128 varint of at most `bits` bits from `data[start:end]`.

    Bytes are examined in order and nothing after the first refused byte is
    read: byte `k` of the encoding must be below $2^{bits - 7k}$ when
    `7k + 7 >= bits`, and a multi-byte encoding may not end in zero.
    """
    comptime assert bits >= 8 and bits <= 64, "varint width"
    comptime last = (bits - 1) // 7
    comptime bound = UInt64(1) << UInt64(bits - 7 * last)
    var value: UInt64 = 0
    var at = start
    for k in range(last + 1):
        if at >= end:
            return _Varint(_Varint.TRUNCATED, 0, at)
        var b = data[at]
        at += 1
        if k == last and UInt64(b) >= bound:
            return _Varint(_Varint.WIDE, 0, at)
        value |= UInt64(b & 0x7F) << UInt64(7 * k)
        if b < 0x80:
            if b == 0 and k > 0:
                return _Varint(_Varint.NON_MINIMAL, 0, at)
            return _Varint(_Varint.OK, value, at)
    return _Varint(_Varint.WIDE, 0, at)


@fieldwise_init
struct _Utf8(ImplicitlyCopyable):
    """The result of `_utf8_sequence`: a status and a length or offset."""

    comptime OK = 0
    """A well-formed sequence."""
    comptime LEAD = 1
    """A byte that cannot start a sequence."""
    comptime TRUNCATED = 2
    """The input ends inside the sequence."""
    comptime SCALAR = 3
    """An overlong form, a surrogate, or a value above U+10FFFF."""
    comptime CONTINUATION = 4
    """A byte that should continue the sequence and does not."""

    var status: Int
    """One of the statuses above."""
    var length: Int
    """For `OK`, the sequence's length; for `CONTINUATION`, the offset of the bad byte in it."""


def _utf8_sequence(bytes: Span[UInt8, _], i: Int) -> _Utf8:
    """Check the UTF-8 sequence that starts at `bytes[i]` (Unicode 15, table 3-7).

    The lead byte is checked first, then the length, the second byte's
    range, and the continuation bytes in order.
    """
    var byte = bytes[i]
    if byte < 0x80:
        return _Utf8(_Utf8.OK, 1)
    var extra: Int
    if byte >= 0xc2 and byte <= 0xdf:
        extra = 1
    elif byte >= 0xe0 and byte <= 0xef:
        extra = 2
    elif byte >= 0xf0 and byte <= 0xf4:
        extra = 3
    else:
        return _Utf8(_Utf8.LEAD, 0)
    if extra >= len(bytes) - i:
        return _Utf8(_Utf8.TRUNCATED, 0)
    var second = bytes[i + 1]
    if (byte == 0xe0 and second < 0xa0) or (byte == 0xed and second >= 0xa0) or (byte == 0xf0 and second < 0x90) or (byte == 0xf4 and second >= 0x90):
        return _Utf8(_Utf8.SCALAR, 0)
    for j in range(1, extra + 1):
        if bytes[i + j] < 0x80 or bytes[i + j] > 0xbf:
            return _Utf8(_Utf8.CONTINUATION, j)
    return _Utf8(_Utf8.OK, extra + 1)
