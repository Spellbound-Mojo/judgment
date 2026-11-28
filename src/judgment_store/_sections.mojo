"""Compressed partition metadata sections (ST8.3): a minimal varint raw length, then raw DEFLATE.

Sections 1 to 4, 6, 7, and 9 of a partition are stored this way; sections 5
and 8 are not (section 8's streams are compressed already, ST8.3). The
writer compresses at level 6, so its bytes are a function of the content; a
reader accepts any DEFLATE stream that inflates to exactly the raw length.

Errors are `StoreError` `FORMAT` or `LIMIT` with offsets in the section's
payload: the raw-length field at 0, a stream fault at its byte in the
payload. Every byte is charged to the caller's budget before the work.
"""
from termbank import Budget
from .errors import StoreError, StoreErrorKind
from ._identity_types import _spend
from ._deflate import _deflate
from ._inflate import _inflate
from .codec import _Varint, _decode_varint, _put_varint, _varint_size

comptime _SECTION_LEVEL = 6
"""The DEFLATE level of every compressed section."""


def _compressed_section(tag: Int) -> Bool:
    """Whether partition section `tag` is stored compressed."""
    return tag != 5 and tag != 8


def _compress_section(data: Span[UInt8, _], limit: Int, mut budget: Budget) raises StoreError -> List[UInt8]:
    """Return the stored payload of a section whose content is `data`.

    Args:
        data: The section's content, as the ST8.1 table describes it.
        limit: The section limit; a longer content is refused, since a reader with that limit would refuse it.
        budget: Charged for the raw-length field and for compression.

    Returns:
        The minimal varint `len(data)`, then the level-6 raw DEFLATE of `data`.

    Raises:
        StoreError: `LIMIT` for content above `limit` or exhausted budget.
    """
    if len(data) > limit: raise StoreError(StoreErrorKind.LIMIT, "section content exceeds the section limit")
    var stream = _deflate(data, _SECTION_LEVEL, budget)
    var size = _varint_size(UInt64(len(data)))
    _spend(budget, size + len(stream), None)
    var out = List[UInt8](capacity=size + len(stream))
    _put_varint(out, UInt64(len(data)))
    out.extend(stream[:])
    return out^


def _inflate_section(payload: Span[UInt8, _], limit: Int, mut budget: Budget) raises StoreError -> List[UInt8]:
    """Return the content of a compressed section's stored payload.

    Args:
        payload: The section payload: a minimal varint `R`, then one raw DEFLATE stream to its end.
        limit: The section limit: an `R` above it is refused before inflating.
        budget: Charged for inflating (by `_inflate`) and for reading the content once.

    Returns:
        Exactly `R` inflated bytes.

    Raises:
        StoreError: `LIMIT` at 0 for an `R` above `limit`, or for exhausted
            budget; `FORMAT` at 0 for a malformed or non-minimal `R`, an `R`
            above 1032 times the stream's length, or a stream that inflates
            to fewer than `R` bytes, and at the stream's own
            offset for a malformed stream, a stream longer than `R`, or bytes
            after its end.
    """
    var v = _decode_varint[64](payload, 0, len(payload))
    if v.status == _Varint.TRUNCATED: raise StoreError(StoreErrorKind.FORMAT, "truncated varint: section raw length", 0)
    if v.status == _Varint.WIDE: raise StoreError(StoreErrorKind.FORMAT, "varint exceeds 64 bits: section raw length", 0)
    if v.status == _Varint.NON_MINIMAL: raise StoreError(StoreErrorKind.FORMAT, "non-minimal varint: section raw length", 0)
    var raw = v.value
    if raw > UInt64(limit): raise StoreError(StoreErrorKind.LIMIT, "section raw length exceeds the section limit", 0)
    var start = v.end
    # DEFLATE writes at least 2 bits per 258 bytes, so no stream inflates beyond 1032 bytes per byte:
    # the content stays linear in the stored bytes before any allocation.
    if raw > UInt64(1032) * UInt64(len(payload) - start): raise StoreError(StoreErrorKind.FORMAT, "section raw length exceeds what its stream can hold", 0)
    var out: List[UInt8]
    try:
        out = _inflate(payload[start:], Int(raw), budget)
    except error:
        var offset = error.offset
        if offset:
            offset = offset.value() + start
        var kind = error.kind
        # More output than the raw length is malformed input, not a resource limit.
        if kind == StoreErrorKind.LIMIT and error.message.startswith("deflate: output exceeds the limit"):
            kind = StoreErrorKind.FORMAT
            error.message = "the stream is longer than its raw length"
        raise StoreError(kind, String("compressed section: ", error.message), offset)
    if UInt64(len(out)) != raw: raise StoreError(StoreErrorKind.FORMAT, "compressed section is shorter than its raw length", 0)
    # Pays for reading every inflated byte once.
    _spend(budget, len(out), 0)
    return out^
