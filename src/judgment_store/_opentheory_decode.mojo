"""Lexical decoding of OpenTheory article commands for the article converter.

Decoded tokens are raw syntax. They contain byte offsets and integer literals,
never kernel handles or evidence. Stack effects are the producer's (`_producer`).
"""
from termbank import Budget
from fp.effects import ThreadTransferable
from .errors import StoreError, StoreErrorKind
from ._identity_types import _spend
from .codec import _Utf8, _utf8_sequence


def _space(byte: UInt8) -> Bool:
    return byte == 32 or (byte >= 9 and byte <= 13)


def _article_utf8(text: Span[UInt8, _], mut budget: Budget) raises StoreError:
    # One step per byte examined, in order: a sequence's lead byte, then each continuation byte up to a bad one.
    var i = 0
    while i < len(text):
        _spend(budget, 1)
        var u = _utf8_sequence(text, i)
        var continuations = u.length - 1 if u.status == _Utf8.OK else (u.length if u.status == _Utf8.CONTINUATION else 0)
        for _ in range(continuations):
            _spend(budget, 1)
        if u.status != _Utf8.OK: raise StoreError(StoreErrorKind.FORMAT, "invalid UTF-8 in article command")
        i += u.length


@fieldwise_init
struct _ArticleToken(ImplicitlyCopyable):
    var kind: UInt8
    var start: Int
    var end: Int
    var value: Int

    def label(self, text: Span[UInt8, _]) -> String:
        if self.kind == 81:
            return "name"
        if self.kind == 78:
            return "number"
        if self.kind == 67:
            return String(unsafe_from_utf8=text[self.start:self.end])
        return "token"


def _locate_article_token(text: Span[UInt8, _], start: Int, end: Int) -> _ArticleToken:
    # The input admission prepays trimming and line scanning.
    var a = start
    var b = end
    while a < b and _space(text[a]):
        a += 1
    if a == b or text[a] == 35:
        return _ArticleToken(0, start, end, 0)
    while b > a and _space(text[b - 1]):
        b -= 1
    return _ArticleToken(1, a, b, 0)



def _decode_article_integer(text: Span[UInt8, _], mut token: _ArticleToken,
        mut budget: Budget) raises StoreError:
    """Decode one canonical signed Int; decreasing bytes and Budget bound work."""
    var a = token.start
    var b = token.end
    var negative = text[a] == 45
    var i = a + Int(negative)
    if i == b or (text[i] == 48 and (negative or b - i != 1)):
        raise StoreError(StoreErrorKind.FORMAT, "noncanonical article integer")
    var value: UInt64 = 0
    var limit = UInt64(Int.MAX) + UInt64(negative)
    while i < b:
        _spend(budget, 1)
        if text[i] < 48 or text[i] > 57:
            raise StoreError(StoreErrorKind.FORMAT, "invalid article integer")
        var digit = UInt64(text[i] - 48)
        if value > (limit - digit) // 10:
            raise StoreError(StoreErrorKind.LIMIT, "article integer exceeds Int capacity")
        value = value * 10 + digit
        i += 1
    token.value = Int(UInt64(0) - value) if negative else Int(value)


def _decode_article_token(text: Span[UInt8, _], mut token: _ArticleToken,
                          token_bytes: Int, mut budget: Budget) raises StoreError:
    if token.kind == 0:
        return
    var a = token.start
    var b = token.end
    if b - a > token_bytes:
        raise StoreError(StoreErrorKind.LIMIT, "article token size limit")
    _article_utf8(text[a:b], budget)
    if text[a] == 34:
        token.kind = 81
        if b - a < 2 or text[b - 1] != 34:
            raise StoreError(StoreErrorKind.FORMAT, "unterminated article name")
        var i = a + 1
        while i < b - 1:
            _spend(budget, 1)
            if text[i] == 34:
                raise StoreError(StoreErrorKind.FORMAT, "multiple commands on a line")
            if text[i] == 92:
                i += 1
                if i == b - 1 or (text[i] != 46 and text[i] != 34 and text[i] != 92):
                    raise StoreError(StoreErrorKind.FORMAT, "invalid article name escape")
            i += 1
    elif text[a] == 45 or (text[a] >= 48 and text[a] <= 57):
        token.kind = 78
        _decode_article_integer(text, token, budget)
    else:
        _spend(budget, b - a)
        token.kind = 67


@fieldwise_init
struct _DecodedArticleLine(ImplicitlyCopyable):
    var start: Int
    var end: Int
    var token: _ArticleToken
    var work: UInt64


@fieldwise_init
struct _DecodedArticleChunk(Movable, ThreadTransferable):
    # One owned String and one owned scalar-only list. No borrowed view,
    # kernel, descriptor, interpreter cursor or mutable shared object.
    var text: String
    var lines: List[_DecodedArticleLine]


def _decode_article_chunk(var text: String, token_bytes: Int, max_lines: Int,
                          mut allowance: Budget) raises StoreError -> _DecodedArticleChunk:
    # The caller reserves the owned text plus max_lines fixed-size records.
    # Its concurrency allowance pays scanning/list work separately from the
    # per-line lexical charges replayed against the sequential caller budget.
    var size = text.byte_length()
    if size == 0 or size > 4194304 or token_bytes < 0 or max_lines < 0 or max_lines > 4194304:
        raise StoreError(StoreErrorKind.LIMIT, "decoded article chunk/line bound")
    if text.as_bytes()[size - 1] != 10:
        raise StoreError(StoreErrorKind.FORMAT, "article chunk lacks a complete final line")
    var capacity = min(max_lines, size)
    _spend(allowance, size * 2 + capacity)
    var lines = List[_DecodedArticleLine](capacity=capacity)
    var bytes = text.as_bytes()
    var start = 0
    for end in range(size):
        if bytes[end] != 10:
            continue
        _spend(allowance, 1)
        if len(lines) == max_lines:
            raise StoreError(StoreErrorKind.LIMIT, "decoded article line bound")
        var token = _locate_article_token(bytes, start, end)
        var before = allowance.remaining
        _decode_article_token(bytes, token, token_bytes, allowance)
        lines.append(_DecodedArticleLine(start, end, token, before - allowance.remaining))
        start = end + 1
    return _DecodedArticleChunk(text^, lines^)
