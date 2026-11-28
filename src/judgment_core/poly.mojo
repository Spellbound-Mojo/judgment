"""The formal-polynomial literal kind: values, encoding, and arithmetic (K2.1; Definitions P-1 and P-2, Requirement P-R1).

A value of ℚ[Xᵢ: i ∈ ℤ] is held as its canonical sparse form: terms in
strictly increasing monomial order, each a monomial and a nonzero rational
coefficient; a monomial is a list of (index, exponent) pairs, indices
strictly increasing, exponents at least 1. Monomials compare pair by pair,
a proper prefix first; pairs by index, as signed integers, then by
exponent. The empty monomial, of a constant term, comes first.

The arithmetic is schoolbook (P-R1): addition merges and multiplication
computes every coefficient product. Large affine products emit their canonical
quadratic terms directly; other small/disjoint products sort a full
product buffer, and sufficiently large overlapping products merge bounded
ordered rows. A power squares from the low bit. The fast algorithms live in the
untrusted `polynomials` package, whose results the kernel checks with
these. Sizes are bounded as for every kind: a product that
would form more than `MAX_POLY_PRODUCTS` term products, and an exponent
past 2³² − 1, which the encoding cannot hold, raise `CAPACITY`; the caller
checks every result against `MAX_LITERAL_BYTES`.
"""
from std.collections import Set

from apn_mojo import Rational

from .codec import apn_error, append_le, encoding_error, rational_from_bytes, rational_into, rational_length, read_le, write_le
from .errors import ErrorKind, KernelError
from .limits import Call
from .literal_numeric import bounded_int, literal_words
from .literal_values import PolyTerm, PolyValue, compare_monomials, poly_is_one

comptime MAX_POLY_PRODUCTS = 1 << 20
"""The most term products one multiplication forms; past it the product raises `CAPACITY` before computing."""
comptime _MIN_TERM_BYTES = 13
"""The fewest bytes a term's encoding takes: its pair count, its coefficient's length, and the shortest coefficient."""


# -------------------------------------------------------------------- codec


def _get[width: Int](data: Span[UInt8, _], at: Int) raises KernelError -> UInt64:
    """Read a little-endian unsigned integer.

    Parameters:
        width: Four or eight bytes.

    Args:
        data: The bytes.
        at: Where it starts.

    Returns:
        The value.

    Raises:
        KernelError: `ENCODING` when the data ends first.
    """
    if at + width > len(data): raise encoding_error("a polynomial encoding that ends too early")
    return read_le[width](data, at)


def poly_length(v: PolyValue) -> Int:
    """Measure a polynomial's encoding (`poly_into`).

    Args:
        v: A canonical polynomial.

    Returns:
        The length in bytes.
    """
    var n = 4
    for t in v.terms:
        n += _term_length(t)
    return n


def _term_length(t: PolyTerm) -> Int:
    return 8 + 12 * len(t.monomial) + rational_length(t.coefficient)


def poly_into(v: PolyValue, mut out: List[UInt8]) raises KernelError:
    """Append a canonical polynomial's encoding (K2.1): its term count, then per term its pair count, its pairs, and its coefficient's length and rational encoding.

    Args:
        v: The polynomial.
        out: The list to append to.

    Raises:
        KernelError: `INTERNAL` when apn_mojo fails.
    """
    append_le[4](out, UInt64(len(v.terms)))
    for t in v.terms:
        append_le[4](out, UInt64(len(t.monomial)))
        for p in t.monomial:
            append_le[8](out, UInt64(p[0]))
            append_le[4](out, UInt64(p[1]))
        var at = len(out)
        append_le[4](out, 0)
        rational_into(t.coefficient, out)
        var length = UInt64(len(out) - at - 4)
        write_le[4](out, at, length)


def poly_from_bytes(data: Span[UInt8, _]) raises KernelError -> PolyValue:
    """Decode a polynomial encoding, checking that it is canonical and neither 0 nor 1, which are the bound `ZERO` and `ONE`.

    Args:
        data: The encoding.

    Returns:
        The polynomial.

    Raises:
        KernelError: `ENCODING` for an encoding that ends early or has bytes left, no term, a term count or pair count the data cannot hold, a zero exponent or coefficient, indices or terms out of order, a non-canonical coefficient, or the value 1.
    """
    var count = Int(_get[4](data, 0))
    if count == 0: raise encoding_error("a polynomial encoding without terms: 0 is the bound ZERO")
    if count * _MIN_TERM_BYTES > len(data) - 4: raise encoding_error("a polynomial's term count exceeds its encoding")
    var at = 4
    var out = PolyValue()
    for _ in range(count):
        var pairs = Int(_get[4](data, at))
        at += 4
        if pairs * 12 > len(data) - at: raise encoding_error("a monomial's pair count exceeds the encoding")
        var monomial = List[Tuple[Int64, UInt32]](capacity=pairs)
        for i in range(pairs):
            var index = Int64(_get[8](data, at))
            var exponent = UInt32(_get[4](data, at + 8))
            at += 12
            if exponent == 0: raise encoding_error("a monomial with an exponent of 0")
            if i > 0 and index <= monomial[i - 1][0]: raise encoding_error("a monomial whose indices do not increase")
            monomial.append((index, exponent))
        var length = Int(_get[4](data, at))
        at += 4
        if length > len(data) - at: raise encoding_error("a coefficient's length exceeds the encoding")
        var coefficient = rational_from_bytes(data[at : at + length])
        at += length
        if not coefficient: raise encoding_error("a polynomial term with a zero coefficient")
        if len(out.terms) > 0 and compare_monomials(out.terms[len(out.terms) - 1].monomial, monomial) >= 0: raise encoding_error("polynomial terms out of order")
        out.terms.append(PolyTerm(monomial^, coefficient^))
    if at != len(data): raise encoding_error("bytes after a polynomial's encoding")
    if poly_is_one(out): raise encoding_error("a polynomial encoding of 1: 1 is the bound ONE")
    return out^


# --------------------------------------------------------------- arithmetic


def _add_coefficients(a: Rational, b: Rational, mut call: Call) raises KernelError -> Rational:
    """Add two coefficients, charged quadratically in their size, as a rational sum normalizes.

    Args:
        a: A coefficient.
        b: Another.
        call: Charged.

    Returns:
        `a + b`.

    Raises:
        KernelError: `LIMIT`; `INTERNAL` when apn_mojo fails.
    """
    var w = literal_words(rational_length(a)) + literal_words(rational_length(b))
    call.charge(w * w)
    try:
        return a + b
    except e:
        raise apn_error(e)


def poly_add(a: PolyValue, b: PolyValue, a_len: Int, b_len: Int, mut call: Call) raises KernelError -> PolyValue:
    """Add two polynomials by merging their terms (P-R1); the caller checks the result against the ceiling.

    Args:
        a: A canonical polynomial.
        b: Another.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        call: Charged linearly in the encodings, and quadratically for each sum of two coefficients.

    Returns:
        `a + b`, canonical.

    Raises:
        KernelError: `LIMIT`; `INTERNAL` when apn_mojo fails.
    """
    var unused = PolyValue()
    var out = PolyValue()
    _ = _poly_add_into[False](a, unused, b, a_len, b_len, out, call)
    return out^


def _add_source[consume: Bool](borrowed: PolyValue, owned: PolyValue) -> ref [borrowed, owned] PolyValue:
    # Exactly one source is live: the public borrowed addition or a fold's
    # private accumulator. The other argument is an empty, allocation-free value.
    comptime if consume:
        return owned
    else:
        return borrowed


def _add_term[consume: Bool](borrowed: PolyValue, mut owned: PolyValue, at: Int) -> PolyTerm:
    comptime if consume:
        var term = PolyTerm(List[Tuple[Int64, UInt32]](), Rational(0))
        swap(term, owned.terms[at])
        return term^
    else:
        return borrowed.terms[at].copy()


def _append_sum[measure: Bool](mut out: PolyValue, var term: PolyTerm, mut length: Int):
    comptime if measure:
        length += _term_length(term)
    out.terms.append(term^)


def _poly_add_into[consume: Bool, measure: Bool = False](borrowed: PolyValue, mut owned: PolyValue, b: PolyValue,
                                 a_len: Int, b_len: Int, mut out: PolyValue, mut call: Call) raises KernelError -> Int:
    # P-R1: one forward merge for borrowed addition and an owned fold. Equal
    # coefficients are added in original order, preserving LIMIT behavior.
    # A fold alternates its two term buffers; cached/right operands are read-only.
    call.charge(literal_words(a_len) + literal_words(b_len))
    out.terms.clear()
    var length = 4
    var size = len(_add_source[consume](borrowed, owned).terms)
    var i = 0
    var j = 0
    while i < size and j < len(b.terms):
        var c = compare_monomials(_add_source[consume](borrowed, owned).terms[i].monomial, b.terms[j].monomial)
        if c < 0:
            _append_sum[measure](out, _add_term[consume](borrowed, owned, i), length)
            i += 1
        elif c > 0:
            _append_sum[measure](out, b.terms[j].copy(), length)
            j += 1
        else:
            var sum = _add_coefficients(_add_source[consume](borrowed, owned).terms[i].coefficient, b.terms[j].coefficient, call)
            if sum:
                var term = PolyTerm(List[Tuple[Int64, UInt32]](), sum^)
                comptime if consume:
                    swap(term.monomial, owned.terms[i].monomial)
                else:
                    term.monomial = borrowed.terms[i].monomial.copy()
                _append_sum[measure](out, term^, length)
            i += 1
            j += 1
    while i < size:
        _append_sum[measure](out, _add_term[consume](borrowed, owned, i), length)
        i += 1
    while j < len(b.terms):
        _append_sum[measure](out, b.terms[j].copy(), length)
        j += 1
    return length


def poly_neg(a: PolyValue, a_len: Int, mut call: Call) raises KernelError -> PolyValue:
    """Negate a polynomial; the result is no longer than the operand.

    Args:
        a: A canonical polynomial.
        a_len: Its encoded length.
        call: Charged linearly.

    Returns:
        `-a`.

    Raises:
        KernelError: `LIMIT`.
    """
    call.charge(literal_words(a_len))
    var out = PolyValue()
    for t in a.terms:
        out.terms.append(PolyTerm(t.monomial.copy(), -t.coefficient))
    return out^


def _mul_monomials(a: List[Tuple[Int64, UInt32]], b: List[Tuple[Int64, UInt32]]) raises KernelError -> List[Tuple[Int64, UInt32]]:
    """Multiply two monomials: merge their pairs, adding the exponents of a common index.

    Args:
        a: A monomial.
        b: Another.

    Returns:
        Their product.

    Raises:
        KernelError: `CAPACITY` for an exponent past 2³² − 1, which the encoding cannot hold.
    """
    var out = List[Tuple[Int64, UInt32]](capacity=len(a) + len(b))
    _mul_monomials_into(a, b, out)
    return out^


def _mul_monomials_into(a: List[Tuple[Int64, UInt32]], b: List[Tuple[Int64, UInt32]], mut out: List[Tuple[Int64, UInt32]]) raises KernelError:
    out.clear()
    var i = 0
    var j = 0
    while i < len(a) and j < len(b):
        if a[i][0] < b[j][0]:
            out.append(a[i])
            i += 1
        elif a[i][0] > b[j][0]:
            out.append(b[j])
            j += 1
        else:
            var e = UInt64(a[i][1]) + UInt64(b[j][1])
            if e > UInt64(UInt32.MAX): raise KernelError(ErrorKind.CAPACITY, "a polynomial exponent past 2^32 - 1")
            out.append((a[i][0], UInt32(e)))
            i += 1
            j += 1
    while i < len(a):
        out.append(a[i])
        i += 1
    while j < len(b):
        out.append(b[j])
        j += 1



def _sorted_order[lex: Bool = False](terms: List[PolyTerm]) -> List[Int]:
    """Order terms by stable merges of natural runs under the actual monomial comparator.

    Args:
        terms: The terms.

    Returns:
        Their positions, in increasing monomial order.
    """
    var n = len(terms)
    var order = List[Int](capacity=n)
    for i in range(n):
        order.append(i)
    # Discover actual runs under the selected order. Kernel order is not
    # multiplicative; only the internal LEX specialization is general-purpose.
    var starts = List[Int]()
    if n > 0:
        starts.append(0)
    for i in range(1, n):
        if _monomial_order[lex](terms[i].monomial, terms[i - 1].monomial) < 0:
            starts.append(i)
    if len(starts) <= 1:
        return order^
    var other = List[Int](length=n, fill=0)
    while len(starts) > 1:
        var run = 0
        var written = 0
        while run < len(starts):
            var lo = starts[run]
            var mid = starts[run + 1] if run + 1 < len(starts) else n
            var hi = starts[run + 2] if run + 2 < len(starts) else n
            starts[written] = lo
            written += 1
            run += 2
            # Boundaries already in order need copying but no element merge.
            if mid == hi or _monomial_order[lex](terms[order[mid - 1]].monomial, terms[order[mid]].monomial) <= 0:
                for at in range(lo, hi):
                    other[at] = order[at]
                continue
            var i = lo
            var j = mid
            var at = lo
            while i < mid and j < hi:
                if _monomial_order[lex](terms[order[j]].monomial, terms[order[i]].monomial) < 0:
                    other[at] = order[j]
                    j += 1
                else:
                    other[at] = order[i]
                    i += 1
                at += 1
            while i < mid:
                other[at] = order[i]
                i += 1
                at += 1
            while j < hi:
                other[at] = order[j]
                j += 1
                at += 1
        starts.shrink(written)
        swap(order, other)
    return order^


def _permute_terms(mut terms: List[PolyTerm], mut permutation: List[Int]):
    """Apply a gather permutation with one moved term; consume its indices."""
    for start in range(len(permutation)):
        if permutation[start] < 0 or permutation[start] == start:
            continue
        var term = PolyTerm(List[Tuple[Int64, UInt32]](), Rational(0))
        swap(term, terms[start])
        var at = start
        while permutation[at] != start:
            var source = permutation[at]
            var moved = PolyTerm(List[Tuple[Int64, UInt32]](), Rational(0))
            swap(moved, terms[source])
            swap(terms[at], moved)
            permutation[at] = -1
            at = source
        swap(terms[at], term)
        permutation[at] = -1


def _gather_terms(mut terms: List[PolyTerm], mut order: List[Int]):
    """Gather distinct surviving sources into a prefix, moving paths before cycles."""
    var n = len(terms)
    var kept = len(order)
    if kept < n:
        # Each source occurs once. Adding n marks destinations whose old
        # value is still needed; modulo n retains their own source index.
        for i in range(kept):
            var source = order[i] % n
            if source < kept:
                order[source] += n
        for start in range(kept):
            if order[start] < 0 or order[start] >= n:
                continue
            # The old root is unused. Each move vacates the next destination
            # while placing a referenced term at its final destination.
            var at = start
            while at < kept:
                var source = order[at] % n
                var moved = PolyTerm(List[Tuple[Int64, UInt32]](), Rational(0))
                swap(moved, terms[source])
                terms[at] = moved^
                order[at] = -1
                at = source
        for i in range(kept):
            if order[i] >= 0:
                order[i] %= n
    # The remaining components are cycles within the surviving prefix.
    _permute_terms(terms, order)


def poly_mul(a: PolyValue, b: PolyValue, a_len: Int, b_len: Int, mut call: Call) raises KernelError -> PolyValue:
    """Multiply every term pair, combining equal monomials in canonical output (P-R1); the caller checks the result against the ceiling.

    Args:
        a: A canonical polynomial.
        b: Another.
        a_len: `a`'s encoded length.
        b_len: `b`'s encoded length.
        call: Charged before computing: the product of the operands' sizes in words, for the coefficient products and the monomials, and ordering work (three comparison allowances for streaming, one for materialized sorting); then quadratically for each sum of two coefficients.

    Returns:
        `a · b`, canonical.

    Raises:
        KernelError: `CAPACITY` for more than `MAX_POLY_PRODUCTS` term products, or an exponent past 2³² − 1; `LIMIT`; `INTERNAL` when apn_mojo fails.
    """
    var pairs = len(a.terms) * len(b.terms)
    if pairs > MAX_POLY_PRODUCTS: raise KernelError(ErrorKind.CAPACITY, String("a polynomial product of ", pairs, " term products exceeds the limit of ", MAX_POLY_PRODUCTS))
    var log = 1
    while (1 << log) <= pairs:
        log += 1
    call.charge(literal_words(a_len) * literal_words(b_len) + pairs * (log + 1))
    if pairs >= 256:
        if _linear_form(a) and _linear_form(b):
            return _linear_product(a, b, call)
        var direct = _single_variable(a, b) or (_fixed_support(a) and _fixed_support(b))
        var lex = not direct
        var mixed = pairs >= 16384
        if (direct or mixed) and _overlapping(a, b):
            # Prepay the heap, input index sort and final permutation. The
            # arithmetic stays schoolbook; only live product storage changes.
            call.charge(2 * pairs * (log + 1))
            if lex:
                if len(a.terms) <= len(b.terms):
                    return _stream_product[True, False](a, b, call)
                return _stream_product[True, True](b, a, call)
            if len(a.terms) <= len(b.terms):
                return _stream_product[False, False](a, b, call)
            return _stream_product[False, True](b, a, call)
    var products = List[PolyTerm](capacity=pairs)
    for ai in range(len(a.terms)):
        ref x = a.terms[ai]
        for bi in range(len(b.terms)):
            ref y = b.terms[bi]
            var c: Rational
            try:
                c = x.coefficient * y.coefficient
            except e:
                raise apn_error(e)
            products.append(PolyTerm(_mul_monomials(x.monomial, y.monomial), c^))
    var order = _sorted_order(products)
    # Combine through stable indices before moving any terms. The surviving
    # indices fit in the already-read prefix; coefficient order and charges
    # include partial zero sums.
    var written = 0
    var i = 0
    while i < len(order):
        var source = order[i]
        var sum = Rational(0)
        swap(sum, products[source].coefficient)
        var j = i + 1
        while j < len(order) and compare_monomials(products[order[j]].monomial, products[source].monomial) == 0:
            sum = _add_coefficients(sum, products[order[j]].coefficient, call)
            j += 1
        if sum:
            swap(products[source].coefficient, sum)
            order[written] = source
            written += 1
        i = j
    order.shrink(written)
    _gather_terms(products, order)
    products.shrink(written)
    # Heavy cancellation must not leave the entire pair table retained.
    # Consuming extend moves elements; no coefficient or monomial is copied.
    if products.capacity() > max(64, 2 * written):
        var fitted = List[PolyTerm](capacity=written)
        fitted.extend(products^)
        return PolyValue(fitted^)
    return PolyValue(products^)


def poly_pow(a: PolyValue, n: Int, a_len: Int, max_bytes: Int, mut call: Call) raises KernelError -> Optional[PolyValue]:
    """Raise a polynomial to a natural power by squaring from the low bit; declines where a size would pass a limit (L5).

    It declines before computing when `n` times the base's length exceeds
    `max_bytes`, as the other kinds do, and while computing when a product
    would raise `CAPACITY` or exceed `max_bytes`: a power's size has no
    cheaper bound. `p⁰ = 1` for every `p` (law Q7).

    Args:
        a: A canonical polynomial.
        n: A natural number, at most `POWER_LIMIT`.
        a_len: `a`'s encoded length.
        max_bytes: The ceiling on a literal's encoding.
        call: Charged by the products.

    Returns:
        `aⁿ`, or None where the operation declines.

    Raises:
        KernelError: `LIMIT`; `INTERNAL`.
    """
    if n != 0 and n * a_len > max_bytes:
        return None
    var result = PolyValue.constant(Rational(1))
    if n == 0:
        return Optional(result^)
    var base = PolyValue()
    var first = True
    # Keep raw polynomial lengths here, including zero and one: power's
    # original multiplication budgets use these rather than unit lengths.
    var result_len = poly_length(result)
    var base_len = poly_length(a)
    var e = n
    try:
        while e > 0:
            ref current = a if first else base
            if e & 1 == 1:
                result = poly_mul(result, current, result_len, base_len, call)
                result_len = poly_length(result)
                if result_len > max_bytes:
                    return None
            e >>= 1
            if e > 0:
                base = poly_mul(current, current, base_len, base_len, call)
                base_len = poly_length(base)
                first = False
                if base_len > max_bytes:
                    return None
    except err:
        if err.kind == ErrorKind.CAPACITY:
            return None
        raise err^
    return Optional(result^)


def poly_indet(i: Rational) raises KernelError -> Optional[PolyValue]:
    """Make the indeterminate `X_i` for an integer `i` with `|i| < 2⁶³`; declines otherwise (`INDET`).

    Args:
        i: A value of the base kind.

    Returns:
        `X_i`, or None.

    Raises:
        KernelError: `INTERNAL` when apn_mojo fails.
    """
    if i.denominator() != 1:
        return None
    var index = bounded_int(i.numerator(), 9223372036854775807)
    if not index:
        return None
    return Optional(PolyValue.indeterminate(Int64(index.value())))


def poly_coeff(c: Rational) -> PolyValue:
    """Make the constant polynomial `c` (`COEFF`).

    Args:
        c: A value of the base kind.

    Returns:
        `c`: 0 has no term.
    """
    return PolyValue.constant(c)


@always_inline
def _monomial_order[lex: Bool](a: List[Tuple[Int64, UInt32]], b: List[Tuple[Int64, UInt32]]) -> Int:
    comptime if not lex:
        return compare_monomials(a, b)
    else:
        # LEX over increasing signed IDs: missing exponents are zero. Unlike
        # the public storage order, this comparison is translation invariant.
        for i in range(min(len(a), len(b))):
            if a[i][0] != b[i][0]:
                return 1 if a[i][0] < b[i][0] else -1
            if a[i][1] != b[i][1]:
                return -1 if a[i][1] < b[i][1] else 1
        return Int(len(a) > len(b)) - Int(len(a) < len(b))


def _fixed_support(p: PolyValue) -> Bool:
    ref first = p.terms[0].monomial
    for t in p.terms:
        if len(t.monomial) != len(first):
            return False
        for i in range(len(first)):
            if first[i][0] != t.monomial[i][0]:
                return False
    return True


def _single_variable(a: PolyValue, b: PolyValue) -> Bool:
    var seen = False
    var variable: Int64 = 0
    for t in a.terms:
        if len(t.monomial) > 1:
            return False
        if len(t.monomial):
            if seen and variable != t.monomial[0][0]:
                return False
            seen = True
            variable = t.monomial[0][0]
    for t in b.terms:
        if len(t.monomial) > 1:
            return False
        if len(t.monomial) and seen and variable != t.monomial[0][0]:
            return False
    return True


def _overlapping(a: PolyValue, b: PolyValue) -> Bool:
    var variables = Set[Int64]()
    for t in a.terms:
        for p in t.monomial:
            variables.add(p[0])
    for t in b.terms:
        for p in t.monomial:
            if p[0] in variables:
                return True
    return False


def _linear_form(p: PolyValue) -> Bool:
    for t in p.terms:
        if len(t.monomial) > 1:
            return False
        if len(t.monomial) and t.monomial[0][1] != 1:
            return False
    return True


def _append_linear_product(a: PolyValue, b: PolyValue, ai: Int, bi: Int, aj: Int, bj: Int,
                           x: Int64, y: Int64, degree: Int, mut out: PolyValue, mut call: Call) raises KernelError:
    # Each output has at most two source pairs. Missing factors have index -1;
    # real pairs arrive in left-major order, as in materialized schoolbook.
    var first = ai >= 0 and bi >= 0
    var second = aj >= 0 and bj >= 0
    if not first and not second:
        return
    var coefficient: Rational
    try:
        coefficient = a.terms[ai].coefficient * b.terms[bi].coefficient if first else a.terms[aj].coefficient * b.terms[bj].coefficient
    except e:
        raise apn_error(e)
    if first and second:
        var other: Rational
        try:
            other = a.terms[aj].coefficient * b.terms[bj].coefficient
        except e:
            raise apn_error(e)
        coefficient = _add_coefficients(coefficient, other, call)
    if coefficient:
        # Allocate only a surviving monomial, never a product to be sorted or
        # discarded. Every exponent is one or two, so overflow is impossible.
        var monomial = List[Tuple[Int64, UInt32]](capacity=degree)
        if degree:
            monomial.append((x, UInt32(2) if degree == 2 and x == y else UInt32(1)))
            if degree == 2 and x != y:
                monomial.append((y, UInt32(1)))
        out.terms.append(PolyTerm(monomial^, coefficient^))


def _linear_product(a: PolyValue, b: PolyValue, mut call: Call) raises KernelError -> PolyValue:
    # P-R1: distribute all affine coefficient pairs. For each increasing x,
    # kernel order is x, then x*y (y>x), then x^2: a proper prefix comes first,
    # and exponent one precedes exponent two. Constants precede every x.
    # The existing product/ordering precharge covers these O(pairs) walks.
    var ac = 0 if len(a.terms[0].monomial) == 0 else -1
    var bc = 0 if len(b.terms[0].monomial) == 0 else -1
    var i = Int(ac == 0)
    var j = Int(bc == 0)
    var out = PolyValue()
    _append_linear_product(a, b, ac, bc, -1, -1, 0, 0, 0, out, call)
    while i < len(a.terms) or j < len(b.terms):
        var from_a = i < len(a.terms) and (j == len(b.terms) or a.terms[i].monomial[0][0] <= b.terms[j].monomial[0][0])
        var from_b = j < len(b.terms) and (i == len(a.terms) or b.terms[j].monomial[0][0] <= a.terms[i].monomial[0][0])
        var x = a.terms[i].monomial[0][0] if from_a else b.terms[j].monomial[0][0]
        var ai = i if from_a else -1
        var bi = j if from_b else -1
        i += Int(from_a)
        j += Int(from_b)
        _append_linear_product(a, b, ac, bi, ai, bc, x, x, 1, out, call)
        # Only visit tails that have a factor at x in the other operand. This
        # stays proportional to actual pairs even for disjoint/skewed supports.
        var u = i if from_b else len(a.terms)
        var v = j if from_a else len(b.terms)
        while u < len(a.terms) or v < len(b.terms):
            var take_a = u < len(a.terms) and (v == len(b.terms) or a.terms[u].monomial[0][0] <= b.terms[v].monomial[0][0])
            var take_b = v < len(b.terms) and (u == len(a.terms) or b.terms[v].monomial[0][0] <= a.terms[u].monomial[0][0])
            var y = a.terms[u].monomial[0][0] if take_a else b.terms[v].monomial[0][0]
            _append_linear_product(a, b, ai, v if take_b else -1, u if take_a else -1, bi, x, y, 2, out, call)
            u += Int(take_a)
            v += Int(take_b)
        _append_linear_product(a, b, ai, bi, -1, -1, x, x, 2, out, call)
    return out^


@fieldwise_init
struct _ProductCursor(Movable):
    var column: Int
    var term: PolyTerm


@always_inline
def _column[lex: Bool](order: List[Int], at: Int) -> Int:
    comptime if lex:
        return order[at]
    else:
        return at


@always_inline
def _product_before[lex: Bool, transposed: Bool](cursors: List[_ProductCursor], order: List[Int], a: Int, b: Int) -> Bool:
    var comparison = _monomial_order[lex](cursors[a].term.monomial, cursors[b].term.monomial)
    if comparison:
        return comparison < 0
    # Preserve the original left-major order within each coefficient sum.
    comptime if transposed:
        var left = _column[lex](order, cursors[a].column)
        var right = _column[lex](order, cursors[b].column)
        if left != right:
            return left < right
    return a < b


def _sift_product[lex: Bool, transposed: Bool](mut heap: List[Int], cursors: List[_ProductCursor], order: List[Int], at: Int):
    var i = at
    while 2 * i + 1 < len(heap):
        var child = 2 * i + 1
        if child + 1 < len(heap) and _product_before[lex, transposed](cursors, order, heap[child + 1], heap[child]):
            child += 1
        if not _product_before[lex, transposed](cursors, order, heap[child], heap[i]):
            break
        var saved = heap[i]
        heap[i] = heap[child]
        heap[child] = saved
        i = child


def _fill_product(mut cursor: _ProductCursor, row: PolyTerm, column: PolyTerm) raises KernelError:
    try:
        cursor.term.coefficient = row.coefficient * column.coefficient
    except e:
        raise apn_error(e)
    _mul_monomials_into(row.monomial, column.monomial, cursor.term.monomial)


def _stream_product[lex: Bool, transposed: Bool](rows: PolyValue, columns: PolyValue, mut call: Call) raises KernelError -> PolyValue:
    var order = List[Int]()
    comptime if lex:
        order = _sorted_order[True](columns.terms)
    var cursors = List[_ProductCursor](capacity=len(rows.terms))
    var heap = List[Int](capacity=len(rows.terms))
    for i in range(len(rows.terms)):
        var cursor = _ProductCursor(0, PolyTerm(List[Tuple[Int64, UInt32]](), Rational(0)))
        _fill_product(cursor, rows.terms[i], columns.terms[_column[lex](order, 0)])
        cursors.append(cursor^)
        heap.append(i)
    for i in range(len(heap) // 2 - 1, -1, -1):
        _sift_product[lex, transposed](heap, cursors, order, i)
    var out = PolyValue()
    var pending = PolyTerm(List[Tuple[Int64, UInt32]](), Rational(0))
    var have = False
    while len(heap):
        var row = heap[0]
        if have and compare_monomials(pending.monomial, cursors[row].term.monomial) == 0:
            pending.coefficient = _add_coefficients(pending.coefficient, cursors[row].term.coefficient, call)
        else:
            if have and pending.coefficient:
                out.terms.append(pending^)
                pending = PolyTerm(List[Tuple[Int64, UInt32]](), Rational(0))
            swap(pending.monomial, cursors[row].term.monomial)
            swap(pending.coefficient, cursors[row].term.coefficient)
            have = True
        cursors[row].column += 1
        if cursors[row].column == len(columns.terms):
            var last = heap.pop()
            if len(heap):
                heap[0] = last
        else:
            _fill_product(cursors[row], rows.terms[row], columns.terms[_column[lex](order, cursors[row].column)])
        if len(heap):
            _sift_product[lex, transposed](heap, cursors, order, 0)
    if have and pending.coefficient:
        out.terms.append(pending^)
    comptime if lex:
        var permutation = _sorted_order(out.terms)
        _permute_terms(out.terms, permutation)
    return out^
