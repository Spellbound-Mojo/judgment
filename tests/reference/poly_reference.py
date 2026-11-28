"""Reference implementation of the kernel's FORMAL_POLYNOMIAL literal kind.

It is deliberately simple and independent of the kernel and of the
`polynomials` package: Python integers and fractions, and a polynomial as a
dict from monomials to nonzero Fractions, a monomial being a tuple of
(index, exponent) pairs with indices strictly increasing and exponents at
least 1. The kernel's polynomial operations, and the `polynomials`
package's conversion to and from the kernel's encoding, are tested against
it (docs/content/spec/extensions.md, K2.1).

Each operation returns the result, or None when the kernel must decline
(requirement L5); addition and multiplication never decline, and raise
`CapacityError` where the kernel raises `CAPACITY`: when the result's
encoding exceeds `MAX_LITERAL_BYTES`, when a product would compute more
than `MAX_POLY_PRODUCTS` term products, or when an exponent passes
2^32 - 1. `POW` declines where the kernel's product would raise. Run it
from the repository root:

    python3 tests/reference/poly_reference.py           # print the table, check the vector file
    python3 tests/reference/poly_reference.py --write   # regenerate the vector file

The vector file, tests/reference/poly_vectors.txt, drives the kernel's
differential tests (K2.5): polynomials drawn from a fixed seed by the
SplitMix64 of literal_reference.py. One record per line, fields separated
by one space:

    poly-vectors SEED
    enc POLY HEX                 the encoding of POLY
    bad HEX                      an encoding decoding must reject (ENCODING)
    op add A B RESULT            likewise mul and eq
    op neg A - RESULT
    op pow A N RESULT            N is a rational, the base kind's value
    op indet Q - RESULT          likewise coeff; Q is a rational
    fold OP N A1... AN RESULT   OP is add or mul

An operand A is `0`, `1`, or a hex encoding; RESULT is one of those,
`True`, `DECLINE`, or `CAPACITY`. POLY is written term by term, separated
by commas, each term its coefficient followed by `*INDEX^EXPONENT` for
each pair of its monomial: X_{-1}^2 - 1/2 is `-1/2,1*-1^2`.
"""
import struct
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from literal_reference import MAX_LITERAL_BYTES, POWER_LIMIT, CapacityError, SplitMix64, rational_bytes, rational_from_bytes  # noqa: E402

INDEX_LIMIT = 2 ** 63         # INDET evaluates on integers i with |i| < 2**63
MAX_POLY_PRODUCTS = 2 ** 20   # the most term products one multiplication computes
EXPONENT_LIMIT = 2 ** 32 - 1  # the largest exponent the encoding holds
VECTOR_FILE = Path(__file__).with_name('poly_vectors.txt')
SEED = 0x706F6C796E6F6D69  # 'polynomi'
MAX_LINE = 3000


def monomial_key(monomial):
    """Monomials compare pair by pair, a proper prefix first: Python's tuple order."""
    return monomial


def canonical(poly):
    """The canonical term list: monomials strictly increasing, no zero coefficient."""
    return [(m, c) for m, c in sorted(poly.items(), key=lambda item: monomial_key(item[0])) if c != 0]


def encode(poly) -> bytes:
    """The K2.1 encoding; the values 0 and 1 have none as atoms."""
    terms = canonical(poly)
    if not terms or terms == [((), Fraction(1))]:
        raise ValueError('0 and 1 are the bound ZERO and ONE, not literal atoms')
    out = bytearray(struct.pack('<I', len(terms)))
    for monomial, coefficient in terms:
        out += struct.pack('<I', len(monomial))
        for index, exponent in monomial:
            out += struct.pack('<qI', index, exponent)
        encoded = rational_bytes(Fraction(coefficient))
        out += struct.pack('<I', len(encoded)) + encoded
    return bytes(out)


def decode(data: bytes):
    """Decode a canonical encoding; raise ValueError on anything else (ENCODING)."""
    position = 0

    def take(fmt):
        nonlocal position
        size = struct.calcsize(fmt)
        if position + size > len(data):
            raise ValueError('truncated')
        values = struct.unpack_from(fmt, data, position)
        position += size
        return values

    (count,) = take('<I')
    if count == 0:
        raise ValueError('no terms')
    poly, previous = {}, None
    for _ in range(count):
        (pairs,) = take('<I')
        monomial, last = [], None
        for _ in range(pairs):
            index, exponent = take('<qI')
            if exponent == 0 or (last is not None and index <= last):
                raise ValueError('not a canonical monomial')
            monomial.append((index, exponent))
            last = index
        monomial = tuple(monomial)
        (length,) = take('<I')
        if position + length > len(data):
            raise ValueError('truncated coefficient')
        coefficient = rational_from_bytes(data[position:position + length])
        position += length
        if coefficient == 0 or (previous is not None and monomial <= previous):
            raise ValueError('not canonical')
        poly[monomial] = coefficient
        previous = monomial
    if position != len(data):
        raise ValueError('trailing bytes')
    if list(poly.items()) == [((), Fraction(1))]:
        raise ValueError('1 is the bound ONE')
    return poly


def _clean(poly):
    return {m: c for m, c in poly.items() if c != 0}


def _checked(poly):
    if _clean(poly) and _clean(poly) != {(): Fraction(1)} and len(encode(_clean(poly))) > MAX_LITERAL_BYTES:
        raise CapacityError()
    return _clean(poly)


def add(p, q):
    out = dict(p)
    for m, c in q.items():
        out[m] = out.get(m, Fraction(0)) + c
    return _checked(out)


def neg(p):
    return {m: -c for m, c in p.items()}


def _mul_monomials(a, b):
    exponents = dict(a)
    for index, exponent in b:
        exponents[index] = exponents.get(index, 0) + exponent
        if exponents[index] > EXPONENT_LIMIT:
            raise CapacityError()
    return tuple(sorted(exponents.items()))


def mul(p, q):
    if len(p) * len(q) > MAX_POLY_PRODUCTS:
        raise CapacityError()
    out = {}
    for ma, ca in p.items():
        for mb, cb in q.items():
            m = _mul_monomials(ma, mb)
            out[m] = out.get(m, Fraction(0)) + ca * cb
    return _checked(out)


def encoded_length(p) -> int:
    """The encoding's length; the values 0 and 1, which have none, count 1, as for the other kinds."""
    p = _clean(p)
    if not p or p == {(): Fraction(1)}:
        return 1
    return len(encode(p))


def power(p, n):
    """p**n for a natural number n <= POWER_LIMIT; None (decline) otherwise.

    It declines before computing when n times the base's encoded length
    exceeds the ceiling, as the other kinds do, and while computing, by
    squaring from the low bit, when a product would raise: a power's size
    has no cheaper bound.
    """
    n = Fraction(n)
    if n.denominator != 1 or n < 0 or n > POWER_LIMIT:
        return None
    n = int(n)
    if n != 0 and n * encoded_length(p) > MAX_LITERAL_BYTES:
        return None
    result, base, e = {(): Fraction(1)}, _clean(p), n
    try:
        while e:
            if e & 1:
                result = mul(result, base)
            e >>= 1
            if e:
                base = mul(base, base)
    except CapacityError:
        return None
    return result


def indet(i):
    """X_i for an integer i with |i| < 2**63; None (decline) otherwise."""
    i = Fraction(i)
    if i.denominator != 1 or abs(i) >= INDEX_LIMIT:
        return None
    return {((int(i), 1),): Fraction(1)}


def coeff(c):
    """The constant polynomial c, for every rational c; CAPACITY past the ceiling, as for every result."""
    c = Fraction(c)
    return _checked({(): c})


def eq(p, q):
    """True for the same literal; None (decline) otherwise: EQ never evaluates to False."""
    return True if _clean(p) == _clean(q) else None


def fold(op: str, values):
    """Combine the literal arguments of an ADD or MUL spine in the order given, from the unit."""
    result = {} if op == 'add' else {(): Fraction(1)}
    for v in values:
        result = add(result, v) if op == 'add' else mul(result, v)
    return result


def table():
    """The rows of the encoding table of K2.1."""
    return [
        ('2', coeff(2)),
        ('X_0', indet(0)),
        ('X_{-1}^2 - 1/2', add(mul(indet(-1), indet(-1)), coeff(Fraction(-1, 2)))),
    ]


def self_test():
    for _, poly in table():
        assert decode(encode(poly)) == poly
    x, y = indet(0), indet(1)
    left = power(add(x, y), 2)
    right = add(add(mul(x, x), mul(coeff(2), mul(x, y))), mul(y, y))
    assert left == right
    assert add(x, neg(x)) == {}
    assert eq(x, y) is None and eq(x, indet(0)) is True
    assert power(x, -1) is None and power(x, Fraction(1, 2)) is None and indet(Fraction(1, 2)) is None
    for bad in (b'', encode(x) + b'\x00', struct.pack('<I', 0)):
        try:
            decode(bad)
        except ValueError:
            continue
        raise AssertionError('accepted a bad encoding')


def _q_text(q) -> str:
    q = Fraction(q)
    return str(q.numerator) if q.denominator == 1 else f'{q.numerator}/{q.denominator}'


def text(poly) -> str:
    """The vector file's writing of a polynomial other than 0 and 1."""
    return ','.join(_q_text(c) + ''.join(f'*{i}^{e}' for i, e in m) for m, c in canonical(poly))


def operand(poly) -> str:
    poly = _clean(poly)
    if not poly:
        return '0'
    if poly == {(): Fraction(1)}:
        return '1'
    return encode(poly).hex()


def _outcome(f, *args) -> str:
    try:
        r = f(*args)
    except CapacityError:
        return 'CAPACITY'
    if r is None:
        return 'DECLINE'
    if r is True:
        return 'True'
    return operand(r)


def _rational(rng: SplitMix64) -> Fraction:
    choice = rng.below(10)
    if choice < 6:
        return Fraction(rng.below(19) - 9, 1 + rng.below(4))
    if choice < 9:
        return Fraction(rng.bits(1 + rng.below(70)) * (1 if rng.below(2) else -1), 1 + rng.bits(1 + rng.below(40)))
    return Fraction(rng.below(3) - 1)


def _polynomial(rng: SplitMix64):
    """A random polynomial: up to six terms over indices -3 to 5, now and then a far index or a large exponent."""
    poly = {}
    for _ in range(rng.below(7)):
        exponents = {}
        for _ in range(rng.below(4)):
            choice = rng.below(20)
            index = (rng.below(9) - 3) if choice < 18 else (2 ** 62 if choice == 18 else -2 ** 63)
            exponent = 1 + rng.below(4) if rng.below(30) else 2 ** 31 + rng.below(3)
            exponents[index] = exponents.get(index, 0) + exponent
        monomial = tuple(sorted((i, e) for i, e in exponents.items() if e <= EXPONENT_LIMIT))
        poly[monomial] = poly.get(monomial, Fraction(0)) + _rational(rng)
    return _clean(poly)


def _bad_encodings():
    """Encodings that are not canonical: each must fail to decode."""
    x0 = encode(indet(0))
    two = encode(coeff(2))
    one_term = struct.pack('<I', 1) + struct.pack('<I', 0) + struct.pack('<I', 7) + rational_bytes(Fraction(1))
    zero_coefficient = struct.pack('<I', 1) + struct.pack('<I', 0) + struct.pack('<I', 7) + bytes.fromhex('01000000000001')
    zero_exponent = struct.pack('<II', 1, 1) + struct.pack('<qI', 0, 0) + struct.pack('<I', 7) + rational_bytes(Fraction(2))
    unordered_pairs = struct.pack('<II', 1, 2) + struct.pack('<qIqI', 1, 1, 0, 1) + struct.pack('<I', 7) + rational_bytes(Fraction(2))
    repeated_index = struct.pack('<II', 1, 2) + struct.pack('<qIqI', 0, 1, 0, 1) + struct.pack('<I', 7) + rational_bytes(Fraction(2))
    unordered_terms = struct.pack('<I', 2) + x0[4:] + two[4:]
    repeated_terms = struct.pack('<I', 2) + x0[4:] + x0[4:]
    not_reduced = struct.pack('<II', 1, 0) + struct.pack('<I', 8) + bytes.fromhex('0200000000020400')
    length_past_end = struct.pack('<II', 1, 0) + struct.pack('<I', 9) + rational_bytes(Fraction(2))
    return [b'', struct.pack('<I', 0), one_term, zero_coefficient, zero_exponent, unordered_pairs, repeated_index,
            unordered_terms, repeated_terms, not_reduced, length_past_end, x0 + b'\x00', x0[:-1], struct.pack('<I', 2) + x0[4:]]


def vector_lines():
    rng = SplitMix64(SEED)
    lines = [f'poly-vectors {SEED:#x}']
    polys = [p for _, p in table()] + [indet(5), add(indet(0), coeff(1)), neg(indet(2))]
    while len(polys) < 120:
        p = _polynomial(rng)
        if p and p != {(): Fraction(1)}:
            polys.append(p)
    for p in polys:
        lines.append(f'enc {text(p)} {encode(p).hex()}')
    for b in _bad_encodings():
        try:
            decode(b)
            raise AssertionError(f'{b.hex()} decodes')
        except ValueError:
            pass
        lines.append(f'bad {b.hex() if b else "-"}')
    operands = [{}, {(): Fraction(1)}] + polys
    for _ in range(150):
        a, b = operands[rng.below(len(operands))], operands[rng.below(len(operands))]
        for name, f in (('add', add), ('mul', mul), ('eq', eq)):
            lines.append(f'op {name} {operand(a)} {operand(b)} {_outcome(f, a, b)}')
        lines.append(f'op eq {operand(a)} {operand(a)} {_outcome(eq, a, a)}')
    for a in operands:
        lines.append(f'op neg {operand(a)} - {_outcome(neg, a)}')
    exponents = [Fraction(n) for n in (0, 1, 2, 3, 5, 12, -1, POWER_LIMIT, POWER_LIMIT + 1)] + [Fraction(1, 2)]
    bases = operands[:12] + [add(indet(0), indet(1)), add(indet(0), coeff(-1))]
    for a in bases:
        for n in exponents:
            if n > 12 and len(a) > 1:
                continue
            lines.append(f'op pow {operand(a)} {_q_text(n)} {_outcome(power, a, n)}')
    # The cap on term products needs operands of over 1,024 terms: the kernel's tests build those directly.
    high = {((0, EXPONENT_LIMIT),): Fraction(1)}
    lines.append(f'op mul {operand(high)} {operand(indet(0))} {_outcome(mul, high, indet(0))}')
    indices = [Fraction(i) for i in (0, 1, -1, 7, 2 ** 63 - 1, -(2 ** 63 - 1), 2 ** 63, -(2 ** 63))] + [Fraction(1, 2), Fraction(-5, 3)]
    for q in indices + [_rational(rng) for _ in range(20)]:
        lines.append(f'op indet {_q_text(q)} - {_outcome(indet, q)}')
        lines.append(f'op coeff {_q_text(q)} - {_outcome(coeff, q)}')
    for op in ('add', 'mul'):
        for _ in range(60):
            count = rng.below(5)
            vs = [operands[rng.below(len(operands))] for _ in range(count)]
            items = ' '.join(operand(v) for v in vs)
            lines.append(f'fold {op} {count}{" " if vs else ""}{items} {_outcome(fold, op, vs)}')
    # Records past MAX_LINE characters are left out, so that the file stays small.
    return [line for line in lines if len(line) <= MAX_LINE]


def main(argv) -> int:
    self_test()
    for name, poly in table():
        print(f'{name:18} {encode(poly).hex(" ")}')
    text_out = '\n'.join(vector_lines()) + '\n'
    if argv == ['--write']:
        VECTOR_FILE.write_text(text_out, encoding='utf-8')
        print(f'wrote {VECTOR_FILE.name}')
        return 0
    if argv:
        print('usage: poly_reference.py [--write]', file=sys.stderr)
        return 2
    if not VECTOR_FILE.is_file() or VECTOR_FILE.read_text(encoding='utf-8') != text_out:
        print(f'{VECTOR_FILE.name} is missing or stale: run with --write', file=sys.stderr)
        return 1
    print(f'{VECTOR_FILE.name} is up to date')
    return 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
