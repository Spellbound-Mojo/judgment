"""Read the generated elementary corpus without rounding or guessing values.

Decimal components are the printed approximations, not exact mathematical
values or interval enclosures. In particular, tiny imaginary components are
preserved. The powers section contains raw limits, including the limit at
base one; this reader never substitutes the profile's exceptional value.
"""
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path
import re


DIRECTIONS = ('plus_one', 'minus_one', 'plus_i', 'minus_i', 'q1', 'q2', 'q3', 'q4', 'complex infinity')
_SECTIONS = (
    '== values on branch cuts',
    '== values at special points',
    '== identities on boundary rays: holds (the composite returns z) or fails',
    '== limits along rays: f(r theta), r -> infinity',
    '== general powers at infinite exponents: z^(r theta), r -> infinity (raw limits)',
)
_NUMBER = r'[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?'
_COMPLEX = rf'{_NUMBER}(?:\s+\+\s+{_NUMBER}i)?'
_CELL = re.compile(rf'D\({_COMPLEX}\)|CINF|IND|{_COMPLEX}')
_UNRESOLVED = 'pole or undefined in mpmath (see the theory page)'


@dataclass(frozen=True)
class DecimalComplex:
    """The two decimal components exactly as printed in the reference file."""

    real: Decimal
    imag: Decimal


@dataclass(frozen=True)
class ReferenceValue:
    """A finite decimal, directed infinity, CINF, IND, or unresolved computation."""

    kind: str
    value: DecimalComplex | None = None


@dataclass(frozen=True)
class PointValue:
    """One special-point or cut value, with an optional cut-closure side."""

    function: str
    argument: DecimalComplex
    value: ReferenceValue
    side: str | None = None


@dataclass(frozen=True)
class IdentityValue:
    """The generator's verdict for a composite at one boundary point."""

    expression: str
    argument: DecimalComplex
    holds: bool


@dataclass
class ReferenceData:
    """All five sections, retaining file order and every printed decimal digit."""

    cuts: list[PointValue]
    special: list[PointValue]
    identities: list[IdentityValue]
    rays: dict[str, dict[str, ReferenceValue]]
    powers: dict[str, dict[str, ReferenceValue]]


def _complex(text: str) -> DecimalComplex:
    if not re.fullmatch(_COMPLEX, text):
        raise ValueError(f'invalid decimal complex value: {text!r}')
    parts = re.split(r'\s+\+\s+', text)
    return DecimalComplex(Decimal(parts[0]), Decimal(parts[1][:-1]) if len(parts) == 2 else Decimal(0))


def parse_value(text: str) -> ReferenceValue:
    """Parse one complete value; reject unknown spellings and zero directions."""
    if text in ('IND', 'CINF', _UNRESOLVED):
        return ReferenceValue({'IND': 'indeterminate', 'CINF': 'complex_infinity', _UNRESOLVED: 'unresolved'}[text])
    if text in ('-inf', '+inf', 'inf'):
        return ReferenceValue('directed', DecimalComplex(Decimal(-1 if text == '-inf' else 1), Decimal(0)))
    if text.startswith('D(') and text.endswith(')'):
        direction = _complex(text[2:-1])
        if direction.real == direction.imag == 0:
            raise ValueError('a directed infinity cannot have direction zero')
        return ReferenceValue('directed', direction)
    return ReferenceValue('finite', _complex(text))


def _table_row(line: str) -> tuple[str, dict[str, ReferenceValue]]:
    label, remainder = line.split(maxsplit=1)
    values = []
    while remainder:
        match = _CELL.match(remainder)
        if not match:
            raise ValueError(f'invalid table cell: {remainder!r}')
        values.append(parse_value(match[0]))
        remainder = remainder[match.end():]
        if remainder and not remainder[0].isspace():
            raise ValueError('table cells need whitespace separators')
        remainder = remainder.lstrip()
    if len(values) != len(DIRECTIONS):
        raise ValueError(f'expected {len(DIRECTIONS)} directions, got {len(values)}')
    return label, dict(zip(DIRECTIONS, values, strict=True))


def parse_reference(text: str) -> ReferenceData:
    """Parse the generator's text, rejecting damaged, duplicate, or missing sections.

    Ray columns are tokenized by value syntax, since complex directions can
    exceed the generator's minimum column width. Errors identify the input line.
    """
    result = ReferenceData([], [], [], {}, {})
    section = -1
    header_pending = False
    seen = set()
    counts = [0] * len(_SECTIONS)
    for number, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        try:
            if line.startswith('=='):
                if section + 1 >= len(_SECTIONS) or line != _SECTIONS[section + 1]:
                    raise ValueError('unknown, repeated, or out-of-order section')
                if section >= 0 and counts[section] == 0:
                    raise ValueError('empty section')
                section += 1
                header_pending = section >= 3
                continue
            if section < 0:
                raise ValueError('data before the first section')
            if header_pending:
                expected = ['function' if section == 3 else 'base', *DIRECTIONS[:-1], 'complex', 'infinity']
                if line.split() != expected:
                    raise ValueError('invalid table header')
                header_pending = False
                continue
            if section <= 1:
                match = re.fullmatch(rf'([a-z]+)\(({_COMPLEX})\) = (.+)', line)
                if not match:
                    raise ValueError('invalid point row')
                name, point, value = match.groups()
                side = None
                if section == 0:
                    cut = re.fullmatch(r'(.+)\s+\[agrees with the (above|below|right|left|neither) side\]', value)
                    if not cut:
                        raise ValueError('invalid cut closure')
                    value, side = cut.groups()
                row = PointValue(name, _complex(point), parse_value(value.strip()), side)
                key = (section, name, row.argument)
                (result.cuts if section == 0 else result.special).append(row)
            elif section == 2:
                match = re.fullmatch(rf'(.+) at z = ({_COMPLEX}): (holds|fails)', line)
                if not match:
                    raise ValueError('invalid identity row')
                name, point, verdict = match.groups()
                row = IdentityValue(name, _complex(point), verdict == 'holds')
                key = (section, name, row.argument)
                result.identities.append(row)
            else:
                name, values = _table_row(line)
                key = (section, name)
                (result.rays if section == 3 else result.powers)[name] = values
            if key in seen:
                raise ValueError('duplicate row')
            seen.add(key)
            counts[section] += 1
        except ValueError as error:
            raise ValueError(f'line {number}: {error}') from error
    if section != len(_SECTIONS) - 1 or not all(counts):
        raise ValueError('incomplete reference: expected five nonempty sections')
    return result


def read_reference(path: str | Path) -> ReferenceData:
    """Read a generated corpus; no mpmath installation or evaluation is needed."""
    return parse_reference(Path(path).read_text(encoding='utf-8'))
