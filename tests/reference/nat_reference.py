"""Reference values for the natural-number package's arithmetic (tests/nat/test_values.mojo).

The values come from Python integers, independently of the kernel and of
judgment_nat: `add`, `mult`, truncated `sub`, `pred`, and the factorial that
the test defines with `define_primrec`. Run it from the repository root:

    python3 tests/reference/nat_reference.py           # check the vector file
    python3 tests/reference/nat_reference.py --write   # regenerate it

The vector file, tests/reference/nat_vectors.txt, has one case per line,
fields separated by one space:

    nat-vectors 1
    OP A B RESULT        OP is add, mult, or sub
    OP A - RESULT        OP is pred or fact
"""
from math import factorial
from pathlib import Path
import sys

PATH = Path(__file__).with_name('nat_vectors.txt')
PAIRS = [(0, 0), (0, 3), (3, 0), (2, 3), (3, 2), (4, 4), (1, 5)]
SINGLES = [0, 1, 2, 3, 4]


def lines():
    out = ['nat-vectors 1']
    for op, f in (('add', lambda a, b: a + b), ('mult', lambda a, b: a * b), ('sub', lambda a, b: max(a - b, 0))):
        out += [f'{op} {a} {b} {f(a, b)}' for a, b in PAIRS]
    out += [f'pred {a} - {max(a - 1, 0)}' for a in SINGLES]
    out += [f'fact {a} - {factorial(a)}' for a in SINGLES]
    return out


def main():
    text = '\n'.join(lines()) + '\n'
    if '--write' in sys.argv[1:]:
        PATH.write_text(text)
        return 0
    if PATH.read_text() != text:
        print(f'{PATH} differs from the reference; rerun with --write', file=sys.stderr)
        return 1
    print(text, end='')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
