"""Remove each actual X6 rewrite guard atom and find an exact counterexample.

tests/scalar_tests/scalar/test_library_reference.mojo generates
docs/examples/scalar/library.md from the public store and checks it for drift.
This test reads those emitted guards/statements, not a copy of the
implementation's proposed guards. Its small exact carrier follows X-1/X-2
and O-1; it never produces proof evidence or approximates analytic functions.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[3]


@dataclass(frozen=True)
class Gaussian:
    re: Q = Q(0)
    im: Q = Q(0)

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def __add__(self, other):
        return Gaussian(self.re + other.re, self.im + other.im)

    def __mul__(self, other):
        return Gaussian(self.re * other.re - self.im * other.im,
                        self.re * other.im + self.im * other.re)

    def inverse(self):
        d = self.re ** 2 + self.im ** 2
        return Gaussian(self.re / d, -self.im / d)


@dataclass(frozen=True)
class Directed:
    direction: Gaussian


ZERO, ONE, IMAG = Gaussian(), Gaussian(Q(1)), Gaussian(Q(0), Q(1))
IND, CINF = 'Indeterminate', 'ComplexInfinity'
POS, NEG = Directed(ONE), Directed(-ONE)


def directed(z):
    if not isinstance(z, Gaussian) or z == ZERO:
        return IND
    # Exact normalization by a positive rational preserves G1 direction equality.
    magnitude = abs(z.re) if z.re else abs(z.im)
    return Directed(Gaussian(z.re / magnitude, z.im / magnitude))


def real(x):
    return isinstance(x, Gaussian) and x.im == 0


def add(a, b):
    if a == IND or b == IND:
        return IND
    if isinstance(a, Gaussian) and isinstance(b, Gaussian):
        return a + b
    if isinstance(a, Gaussian):
        return b
    if isinstance(b, Gaussian):
        return a
    return a if isinstance(a, Directed) and a == b else IND


def mul(a, b):
    if a == IND or b == IND:
        return IND
    if isinstance(a, Gaussian) and isinstance(b, Gaussian):
        return a * b
    if a == ZERO or b == ZERO:
        return IND
    if a == CINF or b == CINF:
        return CINF
    return directed((a.direction if isinstance(a, Directed) else a) *
                    (b.direction if isinstance(b, Directed) else b))


def neg(a):
    if isinstance(a, Gaussian):
        return -a
    return directed(-a.direction) if isinstance(a, Directed) else a


def inv(a):
    if a == IND:
        return IND
    if isinstance(a, Directed) or a == CINF:
        return ZERO
    return CINF if a == ZERO else a.inverse()


def lt(a, b):
    if not (real(a) or a in (POS, NEG)) or not (real(b) or b in (POS, NEG)):
        return False
    if a == b:
        return False
    if a == NEG or b == POS:
        return True
    return real(a) and real(b) and a.re < b.re


def ext(a):
    return real(a) or a in (POS, NEG)


TOKEN = re.compile(r'\s*(λ|[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*(?:#\d+)?|-?\d+(?:/\d+)?|[()\[\]:.,∧∨→↔=¬])')


class Parser:
    def __init__(self, text):
        self.tokens = []
        at = 0
        while at < len(text):
            match = TOKEN.match(text, at)
            assert match, text[at:]
            self.tokens.append(match[1])
            at = match.end()
        self.at = 0

    def take(self, expected=None):
        token = self.tokens[self.at]
        self.at += 1
        assert expected is None or token == expected, (expected, token)
        return token

    def peek(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def term(self):
        token = self.take()
        if token == '(':
            if self.peek() == 'λ':
                self.take('λ')
                name = self.take()
                self.take(':')
                self.term()  # display-only parameter type
                self.take('.')
                result = ('lambda', name, self.term())
            elif self.peek() == '¬':
                self.take('¬')
                result = ('not', self.term())
            else:
                a = self.term()
                op = self.take()
                assert op in ('∧', '∨', '→', '↔', '=')
                result = (op, a, self.term())
            self.take(')')
            return result
        if re.fullmatch(r'-?\d+(?:/\d+)?', token):
            return ('number', Q(token))
        name = token.split('#')[0].removeprefix('scalar.')
        if self.peek() == '[':
            self.take('[')
            while True:
                self.term()
                if self.peek() != ',':
                    break
                self.take(',')
            self.take(']')
        args = []
        if self.peek() == '(':
            self.take('(')
            if self.peek() != ')':
                args.append(self.term())
                while self.peek() == ',':
                    self.take(',')
                    args.append(self.term())
            self.take(')')
        return (name, *args)


def parse(text):
    parser = Parser(text)
    tree = parser.term()
    assert parser.at == len(parser.tokens)
    parameters = []
    while tree[0] == 'lambda':
        parameters.append(tree[1])
        tree = tree[2]
    return parameters, tree


def evaluate(tree, environment):
    op, *children = tree
    if op == 'number':
        return Gaussian(children[0])
    if op in environment:
        assert not children
        return environment[op]
    if op == 'ite':
        return evaluate(children[1] if evaluate(children[0], environment) else children[2], environment)
    a = [evaluate(child, environment) for child in children]
    if op in ('plus', 'times'):
        result = ZERO if op == 'plus' else ONE
        for value in a:
            result = (add if op == 'plus' else mul)(result, value)
        return result
    operations = {
        'True': lambda: True, 'False': lambda: False,
        'zero': lambda: ZERO, 'one': lambda: ONE, 'i': lambda: IMAG,
        'Indeterminate': lambda: IND, 'ComplexInfinity': lambda: CINF,
        'indet': lambda: IND, 'cinf': lambda: CINF,
        'neg': neg, 'inv': inv, 'D': directed, 'dinf': directed,
        'finite': lambda x: isinstance(x, Gaussian), 'real': real,
        'rational': real,  # every finite coordinate in this sample is rational
        'integer': lambda x: real(x) and x.re.denominator == 1,
        'lt': lt, 'le': lambda x, y: lt(x, y) or (x == y and ext(x)),
        'ext': ext,
        'not': lambda x: not x, '∧': lambda x, y: x and y,
        '∨': lambda x, y: x or y, '→': lambda x, y: not x or y,
        '↔': lambda x, y: x == y, '=': lambda x, y: x == y,
    }
    assert op in operations, (op, tree)
    return operations[op](*a)


def atoms(tree):
    if tree == ('True',):
        return []
    return atoms(tree[1]) + atoms(tree[2]) if tree[0] == '∧' else [tree]


NAMES = set('''add_neg_cancel_finite mul_inv_cancel_finite div_self_finite
neg_neg inv_inv_nonzero_finite mul_div_assoc_finite lt_trans le_antisymm_ext
lt_of_le_of_lt ext_infinite_cases real_add real_mul real_neg real_inv
finite_add finite_mul finite_neg rational_real rational_neg rational_add
rational_mul rational_inv positive_mul nonnegative_sq lt_add_real
lt_mul_positive_real add_positive_infinity_finite add_negative_infinity_finite
mul_positive_infinity_real mul_negative_infinity_real trichotomy_real'''.split())
# finite_or_infinite is a guard-free existential classification. The finite_R*
# and eval_real_constant records are exact schema adapters, not minimal rewrites.
SAMPLE = [ZERO, ONE, Gaussian(Q(-1)), Gaussian(Q(2)), Gaussian(Q(1, 2)),
          IMAG, POS, NEG, Directed(IMAG), CINF, IND]


def main():
    rows = {}
    for line in (ROOT / 'docs/examples/scalar/library.md').read_text().splitlines():
        if line.startswith('| `'):
            columns = [part.strip().strip('`') for part in line.strip('|').split('|')]
            if columns[0] in NAMES:
                rows[columns[0]] = columns[1:]
    assert rows.keys() == NAMES, NAMES - rows.keys()
    checked = 0
    for name, (guard, conclusion) in rows.items():
        parameters, guard = parse(guard)
        other, conclusion = parse(conclusion)
        assert other == parameters
        conditions = atoms(guard)
        missing = set(range(len(conditions)))
        for values in product(SAMPLE, repeat=len(parameters)):
            environment = dict(zip(parameters, values))
            truth = [bool(evaluate(atom, environment)) for atom in conditions]
            result = bool(evaluate(conclusion, environment))
            assert not all(truth) or result, (name, 'guarded law failed', values)
            for removed in tuple(missing):
                if not truth[removed] and all(t for i, t in enumerate(truth) if i != removed) and not result:
                    missing.remove(removed)
            if not missing and conditions:
                break
        assert not missing, (name, 'no counterexample after removing atoms', missing)
        checked += len(conditions)
    print(f'{len(rows)} actual library statements; {checked} guard-atom counterexamples checked')


class LibraryGuardsTests(unittest.TestCase):
    def test_each_guard_atom_has_a_counterexample(self):
        main()


if __name__ == '__main__':
    unittest.main()
