"""Evaluate the checked bridge targets' guards on the independent reference inputs.

`tests/scalar_tests/integration/test_dag_bridge_targets.mojo` dumps the 26
bridge targets other than counterexamples, as `show` prints them over the stub
native signatures, to `tests/judgment_mathlib/reference/bridge_targets.txt`
and keeps that file equal to the targets. This script reads each target's
guard (its antecedent after the universal prefix; `True` without one) and
evaluates it on the inputs of `tests/judgment_mathlib/reference/bridge_samples.json`,
which the convention reference generates independently. Guard truth must
equal the reported agreement. Only Boolean operations, arithmetic
comparisons and native coordinates occur in these guards. Exact sampled
cosine poles are preserved as named inputs; other sample distances from a
boundary are at least 1e-10. This check is sampling evidence; the native
theorem proofs supply the logical guarantee. `pixi run scripts-test` runs it
(`tests/scripts/test_bridge_guards.py`).
"""
from pathlib import Path
import cmath
import json
import math
import re

ROOT = Path(__file__).resolve().parents[2]
TARGETS = ROOT / 'tests/judgment_mathlib/reference/bridge_targets.txt'
SAMPLES = ROOT / 'tests/judgment_mathlib/reference/bridge_samples.json'

TOKEN = re.compile(r'\s*(λ|[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*(?:#\d+)?|-?\d+(?:/\d+)?|[()\[\]:.,∧∨→↔=¬])')


class Parser:
    """`show`'s syntax: `name#i[types](args)`, `(λx:T. body)`, parenthesized infix connectives and `(¬p)`."""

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
                self.term()  # the binder's type
                self.take('.')
                result = ('lambda', name, self.term())
            elif self.peek() == '¬':
                self.take('¬')
                result = ('not', self.term())
            else:
                a = self.term()
                op = self.take()
                assert op in ('∧', '∨', '→', '↔', '='), op
                result = (op, a, self.term())
            self.take(')')
            return result
        name = re.sub(r'#\d+$', '', token).removeprefix('stub.')
        if self.peek() == '[':
            self.take('[')
            while True:
                self.term()  # a type argument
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
    """The parameters (outermost first) and the guard of a target statement."""
    parser = Parser(text)
    tree = parser.term()
    assert parser.at == len(parser.tokens), text
    parameters = []
    while tree[0] == 'forall':
        binder = tree[1]
        assert binder[0] == 'lambda', binder
        parameters.append(binder[1])
        tree = binder[2]
    guard = tree[1] if tree[0] == '→' else ('True',)
    return parameters, guard


def input_value(value):
    if isinstance(value, dict):
        return complex(float(value['real']), float(value['imag']))
    specials = {'pi/2': math.pi/2, '-pi/2': -math.pi/2, '+infinity': math.inf, '-infinity': -math.inf}
    return specials[value] if value in specials else float(value)


NATIVE = {
    'Groups.zero_class.zero': lambda: 0, 'Groups.one_class.one': lambda: 1,
    'Groups.uminus_class.uminus': lambda a: -a, 'Groups.plus_class.plus': lambda a, b: a + b,
    'Complex.imaginary_unit': lambda: 1j, 'Complex.complex.Re': lambda z: complex(z).real,
    'Complex.complex.Im': lambda z: complex(z).imag,
    'Orderings.ord_class.less': lambda a, b: a < b,
    'Orderings.ord_class.less_eq': lambda a, b: a <= b,
    'Extended_Nat.infinity_class.infinity': lambda: math.inf,
    'Transcendental.cos': lambda z: 0 if z in (math.pi/2, -math.pi/2) else cmath.cos(z),
}


def evaluate(tree, environment):
    op, *children = tree
    if op in environment and not children:
        return environment[op]
    if op == 'True':
        return True
    if op == 'False':
        return False
    values = [evaluate(c, environment) for c in children]
    logical = {'=': lambda a, b: a == b, 'not': lambda a: not a, '∧': lambda a, b: a and b,
               '∨': lambda a, b: a or b, '→': lambda a, b: (not a) or b, '↔': lambda a, b: a == b}
    if op in logical:
        return logical[op](*values)
    if op not in NATIVE:
        raise ValueError('unexpected guard operation: ' + op)
    return NATIVE[op](*values)


def check(targets, records):
    """Check every sample against its target's guard; the number of samples."""
    guards = {}
    for row in targets.splitlines():
        name, statement = row.split('\t')
        guards[name] = parse(statement)
    assert set(guards) == {r['bridge'] for r in records}, set(guards) ^ {r['bridge'] for r in records}
    for r in records:
        parameters, guard = guards[r['bridge']]
        args = [input_value(v) for v in r['argument_values']]
        assert len(parameters) == len(args), r
        result = bool(evaluate(guard, dict(zip(parameters, args))))
        assert result == r['guard'] == r['agreement'], (r, result)
    return len(records)


def main():
    records = json.loads(SAMPLES.read_text())['samples']
    count = check(TARGETS.read_text(), records)
    print(f'Actual checked guards agree with all {count} independent reference samples')


if __name__ == '__main__':
    main()
