"""Generate HOL model expectations from the independent arithmetic and elementary references."""
from decimal import Decimal
from pathlib import Path
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests'))
from scalar_tests.support.reference import parse_reference
sys.path.insert(0, str(ROOT / 'tests/scalar_tests/reference'))
from axiom_tables import Value, add, multiply, general_power_clauses, exponential_ray, call


def arithmetic_rows():
    """Use the reference generator's multiset model for the two binary tables."""
    sum_rows, product_rows = [], []
    kinds = ['zero', 'nonzero', 'directed', 'cinf', 'indet']
    for i, ka in enumerate(kinds):
        sums, products = [], []
        for j, kb in enumerate(kinds):
            a, b = Value('finite' if i < 2 else ka, 'x'), Value('finite' if j < 2 else kb, 'y')
            result = add(a, b)
            if i < 2 and j < 2:
                scode = 2
            elif result in ('indet', 'cinf'):
                scode = 0 if result == 'indet' else 1
            elif isinstance(result, tuple) and result[0] == 'ite':
                scode = 5
            elif result == a.term:
                scode = 3
            elif result == b.term:
                scode = 4
            else:
                raise ValueError(('unrecognized sum', result))
            result = multiply(Value(ka, 'x'), Value(kb, 'y'))
            if i < 2 and j < 2:
                pcode = 2  # Native multiplication handles every finite value.
            elif result in ('indet', 'cinf'):
                pcode = 0 if result == 'indet' else 1
            elif isinstance(result, tuple) and result[0] == 'dinf':
                pcode = 3
            else:
                raise ValueError(('unrecognized product', result))
            sums.append(scode)
            products.append(pcode)
        sum_rows.append(sums)
        product_rows.append(products)
    return sum_rows, product_rows


def power_code(expr, branch, base, exponent):
    """Evaluate a reference table leaf under its sign and direction guards."""
    def truth(condition):
        head, *args = condition
        if head == 'and':
            return all(truth(x) for x in args)
        if head == 'lt':
            return branch in (1, 2) if args[0] == 'zero' else branch == 0
        if head == 'real':
            return branch == 1
        if head == 'eq' and args[1] == 'zero':
            return branch == 1
        if head == 'eq' and args[1] == ('dinf', 'one'):
            return base == 4 if args[0] == ('dinf', 'x') else exponent == 2
        raise ValueError(('unrecognized guard', condition))
    while isinstance(expr, tuple) and expr[0] == 'ite':
        expr = expr[2] if truth(expr[1]) else expr[3]
    if expr in ('indet', 'cinf', 'zero'):
        return ('indet', 'cinf', 'zero').index(expr)
    if expr == ('dinf', 'one'):
        return 3
    if isinstance(expr, tuple) and expr[0] == 'exp':
        return 4  # Fin(powr z w), W-1's native finite operation.
    if isinstance(expr, tuple) and expr[0] == 'dinf':
        return 5  # Dir(powr theta w), on the real positive-exponent branch.
    raise ValueError(('unrecognized power leaf', expr))


def power_rows():
    clauses = {entry[0]: entry[4] for entry in general_power_clauses()}
    result = []
    for base, kind in enumerate(['zero', 'nonzero', 'one', 'directed', 'directed', 'cinf', 'indet']):
        row = []
        for exponent in range(5):
            if base == 6 or exponent >= 3:
                expression = 'indet'
            else:
                actual_kind = 'nonzero' if kind == 'one' and exponent == 0 else kind
                expression = clauses[f'pow_{actual_kind}_' + ('noninteger' if exponent == 0 else 'directed')]
            row.append([power_code(expression, branch, base, exponent) for branch in range(4)])
        result.append(row)
    return result


def source():
    data = parse_reference((ROOT / 'tests/scalar_tests/reference/elementary_reference.txt').read_text())
    names = [name for name in data.rays if name not in ('exp', 'log', 'sqrt')]
    finite = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1),
              (Decimal('1.5707963267949'), 0), (-Decimal('1.5707963267949'), 0),
              (0, Decimal('1.5707963267949')), (0, -Decimal('1.5707963267949'))]
    codes = [2, 3, 4, 5, 6, 11, 12, 13, 14]
    axes = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    rows = []
    for name in names:
        row = []
        for value in data.rays[name].values():
            if value.kind in ('indeterminate', 'complex_infinity'):
                code = 0 if value.kind == 'indeterminate' else 1
            else:
                pair = (value.value.real, value.value.imag)
                code = 7 + axes.index(pair) if value.kind == 'directed' else codes[finite.index(pair)]
            row.append(code)
        rows.append(row)
    output = ['"""Generated from axiom_tables.py and elementary_reference.txt by generate_model_reference.py."""', '',
              'def model_names() -> List[String]:', '    return [' + ', '.join('"' + n + '"' for n in names) + ']', '',
              'def model_rows() -> List[List[Int]]:', '    return [']
    output += [f'        {row},  # {name}' for name, row in zip(names, rows, strict=True)]
    output += ['    ]', '']
    sums, products = arithmetic_rows()
    for name, rows in [('model_add_codes', sums), ('model_multiply_codes', products)]:
        output += [f'def {name}() -> List[List[Int]]:', '    return [']
        output += [f'        {row},' for row in rows]
        output += ['    ]', '']
    output += ['def model_power_codes() -> List[List[List[Int]]]:', '    return [']
    output += [f'        {row},' for row in power_rows()]
    output += ['    ]', '']
    ray = exponential_ray(call('re', 'x'), call('im', 'x'))
    output += ['def model_exp_codes() -> List[Int]:',
               '    return ' + str([power_code(ray, b, 3, 0) for b in range(4)]), '']
    return '\n'.join(output)


if __name__ == '__main__':
    (ROOT / 'tests/scalar_tests/support/model_reference.mojo').write_text(source())
