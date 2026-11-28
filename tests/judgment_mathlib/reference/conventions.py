"""Isabelle/HOL's conventions against the profile's, evaluated at points on and off every cut.

Isabelle2025-2's definitions are written here as they appear in its sources:
`csqrt` (HOL/Complex.thy), `Arcsin`, `Arccos`, `Arctan` and the complex `Ln`
(HOL/Analysis/Complex_Transcendental.thy), division with `inverse 0 = 0`
(HOL/Fields.thy), `powr` with `0 powr a = 0` (HOL/Transcendental.thy), the real
`ln` with `ln 0 = 0` and `ln (-x) = ln x` (Isabelle2025 and later), and the odd real
`sqrt` (HOL/NthRoot.thy). The profile's are those of `elementary_reference.py`.
For each point the script prints whether the two agree; the bridge theorems'
guards (the theory page *The HOL model and bridges*) must contain exactly the
points that agree.

Run with `pixi run -e reference judgment-mathlib-conventions`.
"""
import argparse
import json
import sys
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scalar_tests/reference'))
import elementary_reference as profile  # noqa: E402

mp.mp.dps = 40
I = mp.mpc(0, 1)
UNSPECIFIED = 'unspecified'


def isa_div(a, b):
    return mp.mpc(0) if b == 0 else mp.mpc(a) / b


def isa_Ln(z):
    return UNSPECIFIED if z == 0 else mp.log(z)          # mpmath's log: -pi < Im <= pi


def isa_csqrt(z):
    z = mp.mpc(z)
    m = abs(z)
    s = 1 if z.imag == 0 else mp.sign(z.imag)
    return mp.mpc(mp.sqrt((m + z.real) / 2), s * mp.sqrt((m - z.real) / 2))


def lift(f, *args):
    for a in args:
        if isinstance(a, str):
            return UNSPECIFIED
    return f(*args)


def isa_Arcsin(z):
    return lift(lambda w: -I * w, isa_Ln(I * z + isa_csqrt(1 - z ** 2)))


def isa_Arccos(z):
    return lift(lambda w: -I * w, isa_Ln(z + I * isa_csqrt(1 - z ** 2)))


def isa_Arctan(z):
    return lift(lambda w: (I / 2) * w, isa_Ln(isa_div(1 - I * z, 1 + I * z)))


def isa_powr(z, w):
    return mp.mpc(0) if z == 0 else lift(lambda l: mp.exp(w * l), isa_Ln(z))


def isa_real_ln(x):
    return mp.mpf(0) if x == 0 else mp.log(abs(x))


def isa_real_sqrt(x):
    return mp.sign(x) * mp.sqrt(abs(x))


# The profile's values: finite complex numbers, or the names of non-finite elements.
def p_sqrt(z):
    return mp.sqrt(mp.mpc(z))                             # principal, closed from above


def p_log(z):
    return 'D(-1)' if z == 0 else mp.log(mp.mpc(z))


def p_arcsin(z):
    return -I * mp.log(I * z + p_sqrt(1 - z ** 2))


def p_arccos(z):
    return mp.pi / 2 - p_arcsin(z)


def p_arctan(z):
    a, b = 1 - I * z, 1 + I * z
    if a == 0:
        return 'D(-i)'
    if b == 0:
        return 'D(i)'
    return (I / 2) * (mp.log(a) - mp.log(b))


def p_div(a, b):
    if b != 0:
        return mp.mpc(a) / b
    return 'I' if a == 0 else 'CINF'


def p_pow(z, w):
    if z != 0:
        return mp.exp(w * mp.log(z))
    re = mp.mpc(w).real
    return mp.mpc(0) if re > 0 else ('CINF' if re < 0 else 'I')


def p_real_log(x):
    return p_log(x)


def show(v):
    if isinstance(v, str):
        return v
    v = mp.mpc(v)
    return f'{mp.nstr(mp.chop(v.real, 1e-30), 12)} + {mp.nstr(mp.chop(v.imag, 1e-30), 12)}i'


def same(a, b):
    return not isinstance(a, str) and not isinstance(b, str) and abs(mp.mpc(a) - mp.mpc(b)) < mp.mpf(10) ** -25


POINTS = [mp.mpc(p) for p in (2, -2, mp.mpf(1) / 2, -mp.mpf(1) / 2, 1, -1, 0, 2 * I, -2 * I, I, -I,
                              I / 2, -I / 2, 1 + I, -1 - 2 * I, 3 + 2 * I, -3 + mp.mpf(1) / 2 * I)]
REALS = [mp.mpf(x) for x in (2, mp.mpf(1) / 2, 0, -mp.mpf(1) / 2, -2)]


def legacy_report():
    print('== complex functions: Isabelle against the profile')
    for name, f, g in [('sqrt', isa_csqrt, p_sqrt), ('log', isa_Ln, p_log), ('arcsin', isa_Arcsin, p_arcsin),
                       ('arccos', isa_Arccos, p_arccos), ('arctan', isa_Arctan, p_arctan)]:
        for z in POINTS:
            a, b = f(z), g(z)
            print(f'{name}({show(z)}): Isabelle {show(a)} | profile {show(b)} | {"agree" if same(a, b) else "DIFFER"}')
    print('== division a / b')
    for a, b in [(1, 2), (1, 0), (0, 0), (I, 2 * I)]:
        x, y = isa_div(a, b), p_div(a, b)
        print(f'{show(a)} / {show(b)}: Isabelle {show(x)} | profile {show(y)} | {"agree" if same(x, y) else "DIFFER"}')
    print('== general power z^w')
    for z, w in [(2, mp.mpf(1) / 2), (-2, mp.mpf(1) / 2), (0, 2), (0, -1), (0, I), (0, 0), (I, I)]:
        x, y = isa_powr(mp.mpc(z), mp.mpc(w)), p_pow(mp.mpc(z), mp.mpc(w))
        print(f'{show(z)}^{show(w)}: Isabelle {show(x)} | profile {show(y)} | {"agree" if same(x, y) else "DIFFER"}')
    print('== real ln and real sqrt')
    for x in REALS:
        a, b = isa_real_ln(x), p_real_log(x)
        print(f'ln({show(x)}): Isabelle {show(a)} | profile {show(b)} | {"agree" if same(a, b) else "DIFFER"}')
    for x in REALS:
        a, b = isa_real_sqrt(x), p_sqrt(x)
        print(f'sqrt({show(x)}): Isabelle {show(a)} | profile {show(b)} | {"agree" if same(a, b) else "DIFFER"}')



def bridge_guard(name, args):
    """H-4–H-7 guards, evaluated independently of the proof implementation."""
    z = args[0]
    if name == 'divide':
        return args[1] != 0
    if name == 'natural_power':
        return z != 0 or args[1] >= 1
    if name == 'log':
        return z != 0
    if name == 'real_log':
        return z > 0
    if name == 'powr':
        return z != 0 or mp.re(args[1]) > 0
    if name == 'real_sqrt':
        return z >= 0
    if name == 'arctan_cut':
        return mp.re(z) == 0 and mp.im(z) > 1
    if name == 'arctan':
        return (mp.re(z) != 0 or mp.im(z) < 1) and z != -I
    if name in ('real_arcsin', 'real_arccos'):
        return -1 <= z <= 1
    if name == 'tan':
        return exact_cos(z) != 0
    if name == 'ereal_plus':
        return not (abs(z) == mp.inf and z == -args[1])
    if name == 'ereal_times':
        return not (z == 0 and abs(args[1]) == mp.inf or args[1] == 0 and abs(z) == mp.inf)
    if name == 'ereal_inv':
        return z != 0
    return True


def exact_cos(z):
    """Normalize the two sampled exact poles before numerical evaluation."""
    return mp.mpf(0) if z in (mp.pi / 2, -mp.pi / 2) else mp.cos(z)


def extended(v):
    if v == mp.inf:
        return 'D(1)'
    if v == -mp.inf:
        return 'D(-1)'
    return v


def ereal_plus(a, b, native):
    if abs(a) == mp.inf and a == -b:
        return 'D(1)' if native else 'I'
    return extended(a + b)


def ereal_times(a, b, native):
    if a == 0 and abs(b) == mp.inf or b == 0 and abs(a) == mp.inf:
        return mp.mpf(0) if native else 'I'
    return extended(a * b)


def ereal_inv(a, native):
    if a == 0:
        return 'D(1)' if native else 'CINF'
    return extended(1 / a)


def input_value(value):
    """Retain exact sampled poles and full precision inputs for guard replay."""
    for name, special in [('pi/2', mp.pi/2), ('-pi/2', -mp.pi/2), ('+infinity', mp.inf), ('-infinity', -mp.inf)]:
        if value == special:
            return name
    if isinstance(value, mp.mpc):
        return {'real': mp.nstr(value.real, 45), 'imag': mp.nstr(value.imag, 45)}
    return mp.nstr(value, 45)


def profile_ereal_lt(a, b):
    if a == -mp.inf:
        return b != -mp.inf
    if a == mp.inf or b == -mp.inf:
        return False
    if b == mp.inf:
        return True
    return a < b


def samples():
    """Compute agreement, and then require it to match the independently stated guard."""
    points = list(POINTS)
    delta = mp.mpf('1e-10')
    for boundary in [2, -2, 1, -1, I, -I, 2*I, -2*I]:
        points.extend([boundary+delta, boundary-delta, boundary+I*delta, boundary-I*delta])
    records = []

    def row(name, args, native, scalar):
        agree = native == scalar if isinstance(native, (str, bool)) or isinstance(scalar, (str, bool)) else same(native, scalar)
        if native == UNSPECIFIED or scalar == UNSPECIFIED:
            agree = False
        guard = bool(bridge_guard(name, args))
        if agree != guard:
            raise AssertionError((name, args, native, scalar, guard))
        records.append(dict(bridge=name, arguments=[show(a) for a in args],
                            argument_values=[input_value(a) for a in args],
                            native=str(native) if isinstance(native, bool) else show(native),
                            profile=str(scalar) if isinstance(scalar, bool) else show(scalar),
                            guard=guard, agreement=bool(agree)))

    for z in points:
        for name, f, g in [('sqrt', isa_csqrt, p_sqrt), ('log', isa_Ln, p_log),
                           ('arcsin', isa_Arcsin, p_arcsin), ('arccos', isa_Arccos, p_arccos),
                           ('arctan', isa_Arctan, p_arctan), ('exp', mp.exp, profile.exp)]:
            row(name, [z], f(z), g(z))
        row('arctan_cut', [z], lift(lambda w: w+mp.pi, isa_Arctan(z)), p_arctan(z))
        row('neg', [z], -z, -z)
        for w in [mp.mpc(0), mp.mpc(1), -I, 1+I]:
            row('plus', [z, w], z+w, z+w)
            row('times', [z, w], z*w, z*w)
            row('divide', [z, w], isa_div(z, w), p_div(z, w))
        for n in range(4):
            row('natural_power', [z, n], z**n, p_pow(z, n))
        for w in [mp.mpc(0), mp.mpc(2), mp.mpc(-1), I, -I, mp.mpc('0.5'), 1+I, -1+I]:
            row('powr', [z, w], isa_powr(z, w), p_pow(z, w))
    for x in [*REALS, -1, 1, -1-delta, -1+delta, 1-delta, 1+delta]:
        for name, f, g in [('real_exp', mp.exp, profile.exp), ('real_sin', mp.sin, profile.sin),
                           ('real_cos', mp.cos, profile.cos), ('real_arctan', mp.atan, p_arctan),
                           ('real_log', isa_real_ln, p_log), ('real_sqrt', isa_real_sqrt, p_sqrt)]:
            row(name, [x], f(x), g(x))
        for name, f, g in [('real_arcsin', mp.asin, p_arcsin), ('real_arccos', mp.acos, p_arccos)]:
            row(name, [x], f(x) if -1 <= x <= 1 else UNSPECIFIED, g(x))
    for z in [*points, mp.pi/2, -mp.pi/2, mp.pi/2+delta, mp.pi/2-delta]:
        cosine = exact_cos(z)
        row('tan', [z], isa_div(mp.sin(z), cosine), p_div(profile.sin(z), cosine))
    for x in [-mp.inf, mp.mpf(-2), mp.mpf(0), mp.mpf(2), mp.inf]:
        row('ereal_inv', [x], ereal_inv(x, True), ereal_inv(x, False))
        for y in [-mp.inf, mp.mpf(-2), mp.mpf(0), mp.mpf(2), mp.inf]:
            row('ereal_lt', [x, y], x < y, profile_ereal_lt(x, y))
            row('ereal_plus', [x, y], ereal_plus(x, y, True), ereal_plus(x, y, False))
            row('ereal_times', [x, y], ereal_times(x, y, True), ereal_times(x, y, False))
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true', help='Machine-readable H-4–H-7 guard coverage')
    args = parser.parse_args()
    records = samples()
    if args.json:
        print(json.dumps(dict(release='Isabelle2025-2', precision=mp.mp.dps, samples=records), indent=2))
    else:
        legacy_report()
        print('== H-4–H-7 complete guard coverage')
        for record in records:
            print(f"{record['bridge']}({'; '.join(record['arguments'])}): Isabelle {record['native']} | profile {record['profile']} | {'agree' if record['agreement'] else 'DIFFER'} | guard {record['guard']}")


if __name__ == '__main__':
    main()
