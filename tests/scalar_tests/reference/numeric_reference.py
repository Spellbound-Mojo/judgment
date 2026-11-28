"""Generate X7's seeded, 60-digit corpus from the F-1 reference formulas.

Run with the pinned reference environment. The committed text lets the normal
Mojo gate check every enclosure without importing Python into the package.
"""
from pathlib import Path
from fractions import Fraction
import mpmath as mp
from elementary_reference import FUNCTIONS, CUTS, POINTS

SEED = 0x5CA1A7
MASK = (1 << 64) - 1


def splitmix(state):
    state = (state + 0x9E3779B97F4A7C15) & MASK
    value = state
    value = ((value ^ (value >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    value = ((value ^ (value >> 27)) * 0x94D049BB133111EB) & MASK
    return state, value ^ (value >> 31)


def rows():
    mp.mp.dps = 60
    state = SEED
    for name, function in FUNCTIONS.items():
        for _ in range(1000):
            state, a = splitmix(state)
            state, b = splitmix(state)
            # Odd numerators exclude both axes and hence every primitive cut.
            re, im = Fraction(2 * (a % 2048) - 2047, 256), Fraction(2 * (b % 2048) - 2047, 256)
            z = mp.mpc(mp.mpf(re.numerator) / re.denominator, mp.mpf(im.numerator) / im.denominator)
            value = function(z)
            yield ('random', name, str(re), str(im), '0', '0', mp.nstr(value.real, 60), mp.nstr(value.imag, 60))
    for name, point, approach in CUTS:
        z = mp.mpc(point)
        re, im = Fraction(str(z.real)), Fraction(str(z.imag))
        # Include both sides as well as the exact closure; eps is a rational.
        for side in (0, -1, 1):
            r = re + (Fraction(side, 1 << 24) if approach != 'i' else 0)
            i = im + (Fraction(side, 1 << 24) if approach == 'i' else 0)
            value = FUNCTIONS[name](mp.mpc(mp.mpf(r.numerator) / r.denominator, mp.mpf(i.numerator) / i.denominator))
            value = mp.mpc(mp.chop(value.real, mp.mpf('1e-55')), mp.chop(value.imag, mp.mpf('1e-55')))
            yield ('cut', name, str(r), str(i), '0', '0', mp.nstr(value.real, 60), mp.nstr(value.imag, 60))
    for name, point in POINTS:
        z = mp.mpc(point)
        coords = []
        for component in (z.real, z.imag):
            coefficient = next((Fraction(n, d) for d in (1, 2, 3, 4, 6) for n in range(-6, 7)
                                if component and abs(component - mp.pi * n / d) < mp.mpf('1e-55')), None)
            coords.append(('0', str(coefficient)) if coefficient is not None else (str(Fraction(str(component))), '0'))
        try:
            value = FUNCTIONS[name](z)
        except (ZeroDivisionError, ValueError):
            continue  # Nonfinite classes have the separate generated F-2 gate.
        if not mp.isfinite(value):
            continue
        value = mp.mpc(mp.chop(value.real, mp.mpf('1e-55')), mp.chop(value.imag, mp.mpf('1e-55')))
        yield ('special', name, coords[0][0], coords[1][0], coords[0][1], coords[1][1], mp.nstr(value.real, 60), mp.nstr(value.imag, 60))


def infinity_rows():
    """Translate the independently committed ray table, keeping exact constants."""
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from scalar_tests.support.reference import read_reference
    data = read_reference(Path(__file__).with_name('elementary_reference.txt'))
    dirs = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, 1), (-1, -1), (1, -1), (0, 0))
    for name, rays in data.rays.items():
        for index, value in enumerate(rays.values()):
            re, im = dirs[index]
            a, b = mp.mpf(0), mp.mpf(0)
            if value.value is not None:
                a, b = mp.mpf(str(value.value.real)), mp.mpf(str(value.value.imag))
                # This table's finite values are 0, +/-1, +/-i, or +/-pi/2.
                for imaginary in (False, True):
                    component = b if imaginary else a
                    if component and abs(abs(component) - mp.pi / 2) < mp.mpf('1e-12'):
                        if imaginary:
                            b = mp.sign(component) * mp.pi / 2
                        else:
                            a = mp.sign(component) * mp.pi / 2
                if value.kind == 'directed':
                    norm = mp.sqrt(a*a + b*b)
                    a, b = a/norm, b/norm
            if name == 'sqrt' and index < 8:
                direction = FUNCTIONS['sqrt'](mp.mpc(re, im))
                direction /= abs(direction)
                a, b = direction.real, direction.imag
            a, b = mp.chop(a, mp.mpf('1e-55')), mp.chop(b, mp.mpf('1e-55'))
            yield (name, str(index), str(re), str(im), value.kind, mp.nstr(a, 60), mp.nstr(b, 60))


def seed_rows():
    """First unit-box points of the filter's independent Python SplitMix64."""
    for seed in (0, SEED, (1 << 64) - 1):
        state, a = splitmix(seed)
        _, b = splitmix(state)
        yield str(seed), str(Fraction(a % 2097153 - 1048576, 1048576)), str(Fraction(b % 2097153 - 1048576, 1048576))


if __name__ == '__main__':
    target = Path(__file__).with_suffix('.tsv')
    target.write_text('# Generated by numeric_reference.py; mpmath 1.4.1; 60 decimal digits; SplitMix64 seed 0x5ca1a7\n'
                      + ''.join('\t'.join(row) + '\n' for row in rows()))
    Path(__file__).with_name('numeric_infinity.tsv').write_text(
        '# Generated from elementary_reference.txt by numeric_reference.py\n'
        + ''.join('\t'.join(row) + '\n' for row in infinity_rows()))
    Path(__file__).with_name('numeric_seeds.tsv').write_text(
        '# Generated SplitMix64 first points by numeric_reference.py\n'
        + ''.join('\t'.join(row) + '\n' for row in seed_rows()))
