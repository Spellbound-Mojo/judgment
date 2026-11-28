"""Reference computations of the scalar profile's elementary functions.

Every function is computed from its defining formula on the theory page
(docs/content/theory/elementary.md), with mpmath at 60 digits: the
principal logarithm (argument in (-pi, pi]), the principal square root
exp(log(z)/2), and the exponential. Nothing here calls mpmath's own
inverse trigonometric or hyperbolic functions, whose branch conventions
are mpmath's, not ours.

It prints three tables that the theory page reproduces, and against which
`scalar`'s numeric semantics and the profile behavior
checklist are compared:

1. values on each branch cut, with the side each value agrees with;
2. values at branch points and special points;
3. limits along rays to infinity, classified as a finite value, a directed
   infinity D(direction), complex infinity CINF, or indeterminate IND.

Run from the repository root:

    pixi run -e reference reference
"""
import mpmath as mp

mp.mp.dps = 60
I = mp.mpc(0, 1)
PI = mp.pi


def log(z):
    z = mp.mpc(z)
    return mp.log(z)            # principal: arg in (-pi, pi]


def sqrt(z):
    z = mp.mpc(z)
    return mp.mpc(0) if z == 0 else mp.exp(log(z) / 2)


def exp(z): return mp.exp(mp.mpc(z))
def sin(z): return (exp(I * z) - exp(-I * z)) / (2 * I)
def cos(z): return (exp(I * z) + exp(-I * z)) / 2
def tan(z): return sin(z) / cos(z)
def cot(z): return cos(z) / sin(z)
def sec(z): return 1 / cos(z)
def csc(z): return 1 / sin(z)
def sinh(z): return (exp(z) - exp(-z)) / 2
def cosh(z): return (exp(z) + exp(-z)) / 2
def tanh(z): return sinh(z) / cosh(z)
def coth(z): return cosh(z) / sinh(z)
def sech(z): return 1 / cosh(z)
def csch(z): return 1 / sinh(z)
def arcsin(z): return -I * log(I * z + sqrt(1 - mp.mpc(z) ** 2))
def arccos(z): return PI / 2 - arcsin(z)
def arctan(z): return (I / 2) * (log(1 - I * z) - log(1 + I * z))
def arccot(z): return PI / 2 if z == 0 else arctan(1 / mp.mpc(z))
def arcsec(z): return arccos(1 / mp.mpc(z))
def arccsc(z): return arcsin(1 / mp.mpc(z))
def arcsinh(z): return log(z + sqrt(mp.mpc(z) ** 2 + 1))
def arccosh(z): return log(z + sqrt(mp.mpc(z) + 1) * sqrt(mp.mpc(z) - 1))
def arctanh(z): return (log(1 + mp.mpc(z)) - log(1 - mp.mpc(z))) / 2
def arccoth(z): return I * PI / 2 if z == 0 else arctanh(1 / mp.mpc(z))
def arcsech(z): return arccosh(1 / mp.mpc(z))
def arccsch(z): return arcsinh(1 / mp.mpc(z))


FUNCTIONS = dict(
    exp=exp, log=log, sqrt=sqrt, sin=sin, cos=cos, tan=tan, cot=cot, sec=sec, csc=csc,
    sinh=sinh, cosh=cosh, tanh=tanh, coth=coth, sech=sech, csch=csch,
    arcsin=arcsin, arccos=arccos, arctan=arctan, arccot=arccot, arcsec=arcsec, arccsc=arccsc,
    arcsinh=arcsinh, arccosh=arccosh, arctanh=arctanh, arccoth=arccoth, arcsech=arcsech, arccsch=arccsch,
)

# A point on each piece of each cut: (function, point on the cut, direction of approach "above" = +i, "right" = +1).
CUTS = [
    ('log', -2, 'i'), ('sqrt', -2, 'i'),
    ('arcsin', 2, 'i'), ('arcsin', -2, 'i'), ('arccos', 2, 'i'), ('arccos', -2, 'i'),
    ('arctan', 2 * I, 1), ('arctan', -2 * I, 1),
    ('arccot', I / 2, 1), ('arccot', -I / 2, 1),
    ('arcsec', mp.mpf(1) / 2, 'i'), ('arcsec', -mp.mpf(1) / 2, 'i'),
    ('arccsc', mp.mpf(1) / 2, 'i'), ('arccsc', -mp.mpf(1) / 2, 'i'),
    ('arcsinh', 2 * I, 1), ('arcsinh', -2 * I, 1),
    ('arccosh', mp.mpf(1) / 2, 'i'), ('arccosh', -mp.mpf(1) / 2, 'i'), ('arccosh', -2, 'i'),
    ('arctanh', 2, 'i'), ('arctanh', -2, 'i'),
    ('arccoth', mp.mpf(1) / 2, 'i'), ('arccoth', -mp.mpf(1) / 2, 'i'),
    ('arcsech', 2, 'i'), ('arcsech', -mp.mpf(1) / 2, 'i'), ('arcsech', -2, 'i'),
    ('arccsch', I / 2, 1), ('arccsch', -I / 2, 1),
]

POINTS = [
    ('log', 0), ('log', 1), ('log', -1), ('log', I), ('sqrt', 0), ('sqrt', -1), ('sqrt', I), ('sqrt', -I),
    ('exp', 0), ('exp', I * PI), ('sin', PI / 6), ('cos', PI / 3), ('tan', PI / 4),
    ('arcsin', 1), ('arcsin', -1), ('arccos', 1), ('arccos', -1), ('arctan', 1), ('arccot', 0),
    ('arcsec', 1), ('arcsec', -1), ('arccsc', 1), ('arccsc', -1),
    ('arcsinh', I), ('arcsinh', -I), ('arccosh', 1), ('arccosh', -1), ('arccosh', 0),
    ('arctanh', 0), ('arccoth', 0), ('arcsech', 1), ('arcsech', 0), ('arccsch', I),
]

DIRECTIONS = dict(
    plus_one=1, minus_one=-1, plus_i=I, minus_i=-I,
    q1=mp.exp(I * PI / 4), q2=mp.exp(3 * I * PI / 4), q3=mp.exp(-3 * I * PI / 4), q4=mp.exp(-I * PI / 4),
)

TOL = mp.mpf(10) ** -20
BIG = mp.mpf(10) ** 15


def show(z):
    z = mp.mpc(z)
    re, im = mp.nstr(z.real, 15), mp.nstr(z.imag, 15)
    return f'{re} + {im}i' if z.imag != 0 else re


def side(f, x, d):
    """Which side of the cut the value at x agrees with: 'above/right', 'below/left', or 'neither'."""
    eps = mp.mpf(10) ** -30
    step = I * eps if d == 'i' else eps
    at, plus, minus = f(x), f(x + step), f(x - step)
    plus_name, minus_name = ('above', 'below') if d == 'i' else ('right', 'left')
    if abs(at - plus) < mp.mpf(10) ** -10:
        return plus_name
    if abs(at - minus) < mp.mpf(10) ** -10:
        return minus_name
    return 'neither'


NICE = [mp.mpc(1), mp.mpc(-1), I, -I, (1 + I) / mp.sqrt(2), (-1 + I) / mp.sqrt(2),
        (-1 - I) / mp.sqrt(2), (1 - I) / mp.sqrt(2)]


def classify(f, theta):
    """The limit of f(r theta) as r -> infinity: a value, D(direction), CINF, or IND.

    The radii are r_k = 10**(30 * 2**k), k = 0..4, each evaluated with
    twice its number of digits of working precision. A value is unbounded when
    its modulus grows at every step and by a factor of at least 3 overall
    (logarithmic growth doubles per step). Its direction converges when the
    distances between consecutive unit vectors shrink to at most 0.6 of the
    previous one per step (logarithmic growth halves them), or vanish; the
    limit direction is then the nearest of the eight
    compass directions, which every function here reaches. A bounded value
    converges when consecutive values approach each other the same way.
    """
    values = []
    try:
        for k in range(5):
            exponent = 30 * 2 ** k
            # Formulas such as iz + sqrt(1 - z^2) cancel to about 1/z, so the
            # working precision grows with the radius: twice its digits.
            with mp.workdps(2 * exponent + 60):
                values.append(+f(mp.power(10, exponent) * theta))
    except (ZeroDivisionError, ValueError, OverflowError):
        return 'IND'
    moduli = [abs(v) for v in values]

    def converging(points):
        gaps = [abs(a - b) for a, b in zip(points, points[1:])]
        return gaps[-1] < mp.mpf(10) ** -12 or all(b <= a * mp.mpf("0.6") for a, b in zip(gaps, gaps[1:]))

    if all(a < b for a, b in zip(moduli, moduli[1:])) and moduli[-1] > 3 * moduli[0]:
        units = [v / m for v, m in zip(values, moduli)]
        if converging(units):
            nearest = min(NICE, key=lambda u: abs(u - units[-1]))
            return f'D({show(nearest)})' if abs(nearest - units[-1]) < mp.mpf(10) ** -2 else f'D({show(units[-1])})'
        return 'CINF'
    if converging(values):
        v = values[-1]
        return show(mp.mpc(mp.chop(v.real, TOL), mp.chop(v.imag, TOL)))
    return 'IND'


def at_complex_infinity(results):
    """The value at complex infinity: the common limit of every direction, if there is one."""
    if all(r == results[0] for r in results) and not results[0].startswith('D(') and results[0] != 'IND':
        return results[0]
    if all(r.startswith('D(') or r == 'CINF' for r in results):
        return 'CINF' if len(set(results)) > 1 or results[0] == 'CINF' else results[0]
    return 'IND'


# Theorem F-4 (2), (3): arcsin(sin z) = z and arctan(tan z) = z exactly on each function's range,
# whose boundary rays come from the cut closures.
# On a boundary ray, sin z and tan z are exactly on the inverse function's cut (real, respectively
# purely imaginary), but pi/2 is not exact in floating point, so the computed value carries a
# rounding-level component that would pick a side of the cut at random. `onto_cut` removes it.


def onto_cut(w):
    w = mp.mpc(w)
    return mp.mpc(mp.chop(w.real, mp.mpf(10) ** -40), mp.chop(w.imag, mp.mpf(10) ** -40))


IDENTITIES = [
    ('arcsin(sin z)', lambda z: arcsin(onto_cut(sin(z))), [PI / 2 - I, PI / 2 + I, -PI / 2 + I, -PI / 2 - I, mp.mpf(1) / 3 + 2 * I]),
    ('arctan(tan z)', lambda z: arctan(onto_cut(tan(z))), [PI / 2 + I, PI / 2 - I, -PI / 2 - I, -PI / 2 + I, mp.mpf(1) / 3 - 2 * I]),
]


# Definition W-1 at infinite exponents: for a finite nonzero base z, the limit of
# z^(r theta) = exp(r theta log z) as r -> infinity. The table lists the raw limit;
# the profile's value differs from it only at z = 1, where 1^Infinity is defined as
# indeterminate although the limit is 1 (the one exception, as arccot 0 is for arccot).
# The radii are scaled by sqrt(2): the classifier's radii 10**(30 * 2**k) are multiples of 4,
# so a rotation by a rational multiple of pi per unit (bases -2, i, 2i) would look constant.
POWER_BASES = [
    ('2', mp.mpc(2)), ('1/2', mp.mpc(mp.mpf(1) / 2)), ('-2', mp.mpc(-2)), ('-1/2', mp.mpc(mp.mpf(-1) / 2)),
    ('e', mp.mpc(mp.e)), ('i', I), ('2i', 2 * I), ('-1', mp.mpc(-1)), ('1', mp.mpc(1)),
]


def power_of(z):
    # sqrt(2) is computed here, at the classifier's working precision; a constant computed
    # beforehand would carry only 60 digits, and its product with 10**480 would alias again.
    return lambda w: exp(mp.mpc(w) * mp.sqrt(2) * log(z))


def main():
    import sys
    if sys.argv[1:] == ["--axiom-dag-tables"]:
        from axiom_tables import mojo_dag_source
        print(mojo_dag_source(), end="")
        return
    print('== values on branch cuts')
    for name, x, d in CUTS:
        f = FUNCTIONS[name]
        print(f'{name}({show(x)}) = {show(f(x))}   [agrees with the {side(f, x, d)} side]')
    print('== values at special points')
    for name, x in POINTS:
        try:
            value = show(FUNCTIONS[name](x))
        except (ZeroDivisionError, ValueError):
            value = 'pole or undefined in mpmath (see the theory page)'
        print(f'{name}({show(x)}) = {value}')
    print('== identities on boundary rays: holds (the composite returns z) or fails')
    for name, g, points in IDENTITIES:
        for z in points:
            print(f'{name} at z = {show(z)}: {"holds" if abs(g(z) - z) < mp.mpf(10) ** -30 else "fails"}')
    print('== limits along rays: f(r theta), r -> infinity')
    print('function ' + ' '.join(f'{d:>22}' for d in DIRECTIONS) + f'{"complex infinity":>22}')
    for name, f in FUNCTIONS.items():
        results = [classify(f, theta) for theta in DIRECTIONS.values()]
        print(f'{name:8} ' + ' '.join(f'{r:>22}' for r in results) + f'{at_complex_infinity(results):>22}')
    print('== general powers at infinite exponents: z^(r theta), r -> infinity (raw limits)')
    print('base     ' + ' '.join(f'{d:>22}' for d in DIRECTIONS) + f'{"complex infinity":>22}')
    for label, z in POWER_BASES:
        results = [classify(power_of(z), theta) for theta in DIRECTIONS.values()]
        print(f'{label:8} ' + ' '.join(f'{r:>22}' for r in results) + f'{at_complex_infinity(results):>22}')


if __name__ == '__main__':
    main()
