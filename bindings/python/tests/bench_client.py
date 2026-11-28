"""Measure the Python client: import time, per-call cost, and memory per session.

    PYTHONPATH=bindings/python python bindings/python/tests/bench_client.py

Each facade `Session` holds its own workspace (about 35 MB), so programs that
create many sessions should reuse them or let them go.
"""

import gc
import os
import resource
import subprocess
import sys
import time


def import_time():
    code = 'import time; t = time.perf_counter(); import judgment; print(time.perf_counter() - t)'
    runs = [float(subprocess.run([sys.executable, '-c', code], capture_output=True, text=True, check=True,
                                 env=os.environ).stdout) for _ in range(3)]
    return min(runs)


def per_call(fn, n):
    fn()
    t = time.perf_counter()
    for _ in range(n):
        fn()
    return (time.perf_counter() - t) / n * 1e6


def rss_mb():
    with open('/proc/self/statm') as f:
        return int(f.read().split()[1]) * os.sysconf('SC_PAGE_SIZE') / 1e6


def scalar():
    """Scalar through the core: the value encoding's cost on top of each call."""
    from fractions import Fraction
    from judgment import Budget, ExactPoint, ExactValue, LiteralValue, ProfileLevel, build_scalar, evaluate, refute, session
    t = time.perf_counter()
    profile = build_scalar(Budget(100_000_000), ProfileLevel.EXACT_ARITHMETIC)
    print(f'build_scalar(X2):                         {time.perf_counter() - t:6.2f} s')
    s = session(profile, ['x'], work=100_000_000)
    half = s.literal(profile.literal_kind(s), LiteralValue(Fraction(1, 2)))
    plus, one, x = profile.constant(s, 'plus'), profile.constant(s, 'one'), s.import_symbol('x')
    at = ExactPoint([(x, ExactValue(3))])
    term = plus(x, half)
    print(f'Session.literal (a rational value in):    {per_call(lambda: s.literal(profile.literal_kind(s), LiteralValue(Fraction(1, 3))), 500):6.2f} us')
    print(f'evaluate (a point in, a ball out):        {per_call(lambda: evaluate(s, profile, term, at), 100):6.2f} us')
    guard = profile.constant(s, 'finite')(x)
    print(f'refute (a verdict out):                   {per_call(lambda: refute(s, profile, plus(x, one), x, guard, [x]), 20):6.2f} us')


def store():
    """The Store's import through the core, when the core is the Store variant and a library is given."""
    from judgment import Budget, Library, Session
    from judgment import _core
    path = os.environ.get('JUDGMENT_EXAMPLE_LIBRARY')
    if not path or not hasattr(_core._lib, 'jd_library_open'):
        print('import_theorem: skipped (needs the Store variant and JUDGMENT_EXAMPLE_LIBRARY)')
        return
    lib = Library.open(path)
    snap = lib.profile_snapshot(Budget(10_000_000))
    # A theorem is imported once per session: time a fresh session with and without the import.
    opened = per_call(lambda: Session.open(snap), 20)
    both = per_call(lambda: Session.open(snap).import_theorem(lib, "pairs.both"), 20)
    print(f'Session.import_theorem (a library claimed): {both - opened:6.2f} us (Session.open: {opened:.0f} us)')
    print(f'Library.find (a record out):              {per_call(lambda: lib.find("pairs.both"), 2000):6.2f} us')


def main():
    print(f'import judgment: {import_time() * 1e3:.0f} ms (loads libjudgment.so and checks its identity)')
    from judgment import Session, implies
    s = Session()
    P, Q = s.prop('P'), s.prop('Q')
    PQ = P & Q
    proof = s.theorem('t', implies(P, P))
    print(f'Expr.format (one argument-free call):     {per_call(PQ.format, 20000):6.2f} us')
    print(f'P & Q (one handle in, one handle out):    {per_call(lambda: P & Q, 5000):6.2f} us')
    print(f'Proof.select("t") (dispatched overload):  {per_call(lambda: proof.select("t"), 5000):6.2f} us')
    print(f'Session.work_remaining (non-raising):     {per_call(s.work_remaining, 20000):6.2f} us')
    scalar()
    store()
    gc.collect()
    before = rss_mb()
    sessions = [Session() for _ in range(20)]
    for x in sessions:
        x.prop('P')
    after = rss_mb()
    print(f'memory per Session: {(after - before) / 20:.1f} MB (20 sessions; peak RSS '
          f'{resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024:.0f} MB)')


if __name__ == '__main__':
    main()
