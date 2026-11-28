"""Scalar, exact numbers, records and objects through the Python client (the default core).

Run with `pixi run python-test` (the core must be built: `pixi run build-core`).
"""

import ctypes
from fractions import Fraction
import gc
from pathlib import Path
import sys
import threading
import unittest

import judgment
from judgment import (
    Budget, ClassCase, ExactPoint, ExactValue, FilterConfig, GuardDecision, JudgmentError, LibErrorKind, LiteralImpl,
    LiteralOp, FilterVerdict, LiteralValue, NativeNames, NumericValue, ProfileLevel, PolyTerm, PolyValue, Reified,
    ScalarAtom, ScalarRelation, Session, TransferResult, build_library, build_scalar, build_scalar_poly, class_split,
    decide, default_context, evaluate, identity, implies, is_generic, literal_facts, refute, reify, session, to_guard,
    transfer,
)
from judgment import _core

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'docs' / 'examples' / 'python'))
from arithmetic_theory import arithmetic_theory  # noqa: E402

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)  # the tests compare 10,000-digit integers with their decimal text


def live_objects():
    n = ctypes.c_int64(0)
    f = _core._lib.jd_debug_live_objects
    f.argtypes = [ctypes.c_void_p]
    f.restype = ctypes.c_int32
    assert f(ctypes.byref(n)) == 0
    return n.value


def has_store():
    return hasattr(_core._lib, 'jd_library_open')


BIG = [0, 1, -1, 7, -7, 255, 256, -256, 2 ** 31, 2 ** 63 - 1, -2 ** 63, 2 ** 63, -2 ** 63 - 1, 2 ** 64, -2 ** 64,
       10 ** 40 + 1, 10 ** 10000 + 7, -(10 ** 10000)]


class ExactNumbers(unittest.TestCase):
    """apn `Integer` and `Rational` arguments: any Python int, and Fraction, cross exactly."""

    @classmethod
    def setUpClass(cls):
        cls.s = Session()
        cls.theory = arithmetic_theory(cls.s)
        cls.q = cls.theory.rational

    def test_integers_of_any_size_round_trip(self):
        for n in BIG:
            with self.subTest(n=n if abs(n) < 2 ** 70 else f'{len(str(n))} digits'):
                by_value = self.q.number(n)
                by_text = self.q.number(str(n))
                self.assertTrue(by_value.same_as(by_text))

    def test_machine_and_apn_integers_give_equal_terms(self):
        # The Python client offers `number(Integer)` for every int ([python_shadowed]): it must build the same term
        # as `number(Int)` wherever both apply, and `rational(Integer, Integer)` the same as `rational(Int, Int)`.
        api = judgment._api
        number_int = _core._fn('jd_arithmetic_number_int', [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int64,
                                                              ctypes.c_void_p, ctypes.c_void_p])
        rational_int = _core._fn('jd_arithmetic_rational_int_int', [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int64,
                                                                     ctypes.c_int64, ctypes.c_void_p, ctypes.c_void_p])
        for n in [0, 1, -1, 12345, -2 ** 63, 2 ** 63 - 1]:
            h, err = ctypes.c_uint64(0), ctypes.c_int64(0)
            _core._check(number_int(self.s._id, self.q._h, n, ctypes.byref(h), ctypes.byref(err)), err)
            by_int = _core._wrap(api.Expr, self.s, h.value)
            self.assertTrue(by_int.same_as(self.q.number(n)), n)
        for a, b in [(1, 2), (-10, -12), (3, -9), (0, 5), (2 ** 63 - 1, 3)]:
            h, err = ctypes.c_uint64(0), ctypes.c_int64(0)
            _core._check(rational_int(self.s._id, self.q._h, a, b, ctypes.byref(h), ctypes.byref(err)), err)
            by_int = _core._wrap(api.Expr, self.s, h.value)
            self.assertTrue(by_int.same_as(self.q.rational(a, b)), (a, b))

    def test_number_dispatches_by_range(self):
        # `number(Int)` builds symbolic numerals on a profile without literals; `number(Integer)` refuses there.
        s = Session()
        T = s.declare_type('N.T')
        zero, one = s.symbol('N.zero', T), s.symbol('N.one', T)
        add = s.symbol('N.add', judgment.arrow(T, judgment.arrow(T, T)))
        mul = s.symbol('N.mul', judgment.arrow(T, judgment.arrow(T, T)))
        n = s.arithmetic(T, zero, one, add, mul)
        self.assertEqual(n.number(3).format(), '3')          # number(Int): a symbolic numeral
        with self.assertRaises(JudgmentError) as caught:
            judgment._api._Arithmetic_number_0(n, 3)          # what the [python_shadowed] rule called before
        self.assertEqual(caught.exception.kind, LibErrorKind.UNSUPPORTED)
        with self.assertRaises(JudgmentError) as caught:
            n.number(2 ** 63)            # beyond Int64: number(Integer), which needs literals
        self.assertEqual(caught.exception.kind, LibErrorKind.UNSUPPORTED)

    def test_rationals_are_reduced(self):
        self.assertTrue(self.q.rational(-10, -12).same_as(self.q.rational(5, 6)))
        self.assertTrue(self.q.rational(10 ** 50, 10 ** 49).same_as(self.q.number(10)))
        big = self.q.rational(10 ** 5000 + 1, 3)
        self.assertTrue(big.same_as(self.q.rational(2 * (10 ** 5000 + 1), 6)))
        with self.assertRaises(JudgmentError):
            self.q.rational(1, 0)

    def test_polynomials_take_rationals(self):
        p = self.theory.polynomial
        x = p.indeterminate(0)
        self.assertTrue(p.polynomial([-1, 0, 1]).same_as((x + 1) * (x - 1)))
        self.assertTrue(p.polynomial([Fraction(1, 2), Fraction(0), 2]).same_as(
            p.polynomial([Fraction(2, 4), 0, Fraction(4, 2)])))
        p.polynomial([Fraction(10 ** 60, 7)])

    def test_wrong_types_raise_type_error(self):
        for bad in (1.5, '7', None, True):
            with self.assertRaises(TypeError):
                self.q.rational(bad, 1)
        with self.assertRaises(TypeError):
            self.theory.polynomial.polynomial(['a'])
        with self.assertRaises(TypeError):
            self.theory.polynomial.polynomial([1.0])


class Records(unittest.TestCase):
    """Records are plain values with the facade's fields, constants, comparison and text."""

    def test_constants_and_equality(self):
        self.assertEqual(ProfileLevel.FOUNDATION, ProfileLevel(1))
        self.assertNotEqual(ProfileLevel.FOUNDATION, ProfileLevel.EXACT_ARITHMETIC)
        self.assertEqual(ProfileLevel.ALL.code, 9)
        self.assertEqual(GuardDecision.HOLDS, GuardDecision(0))
        self.assertEqual(judgment.FilterVerdict.REFUTED, 1)
        with self.assertRaises(TypeError):
            hash(ProfileLevel.FOUNDATION)  # Equatable, not Hashable

    def test_defaults_match_the_facade(self):
        c = FilterConfig()
        self.assertEqual((c.seed, c.random_points, c.scales, c.precision, c.max_precision, c.max_undecided_fraction),
                         (0x5CA1A7, 256, [1, 4, 16], 80, 320, 0.1))
        self.assertIsNot(FilterConfig().scales, FilterConfig().scales)  # a fresh list per call
        v = ExactValue(Fraction(1, 2))
        self.assertEqual((v.re, v.im, v.pi_re, v.pi_im, v.roots), (Fraction(1, 2), 0, 0, 0, []))
        self.assertEqual(ExactPoint().assignment, [])
        self.assertIn('re=Fraction(1, 2)', repr(v))

    def test_literal_values(self):
        self.assertEqual(str(LiteralValue(3)), str(LiteralValue(3)))
        self.assertTrue(LiteralValue(3).is_integer())
        self.assertEqual(LiteralValue(Fraction(1, 2)).rational(), Fraction(1, 2))
        poly = PolyValue([PolyTerm([(0, 2)], Fraction(1, 3)), PolyTerm([], -1)])
        lit = LiteralValue(poly)
        self.assertTrue(lit.is_polynomial())
        self.assertEqual(lit.polynomial(), poly)
        for v in (LiteralValue(10 ** 30), LiteralValue(Fraction(-5, 7)), lit):
            self.assertIsInstance(str(v), str)
            self.assertTrue(str(v))
        with self.assertRaises(TypeError):
            LiteralValue(0.5)
        with self.assertRaises(ValueError):
            LiteralValue(3).polynomial()
        self.assertEqual(LiteralValue(3).rational(), Fraction(3))   # as the kernel: the integer as a rational
        with self.assertRaises(ValueError):
            lit.rational()

    def test_kernel_codes(self):
        self.assertEqual(LiteralImpl.EXACT_INTEGER, LiteralImpl(1))
        self.assertEqual(LiteralOp.ADD.code, 2)
        self.assertEqual(str(LiteralOp.ADD), str(LiteralOp(2)))


class Scalar(unittest.TestCase):
    """Scalar's profile builders, sessions and objects."""

    @classmethod
    def setUpClass(cls):
        cls.budget = Budget(10_000_000)
        cls.profile = build_scalar(cls.budget, ProfileLevel.FOUNDATION)

    def test_one_call_at_a_time_on_a_budget(self):
        b = Budget(10_000_000)
        b._lock.acquire()                # as another thread's call holds it
        try:
            with self.assertRaises(JudgmentError) as caught:
                build_scalar(b, ProfileLevel.FOUNDATION)
            self.assertEqual(caught.exception.kind, LibErrorKind.BUSY)
            self.assertEqual(b.remaining, 10_000_000)
        finally:
            b._lock.release()
        build_scalar(b, ProfileLevel.FOUNDATION)        # released: usable again
        self.assertLess(b.remaining, 10_000_000)

    def test_budget_is_charged_and_written_back(self):
        self.assertLess(self.budget.remaining, 10_000_000)
        b = Budget(10)
        with self.assertRaises(JudgmentError) as caught:
            build_scalar(b, ProfileLevel.FOUNDATION)
        self.assertEqual(caught.exception.kind, LibErrorKind.LIMIT)
        self.assertLessEqual(b.remaining, 10)
        with self.assertRaises(TypeError):
            build_scalar(10, ProfileLevel.FOUNDATION)
        with self.assertRaises(OverflowError):
            build_scalar(Budget(-1), ProfileLevel.FOUNDATION)

    def test_profile_and_session(self):
        p = self.profile
        self.assertFalse(p.has_literal_kind())
        self.assertEqual(len(p.definitions()), 8)
        self.assertEqual(len(p.theorems()), 8)
        s = session(p, ['x'], work=1_000_000)
        default_context(s)
        t = p.scalar_type(s)
        self.assertTrue(str(t))
        with self.assertRaises(JudgmentError):
            p.constant(s, 'no.such.constant')
        with self.assertRaises(TypeError):
            p.constant(t, 'x')  # the session argument must be a Session

    def test_objects_are_freed_and_movable_not_copyable(self):
        import copy
        gc.collect()
        before = live_objects()
        p = build_scalar(Budget(10_000_000), ProfileLevel.FOUNDATION)
        self.assertEqual(live_objects(), before + 1)
        with self.assertRaises(TypeError):
            copy.copy(p)
        del p
        gc.collect()
        self.assertEqual(live_objects(), before)

    def test_native_names_copy_is_a_new_object(self):
        n = NativeNames()
        n.add('type', 'bool', 'HOL.bool')
        m = n.copy()
        n.add('type', 'nat', 'Nat.nat')
        self.assertEqual((len(n), len(m)), (2, 1))
        self.assertEqual(m.full('type', 'bool'), 'HOL.bool')
        with self.assertRaises(JudgmentError):
            m.full('type', 'nat')

    def test_a_freed_object_is_bad_handle(self):
        n = NativeNames()
        n._fin()       # release it as the finalizer would
        with self.assertRaises(JudgmentError) as caught:
            n.full('type', 'x')
        self.assertEqual(caught.exception.kind, LibErrorKind.BAD_HANDLE)

    def test_one_call_at_a_time_on_an_object(self):
        n = NativeNames()
        for i in range(200):
            n.add('type', f't{i}', f'T.t{i}')
        outcomes, stop = [], threading.Event()

        def hammer():
            while not stop.is_set():
                try:
                    n.full('type', 't7')
                    outcomes.append('ok')
                except JudgmentError as e:
                    outcomes.append(e.kind)

        threads = [threading.Thread(target=hammer) for _ in range(4)]
        for t in threads:
            t.start()
        for _ in range(300):
            len(n)           # non-raising: waits out a busy object
        stop.set()
        for t in threads:
            t.join()
        self.assertTrue(set(outcomes) <= {'ok', LibErrorKind.BUSY}, set(outcomes))
        self.assertIn('ok', outcomes)

    def test_the_store_is_refused_without_its_variant(self):
        if has_store():
            self.skipTest('this core is the Store variant')
        calls = [lambda: judgment.Library.open('/nonexistent'),
                 lambda: judgment.Library.create('/nonexistent', 'none'),
                 lambda: judgment.Article.open('/nonexistent'),
                 lambda: judgment.Identity.from_hex('0' * 64),
                 lambda: judgment.Article.write('/nonexistent', [], judgment.Budget(100)),
                 lambda: judgment.write_article('/nonexistent', [], judgment.Budget(100))]
        for call in calls:
            with self.assertRaises(JudgmentError) as caught:
                call()
            self.assertEqual(caught.exception.kind, LibErrorKind.UNSUPPORTED)


class Literals(unittest.TestCase):
    """`Session.literal` and `literal_kind` take the kernel's literal values and codes."""

    @classmethod
    def setUpClass(cls):
        cls.profile = build_scalar(Budget(100_000_000), ProfileLevel.EXACT_ARITHMETIC)
        cls.poly = build_scalar_poly(cls.profile, Budget(200_000_000))
        cls.s = session(cls.profile, work=10_000_000)

    def test_literal(self):
        kind = self.profile.literal_kind(self.s)
        half = self.s.literal(kind, LiteralValue(Fraction(1, 2)))
        again = self.s.literal(kind, LiteralValue(Fraction(2, 4)))
        self.assertTrue(half.same_as(again))
        self.assertIn('1/2', half.format())
        big = self.s.literal(kind, LiteralValue(10 ** 100))
        self.assertIn(str(10 ** 100), big.format())

    def test_numeric_evaluation_decision_and_filter(self):
        p = self.profile
        s = session(p, ['x'], work=100_000_000)
        half = s.literal(p.literal_kind(s), LiteralValue(Fraction(1, 2)))
        plus, one = p.constant(s, 'plus'), p.constant(s, 'one')
        x = s.import_symbol('x')
        at = ExactPoint([(x, ExactValue(3))])
        value = evaluate(s, p, plus(x, half), at)
        self.assertEqual(value.kind, NumericValue.BALL)
        ball = value.ball
        self.assertLessEqual(abs(ball.real_mid - Fraction(7, 2)), ball.real_rad)   # an exact enclosure of 7/2
        self.assertLessEqual(abs(ball.imag_mid), ball.imag_rad)
        self.assertIsInstance(ball.real_rad, Fraction)
        self.assertEqual(decide(s, p, ScalarAtom(ScalarAtom.FINITE, [x]), at), GuardDecision.HOLDS)
        verdict = refute(s, p, plus(x, one), x, p.constant(s, 'finite')(x), [x])
        self.assertEqual(verdict.kind, FilterVerdict.REFUTED)
        self.assertTrue(verdict.witness.assignment[0][0].same_as(x))
        self.assertIsInstance(verdict.witness.assignment[0][1], ExactValue)
        passed = refute(s, p, plus(x, one), plus(one, x), p.constant(s, 'finite')(x), [x],
                        FilterConfig(random_points=8))
        self.assertNotEqual(passed.kind, FilterVerdict.REFUTED)
        other = Session()
        with self.assertRaises(JudgmentError) as caught:
            evaluate(s, p, other.prop('P'), at)       # another session's expression
        self.assertEqual(caught.exception.kind, LibErrorKind.WRONG_KERNEL)
        with self.assertRaises(JudgmentError) as caught:
            evaluate(s, p, x, ExactPoint([(other.prop('Q'), ExactValue())]))  # inside a value, too
        self.assertEqual(caught.exception.kind, LibErrorKind.WRONG_KERNEL)

    def test_build_library_borrows_its_polynomial_theory(self):
        # The facade takes `poly: Optional[PolyTheory]` by borrow: the core lends the object for the call and keeps
        # it, also when the call fails (G9), so a second call can use it again.
        poly = self.poly
        before = live_objects()
        for _ in range(2):
            try:
                build_library(self.profile, Budget(10), poly)
            except JudgmentError as e:
                self.assertNotEqual(e.kind, LibErrorKind.BAD_HANDLE)
        self.assertEqual(live_objects(), before)  # still there, nothing new
        self.assertNotEqual(poly._h, 0)

    def test_literal_kind_marshals_its_bindings_and_laws(self):
        t = self.profile.scalar_type(self.s)
        zero = self.s.literal(self.profile.literal_kind(self.s), LiteralValue(0))
        # Bindings without laws are refused by the facade; the call reaches it with every list decoded.
        with self.assertRaises(JudgmentError):
            self.s.literal_kind('k', LiteralImpl.EXACT_INTEGER, t, None, [(LiteralOp.ZERO, zero)], [], None)
        with self.assertRaises(TypeError):
            self.s.literal_kind('k', LiteralImpl.EXACT_INTEGER, t, None, [(zero, LiteralOp.ZERO)], [], None)

    def test_symbolic_helpers_and_sealed_snapshot(self):
        p = self.profile
        self.assertEqual((TransferResult.PROVED, TransferResult.NOT_EQUAL, TransferResult.UNSUPPORTED), (0, 1, 2))
        s = session(p, ['x'], work=50_000_000)
        x = s.import_symbol('x')
        tb = Budget(20_000_000)

        # is_generic works both with live session operands and with an empty operand list.
        fin_atom = ScalarAtom(ScalarAtom.FINITE, [x])
        self.assertTrue(is_generic(fin_atom))
        self.assertTrue(is_generic(ScalarAtom(ScalarAtom.FINITE, [])))
        self.assertFalse(is_generic(ScalarAtom(ScalarAtom.REAL, [x])))
        self.assertTrue(to_guard(s, p, fin_atom, tb).same_as(p.constant(s, 'finite')(x)))

        # class_split returns G1's 4 cases with a fixed direction witness only on case 3.
        cases = class_split(s, p, s.base(), x)
        self.assertEqual([c.code for c in cases], [0, 1, 2, 3])
        self.assertIsNone(cases[0].witness)
        self.assertIsNotNone(cases[3].witness)

        # literal_facts returns 4 checked domain steps.
        steps = literal_facts(s, p, Fraction(1, 2), tb)
        self.assertEqual(len(steps), 4)

        # sealed_snapshot lets Python open a Session over PolyTheory and run reify/identity.
        poly = self.poly
        ps = Session.open(poly.sealed_snapshot(), work=50_000_000)
        st = ps.import_type('scalar.Scalar')
        a, b = ps.symbol('a', st), ps.symbol('b', st)
        plus, times = poly.constant(ps, 'plus'), poly.constant(ps, 'times')
        lhs = times(a, plus(a, b))
        rhs = plus(times(a, a), times(a, b))
        reified = reify(ps, poly, ps.base(), lhs, tb)
        self.assertIsInstance(reified, Reified)
        self.assertEqual(len(reified.atoms), 2)
        eq_step = identity(ps, poly, ps.base(), lhs, rhs, tb)
        self.assertIsNotNone(eq_step)
        self.assertEqual(len(eq_step.hypotheses()), 0)
        self.assertIsNone(identity(ps, poly, ps.base(), a, b, tb))


if __name__ == '__main__':
    unittest.main()


class Loading(unittest.TestCase):
    """The loader refuses an older core clearly, and takes the Store variant only while it is current."""

    def test_an_older_core_is_an_import_error(self):
        import os
        import shutil
        import subprocess
        import tempfile
        cc = shutil.which('cc')
        if not cc:
            self.skipTest('no C compiler')
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 'old.c'
            src.write_text('unsigned int jd_abi_version(void) { return 2; }\n')
            lib = Path(d) / f'libold{_core._SHLIB_EXT}'
            subprocess.run([cc, '-shared', '-fPIC', str(src), '-o', str(lib)], check=True)
            env = dict(os.environ, JUDGMENT_CORE=str(lib))
            r = subprocess.run([sys.executable, '-c', 'import judgment'], env=env, capture_output=True, text=True)
            self.assertNotEqual(r.returncode, 0)
            self.assertIn('ImportError', r.stderr)
            self.assertIn('ABI 2', r.stderr)
            self.assertNotIn('AttributeError', r.stderr)

    def test_the_store_variant_only_while_current(self):
        import tempfile
        import time
        with tempfile.TemporaryDirectory() as d:
            repo = Path(d)
            lib = repo / 'lib'
            (repo / 'build').mkdir()
            lib.mkdir()
            (repo / 'build' / 'judgment_store.stamp').write_text('k1\n')
            (lib / 'libjudgment.stamp').write_text('x\n')
            time.sleep(0.01)
            for name in (f'libjudgment_store{_core._SHLIB_EXT}', 'libjudgment_store.stamp'):
                (lib / name).write_text('x')
            (lib / 'libjudgment_store.packages.json').write_text('{"judgment_store": "k1"}')
            self.assertTrue(_core._store_is_current(repo, lib))
            (repo / 'build' / 'judgment_store.stamp').write_text('k2\n')   # the Store packages were rebuilt
            self.assertFalse(_core._store_is_current(repo, lib))
            (repo / 'build' / 'judgment_store.stamp').write_text('k1\n')
            time.sleep(0.01)
            (lib / 'libjudgment.stamp').write_text('y\n')                 # the default core is newer
            self.assertFalse(_core._store_is_current(repo, lib))

    def test_an_unknown_store_kind_is_still_a_store_error(self):
        e = judgment.StoreError(99, 'a new kind')
        self.assertEqual(e.kind, 99)
        self.assertEqual(str(e), 'UNKNOWN: a new kind')
