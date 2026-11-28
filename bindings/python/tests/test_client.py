"""The Python client over the prebuilt core: refusals, handles, threads, dispatch and Python semantics.

Run with `pixi run python-test` (the core must be built: `pixi run build-core`).
"""

import ctypes
import gc
import threading
import unittest

import judgment
from judgment import (
    ErrorKind, JudgmentError, LibErrorKind, Session, StopSignal, TypeData, ExprData, TacticData, arrow, implies,
)
from judgment import _core


def live_handles(session):
    n = ctypes.c_int64(0)
    f = _core._lib.jd_debug_live_handles
    f.argtypes = [ctypes.c_uint64, ctypes.c_void_p]
    f.restype = ctypes.c_int32
    assert f(session._id, ctypes.byref(n)) == 0
    return n.value


def live_sessions():
    n = ctypes.c_int64(0)
    f = _core._lib.jd_debug_live_sessions
    f.argtypes = [ctypes.c_void_p]
    f.restype = ctypes.c_int32
    f(ctypes.byref(n))
    return n.value


class Refusals(unittest.TestCase):
    """Refusals arrive as `JudgmentError` with the facade's kinds and messages."""

    def test_kernel_refusal_keeps_its_kernel_kind(self):
        # As in the facade (tests/library/judgment_shell/test_kernel_kind.mojo): a KERNEL refusal carries the kernel
        # kind of its cause, and the error's text names it as the Mojo LibError writes it.
        s = Session()
        s.prop('P')
        with self.assertRaises(JudgmentError) as caught:
            s.prop('P')
        e = caught.exception
        self.assertEqual(e.kind, LibErrorKind.KERNEL)
        self.assertEqual(e.kernel_kind, ErrorKind.NAME_CLASH)
        self.assertEqual(e.kernel_kind.name, 'NAME_CLASH')
        self.assertTrue(str(e).startswith('KERNEL(NAME_CLASH): '), str(e))
        T = s.declare_type('T')
        with self.assertRaises(JudgmentError) as caught:
            s.declare_type('T')
        self.assertEqual(caught.exception.kernel_kind, ErrorKind.NAME_CLASH)
        U = s.declare_type('U')
        f, u = s.symbol('f', arrow(T, T)), s.symbol('u', U)
        with self.assertRaises(JudgmentError) as caught:
            f(u)                                   # applied to an argument of another type
        self.assertEqual(caught.exception.kind, LibErrorKind.KERNEL)
        self.assertEqual(caught.exception.kernel_kind, ErrorKind.ILL_TYPED)

    def test_library_kinds_carry_no_kernel_kind(self):
        s = Session()
        T = s.declare_type('T')
        K = s.type_constructor('K', 1)
        with self.assertRaises(JudgmentError) as caught:
            K.apply([T, T])
        self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)
        self.assertIsNone(caught.exception.kernel_kind)

    def test_library_kinds(self):
        s = Session()
        P, Q = s.prop('P'), s.prop('Q')
        proof = s.theorem('t', implies(P, Q))
        with self.assertRaises(JudgmentError) as caught:
            proof.select('missing')
        self.assertEqual(caught.exception.kind, LibErrorKind.NO_MATCH)
        h = proof.intro('h')
        with self.assertRaises(JudgmentError) as caught:
            proof.left(h)
        self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)
        with self.assertRaises(JudgmentError) as caught:
            proof.finish()
        self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)

    def test_another_sessions_object_is_wrong_kernel(self):
        s, other = Session(), Session()
        P, R = s.prop('P'), other.prop('R')
        with self.assertRaises(JudgmentError) as caught:
            P & R
        self.assertEqual(caught.exception.kind, LibErrorKind.WRONG_KERNEL)

    def test_a_freed_handle_is_bad_handle(self):
        s = Session()
        P = s.prop('P')
        proof = s.theorem('t', implies(P, P))
        proof._fin.detach()
        _core._handle_free(s._id, proof._h)  # as if the slot had been released behind the object
        with self.assertRaises(JudgmentError) as caught:
            proof.intro('h')
        self.assertEqual(caught.exception.kind, LibErrorKind.BAD_HANDLE)

    def test_an_empty_list_names_no_session(self):
        from judgment import ArithmeticLaws
        with self.assertRaises(JudgmentError) as caught:
            ArithmeticLaws([])
        self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)


class PythonSemantics(unittest.TestCase):
    def test_eq_builds_an_equation_and_has_no_truth_value(self):
        s = Session()
        T = s.declare_type('T')
        x = s.symbol('x', T)
        equation = x == x
        self.assertEqual(type(equation).__name__, 'Expr')
        self.assertEqual(equation.format(), 'x = x')
        with self.assertRaises(TypeError):
            bool(equation)
        with self.assertRaises(TypeError):
            hash(x)
        # Identity of expressions: same_as compares canonical nodes in the owning session.
        self.assertTrue(x.same_as(x))
        self.assertFalse(x.same_as(equation))

    def test_dispatch_by_type(self):
        s = Session()
        P, Q = s.prop('P'), s.prop('Q')
        proof = s.theorem('t', implies(P & Q, P))
        h = proof.intro()                      # the default name
        self.assertEqual(proof.select('t').target().format(), 'P')
        proof.exact(proof.left(h))             # exact(Step)
        fact = proof.finish()
        with self.assertRaises(TypeError):
            proof.exact(42)                    # no overload takes an int
        self.assertIn('⊢', str(fact))

    def test_operators_and_reflected_operators(self):
        s = Session()
        T = s.declare_type('T')
        zero, one = s.symbol('zero', T), s.symbol('one', T)
        binary = judgment.arrow(T, judgment.arrow(T, T))
        add, mul = s.symbol('add', binary), s.symbol('mul', binary)
        s.arithmetic(T, zero=zero, one=one, add=add, mul=mul)
        x = s.symbol('x', T)
        self.assertEqual((2 * x + x ** 2).format(), '2 * x + x**2')

    def test_keyword_and_default_arguments(self):
        s = Session(work=500000)
        P = s.prop('P')
        proof = s.theorem('t', implies(P, P))
        h = proof.intro(name='assumption', fresh=False)
        proof.exact(h)
        self.assertEqual(proof.finish().axioms(), [])

    def test_data_values_belong_to_no_session(self):
        t = TypeData.arrow(TypeData.name('A'), TypeData.prop())
        e = ExprData.forall('x', TypeData.name('A'), ExprData.name('p'))
        self.assertEqual(t.format(), 'A → Prop')
        self.assertIn('∀', e.format())
        tactic = TacticData.intro('h').then(TacticData.assumption())
        self.assertIsNotNone(tactic)

    def test_stop_signal(self):
        stop = StopSignal()
        self.assertFalse(stop.requested())
        stop.request()
        self.assertTrue(stop.requested())


class ReviewRegressions(unittest.TestCase):
    """Cases the adversarial review found."""

    def setUp(self):
        self.s = Session()
        T = self.s.declare_type('T')
        self.T = T
        self.x = self.s.symbol('x', T)

    def test_six_or_more_call_arguments(self):
        s, T, x = self.s, self.T, self.x
        arrow = judgment.arrow
        sig = T
        for _ in range(7):
            sig = arrow(T, sig)
        f = s.symbol('f', sig)
        self.assertEqual(f(x, x, x, x, x, x, x).format(), 'f(x, x, x, x, x, x, x)')
        with self.assertRaises(TypeError):
            f(x, x, x, x, x, [x])

    def test_integers_are_range_checked(self):
        with self.assertRaises(OverflowError):
            Session(work=-1)
        with self.assertRaises(OverflowError):
            ExprData.integer(2 ** 64 + 9)
        self.assertEqual(ExprData.integer(-(2 ** 63)).format(), str(-(2 ** 63)))

    def test_lists_take_lists_and_tuples_only(self):
        s = self.s
        P = s.prop('P')
        identity = s.theorem('identity', judgment.implies(P, P))
        identity.exact(identity.intro('h'))
        fact = identity.finish()
        goal = s.theorem('t', P)
        with self.assertRaises(TypeError):                    # dispatched: a generator matches no overload
            goal.apply(fact, using=(y for y in []))
        goal.apply(fact, type_args=(), terms=[])              # tuples and lists are taken
        from judgment import ArithmeticLaws
        with self.assertRaises(TypeError):                    # one overload: refused, not silently drained
            ArithmeticLaws((e for e in [('law', fact)]))

    def test_errors_pickle_with_the_spec_signature(self):
        import copy
        import pickle
        e = JudgmentError(LibErrorKind.SHAPE, None, 'm')
        for f in (pickle.loads(pickle.dumps(e)), copy.copy(e)):
            self.assertEqual((f.kind, f.kernel_kind, f.message, str(f)), (e.kind, None, 'm', 'SHAPE: m'))

    def test_user_subclasses_do_not_replace_the_bound_types(self):
        class Session(judgment.Session):  # noqa: F811
            pass
        fork = judgment.Session().fork()
        self.assertIs(type(fork), judgment.Session)

    def test_equality_with_an_unsupported_type_raises(self):
        with self.assertRaises(TypeError):
            self.x == 1.5
        with self.assertRaises(TypeError):
            self.x != 'x'


class CoordinatorReview(unittest.TestCase):
    """Cases from the coordinator's review of slice 3."""

    def test_frees_from_a_gc_on_another_thread_never_make_a_call_busy(self):
        s = Session()
        P = s.prop('P')
        base = live_handles(s)
        busy = []
        for _ in range(3):
            gc.disable()
            try:
                for _ in range(4000):
                    cycle = [P & P]
                    cycle.append(cycle)  # collectable only by the cyclic collector
                del cycle
                stop = threading.Event()
                started = threading.Event()

                def calls():
                    started.set()
                    while not stop.is_set():
                        try:
                            P.format()
                        except JudgmentError as e:
                            busy.append(e.kind)

                caller = threading.Thread(target=calls)
                caller.start()
                started.wait()
                collector = threading.Thread(target=gc.collect)  # the finalizers run on this thread
                collector.start()
                collector.join()
                stop.set()
                caller.join()
            finally:
                gc.enable()
        self.assertEqual(busy, [], 'an ordinary call saw BUSY because of another thread\'s garbage collection')
        P.format()  # drains the queued frees
        self.assertEqual(live_handles(s), base)

    def test_handles_do_not_pickle_and_copies_are_the_same_object(self):
        import copy
        import pickle
        s = Session()
        P = s.prop('P')
        with self.assertRaises(TypeError):
            pickle.dumps(P)
        with self.assertRaises(TypeError):
            pickle.dumps(s)
        self.assertIs(copy.copy(P), P)
        self.assertIs(copy.deepcopy([P])[0], P)

    def test_kernel_error_kinds_are_constants(self):
        from judgment import ErrorKind
        self.assertEqual(ErrorKind.NAME_CLASH, ErrorKind(9, 'NAME_CLASH'))
        self.assertEqual(ErrorKind.ILL_TYPED.code, 1)

    def test_a_forked_child_refuses_calls(self):
        import os
        s = Session()
        P = s.prop('P')
        pid = os.fork()
        if pid == 0:
            try:
                P.format()
                os._exit(1)
            except RuntimeError:
                os._exit(0)
            except BaseException:
                os._exit(2)
        _, status = os.waitpid(pid, 0)
        self.assertEqual(os.waitstatus_to_exitcode(status), 0)
        self.assertEqual(P.format(), 'P')  # the parent is unaffected

    def test_integers_through_index(self):
        class Two:
            def __index__(self):
                return 2

        self.assertEqual(ExprData.integer(Two()).format(), '2')


class Lifetimes(unittest.TestCase):
    def test_objects_keep_their_session_and_free_their_handles(self):
        before = live_sessions()
        s = Session()
        P = s.prop('P')
        base = live_handles(s)
        exprs = [P & P for _ in range(100)]
        self.assertEqual(live_handles(s), base + 100)
        del exprs
        gc.collect()
        self.assertEqual(live_handles(s), base)
        del s
        gc.collect()
        self.assertEqual(live_sessions(), before + 1)  # P keeps its session alive
        self.assertEqual(P.format(), 'P')
        del P
        gc.collect()
        self.assertEqual(live_sessions(), before)


class Threads(unittest.TestCase):
    def test_one_call_at_a_time_and_busy(self):
        s = Session()
        P = s.prop('P')
        counts = {'ok': 0, 'busy': 0}
        lock = threading.Lock()

        def work():
            for _ in range(500):
                try:
                    P & P
                    k = 'ok'
                except JudgmentError as e:
                    self.assertEqual(e.kind, LibErrorKind.BUSY)
                    k = 'busy'
                with lock:
                    counts[k] += 1

        threads = [threading.Thread(target=work) for _ in range(4)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(counts['ok'] + counts['busy'], 2000)
        self.assertGreater(counts['ok'], 0)

    def test_non_raising_methods_wait_on_a_busy_session(self):
        s = Session()
        P = s.prop('P')
        stop = threading.Event()

        def hammer():
            while not stop.is_set():
                try:
                    P & P
                except JudgmentError:
                    pass

        t = threading.Thread(target=hammer)
        t.start()
        try:
            for _ in range(200):
                self.assertGreater(s.work_remaining(), 0)  # non-raising: waits out BUSY
        finally:
            stop.set()
            t.join()

    def test_frees_from_another_thread_while_busy_are_released(self):
        s = Session()
        P = s.prop('P')
        base = live_handles(s)
        made = [P & P for _ in range(300)]
        stop = threading.Event()

        def hammer():
            while not stop.is_set():
                try:
                    P.format()
                except JudgmentError:
                    pass

        t = threading.Thread(target=hammer)
        t.start()
        del made
        gc.collect()
        stop.set()
        t.join()
        P.format()  # the session's next call releases the queued frees
        self.assertEqual(live_handles(s), base)

    def test_fetch_mathlib_is_exported(self):
        self.assertTrue(callable(judgment.fetch_mathlib))


if __name__ == '__main__':
    unittest.main()
