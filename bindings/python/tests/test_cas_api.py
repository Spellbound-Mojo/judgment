"""Public CAS support APIs through the Python client (inspection, claims/labels, shared-read objects).

Run with `pixi run python-test` (the core must be built: `pixi run build-core`).
"""

from fractions import Fraction
import ctypes
import threading
import unittest

from judgment import (
    Budget,
    ClaimTable,
    DependencyClass,
    EvidenceLabel,
    EvidenceLevel,
    ExprView,
    JudgmentError,
    LibErrorKind,
    LiteralValue,
    ProfileLevel,
    Session,
    TypeExprView,
    acu_operators,
    arrow,
    assume_claim,
    build_scalar,
    build_scalar_poly,
    compare,
    discharge,
    export_claims,
    expr_type,
    forall,
    inspect_dag,
    inspect_expr,
    inspect_type,
    label,
    lambda_,
    open_binder,
    open_binder_at,
    session,
)


class EvidenceCodeBoundaries(unittest.TestCase):
    classes = ('CORE', 'PROFILE_AXIOM', 'LITERAL_KIND', 'ACU', 'DEFINITION', 'THEOREM',
               'INSTANCE', 'IMPORTED_STATEMENT', 'EXTERNAL', 'CHECKER', 'UNCLASSIFIED')
    levels = ('CHECKED', 'UNCHECKED')

    def test_transport_constants_keep_codes_names_and_equality(self):
        for typ, names in ((DependencyClass, self.classes), (EvidenceLevel, self.levels)):
            for code, name in enumerate(names):
                value = getattr(typ, name)
                self.assertEqual(value.code, code)
                self.assertEqual(typ(code), value)
                self.assertEqual(str(value), name)

    def test_every_raw_byte_is_checked_by_the_core(self):
        from judgment import _api, _core
        for fn, names in ((_api._W_DependencyClass, self.classes), (_api._W_EvidenceLevel, self.levels)):
            for code in range(256):
                p, n, err = ctypes.c_int64(), ctypes.c_int64(), ctypes.c_int64()
                status = fn(bytes([code]), 1, ctypes.byref(p), ctypes.byref(n), ctypes.byref(err))
                if code < len(names):
                    _core._check(status, err)
                    self.assertEqual(_core._take_text(p.value, n.value), names[code])
                else:
                    with self.assertRaises(JudgmentError) as caught:
                        _core._check(status, err)
                    self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)
                    self.assertIsNone(caught.exception.kernel_kind)
                    self.assertEqual((p.value, n.value), (0, 0))

    def test_mutated_transport_record_is_revalidated(self):
        for typ in (DependencyClass, EvidenceLevel):
            value = typ(0)
            value.code = 255
            with self.assertRaises(JudgmentError) as caught:
                str(value)
            self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)

    def test_truncated_code_preserves_the_reader_failure(self):
        from judgment import _api, _core
        for fn in (_api._W_DependencyClass, _api._W_EvidenceLevel):
            p, n, err = ctypes.c_int64(), ctypes.c_int64(), ctypes.c_int64()
            status = fn(b'', 0, ctypes.byref(p), ctypes.byref(n), ctypes.byref(err))
            with self.assertRaises(JudgmentError) as caught:
                _core._check(status, err)
            self.assertEqual(caught.exception.kind, LibErrorKind.SHAPE)
            self.assertEqual(caught.exception.message, 'a value buffer that ends early')


class InspectionAndProvenance(unittest.TestCase):
    def test_inspect_expr_type_dag_and_acu(self):
        s = Session(work=50_000_000)
        b = Budget(5_000_000)
        T = s.declare_type('T')
        K = s.type_constructor('Box', 1)
        KT = K.apply([T])
        alpha = s.type_var('a')
        fn_ty = arrow(T, arrow(T, T))

        tv_var = inspect_type(s, alpha, b)
        self.assertEqual(tv_var.kind, TypeExprView.VARIABLE)
        self.assertEqual(tv_var.name, 'a')

        tv_arr = inspect_type(s, fn_ty, b)
        self.assertEqual(tv_arr.kind, TypeExprView.ARROW)
        self.assertEqual(len(tv_arr.args), 2)
        self.assertTrue(tv_arr.args[0].same_as(T))

        tv_con = inspect_type(s, KT, b)
        self.assertEqual(tv_con.kind, TypeExprView.CONSTRUCTOR)
        self.assertEqual(tv_con.name, 'Box')
        self.assertEqual(tv_con.declaration.name(), 'Box')
        self.assertEqual(len(tv_con.args), 1)
        self.assertTrue(tv_con.args[0].same_as(T))

        a, z = s.symbol('a', T), s.symbol('z', T)
        pair = s.symbol('pair', fn_ty)
        left = pair(a, z)
        top = pair(left, left)

        va = inspect_expr(s, a, b)
        self.assertEqual(va.kind, ExprView.CONSTANT)
        self.assertEqual(va.name, 'a')
        self.assertEqual(va.declaration.name(), 'a')
        self.assertTrue(va.declaration.same_as(va.declaration))

        dag = inspect_dag(s, top, b)
        self.assertEqual(len(dag), 5)
        self.assertTrue(dag[-1].term.same_as(top))
        self.assertEqual(dag[-1].children[1], dag[-1].children[2])
        self.assertTrue(dag[dag[-1].children[0]].term.same_as(pair))
        self.assertTrue(dag[dag[-1].children[1]].term.same_as(left))

        self.assertTrue(expr_type(s, top, b).same_as(T))
        self.assertEqual(compare(s, a, a), 0)
        self.assertEqual(compare(s, a, z), -compare(s, z, a))

        bv = s.bound_var('x', T)
        lam = lambda_(bv, pair(bv, a))
        vlam = inspect_expr(s, lam, b)
        self.assertEqual(vlam.kind, ExprView.LAMBDA)
        self.assertTrue(vlam.type_.same_as(T))
        self.assertEqual(len(inspect_dag(s, lam, b)), 1)

        _, loc, _ = open_binder(s, s.base(), lam, 'x_open', b)
        self.assertEqual(inspect_expr(s, loc, b).kind, ExprView.LOCAL)
        _, loc2, _ = open_binder_at(s, s.base(), lam, 'x_open_at', b, internal=True)
        self.assertEqual(inspect_expr(s, loc2, b).kind, ExprView.LOCAL)

        # ACU operators + Step.context
        self.assertEqual(acu_operators(s, b), [])
        e = s.symbol('e', T)
        u, y, w = s.bound_var('u', T), s.bound_var('y', T), s.bound_var('w', T)
        assoc = s.axiom('assoc', forall(u, forall(y, forall(w, pair(pair(u, y), w) == pair(u, pair(y, w))))))
        comm = s.axiom('comm', forall(u, forall(y, pair(u, y) == pair(y, u))))
        unit = s.axiom('unit', forall(u, pair(e, u) == u))
        s.acu_operator(pair, e, assoc, comm, unit)
        self.assertEqual(acu_operators(s, b), [inspect_expr(s, pair, b).declaration.declaration()])

        P = s.prop('P')
        f = s.assume(s.base(), P, 'hP')
        st = s.hypothesis(f)
        self.assertEqual(st.context(), f.context())
        self.assertEqual(s.imp_intro(f, st).context(), s.base().context())

    def test_claims_and_evidence_label(self):
        s = Session(work=50_000_000)
        b = Budget(5_000_000)
        P, Q = s.prop('P'), s.prop('Q')
        ax = s.profile_axiom('prof_ax', P)
        table = ClaimTable(s)

        hc = assume_claim(s, table, s.base(), Q, '(assert (not Q))', 'cvc5', '1.4.1.1', b)
        exported = export_claims(s, table, s.and_intro(s.cite(ax), s.hypothesis(hc)), [hc], b)
        ev = label(s, table, exported, b)
        self.assertEqual(ev.level, EvidenceLevel.CHECKED)
        self.assertEqual(len(ev.claims), 1)
        self.assertEqual(ev.claims[0].decider_name(), 'cvc5')
        self.assertEqual(ev.claims[0].decider_version(), '1.4.1.1')
        self.assertEqual(ev.claims[0].query_text(), '(assert (not Q))')
        self.assertTrue(ev.claims[0].claimed_proposition().same_as(Q))
        self.assertIn(DependencyClass.EXTERNAL, ev.classes)
        self.assertIn(DependencyClass.PROFILE_AXIOM, [d.dependency_class() for d in ev.declarations])

        ax_q = s.axiom('ax_q', Q)
        discharged = discharge(s, table, exported, s.cite(ax_q), b)
        self.assertEqual(len(label(s, table, discharged, b).claims), 0)

        # Foreign session passed to ClaimTable method must raise WRONG_KERNEL (G6).
        s2 = Session(work=1_000_000)
        with self.assertRaises(JudgmentError) as ctx:
            table.inspect(s2, exported, b)
        self.assertEqual(ctx.exception.kind, LibErrorKind.WRONG_KERNEL)

        # ClaimTable.restore rejects a stale guard whose frame slot was reused by an unclaimed assume (G6).
        R = s.prop('R')
        mark = s.snapshot()
        hc_stale = assume_claim(s, table, s.base(), R, '(assert (not R))', 'cvc5', '1.4.1.1', b)
        old_ctx = hc_stale.context()
        exp_stale = export_claims(s, table, s.hypothesis(hc_stale), [hc_stale], b)
        snap_stale = table.inspect(s, exp_stale, b)
        s.rollback(mark)
        f_reused = s.assume(s.base(), R)
        self.assertEqual(f_reused.context(), old_ctx)
        step_reused = s.imp_intro(f_reused, s.hypothesis(f_reused))
        from judgment import ClaimSnapshot
        with self.assertRaises(JudgmentError) as rctx:
            table.restore(s, step_reused, ClaimSnapshot(step_reused.statement(), [], snap_stale.guards), b)
        self.assertEqual(rctx.exception.kind, LibErrorKind.KERNEL)

        unchk = EvidenceLabel(EvidenceLevel.UNCHECKED, [], [], [])
        self.assertEqual(unchk.level, EvidenceLevel.UNCHECKED)


class SharedReadObjects(unittest.TestCase):
    def test_concurrent_forks_share_scalar_profile_without_busy(self):
        profile = build_scalar(Budget(100_000_000), ProfileLevel.EXACT_ARITHMETIC)
        poly = build_scalar_poly(profile, Budget(200_000_000))
        sp = Session.open(poly.sealed_snapshot(), work=50_000_000)
        self.assertEqual(poly.literal_kind(sp).name(), 'scalar.poly.polynomials')
        self.assertEqual(len(poly.theorems()), len(profile.theorems()))
        self.assertEqual(len(poly.polynomial_laws()), 20)
        self.assertGreater(poly.fact(sp, 'poly.eval_add').declaration(), 0)

        base = session(profile, ['x'], work=50_000_000)
        b = Budget(1_000_000)
        half = base.literal(profile.literal_kind(base), LiteralValue(Fraction(1, 2)))
        vhalf = inspect_expr(base, half, b)
        self.assertEqual(vhalf.kind, ExprView.LITERAL)
        self.assertEqual(vhalf.literal.rational(), Fraction(1, 2))
        self.assertEqual(vhalf.declaration.name(), 'scalar.rationals')

        forks = [base.fork(10_000_000) for _ in range(4)]
        errors = [None] * 4

        def worker(i):
            try:
                for _ in range(50):
                    plus = profile.constant(forks[i], 'plus')
                    one = profile.constant(forks[i], 'one')
                    x = forks[i].import_symbol('x')
                    _ = plus(x, one)
            except Exception as e:
                errors[i] = repr(e)

        threads = [threading.Thread(target=worker, args=(i,)) for i in range(4)]
        for th in threads:
            th.start()
        for th in threads:
            th.join()
        self.assertEqual(errors, [None, None, None, None])


if __name__ == '__main__':
    unittest.main()
