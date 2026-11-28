"""The Store's `Library` through the Python client (the Store variant of the core).

The reading tests use `docs/examples/store/load_library.mojo`, published at
`JUDGMENT_EXAMPLE_LIBRARY` (`pixi run core-test` publishes it with
`bindings/python/tests/example_library.mojo`). They are skipped on the
default core or without the library.
"""

import gc
import os
import threading
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from judgment import (
    Article, Budget, Identity, JudgmentError, LibErrorKind, Library, LibraryRecheck, PreparedInterpretation, Session,
    StoreError, StoreErrorKind, TheoremInfo, TypeImage, arrow, forall, lambda_, prepare_interpretation, reuse,
    transport_scoped_term, transport_term, transport_type, write_article,
)
from judgment import _core

PATH = os.environ.get('JUDGMENT_EXAMPLE_LIBRARY')


@unittest.skipUnless(hasattr(_core._lib, 'jd_article_open'), 'the core is not the Store variant')
class Publication(unittest.TestCase):
    """Exercise the public round trip without a Mojo-created fixture."""

    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.path = str(self.root / 'library')
        self.lib = Library.create(self.path, 'none')
        self.budget = Budget(10_000_000)
        self.session = Session.open(self.lib.profile_snapshot(self.budget))
        proof = self.session.theorem('reflexivity', self.session.true_() == self.session.true_())
        proof.rfl()
        self.fact = proof.finish()
        self.export = self.session.export(self.fact, 'basics.reflexivity')

    def test_publish_reopen_and_reuse_export(self):
        change = self.lib.change()
        change.add(self.export)
        version = change.publish()
        self.assertEqual(change.base(), self.lib.version())
        self.assertFalse(self.lib.is_current())
        reopened = Library.open(self.path, version=Identity.from_hex(str(version)))
        loaded = Session.open(reopened.snapshot(self.budget))
        fact = loaded.import_fact('basics.reflexivity')
        self.assertEqual(fact.statement().format(), 'True = True')
        self.assertEqual(len(fact.axioms()), 0)
        self.assertEqual(len(fact.admissions()), 0)
        # The export is detached from its session and remains usable after publication.
        self.fact = self.session = None
        gc.collect()
        twin = Library.create(str(self.root / 'twin'), 'none')
        pending = twin.change()
        pending.add(self.export)
        self.assertEqual(pending.publish(), version)

    def test_version_identity_parsing(self):
        version = self.lib.version()
        self.assertEqual(Identity.from_hex(str(version).upper()), version)
        for text, offset in [('short', None), ('0' * 63 + 'z', 63)]:
            with self.assertRaises(StoreError) as caught:
                Identity.from_hex(text)
            self.assertEqual(caught.exception.kind, StoreErrorKind.FORMAT)
            self.assertEqual(caught.exception.offset, offset)

    def test_conflict_rebase_and_retry(self):
        first, stale = self.lib.change(), self.lib.change()
        first.add(self.export)
        stale.add(self.session.export(self.fact, 'basics.alias'))
        version = first.publish()
        with self.assertRaises(StoreError) as caught:
            stale.publish()
        self.assertEqual(caught.exception.kind, StoreErrorKind.CONFLICT)
        self.assertEqual(Library.open(self.path).version(), version)
        stale.rebase()
        self.assertEqual(stale.base(), version)
        stale.publish()
        self.assertIsNotNone(Library.open(self.path).find('basics.alias'))

    def test_replace_and_withdraw(self):
        change = self.lib.change()
        change.add(self.export)
        change.publish()
        current = Library.open(self.path)
        replacement = current.change()
        replacement.replace('basics.reflexivity', self.export)
        replacement.publish()
        current = Library.open(self.path)
        self.assertGreater(current.recheck(self.budget).rows, 0)
        withdrawal = current.change()
        withdrawal.withdraw('basics.reflexivity')
        withdrawal.publish()
        self.assertIsNone(Library.open(self.path).find('basics.reflexivity'))

    def test_publish_snapshot(self):
        change = self.lib.change()
        change.add_snapshot(self.session.seal(), '', self.budget)
        change.publish()
        loaded = Session.open(Library.open(self.path).snapshot(self.budget))
        self.assertEqual(loaded.import_fact('reflexivity').statement().format(), 'True = True')

    def test_article_roundtrip_both_import_overloads_and_cleanup(self):
        path, again = str(self.root / 'proof.art'), str(self.root / 'again.art')
        scratch = self.root / 'scratch'
        scratch.mkdir()
        Article.write(path, [self.export], self.budget, scratch=str(scratch))
        self.assertEqual(list(scratch.iterdir()), [])  # verified writer cleaned its read-back
        write_article(again, [self.export], self.budget, scratch=str(scratch))
        self.assertEqual(Path(path).read_bytes(), Path(again).read_bytes())
        article = Article.open(path, scratch=str(scratch))
        self.assertTrue(list(scratch.iterdir()))
        entries = article.theorems()
        self.assertEqual(len(entries), 1)
        single, batch = Session(), Session()
        fact = single.import_theorem(article, entries[0].name)
        facts = batch.import_theorems(article, [entries[0].name])
        self.assertEqual(fact.statement().format(), 'True = True')
        self.assertEqual(facts[0].statement().format(), fact.statement().format())
        self.assertIsNotNone(fact.imported())
        del article
        gc.collect()
        self.assertEqual(list(scratch.iterdir()), [])
        self.assertEqual(fact.statement().format(), 'True = True')  # imported rows outlive source
        pending = self.lib.change()
        pending.add_article(path)
        pending.publish()
        reopened = Library.open(self.path)
        checked = Session.open(reopened.snapshot(self.budget))
        recovered = checked.import_fact(reopened.theorems()[0].name)
        self.assertEqual(len(recovered.axioms()), 0)

    def test_article_refusals_preserve_files_and_cleanup(self):
        scratch = self.root / 'scratch'
        scratch.mkdir()
        path = self.root / 'proof.art'
        Article.write(str(path), [self.export], self.budget, scratch=str(scratch))
        original = path.read_bytes()
        with self.assertRaises(StoreError) as caught:
            Article.write(str(path), [self.export], Budget(0), scratch=str(scratch))
        # A limit during native type computation currently arrives in the
        # writer's LIBRARY refusal; preserve its diagnostic across the binding.
        self.assertIn('LIMIT', str(caught.exception))
        self.assertEqual(path.read_bytes(), original)
        self.assertEqual(list(scratch.iterdir()), [])
        broken = self.root / 'broken.art'
        broken.write_text('6\nversion\nrefl\n')  # stack underflow: no term for reflexivity
        with self.assertRaises(StoreError):
            Article.open(str(broken), scratch=str(scratch))
        self.assertEqual(list(scratch.iterdir()), [])
        pending = self.lib.change()
        pending.add_article(str(broken))
        before = self.lib.version()
        with self.assertRaises(StoreError):
            pending.publish()
        self.assertEqual(Library.open(self.path).version(), before)

    def test_export_bad_handle_and_failed_add_do_not_consume_it(self):
        change = self.lib.change()
        change.add(self.export)
        change.publish()
        for _ in range(2):
            with self.assertRaises(StoreError) as caught:
                change.add(self.export)  # a published change refuses further additions
            self.assertEqual(caught.exception.kind, StoreErrorKind.LIBRARY)
        retry = Library.create(str(self.root / 'retry'), 'none').change()
        retry.add(self.export)
        retry.publish()
        self.export._fin()
        with self.assertRaises(JudgmentError) as caught:
            self.lib.change().add(self.export)
        self.assertEqual(caught.exception.kind, LibErrorKind.BAD_HANDLE)

    def test_article_checks_the_claim_and_requires_axiom_provenance(self):
        # A small version-6 fixture: term 4 is p, term 5 is p = p.
        prelude = ('6\nversion\n"bool"\ntypeOp\nnil\nopType\n0\ndef\npop\n'
                   '"->"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n'
                   '"->"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n'
                   '"p"\n0\nref\nvar\n3\ndef\npop\n3\nref\nvarTerm\n4\ndef\npop\n'
                   '"="\nconst\n2\nref\nconstTerm\n4\nref\nappTerm\n4\nref\nappTerm\n5\ndef\npop\n')
        cases = [('4\nref\nrefl\nnil\n4\nref\nthm\n', StoreErrorKind.KERNEL),  # p=p cannot prove p
                 ('nil\n5\nref\naxiom\nnil\n5\nref\nthm\n', StoreErrorKind.LIBRARY)]
        scratch = self.root / 'scratch'
        scratch.mkdir()
        path = self.root / 'untrusted.art'
        for ending, kind in cases:
            path.write_text(prelude + ending)
            with self.assertRaises(StoreError) as caught:
                Article.open(str(path), scratch=str(scratch))
            self.assertEqual(caught.exception.kind, kind)
            self.assertEqual(list(scratch.iterdir()), [])


@unittest.skipUnless(hasattr(_core._lib, 'jd_library_open'), 'the core is not the Store variant')
@unittest.skipUnless(PATH, 'JUDGMENT_EXAMPLE_LIBRARY names no published library')
class Store(unittest.TestCase):

    def setUp(self):
        self.lib = Library.open(PATH)

    def test_reading(self):
        lib = self.lib
        v = lib.version()
        self.assertIsInstance(v, Identity)
        self.assertEqual(len(v.bytes), 32)
        self.assertEqual(len(str(v)), 64)
        self.assertEqual(v, lib.version())
        self.assertEqual(hash(v), hash(lib.version()))
        self.assertTrue(lib.is_current())
        names = sorted(t.name for t in lib.theorems())
        self.assertEqual(names, ['basics.truth', 'pairs.both'])
        self.assertTrue(all(isinstance(t, TheoremInfo) for t in lib.theorems()))
        self.assertEqual([t.name for t in lib.theorems('pairs')], ['pairs.both'])
        self.assertIn('pairs', lib.categories())
        info = lib.find('pairs.both')
        self.assertEqual(info.name, 'pairs.both')
        self.assertEqual(lib.find(f'judgment.stmt.{info.sid}').name, 'pairs.both')
        self.assertIsNone(lib.find('pairs.none'))
        self.assertIn('pairs.both', str(info))
        self.assertIsInstance(lib.dependents('basics.truth'), list)

    def test_budgets_snapshots_and_recheck(self):
        b = Budget(10_000_000)
        check = self.lib.recheck(b, workers=1)
        self.assertIsInstance(check, LibraryRecheck)
        self.assertGreater(check.rows, 0)
        self.assertEqual(check.version, self.lib.version())
        spent = b.remaining
        self.assertLess(spent, 10_000_000)
        snap = self.lib.snapshot(b, workers=1)
        self.assertLess(b.remaining, spent)
        s = Session.open(snap)
        self.assertIn('True', str(s.import_fact('pairs.both')))
        tiny = Budget(1)
        with self.assertRaises(StoreError) as caught:
            self.lib.snapshot(tiny)
        self.assertEqual(caught.exception.kind, StoreErrorKind.LIMIT)
        self.assertLessEqual(tiny.remaining, 1)

    def test_import_theorem_into_a_session(self):
        s = Session.open(self.lib.profile_snapshot(Budget(10_000_000)))
        fact = s.import_theorem(self.lib, 'pairs.both')
        with self.assertRaises(JudgmentError):   # as in the facade: a theorem is imported once per session
            s.import_theorem(self.lib, 'pairs.both')
        other = Session.open(self.lib.profile_snapshot(Budget(10_000_000)))
        facts = other.import_theorems(self.lib, ['basics.truth', 'pairs.both'])
        self.assertEqual(len(facts), 2)
        self.assertEqual(str(facts[1]), str(fact))
        with self.assertRaises(JudgmentError):
            s.import_theorem(self.lib, 'pairs.none')
        # The facts stay valid after the library is freed.
        self.lib = None
        gc.collect()
        self.assertIn('True', str(fact))

    def test_store_errors(self):
        with self.assertRaises(StoreError) as caught:
            Library.open(PATH + '/missing')
        e = caught.exception
        self.assertIsInstance(e.kind, StoreErrorKind)
        self.assertIsNone(e.offset)
        self.assertTrue(str(e).startswith(str(e.kind)))
        with self.assertRaises(StoreError):
            Library.open(PATH, version=Identity(bytes(32)))
        with self.assertRaises(TypeError):
            Library.open(PATH, version=Identity(b'short'))

    def test_a_freed_library_is_bad_handle(self):
        lib = Library.open(PATH)
        lib._fin()
        with self.assertRaises(JudgmentError) as caught:
            lib.dependents('basics.truth')
        self.assertEqual(caught.exception.kind, LibErrorKind.BAD_HANDLE)

    def test_one_call_at_a_time_on_a_library(self):
        outcomes, stop = [], threading.Event()

        def hammer():
            while not stop.is_set():
                try:
                    self.lib.dependents('basics.truth')
                    outcomes.append('ok')
                except JudgmentError as e:
                    outcomes.append(e.kind)

        threads = [threading.Thread(target=hammer) for _ in range(3)]
        for t in threads:
            t.start()
        done = 0
        while done < 5:
            try:
                self.lib.recheck(Budget(10_000_000))
                done += 1
            except JudgmentError as e:
                self.assertEqual(e.kind, LibErrorKind.BUSY)
        stop.set()
        for t in threads:
            t.join()
        self.assertTrue(set(outcomes) <= {'ok', LibErrorKind.BUSY}, set(outcomes))


@unittest.skipUnless(hasattr(_core._lib, 'jd_reuse'), 'the core is not the Store variant')
class TheoryInterpretation(unittest.TestCase):
    """Two-session syntax transport, prepared interpretations, and checked proof reuse."""

    def test_cross_session_and_same_session_interpretation(self):
        budget = Budget(20_000_000)
        base = Session().seal()

        source = Session.open(base)
        Carrier = source.type_constructor('Carrier', 0)
        C = Carrier()
        op = source.symbol('op', arrow(C, C))
        sx = source.bound_var('x', C)
        invol = source.axiom('invol', forall(sx, op(op(sx)) == sx))

        p = source.theorem('quad', forall(sx, op(op(op(op(sx)))) == sx))
        xv = p.intro_var('x')
        chain = p.calc(op(op(op(op(xv)))))
        chain.eq(op(op(xv)), invol, 'outer')
        chain.eq(xv, invol, 'inner')
        p.exact(chain.finish())
        quad = p.finish()

        target = Session.open(base)
        Concrete = target.declare_type('Concrete')
        ty = target.bound_var('y', Concrete)
        id_fn = lambda_(ty, ty)
        tp = target.theorem('id_invol', forall(ty, id_fn(id_fn(ty)) == ty))
        tp.intro_var('y')
        tp.rfl()
        target_invol = tp.finish()

        tmap = [TypeImage(Carrier, [], Concrete)]
        self.assertTrue(transport_type(source, target, base, C, tmap, budget).same_as(Concrete))
        stmt = transport_term(source, target, base, quad.statement(), [(op, id_fn)], budget, type_images=tmap)

        # Scoped term transport with fixed local correspondence.
        sf, sv = source.fix(source.base(), 'u', C)
        tf, tv = target.fix(target.base(), 'v', Concrete)
        scoped = transport_scoped_term(source, target, base, sf, tf, op(sv), [(op, id_fn)], [(sv, tv)], budget,
                                       type_images=tmap)
        self.assertTrue(scoped.same_as(id_fn(tv)))

        # PreparedInterpretation inside paired transactions.
        stx = source.transaction()
        ttx = target.transaction()
        prep = prepare_interpretation(source, target, base, [(op, id_fn)], budget, type_images=tmap)
        self.assertIsInstance(prep, PreparedInterpretation)
        pty = prep.type_(source, target, base, C, budget)
        pterm = prep.term(source, target, base, quad.statement(), budget)
        stx.discard()
        ret = ttx.commit(types=[pty], exprs=[pterm])
        self.assertTrue(ret.types()[0].same_as(Concrete))
        self.assertTrue(ret.expressions()[0].same_as(stmt))

        # Checked proof replay discharges the source axiom completely.
        reused = reuse(source, target, base, quad, 'concrete.quad', [(op, id_fn)], [(invol, target_invol)],
                       budget, type_images=tmap)
        self.assertTrue(reused.statement().same_as(stmt))
        self.assertEqual(len(reused.axioms()), 0)

        # Same-session transport (source is target) does not self-deadlock or report BUSY.
        self.assertTrue(transport_type(source, source, base, C, [TypeImage(Carrier, [], C)], budget).same_as(C))

        # Missing obligation is refused with NO_MATCH; swapped handles report WRONG_KERNEL.
        with self.assertRaises(JudgmentError) as caught:
            reuse(source, target, base, quad, 'concrete.missing', [(op, id_fn)], [], budget, type_images=tmap)
        self.assertEqual(caught.exception.kind, LibErrorKind.NO_MATCH)

        with self.assertRaises(JudgmentError) as caught:
            transport_term(source, target, base, id_fn, [(op, id_fn)], budget, type_images=tmap)
        self.assertEqual(caught.exception.kind, LibErrorKind.WRONG_KERNEL)

        with self.assertRaises(JudgmentError) as caught:
            transport_type(source, target, base, C, [TypeImage(Carrier, [], C)], budget)
        self.assertEqual(caught.exception.kind, LibErrorKind.WRONG_KERNEL)


if __name__ == '__main__':
    unittest.main()
