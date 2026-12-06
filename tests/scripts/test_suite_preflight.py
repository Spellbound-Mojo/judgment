"""Required fixtures block only the selected checks, before any compiler work."""
from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
import suite
from store import fixtures
from store.fetch_opentheory import archive_files

PROGRAM = 'tests/store/judgment_store/test_fixture.mojo'
FREE = 'tests/store/judgment_store/test_free.mojo'
ARTICLE = '.cache/opentheory/sample-1/sample.art'


def archive(members):
    output = io.BytesIO()
    with tarfile.open(fileobj=output, mode='w:gz') as stream:
        for name, body, kind in members:
            member = tarfile.TarInfo(name)
            member.type = kind
            member.size = len(body) if kind == tarfile.REGTYPE else 0
            if kind in (tarfile.SYMTYPE, tarfile.LNKTYPE):
                member.linkname = 'sample.art'
            stream.addfile(member, io.BytesIO(body) if member.isfile() else None)
    return output.getvalue()


class FixtureTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.article = self.root / ARTICLE
        self.article.parent.mkdir(parents=True)
        self.article.write_bytes(b'6\nversion\n')
        data = archive([('sample/sample.art', self.article.read_bytes(), tarfile.REGTYPE)])
        self.package = dict(name='sample-1', sha256=hashlib.sha256(data).hexdigest())
        self.cached = self.root / '.cache/opentheory/sample-1.tgz'
        self.cached.write_bytes(data)
        self.metadata = self.root / 'tests/store/opentheory'
        self.metadata.mkdir(parents=True)
        (self.metadata / 'packages.json').write_text(json.dumps(dict(packages=[self.package])))
        (self.metadata / 'requirements.json').write_text(json.dumps(
            dict(programs={PROGRAM: [ARTICLE]}, classical_corpus=['reference.py'])))
        table = self.root / 'tests/store/dual_run/table.tsv'
        table.parent.mkdir(parents=True)
        table.write_text('article\tprofile\told\tdag\n' + ARTICLE + '\tclassical\taccept\taccept\n' +
                         'missing-local.art\tclassical\taccept\taccept\n')

    def test_validated_article_and_unaffected_selection(self):
        self.assertEqual(fixtures.inspect([PROGRAM], self.root), [])
        self.cached.unlink()
        self.assertEqual(fixtures.inspect([FREE], self.root), [])
        issue, = fixtures.inspect([FREE, PROGRAM + ' [variant]'], self.root)
        self.assertEqual(issue['required_by'], [PROGRAM + ' [variant]'])
        self.assertIn('missing', issue['reason'])
        self.assertIn('fetch_opentheory.py', issue['remedy'])

    def test_hash_mismatch_names_the_cache_entry_to_remove(self):
        self.cached.write_bytes(b'corrupt')
        issue, = fixtures.inspect([PROGRAM], self.root)
        self.assertIn('SHA-256', issue['reason'])
        self.assertIn('Remove .cache/opentheory/sample-1.tgz', issue['remedy'])

    def test_missing_modified_and_truncated_articles_do_not_pass(self):
        for body in (None, b'altered', b'6\n'):
            with self.subTest(body=body):
                if body is None:
                    self.article.unlink()
                else:
                    self.article.write_bytes(body)
                issue, = fixtures.inspect([PROGRAM], self.root)
                self.assertEqual(issue['path'], ARTICLE)
                self.assertIn('missing' if body is None else 'differs', issue['reason'])

    def test_archive_member_safety_is_shared_with_fetcher(self):
        cases = [
            [('../sample.art', b'x', tarfile.REGTYPE)],
            [('/sample.art', b'x', tarfile.REGTYPE)],
            [('sample.art', b'', tarfile.SYMTYPE)],
            [('sample.art', b'', tarfile.LNKTYPE)],
            [('a/sample.art', b'x', tarfile.REGTYPE), ('b/sample.art', b'x', tarfile.REGTYPE)],
        ]
        for members in cases:
            with self.subTest(members=members):
                data = archive(members)
                package = dict(name='sample-1', sha256=hashlib.sha256(data).hexdigest())
                with self.assertRaisesRegex(ValueError, 'unsafe|duplicate'):
                    archive_files(package, data)
                self.cached.write_bytes(data)
                (self.metadata / 'packages.json').write_text(json.dumps(dict(packages=[package])))
                issue, = fixtures.inspect([PROGRAM], self.root)
                self.assertIn('invalid pinned archive', issue['reason'])

    def test_archive_size_bound_precedes_decompression(self):
        data = b'too large'
        with patch('store.fetch_opentheory.MAX_ARCHIVE', 1), self.assertRaisesRegex(ValueError, 'size'):
            archive_files(dict(name='sample-1', sha256=hashlib.sha256(data).hexdigest()), data)

    def test_reference_selection_cannot_shrink_to_existing_articles(self):
        self.assertEqual(fixtures.accepted_articles(self.root), [ARTICLE, 'missing-local.art'])
        issue, = fixtures.inspect(['reference.py'], self.root)
        self.assertEqual(issue['path'], 'missing-local.art')
        with self.assertRaisesRegex(RuntimeError, 'missing-local.art'):
            fixtures.require(['reference.py'], self.root)

    def invoke(self, *arguments):
        report = self.root / 'report.json'
        tests = [(PROGRAM, self.root / PROGRAM, ()), (FREE, self.root / FREE, ())]
        with patch.object(suite, 'ROOT', self.root), patch.object(suite, 'tests_of', return_value=tests), \
                patch.object(suite, 'others_of', return_value=[]), redirect_stdout(io.StringIO()):
            code = suite.main(['--with-store', '--single', '--report', str(report), *arguments])
        return code, json.loads(report.read_text()) if report.exists() else None

    def test_missing_mixed_selection_stops_before_build_and_compiler(self):
        self.cached.unlink()
        with patch.object(suite, 'build') as build, patch.object(suite, 'compiler_identity') as compiler, \
                patch.object(suite, 'pin') as pin:
            code, report = self.invoke()
        self.assertEqual(code, 1)
        self.assertEqual(report['status'], 'blocked')
        self.assertFalse(report['passed'])
        self.assertEqual(report['results'], {})
        self.assertEqual(report['not_run'], sorted([PROGRAM, FREE]))
        self.assertEqual(report['preflight_issues'][0]['required_by'], [PROGRAM])
        build.assert_not_called()
        compiler.assert_not_called()
        pin.assert_not_called()

    def test_path_filter_and_shard_preflight_only_their_selection(self):
        self.cached.unlink()
        for arguments in ((FREE,), ('--shard', '2/2')):
            with self.subTest(arguments=arguments), \
                    patch.object(suite, 'build', side_effect=SystemExit('setup reached')) as build, \
                    self.assertRaisesRegex(SystemExit, 'setup reached'):
                self.invoke(*arguments)
            build.assert_called_once()
        with patch.object(suite, 'build') as build:
            code, report = self.invoke('--shard', '1/2')
        self.assertEqual(code, 1)
        self.assertEqual(report['not_run'], [PROGRAM])
        build.assert_not_called()

    def test_plan_remains_read_only_inventory(self):
        self.cached.unlink()
        with patch.object(suite, 'fixture_issues') as inspect, patch.object(suite, 'build') as build:
            code, report = self.invoke('--plan')
        self.assertEqual(code, 0)
        self.assertIsNone(report)
        inspect.assert_not_called()
        build.assert_not_called()

    def test_empty_shard_is_incomplete_before_setup(self):
        with patch.object(suite, 'fixture_issues') as inspect, patch.object(suite, 'build') as build:
            code, report = self.invoke('--shard', '3/3')
        self.assertEqual(code, 1)
        self.assertEqual(report['status'], 'incomplete')
        self.assertFalse(report['passed'])
        self.assertIn('no checks', report['incomplete_reason'])
        inspect.assert_not_called()
        build.assert_not_called()


class RegistryTests(unittest.TestCase):
    def test_every_native_cache_dependency_has_explicit_requirements(self):
        registry = json.loads((ROOT / 'tests/store/opentheory/requirements.json').read_text())
        observed = {}
        for path in (ROOT / 'tests').rglob('test_*.mojo'):
            paths = sorted(set(re.findall(r'"(\.cache/opentheory/[^\"]+)"', path.read_text())))
            if paths:
                observed[str(path.relative_to(ROOT))] = paths
        actual = {name: files for name, files in registry['programs'].items() if name.endswith('.mojo')}
        self.assertEqual(actual, observed)
        self.assertEqual(len(actual), 7)
        self.assertEqual(registry['programs']['tests/store/st9_import/test_st9_import.py'],
                         ['.cache/opentheory/bool-int-1.18/bool-int.art'])
        self.assertEqual(set(registry['classical_corpus']),
                         {'tests/store/dual_run/test_br_rows.py', 'tests/store/dual_run/test_reference_rows.py'})


if __name__ == '__main__':
    unittest.main()
