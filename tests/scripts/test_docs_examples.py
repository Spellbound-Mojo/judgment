"""Documentation reports use the same streams and deadlines as other commands."""
from pathlib import Path
import json
import os
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from commands import Deadline, Result
import verify_docs_examples as docs
import programs


class DocsExamplesTests(unittest.TestCase):
    def python_example(self, path, fixture=None):
        with tempfile.TemporaryDirectory() as temporary:
            folder = Path(temporary) / 'report'
            args = ['docs', '--output', str(folder), '--jobs', '1', '--require-python']
            if fixture is not None:
                args += ['--example-library', str(fixture)]
            manifest = {'examples': {path: {'stdout': 'expected\n'}}}
            with patch.object(sys, 'argv', args), \
                    patch.object(docs, 'data', return_value=manifest), \
                    patch.dict(sys.modules, {'build_core': SimpleNamespace(core_status=lambda _: 'current')}), \
                    patch.dict(os.environ, {'JUDGMENT_EXAMPLE_LIBRARY': '/unrelated/inherited/library'}), \
                    patch.object(docs, 'run', side_effect=AssertionError('unexpected fixture compilation')), \
                    patch.object(docs, '_run_isolated', return_value=Result(0, 'expected\n', 0.1)) as executed:
                self.assertEqual(docs.main(), 0)
                return executed.call_args.args[2]

    def test_publication_examples_need_no_reading_fixture(self):
        ext = '.dylib' if sys.platform == 'darwin' else '.so'
        for name in ('binary_roundtrip', 'opentheory_roundtrip'):
            with self.subTest(name=name):
                env = self.python_example(f'docs/examples/python/store/{name}.py')
                self.assertNotIn('JUDGMENT_EXAMPLE_LIBRARY', env)
                self.assertTrue(env['JUDGMENT_CORE'].endswith(f'libjudgment_store{ext}'))

    def test_reading_example_reuses_explicit_fixture(self):
        fixture = Path('/tmp/already-published-example-library')
        env = self.python_example('docs/examples/python/store/load_library.py', fixture)
        self.assertEqual(env['JUDGMENT_EXAMPLE_LIBRARY'], str(fixture.resolve()))

    def execute(self, command):
        with tempfile.TemporaryDirectory() as temporary:
            folder = Path(temporary) / 'report'
            manifest = {'examples': {'docs/example.mojo': {'stdout': 'expected\n'}}}
            with patch.object(sys, 'argv', ['docs', '--output', str(folder), '--jobs', '1']), patch.object(docs, 'data', return_value=manifest), patch.object(docs, 'build_packages', return_value=[]), patch.object(programs, 'run', side_effect=command):
                code = docs.main()
            return code, json.loads((folder / 'report.json').read_text())

    def test_compiler_diagnostics_and_runtime_stderr_remain_separate(self):
        deadlines = []

        def command(cmd, deadline):
            self.assertIsInstance(deadline, Deadline)
            if cmd[0] == 'mojo':
                deadlines.append(deadline)
                # External packages come from the environment; only the route is included.
                self.assertIn('-I', cmd)
                return Result(0, 'compiler stdout', 0.1, 'compiler stderr')
            self.assertIs(deadline, deadlines[-1])
            return Result(0, 'expected\n', 0.1, 'runtime stderr')

        code, report = self.execute(command)
        self.assertEqual(code, 0)
        self.assertEqual(len(report['records']), 4)
        for record in report['records']:
            self.assertEqual(record['compile']['stdout'], 'compiler stdout')
            self.assertEqual(record['compile']['stderr'], 'compiler stderr')
            self.assertEqual(record['run']['stderr'], 'runtime stderr')
            self.assertTrue(record['passed'])

    def test_timeout_partial_output_is_reported_and_fails(self):
        def command(cmd, deadline):
            return Result(None, 'partial output', 0.1, 'partial error')
        code, report = self.execute(command)
        self.assertEqual(code, 1)
        for record in report['records']:
            self.assertIsNone(record['run'])
            self.assertEqual(record['compile']['stdout'], 'partial output')
            self.assertEqual(record['compile']['stderr'], 'partial error')
            self.assertFalse(record['passed'])

    def test_failed_compile_never_launches_its_output(self):
        calls = []

        def command(cmd, deadline):
            calls.append(cmd)
            return Result(1, 'expected\n', 0.1, 'compile error')

        code, report = self.execute(command)
        self.assertEqual(code, 1)
        self.assertEqual(len(calls), 4)
        self.assertTrue(all(cmd[:2] == ['mojo', 'build'] for cmd in calls))
        self.assertTrue(all(record['run'] is None for record in report['records']))

    def test_compile_exhausting_deadline_never_launches_program(self):
        calls = []

        def command(cmd, deadline):
            calls.append(cmd)
            return Result(0, 'compiled', 301)

        code, report = self.execute(command)
        self.assertEqual(code, 1)
        self.assertEqual(len(calls), 4)
        for record in report['records']:
            self.assertEqual(record['compile']['returncode'], 0)
            self.assertIsNone(record['run']['returncode'])

    def test_runtime_exit_failure_and_extra_stdout_are_rejected(self):
        for execution in (Result(7, 'expected\n', 0.1), Result(0, 'expected\nextra', 0.1)):
            def command(cmd, deadline):
                return Result(0, '', 0.1) if cmd[0] == 'mojo' else execution

            with self.subTest(execution=execution):
                code, report = self.execute(command)
                self.assertEqual(code, 1)
                self.assertTrue(all(not record['passed'] for record in report['records']))
