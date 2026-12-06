"""Structured unittest coverage cannot turn skipped, failed or missing checks into passes."""
from contextlib import redirect_stdout, redirect_stderr
import io
import json
from pathlib import Path
import sys
import tempfile
import textwrap
import threading
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from commands import Result
from python_contract import classify
import suite
from suite import OutcomeStatus


def passing_report():
    return dict(version=1, counts=dict(selected=1, tests_run=1, successes=1,
                successful_subtests=0, failures=0, errors=0, skips=0,
                expected_failures=0, unexpected_successes=0), skipped=[])


class PythonContractTests(unittest.TestCase):
    def invoke(self, source, timeout=10):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'test_contract.py'
            path.write_text('import unittest\n' + textwrap.dedent(source))
            return suite.run_python(path, timeout)

    def test_success_retains_counts(self):
        result = self.invoke('''
            class Check(unittest.TestCase):
                def test_ok(self): self.assertEqual(2 + 2, 4)
        ''')
        self.assertTrue(result.ok, result.detail)
        self.assertEqual(result.status, OutcomeStatus.PASSED)
        self.assertEqual(result.coverage, passing_report())
        self.assertEqual(result.report()['status'], 'passed')

    def test_skips_are_distinct_from_passes(self):
        sources = [
            '''
            @unittest.skip('fixture missing')
            class Check(unittest.TestCase):
                def test_a(self): self.fail()
                def test_b(self): self.fail()
            ''',
            '''
            class Check(unittest.TestCase):
                @classmethod
                def setUpClass(cls): raise unittest.SkipTest('fixture missing')
                def test_a(self): self.fail()
                def test_b(self): self.fail()
            ''',
            '''
            class Check(unittest.TestCase):
                def test_a(self):
                    for i in range(2):
                        with self.subTest(i=i): self.skipTest('fixture missing')
            ''',
        ]
        for source in sources:
            with self.subTest(source=source):
                result = self.invoke(source)
                self.assertEqual(result.status, OutcomeStatus.SKIPPED, result.detail)
                self.assertFalse(result.ok)
                self.assertGreater(result.coverage['counts']['skips'], 0)
                self.assertTrue(all(item['reason'] == 'fixture missing' for item in result.coverage['skipped']))

    def test_partial_skips_and_expected_failures_are_incomplete(self):
        sources = [
            '''
            class Check(unittest.TestCase):
                def test_a(self): self.assertTrue(True)
                @unittest.skip('omitted')
                def test_b(self): self.fail()
            ''',
            '''
            class Check(unittest.TestCase):
                def test_a(self):
                    with self.subTest(i=0): self.assertTrue(True)
                    with self.subTest(i=1): self.skipTest('omitted')
            ''',
            '''
            class Check(unittest.TestCase):
                @unittest.expectedFailure
                def test_a(self): self.fail('known failure')
            ''',
        ]
        for source in sources:
            with self.subTest(source=source):
                result = self.invoke(source)
                self.assertEqual(result.status, OutcomeStatus.INCOMPLETE, result.detail)
                self.assertFalse(result.ok)

    def test_failures_errors_and_unexpected_successes_override_skips(self):
        for body in ("self.fail('broken')", "raise RuntimeError('broken')", 'self.assertTrue(True)'):
            expected = '@unittest.expectedFailure\n' if body == 'self.assertTrue(True)' else ''
            source = ('class Check(unittest.TestCase):\n'
                      '    @unittest.skip("omitted")\n    def test_a(self): pass\n' +
                      ''.join('    ' + line + '\n' for line in expected.splitlines()) +
                      '    def test_b(self): ' + body + '\n')
            with self.subTest(body=body):
                result = self.invoke(source)
                self.assertEqual(result.status, OutcomeStatus.FAILED, result.detail)
                self.assertFalse(result.ok)

    def test_empty_discovery_is_incomplete(self):
        result = self.invoke('assert True\n')
        self.assertEqual(result.status, OutcomeStatus.INCOMPLETE)
        self.assertEqual(result.coverage['counts']['tests_run'], 0)

    def test_import_error_and_exit_without_metadata_cannot_pass(self):
        for source in ("raise RuntimeError('import failed')", 'import os\nos._exit(0)'):
            with self.subTest(source=source):
                result = self.invoke(source)
                self.assertEqual(result.status, OutcomeStatus.FAILED)
                self.assertIn('report unavailable or invalid', result.detail)

    def test_timeout_remains_a_failure(self):
        result = self.invoke('import time\ntime.sleep(5)', timeout=0.1)
        self.assertEqual(result.status, OutcomeStatus.FAILED)
        self.assertIn('timed out', result.detail)

    def test_invalid_metadata_and_nonzero_exit_cannot_pass(self):
        for payload, code in (('{bad json', 0), ('{}', 0), (json.dumps(passing_report()), 3)):
            def run(arguments, timeout):
                Path(arguments[-1]).write_text(payload)
                return Result(code, 'process output', 1.0)
            with self.subTest(payload=payload, code=code), patch.object(suite, 'run', side_effect=run):
                result = suite.run_python(Path('unused.py'))
            self.assertEqual(result.status, OutcomeStatus.FAILED)
            self.assertIn('process output', result.detail)

    def test_malformed_counts_and_skip_records_are_rejected(self):
        for field, value in (('tests_run', -1), ('successes', True), ('skips', 1)):
            report = passing_report()
            report['counts'][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                classify(report)

    def test_report_ok_is_derived_from_status(self):
        for status in OutcomeStatus:
            result = suite.Outcome(status, '', 1.0)
            self.assertEqual(result.ok, status is OutcomeStatus.PASSED)
            self.assertEqual(result.report()['ok'], result.ok)


class AggregateReportTests(unittest.TestCase):
    def invoke(self, contracts, report, output, jobs=1):
        cache = SimpleNamespace(slots=threading.BoundedSemaphore(jobs))
        with patch.object(suite, 'BUILD', 'build'), patch.object(suite, 'TIMES', report.parent / 'times.json'), \
                patch.object(suite, 'tests_of', return_value=[]), \
                patch.object(suite, 'others_of', return_value=contracts), \
                patch.object(suite, 'pin', return_value=ROOT / 'build'), \
                patch.object(suite, 'compiler_identity', return_value='test toolchain'), \
                patch.object(suite, 'DriverCache', return_value=cache), \
                patch.object(suite, '_load_times', return_value={}), \
                redirect_stdout(output), redirect_stderr(io.StringIO()):
            return suite.main(['--no-build', '--jobs', str(jobs), '--report', str(report)])

    def test_skips_and_incomplete_coverage_have_separate_totals(self):
        statuses = (OutcomeStatus.PASSED, OutcomeStatus.SKIPPED, OutcomeStatus.INCOMPLETE)
        contracts = [(f'tests/compile/{state.value}.mojo',
                      lambda *_, status=state: suite.Outcome(status, 'detail', 1.0), Path('unused'))
                     for state in statuses]
        with tempfile.TemporaryDirectory() as directory:
            report = Path(directory) / 'report.json'
            output = io.StringIO()
            code = self.invoke(contracts, report, output)
            data = json.loads(report.read_text())
        self.assertEqual(code, 1)
        self.assertFalse(data['passed'])
        self.assertEqual(data['counts'], dict(passed=1, failed=0, skipped=1, incomplete=1))
        self.assertEqual(data['unreported'], [])
        self.assertIn('1 passed, 0 failed, 1 skipped, 1 incomplete', output.getvalue())
        for label, _, _ in contracts:
            record = data['results'][label]
            self.assertEqual(record['ok'], record['status'] == 'passed')

    def test_interruption_preserves_settled_nonpassing_status(self):
        for state in (OutcomeStatus.SKIPPED, OutcomeStatus.INCOMPLETE):
            with self.subTest(state=state), tempfile.TemporaryDirectory() as directory:
                report = Path(directory) / 'report.json'
                output = io.StringIO()
                visible = threading.Event()
                first = 'tests/compile/first.mojo'
                second = 'tests/compile/second.mojo'
                write = suite.write_report

                def publish(path, data):
                    write(path, data)
                    if first in data['results']:
                        visible.set()

                def interrupt(*_):
                    self.assertTrue(visible.wait(5))
                    raise RuntimeError('interrupted')

                contracts = [(first, lambda *_: suite.Outcome(state, 'omitted', 1.0), Path('first')),
                             (second, interrupt, Path('second'))]
                with patch.object(suite, 'write_report', side_effect=publish), \
                        self.assertRaisesRegex(RuntimeError, 'interrupted'):
                    self.invoke(contracts, report, output, jobs=2)
                data = json.loads(report.read_text())
                self.assertEqual(data['status'], 'incomplete')
                self.assertFalse(data['passed'])
                self.assertEqual(data['results'][first]['status'], state.value)
                self.assertFalse(data['results'][first]['ok'])
                self.assertEqual(data['unreported'], [second])


if __name__ == '__main__':
    unittest.main()
