"""Coverage and interrupted documentation runs never become false successes."""
from contextlib import ExitStack
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from commands import Result
from programs import ProgramResult
import verify_docs_examples as docs


MOJO = 'docs/example.mojo'
PYTHON = 'docs/examples/python/example.py'


def successful_program(*args):
    return ProgramResult(Result(0, '', 0.1), Result(0, 'expected\n', 0.1))


class DocsReportingTests(unittest.TestCase):
    def run_case(self, paths=(MOJO,), *, args=(), core='current', packages=(), build=successful_program,
                 command=None, python=None, publish=None, completions=None):
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
            folder = Path(directory) / 'report'
            output = folder / 'report.json'
            manifest = {'examples': {path: {'stdout': 'expected\n'} for path in paths}}
            stack.enter_context(patch.object(sys, 'argv', ['docs', '--output', str(folder), '--jobs', '1', *args]))
            stack.enter_context(patch.object(docs, 'data', return_value=manifest))
            stack.enter_context(patch.dict(sys.modules, {'build_core': SimpleNamespace(core_status=lambda _: core)}))
            stack.enter_context(patch.object(docs, 'build_packages', return_value=packages))
            stack.enter_context(patch.object(docs, 'precompile_command', return_value=['package-compiler']))
            stack.enter_context(patch.object(docs, 'run', side_effect=command or AssertionError('unexpected package build')))
            stack.enter_context(patch.object(docs, 'build_and_run', side_effect=build))
            stack.enter_context(patch.object(docs, '_run_isolated', side_effect=python or AssertionError('unexpected Python run')))
            if publish:
                stack.enter_context(patch.object(docs, 'write_report', side_effect=publish))
            if completions:
                stack.enter_context(patch.object(docs, 'as_completed', side_effect=completions))
            code = docs.main()
            return code, json.loads(output.read_text())

    def test_empty_selection_fails_without_starting_setup(self):
        code, report = self.run_case(args=('--only', 'absent'), packages=('judgment_core',))
        self.assertEqual(code, 1)
        self.assertFalse(report['passed'])
        self.assertEqual(report['status'], 'incomplete')
        self.assertEqual(report['stage'], 'planning')
        self.assertEqual(report['records'], [])
        self.assertEqual(sum(report['counts'].values()), 0)

    def test_missing_or_explicitly_skipped_python_is_not_a_pass(self):
        for core, args in [('missing', ()), ('current', ('--skip-python',))]:
            with self.subTest(core=core, args=args):
                code, report = self.run_case((PYTHON,), core=core, args=args)
                self.assertEqual(code, 1)
                self.assertFalse(report['passed'])
                self.assertEqual(report['counts'], dict(passed=0, failed=0, skipped=1, incomplete=0))
                self.assertEqual(report['skipped'], 1)
                record, = report['records']
                self.assertEqual(record['status'], 'skipped')
                self.assertFalse(record['passed'])
                self.assertTrue(record['reason'])

    def test_mixed_passes_and_skips_fail_but_explicit_mojo_scope_passes(self):
        code, report = self.run_case((MOJO, PYTHON), core='missing')
        self.assertEqual(code, 1)
        self.assertEqual(report['status'], 'complete')
        self.assertEqual(report['counts'], dict(passed=4, failed=0, skipped=1, incomplete=0))
        code, report = self.run_case((MOJO, PYTHON), core='missing', args=('--only', '.mojo'))
        self.assertEqual(code, 0)
        self.assertTrue(report['passed'])
        self.assertEqual(report['selected'], 4)
        self.assertEqual(report['skipped'], 0)

    def test_python_preflight_blocks_before_package_build(self):
        for core, args in [('missing', ('--require-python',)), ('stale', ()), ('unknown', ())]:
            with self.subTest(core=core):
                code, report = self.run_case((MOJO, PYTHON), core=core, args=args, packages=('judgment_core',))
                self.assertEqual(code, 1)
                self.assertEqual(report['status'], 'blocked')
                self.assertFalse(report['passed'])
                self.assertEqual(report['counts']['incomplete'], 5)
                self.assertIn('core', report['error'])

    def test_package_failure_preserves_streams_and_pending_coverage(self):
        code, report = self.run_case(packages=('judgment_core',),
                                     command=lambda *_: Result(1, 'partial stdout', 0.25, 'compile error'))
        self.assertEqual(code, 1)
        self.assertEqual(report['status'], 'blocked')
        self.assertEqual(report['counts']['incomplete'], 4)
        self.assertEqual(report['setup_failure']['package'], 'judgment_core')
        self.assertEqual(report['setup_failure']['compile']['stdout'], 'partial stdout')
        self.assertEqual(report['setup_failure']['compile']['stderr'], 'compile error')

    def test_setup_interruption_keeps_planned_checks(self):
        code, report = self.run_case(packages=('judgment_core',), command=KeyboardInterrupt())
        self.assertEqual(code, 130)
        self.assertEqual(report['status'], 'incomplete')
        self.assertFalse(report['passed'])
        self.assertEqual(report['counts']['incomplete'], 4)

    def test_worker_exception_is_failed_and_other_variants_still_run(self):
        calls = []

        def build(*args):
            calls.append(args)
            if len(calls) == 1:
                raise OSError('compiler unavailable')
            return successful_program()

        code, report = self.run_case(build=build)
        self.assertEqual(code, 1)
        self.assertEqual(report['status'], 'complete')
        self.assertEqual(report['counts'], dict(passed=3, failed=1, skipped=0, incomplete=0))
        self.assertEqual(report['records'][0]['error'], 'compiler unavailable')

    def test_out_of_order_completion_is_published_before_earlier_check_finishes(self):
        first, second = 'docs/examples/python/first.py', 'docs/examples/python/second.py'
        started, published = threading.Event(), threading.Event()
        writer = docs.write_report

        def execute(command, *_):
            if command[-1] == first:
                started.set()
                self.assertTrue(published.wait(5), 'later completion was not published')
            else:
                self.assertTrue(started.wait(5))
            return Result(0, 'expected\n', 0.1)

        def publish(path, report):
            writer(path, report)
            saved = json.loads(path.read_text())
            records = {record['source']: record for record in saved['records']}
            if records.get(second, {}).get('status') == 'passed' and records[first]['status'] == 'incomplete':
                self.assertEqual(saved['status'], 'incomplete')
                self.assertFalse(saved['passed'])
                published.set()

        code, report = self.run_case((first, second), args=('--jobs', '2'), python=execute, publish=publish)
        self.assertTrue(published.is_set())
        self.assertEqual(code, 0)
        self.assertEqual(report['counts']['passed'], 2)

    def test_interrupt_cancels_queued_work_drains_running_work_and_keeps_skips(self):
        release = threading.Event()
        writer = docs.write_report
        calls = []

        def build(*args):
            calls.append(args)
            if len(calls) > 1:
                self.assertTrue(release.wait(5), 'interruption was not published before draining')
            return successful_program()

        def publish(path, report):
            writer(path, report)
            if 'draining' in report.get('error', ''):
                release.set()

        def interrupt(futures):
            futures[0].result()
            raise KeyboardInterrupt()
            yield  # This iterator interrupts the coordinator after the first settled check.

        code, report = self.run_case((MOJO, PYTHON), core='missing', build=build,
                                     publish=publish, completions=interrupt)
        self.assertEqual(code, 130)
        self.assertFalse(report['passed'])
        self.assertEqual(report['status'], 'incomplete')
        self.assertEqual(report['counts']['skipped'], 1)
        self.assertEqual(report['counts']['failed'], 0)
        self.assertIn(len(calls), (1, 2))
        self.assertEqual(report['counts']['passed'], len(calls))
        self.assertEqual(report['counts']['incomplete'], 4 - len(calls))

    def test_timeout_bytes_remain_serializable_and_preserve_both_streams(self):
        timeout = subprocess.TimeoutExpired(['python'], 1, output=b'partial\xff', stderr=b'diagnostic')
        with patch('subprocess.run', side_effect=timeout):
            result = docs._run_isolated(['python'], 1, {})
        saved = json.loads(json.dumps(result.report()))
        self.assertIsNone(saved['returncode'])
        self.assertEqual(saved['stdout'], 'partial\ufffd')
        self.assertIn('diagnostic', saved['stderr'])
        self.assertIn('timeout', saved['stderr'])
