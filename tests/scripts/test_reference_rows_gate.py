"""Consolidating corpus runs preserves refusal, unsupported and independent-parity failures."""
from contextlib import redirect_stdout
import importlib.util
import io
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location('reference_rows_gate', ROOT / 'tests/store/dual_run/test_reference_rows.py')
gate = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(gate)
BRIDGE_SPEC = importlib.util.spec_from_file_location('bridge_rows_gate', ROOT / 'tests/store/dual_run/test_br_rows.py')
bridge = importlib.util.module_from_spec(BRIDGE_SPEC)
BRIDGE_SPEC.loader.exec_module(bridge)


def result(text='', code=0):
    counters = 'ROWS 3\nSAME 3\nPROVENS 2\nSAME_PROVENS 2\n'
    return gate.parse_output('sample.art', SimpleNamespace(stdout=counters + text, stderr='', returncode=code))


def run_gate(results, pinned=None, build_error=None):
    with patch.object(gate, 'build', return_value=build_error) as build, \
            patch.object(gate, 'run_all', return_value=results) as run, \
            patch.object(gate, 'read_pinned', return_value=pinned or {}), redirect_stdout(io.StringIO()):
        outcome = unittest.TestResult()
        unittest.defaultTestLoader.loadTestsFromTestCase(gate.ReferenceRowsTests).run(outcome)
    return outcome, build.call_count, run.call_count


class ReferenceAuditTests(unittest.TestCase):
    def test_two_independent_assertions_share_one_corpus_run(self):
        outcome, builds, runs = run_gate([result()])
        self.assertEqual(outcome.testsRun, 2)
        self.assertTrue(outcome.wasSuccessful(), outcome.errors + outcome.failures)
        self.assertEqual((builds, runs), (1, 1))

    def test_each_failure_channel_is_retained(self):
        cases = [
            result('REFUSED refl 7\n'), result('REFUSED Proven 4\n'),
            result('UNSUPPORTED refl | unavailable\n'), result('UNSUPPORTED Proven | unavailable\n'),
            result('MISMATCH refl 7 | batch: accepted | row: refused\n'),
            result('MISMATCH Proven 4 | reference: refused | kernel: accepted\n'),
            result()._replace(same=2), result()._replace(same_provens=1), result(code=3),
        ]
        for row in cases:
            with self.subTest(row=row):
                outcome, _, runs = run_gate([row])
                self.assertFalse(outcome.wasSuccessful())
                self.assertEqual(runs, 1)

    def test_unsupported_pins_keep_their_exact_counts_and_reasons(self):
        row = result('UNSUPPORTED refl | unavailable\n' * 2)
        allowed = {('sample.art', 'refl', 'unavailable'): 2}
        self.assertTrue(run_gate([row], allowed)[0].wasSuccessful())
        self.assertFalse(run_gate([row], {**allowed, ('sample.art', 'refl', 'unavailable'): 1})[0].wasSuccessful())
        self.assertEqual(gate.render([row]), 'article\trule\treason\tcount\nsample.art\trefl\tunavailable\t2\n')

    def test_incomplete_output_and_missing_corpus_cannot_pass(self):
        incomplete = gate.parse_output('sample.art', SimpleNamespace(stdout='ROWS 3\n', stderr='', returncode=0))
        self.assertIn('incomplete audit', incomplete.error)
        self.assertFalse(run_gate([incomplete])[0].wasSuccessful())
        self.assertFalse(run_gate([])[0].wasSuccessful())
        with self.assertRaisesRegex(ValueError, 'duplicate audit counter'):
            result('ROWS 3\n')

    def test_failed_build_never_launches_corpus(self):
        outcome, builds, runs = run_gate([], build_error='compile failed')
        self.assertFalse(outcome.wasSuccessful())
        self.assertEqual((builds, runs), (1, 0))

    def test_native_invocation_requests_both_checks_once(self):
        output = SimpleNamespace(stdout='ROWS 0\nSAME 0\nPROVENS 0\nSAME_PROVENS 0\n', stderr='', returncode=0)
        with patch.object(gate.subprocess, 'run', return_value=output) as run:
            row = gate.run_one('sample.art')
        run.assert_called_once()
        self.assertEqual(run.call_args.args[0][1], '--audit')
        self.assertIsNone(row.error)

    def test_default_parallelism_respects_environment_cpu_allowance(self):
        for module in (gate, bridge):
            for environment, expected in (({}, 2), ({'DUAL_RUN_JOBS': '1'}, 1)):
                with self.subTest(module=module.__name__, environment=environment), \
                        patch.object(module, 'cpu_jobs', return_value=2), \
                        patch.dict(module.os.environ, environment, clear=True), \
                        patch.object(module, 'accepted_articles', return_value=[]), \
                        patch.object(module.concurrent.futures, 'ThreadPoolExecutor') as pool:
                    pool.return_value.__enter__.return_value.map.return_value = []
                    self.assertEqual(module.run_all(), [])
                pool.assert_called_once_with(max_workers=expected)


if __name__ == '__main__':
    unittest.main()
