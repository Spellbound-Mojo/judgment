"""The core gate compares one execution per parity client, with compiler output kept separate."""
from contextlib import redirect_stdout
import io
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'bindings'))
import core_test as gate


class CoreGateTests(unittest.TestCase):
    def run_gate(self, mismatch=None, fail_execution=False):
        calls = []
        def run(command, **options):
            calls.append((command, options))
            if command[:2] == ['mojo', 'build']:
                return SimpleNamespace(returncode=0, stdout='compiler output\n')
            name = Path(command[0]).name
            if len(command) == 1 and name in ('work_parity', 'parity_client', 'parity_facade'):
                if fail_execution and name == 'work_parity':
                    raise subprocess.CalledProcessError(1, command)
                return SimpleNamespace(returncode=0, stdout='different\n' if name == mismatch else 'proof output\n')
            return SimpleNamespace(returncode=0, stdout='proof output\n')
        with patch.object(gate.subprocess, 'run', side_effect=run), redirect_stdout(io.StringIO()):
            gate.main()
        return calls

    def test_each_parity_client_runs_once_and_keeps_exact_comparisons(self):
        calls = self.run_gate()
        self.assertIn('--variant', calls[0][0])
        self.assertIn('all', calls[0][0])
        for name in ('work_parity', 'parity_client', 'parity_facade'):
            executions = [(cmd, opts) for cmd, opts in calls if len(cmd) == 1 and Path(cmd[0]).name == name]
            self.assertEqual(len(executions), 1, name)
            self.assertTrue(executions[0][1]['check'])
        for source in ('work_parity.mojo', 'refusal_parity.mojo'):
            self.assertFalse(any('--run' in cmd and any(arg.endswith(source) for arg in cmd) for cmd, _ in calls))
        client_builds = [cmd for cmd, _ in calls if cmd[:2] == ['mojo', 'build'] and str(gate.CLIENT) in cmd]
        self.assertEqual(len(client_builds), 2)
        for command in client_builds:
            self.assertIn('-O3', command)
            self.assertIn('-ljudgment', command)

    def test_both_output_mismatches_fail(self):
        for name in ('work_parity', 'parity_client'):
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, 'parity'):
                self.run_gate(mismatch=name)

    def test_compile_failure_does_not_execute(self):
        with patch.object(gate.subprocess, 'run', return_value=SimpleNamespace(returncode=1)) as run, \
                redirect_stdout(io.StringIO()), self.assertRaisesRegex(SystemExit, 'compile'):
            gate.compile_client('compile', 'example.mojo', 'example')
        run.assert_called_once()
        self.assertEqual(run.call_args.args[0][:2], ['mojo', 'build'])

    def test_runtime_failure_stops_gate(self):
        with self.assertRaises(subprocess.CalledProcessError):
            self.run_gate(fail_execution=True)


if __name__ == '__main__':
    unittest.main()
