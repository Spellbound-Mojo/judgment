"""Native Scalar cases share one checked load without broadening a focused selection."""
from contextlib import redirect_stdout, redirect_stderr
import io
import json
from pathlib import Path
import re
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts' / 'scalar'))
import test_integration as integration


class SharedLibraryTests(unittest.TestCase):
    def test_complete_selection_has_one_checked_execution(self):
        steps = integration.execution_steps([])
        checked = [s for s in steps if s['source'] == integration.CHECKED_SOURCE]
        self.assertEqual(len(checked), 1)
        self.assertEqual(checked[0]['cases'], list(integration.CHECKED_CASES))
        self.assertEqual(len(steps), 8)
        self.assertEqual(len({s['source'] for s in steps}), len(steps))
        self.assertEqual(sorted(c for s in steps for c in s['cases']), sorted(n for n, _ in integration.GATES))

    def test_focused_selection_controls_the_actual_mojo_switches(self):
        step, = integration.execution_steps(['h2_positive', 'h2_conversion', 'h2_positive'])
        self.assertEqual(step['cases'], ['h2_positive', 'h2_conversion'])
        settings = dict(s.split('=') for s in step['flags'][1::2])
        source = (integration.ROOT / step['source']).read_text()
        switches = re.findall(r'get_defined_string\["(SCALAR_CHECK_\w+)"', source)
        self.assertEqual(set(settings), set(switches))
        enabled = {name for name, value in settings.items() if value == '1'}
        self.assertEqual(enabled, {'SCALAR_CHECK_H2_POSITIVE', 'SCALAR_CHECK_H2_CONVERSION'})
        self.assertTrue(all(value == '0' for name, value in settings.items() if name not in enabled))

    def test_plan_and_invalid_case_do_not_launch_commands(self):
        output = io.StringIO()
        with patch.object(integration.subprocess, 'run') as run, redirect_stdout(output):
            self.assertEqual(integration.main(['--plan', '--only', 'h2_full']), 0)
        run.assert_not_called()
        self.assertEqual(json.loads(output.getvalue())[0]['cases'], ['h2_full'])
        with patch.object(integration.subprocess, 'run') as run, redirect_stderr(io.StringIO()), \
                self.assertRaises(SystemExit) as stopped:
            integration.main(['--only', 'missing'])
        self.assertEqual(stopped.exception.code, 2)
        run.assert_not_called()

    def test_selected_native_cases_compile_and_execute_once(self):
        with tempfile.TemporaryDirectory() as directory, \
                patch.object(integration, 'OUTPUT', Path(directory)), \
                patch.object(integration.subprocess, 'run', return_value=SimpleNamespace(returncode=0)) as run, \
                redirect_stdout(io.StringIO()):
            self.assertEqual(integration.main(['--no-build', '--only', 'h2_positive', '--only', 'h2_full']), 0)
            report = json.loads((Path(directory) / 'report.json').read_text())
        self.assertEqual(run.call_count, 2)
        self.assertEqual(run.call_args_list[0].args[0].count(integration.CHECKED_SOURCE), 1)
        self.assertIn('SCALAR_CHECK_H2_CONVERSION=0', run.call_args_list[0].args[0])
        self.assertEqual(len(run.call_args_list[1].args[0]), 1)
        self.assertTrue(report['passed'])
        self.assertEqual([s['name'] for s in report['steps']], ['compile-checked_library', 'checked_library'])

    def test_compile_failure_does_not_run_or_report_success(self):
        with tempfile.TemporaryDirectory() as directory, \
                patch.object(integration, 'OUTPUT', Path(directory)), \
                patch.object(integration.subprocess, 'run', return_value=SimpleNamespace(returncode=1)) as run, \
                redirect_stdout(io.StringIO()):
            with self.assertRaises(SystemExit):
                integration.main(['--no-build', '--only', 'h2_full'])
            report = json.loads((Path(directory) / 'report.json').read_text())
        self.assertEqual(run.call_count, 1)
        self.assertFalse(report['passed'])
        self.assertEqual(report['steps'][0]['returncode'], 1)


if __name__ == '__main__':
    unittest.main()
