"""The test runner's pure parts: reading a driver's output, settling a driver's run, and grouping tests into drivers."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout, redirect_stderr
import io
import json
import re
import shutil
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from packages import GRAPH, ROOT
from commands import Result
import suite
import programs
from suite import Driver, Outcome, OutcomeStatus, drivers_of, parse_driver, settle


def driver(*stems, directory='tests/judgment_core'):
    return Driver('d', tuple((f'{directory}/{s}.mojo', ROOT / directory / f'{s}.mojo') for s in stems), ())


class ObjectPartsTests(unittest.TestCase):
    def test_scalar_tests_compile_in_smaller_objects(self):
        scalar = driver(*[f'test_{i:02}' for i in range(30)], directory='tests/scalar_tests/scalar')
        library = driver(*[f'test_{i:02}' for i in range(30)], directory='tests/library/judgment_shell')
        combined = Driver('d', scalar.members + library.members, ())
        parts = suite.object_parts(combined, ROOT)
        self.assertEqual([(p.name, len(p.members)) for p in parts],
                         [('d_library_0', 30), ('d_scalar_tests_0', 12), ('d_scalar_tests_1', 12), ('d_scalar_tests_2', 6)])
        self.assertEqual(sum((p.members for p in parts), ()), library.members + scalar.members)


class ShardTests(unittest.TestCase):
    def test_parts_are_disjoint_and_cover_every_unit(self):
        units = [('other', (f'tests/compile/p{i}.mojo', None, None)) for i in range(23)]
        parts = [suite.shard_of(units, i, 5) for i in range(1, 6)]
        self.assertEqual(sorted(u for part in parts for u in part), sorted(units))
        self.assertEqual({len(part) for part in parts}, {4, 5})

    def test_a_driver_unit_reports_its_selected_tests(self):
        d = driver('test_a', 'test_b')._replace(selected=('tests/judgment_core/test_b.mojo',))
        self.assertEqual(suite.unit_labels('driver', d), ['tests/judgment_core/test_b.mojo'])
        self.assertEqual(suite.unit_labels('other', ('tests/compile/p.mojo', None, None)), ['tests/compile/p.mojo'])


class ParseDriverTests(unittest.TestCase):
    def test_pass_and_fail(self):
        output = '\n'.join([
            'SUITE START a', 'SUITE PASS a 2000000000',
            'SUITE START b', 'FAIL b: wrong', 'SUITE FAIL b 1000 Error: 1 of 3 checks failed',
            'a later line of the failure',
            'SUITE START c', 'SUITE PASS c 5',
        ])
        outcomes, stopped, started, _ = parse_driver(output, ['a', 'b', 'c'])
        self.assertTrue(started)
        self.assertIsNone(stopped)
        self.assertEqual(outcomes['a'], Outcome(OutcomeStatus.PASSED, '', 2.0))
        self.assertFalse(outcomes['b'].ok)
        self.assertEqual(outcomes['b'].detail.splitlines(), ['FAIL b: wrong', 'Error: 1 of 3 checks failed', 'a later line of the failure'])
        self.assertTrue(outcomes['c'].ok)

    def test_stopped_and_unreported(self):
        outcomes, stopped, started, lines = parse_driver('SUITE START a\nSUITE PASS a 1\nSUITE START b\nsome output\ncrash', ['a', 'b', 'c'])
        self.assertTrue(started)
        self.assertEqual(stopped, 'b')
        self.assertEqual(lines, 'some output\ncrash')
        self.assertIsNone(outcomes['b'])
        self.assertIsNone(outcomes['c'])

    def test_never_started(self):
        outcomes, stopped, started, _ = parse_driver('tests/x.mojo:1:1: error: nope', ['a'])
        self.assertFalse(started)
        self.assertIsNone(stopped)
        self.assertEqual(outcomes, {'a': None})

    def test_markers_of_another_test_are_ignored(self):
        outcomes, _, _, _ = parse_driver('SUITE START a\nSUITE PASS b 1\nSUITE PASS a 1', ['a', 'b'])
        self.assertTrue(outcomes['a'].ok)
        self.assertIsNone(outcomes['b'])


class SettleTests(unittest.TestCase):
    def test_error_in_unselected_test_fails_shared_build_without_fallback(self):
        d = driver('test_a', 'test_b')._replace(selected=('tests/judgment_core/test_a.mojo',))
        result = programs.ProgramResult(Result(1, 'tests/judgment_core/test_b.mojo:3:4: error: bad', 1), None)
        settled, again, alone, failure = settle(d, result)
        self.assertEqual(list(settled), ['tests/judgment_core/test_a.mojo'])
        self.assertFalse(settled['tests/judgment_core/test_a.mojo'].ok)
        self.assertEqual((again, alone, failure), ([], [], None))

    def test_compile_error_in_a_test_runs_it_alone(self):
        d = driver('test_a', 'test_b', 'test_c')
        settled, again, alone, failure = settle(d, Result(1, 'tests/judgment_core/test_b.mojo:3:4: error: bad', 9.0))
        self.assertEqual(settled, {})
        self.assertEqual([m[0] for m in alone], ['tests/judgment_core/test_b.mojo'])
        self.assertEqual([m[0] for m in again], ['tests/judgment_core/test_a.mojo', 'tests/judgment_core/test_c.mojo'])
        self.assertIsNone(failure)

    def test_compile_error_in_a_package_and_its_tests_is_reported_once(self):
        d = driver('test_a', 'test_b')
        out = 'src/termbank/budget.mojo:6:8: error: no module\ntests/judgment_core/test_b.mojo:11:13: error: cannot call'
        settled, again, alone, failure = settle(d, Result(1, out, 9.0))
        self.assertEqual((again, alone, failure), ([], [], None))
        self.assertEqual(len(settled), 2)

    def test_compile_error_elsewhere_is_reported_once_for_all(self):
        d = driver('test_a', 'test_b')
        settled, again, alone, failure = settle(d, Result(1, 'src/judgment_core/kernel.mojo:3:4: error: bad', 9.0))
        self.assertEqual((again, alone, failure), ([], [], None))
        self.assertEqual(sorted(settled), ['tests/judgment_core/test_a.mojo', 'tests/judgment_core/test_b.mojo'])
        self.assertTrue(all(not o.ok and 'kernel.mojo' in o.detail for o in settled.values()))

    def test_stop_fails_the_test_and_reruns_the_rest(self):
        d = driver('test_a', 'test_b', 'test_c')
        out = 'SUITE START tests/judgment_core/test_a.mojo\nSUITE PASS tests/judgment_core/test_a.mojo 1\nSUITE START tests/judgment_core/test_b.mojo\nboom'
        settled, again, alone, failure = settle(d, Result(-11, out, 9.0))
        self.assertTrue(settled['tests/judgment_core/test_a.mojo'].ok)
        self.assertFalse(settled['tests/judgment_core/test_b.mojo'].ok)
        self.assertIn('status -11', settled['tests/judgment_core/test_b.mojo'].detail)
        self.assertEqual([m[0] for m in again], ['tests/judgment_core/test_c.mojo'])
        self.assertEqual((alone, failure), ([], None))

    def test_timeout_while_running(self):
        d = driver('test_a', 'test_b')
        settled, again, _, _ = settle(d, Result(None, 'SUITE START tests/judgment_core/test_a.mojo\n', 9.0))
        self.assertIn('timed out', settled['tests/judgment_core/test_a.mojo'].detail)
        self.assertEqual([m[0] for m in again], ['tests/judgment_core/test_b.mojo'])

    def test_bad_exit_after_every_report(self):
        d = driver('test_a')
        _, again, _, failure = settle(d, Result(1, 'SUITE START tests/judgment_core/test_a.mojo\nSUITE PASS tests/judgment_core/test_a.mojo 1\n', 9.0))
        self.assertEqual(again, [])
        self.assertIn('status 1', failure)

    def test_failed_compilation_cannot_supply_runtime_markers(self):
        d = driver('test_a', 'test_b')
        result = programs.ProgramResult(Result(1, 'SUITE START tests/judgment_core/test_a.mojo\nSUITE PASS tests/judgment_core/test_a.mojo 1\ncompile failed', 1), None)
        settled, again, alone, failure = settle(d, result)
        self.assertTrue(all(not o.ok for o in settled.values()))
        self.assertEqual((again, alone, failure), ([], [], None))


class ShownDetailTests(unittest.TestCase):
    def test_short_detail_is_printed_whole(self):
        detail = 'timed out compiling the driver d\n' + '\n'.join(f'line {i}' for i in range(40))
        self.assertEqual(suite.shown(detail), detail.splitlines())

    def test_long_detail_keeps_its_reason_and_tail(self):
        reason = 'the driver d did not compile, and its errors name none of its tests:'
        detail = reason + '\n' + '\n'.join(f'line {i}' for i in range(100))
        printed = suite.shown(detail)
        self.assertEqual(printed[0], reason)
        self.assertEqual(printed[1], '... 60 lines omitted ...')
        self.assertEqual(printed[2:], [f'line {i}' for i in range(60, 100)])

    def test_driver_failure_reason_survives_a_long_compiler_output(self):
        # A failed object build yields the reason and the last 40 lines of output; printing must not drop the reason.
        compile_output = '\n'.join(f'warning {i}' for i in range(500))
        result = programs.ProgramResult(Result(1, compile_output, 1.0), None)
        settled, again, alone, failure = settle(driver('test_a', 'test_b'), result)
        detail = settled['tests/judgment_core/test_a.mojo'].detail
        self.assertTrue(suite.shown(detail)[0].startswith('the driver d did not compile'))


class DriversTests(unittest.TestCase):
    def make(self, n, directory='tests/judgment_core', defines=()):
        return [(f'{directory}/t{i:02}.mojo', ROOT / directory / f't{i:02}.mojo', defines) for i in range(n)]

    def test_chunk_zero_is_one_stable_binary(self):
        tests = self.make(200)
        with patch.object(suite, 'CHUNK', 0):
            drivers = drivers_of(tests)
            self.assertEqual(drivers, drivers_of(list(reversed(tests))))
        self.assertEqual(len(drivers), 1)
        self.assertEqual(sorted(drivers[0].members), sorted((t[0], t[1]) for t in tests))

    def test_default_chunks_are_stable(self):
        tests = self.make(200)
        drivers = drivers_of(tests)
        self.assertEqual([len(d.members) for d in drivers], [suite.CHUNK] * (200 // suite.CHUNK) + [200 % suite.CHUNK] * (200 % suite.CHUNK > 0))
        self.assertEqual(sorted(m for d in drivers for m in d.members), sorted((t[0], t[1]) for t in tests))
        self.assertEqual(drivers, drivers_of(list(reversed(tests))))

    def test_chunking_is_explicit(self):
        with patch.object(suite, 'CHUNK', 12):
            drivers = drivers_of(self.make(25))
        self.assertEqual([len(d.members) for d in drivers], [12, 12, 1])

    def test_only_distinct_builds_are_separate(self):
        tests = self.make(2) + self.make(2, defines=('-D', 'TEST_VARIANT=regions')) + self.make(2, 'tests/termbank')
        drivers = drivers_of(tests)
        self.assertEqual([d.name for d in drivers], ['runtime_default_0', 'runtime_regions_0'])
        self.assertEqual([len(d.members) for d in drivers], [4, 2])

    def test_duplicate_filenames_share_a_driver(self):
        tests = self.make(2) + self.make(2, 'tests/judgment_core/sub')
        self.assertEqual(len(drivers_of(tests)), 1)

    def test_whole_repository_uses_one_binary_per_configuration_at_chunk_zero(self):
        with patch.object(suite, 'CHUNK', 0):
            drivers = drivers_of(suite.tests_of(None))
        self.assertEqual(len(drivers), 1 + len(suite.VARIANTS))
        self.assertEqual(sum(len(d.members) for d in drivers), len(suite.tests_of(None)))

    def test_whole_repository_chunks_cover_every_test(self):
        drivers = drivers_of(suite.tests_of(None))
        self.assertTrue(all(len(d.members) <= suite.CHUNK for d in drivers))
        self.assertEqual(sum(len(d.members) for d in drivers), len(suite.tests_of(None)))

    def test_filter_compiles_only_the_selected_programs(self):
        inventory = self.make(32)
        selected, contracts = suite.select_programs(inventory, [], ['t07.mojo'])
        units = suite.planned_units(selected, contracts)
        self.assertEqual(len(units), 1)
        self.assertEqual(units[0][1].members, ((inventory[7][0], inventory[7][1]),))
        # Overlapping requests must neither repeat a test nor pull in neighboring programs.
        selected, contracts = suite.select_programs(inventory, [], ['t07', 't07.mojo', 't21'])
        units = suite.planned_units(selected, contracts)
        self.assertEqual([label for _, d in units for label, _ in d.members],
                         [inventory[7][0], inventory[21][0]])


class PlanningTests(unittest.TestCase):
    def test_plan_never_builds_or_loads_a_toolchain(self):
        output = io.StringIO()
        with patch.object(suite, 'build') as build, patch.object(suite, 'pin') as pin, \
                patch.object(suite, 'compiler_identity') as compiler, redirect_stdout(output):
            code = suite.main(['--plan', '--with-store', 'tests/store/judgment_store/test_dag_conv_elim.mojo'])
        self.assertEqual(code, 0)
        build.assert_not_called()
        pin.assert_not_called()
        compiler.assert_not_called()
        plan = json.loads(output.getvalue())
        self.assertEqual(plan['runtime_programs'], 1)
        self.assertEqual(plan['standalone_programs'], 0)
        self.assertEqual(plan['units'][0]['programs'], plan['units'][0]['compilation_members'])

    def test_missing_pattern_fails_before_setup(self):
        with patch.object(suite, 'build') as build, patch.object(suite, 'pin') as pin, \
                redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as stopped:
            suite.main(['no-such-test-anywhere'])
        self.assertEqual(stopped.exception.code, 2)
        build.assert_not_called()
        pin.assert_not_called()

    def test_plan_shards_cover_each_selected_variant_once(self):
        runs = [(f'tests/judgment_core/test_{i}.mojo{suffix}', ROOT / f'tests/judgment_core/test_{i}.mojo', flags)
                for suffix, flags in [('', ()), (' [weak_hash]', ('-D', 'TEST_VARIANT=weak_hash'))]
                for i in range(20)]
        units = suite.planned_units(runs, [('compile/example', suite.run_compile, ROOT / 'example.mojo')])
        parts = [suite.describe_plan(suite.shard_of(units, i, 3), 1) for i in range(1, 4)]
        labels = [label for part in parts for unit in part['units'] for label in unit['programs']]
        self.assertEqual(sorted(labels), sorted([t[0] for t in runs] + ['compile/example']))
        self.assertEqual(len(labels), len(set(labels)))

    def test_driver_timings_distinguish_build_cache_and_failure(self):
        d = driver('test_a')
        scenarios = [
            (programs.ProgramResult(Result(0, '', 12.0), Result(0, '', 3.0)), 12.0, 3.0, False),
            (programs.ProgramResult(None, Result(0, '', 3.0)), 0.0, 3.0, True),
            (programs.ProgramResult(Result(1, 'compile failed', 7.0), None), 7.0, 0.0, False),
        ]
        for result, compile_seconds, run_seconds, reused in scenarios:
            with self.subTest(result=result):
                measured = suite.measured_unit('driver', d, result)
                self.assertEqual(measured['compilation_seconds'], compile_seconds)
                self.assertEqual(measured['execution_seconds'], run_seconds)
                self.assertEqual(measured['reused_executable'], reused)
        measured = suite.measured_unit('other', ('contract', None, None), Outcome(OutcomeStatus.PASSED, '', 4.0))
        self.assertNotIn('compilation_seconds', measured)  # This stage split is not measured.

    def test_failed_run_writes_a_failed_report(self):
        from types import SimpleNamespace
        label = 'tests/judgment_core/test_example.mojo'
        result = programs.ProgramResult(Result(0, '', 2.0),
            Result(0, f'SUITE START {label}\nSUITE FAIL {label} 1000000000 deliberate failure\n', 1.0))
        cache = SimpleNamespace(run=lambda *_: result, slots=threading.BoundedSemaphore(1))
        with tempfile.TemporaryDirectory() as directory:
            report = Path(directory) / 'nested/report.json'
            with patch.object(suite, 'BUILD', 'build'), patch.object(suite, 'TIMES', Path(directory) / 'times.json'), \
                    patch.object(suite, 'tests_of', return_value=[(label, ROOT / label, ())]), \
                    patch.object(suite, 'others_of', return_value=[]), patch.object(suite, '_load_times', return_value={}), \
                    patch.object(suite, 'pin', return_value=ROOT / 'build'), \
                    patch.object(suite, 'compiler_identity', return_value='test toolchain'), \
                    patch.object(suite, 'DriverCache', return_value=cache), \
                    redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                code = suite.main(['--no-build', '--report', str(report), 'test_example'])
            data = json.loads(report.read_text())
        self.assertEqual(code, 1)
        self.assertFalse(data['passed'])
        self.assertFalse(data['results'][label]['ok'])
        self.assertIn('deliberate failure', data['results'][label]['detail'])
        self.assertEqual(data['units'][0]['compilation_seconds'], 2.0)
        self.assertEqual(data['units'][0]['execution_seconds'], 1.0)

    def test_setup_failure_replaces_an_old_passing_report(self):
        with tempfile.TemporaryDirectory() as directory:
            report = Path(directory) / 'report.json'
            report.write_text('{"passed": true}')
            with patch.object(suite, 'build', side_effect=SystemExit('package build failed')), \
                    self.assertRaises(SystemExit):
                suite.main(['--report', str(report), 'test_dag_api.mojo'])
            data = json.loads(report.read_text())
        self.assertFalse(data['passed'])
        self.assertEqual(data['status'], 'setup_failed')
        self.assertEqual(data['setup_error'], 'package build failed')
        self.assertEqual(data['results'], {})

    def test_completed_results_are_visible_while_another_test_is_pending(self):
        from types import SimpleNamespace
        for interrupted in (False, True):
            with self.subTest(interrupted=interrupted), tempfile.TemporaryDirectory() as directory:
                report = Path(directory) / 'report.json'
                visible = threading.Event()
                output = io.StringIO()
                first = 'tests/compile/first.mojo'
                second = 'tests/compile/second.mojo'
                cache = SimpleNamespace(slots=threading.BoundedSemaphore(2))
                original_write = suite.write_report

                def publish(path, data):
                    original_write(path, data)
                    if first in data['results'] and data['status'] == 'incomplete':
                        visible.set()

                def finish_first(*_):
                    return Outcome(OutcomeStatus.PASSED if interrupted else OutcomeStatus.FAILED, '' if interrupted else 'early refusal', 1.0)

                def finish_second(*_):
                    self.assertTrue(visible.wait(5), 'first result was not published while second was pending')
                    data = json.loads(report.read_text())
                    self.assertFalse(data['passed'])
                    self.assertEqual(data['status'], 'incomplete')
                    self.assertEqual(list(data['results']), [first])
                    self.assertIn(('PASS ' if interrupted else 'FAIL ') + first, output.getvalue())
                    if interrupted:
                        raise RuntimeError('runner interrupted after a completed test')
                    return Outcome(OutcomeStatus.PASSED, '', 2.0)

                with patch.object(suite, 'BUILD', 'build'), patch.object(suite, 'TIMES', Path(directory) / 'times.json'), \
                        patch.object(suite, 'tests_of', return_value=[]), \
                        patch.object(suite, 'others_of', return_value=[(first, finish_first, ROOT / first),
                                                                    (second, finish_second, ROOT / second)]), \
                        patch.object(suite, '_load_times', return_value={}), \
                        patch.object(suite, 'pin', return_value=ROOT / 'build'), \
                        patch.object(suite, 'compiler_identity', return_value='test toolchain'), \
                        patch.object(suite, 'DriverCache', return_value=cache), \
                        patch.object(suite, 'write_report', side_effect=publish), \
                        redirect_stdout(output), redirect_stderr(io.StringIO()):
                    arguments = ['--no-build', '--jobs', '2', '--report', str(report)]
                    if interrupted:
                        with self.assertRaisesRegex(RuntimeError, 'runner interrupted'):
                            suite.main(arguments)
                    else:
                        self.assertEqual(suite.main(arguments), 1)
                data = json.loads(report.read_text())
                self.assertEqual(data['status'], 'incomplete' if interrupted else 'complete')
                self.assertFalse(data['passed'])
                self.assertEqual(len(data['results']), 1 if interrupted else 2)
                self.assertEqual(output.getvalue().count(('PASS ' if interrupted else 'FAIL ') + first), 1)

    def test_report_replacement_failure_preserves_readable_snapshot(self):
        with tempfile.TemporaryDirectory() as directory:
            report = Path(directory) / 'report.json'
            previous = {'passed': False, 'status': 'incomplete', 'results': {'completed': {'ok': True}}}
            suite.write_report(report, previous)
            with patch.object(suite.os, 'replace', side_effect=OSError('publication failed')), \
                    self.assertRaisesRegex(OSError, 'publication failed'):
                suite.write_report(report, {'passed': True, 'status': 'complete'})
            self.assertEqual(json.loads(report.read_text()), previous)
            self.assertEqual(list(Path(directory).iterdir()), [report])


class InventoryTests(unittest.TestCase):
    def test_batch_selection_across_programs_and_contracts(self):
        runs = [('library/cite',), ('store/replay',), ('library/cite [checked]',), ('library/views',)]
        contracts = [('compile/replay',), ('compile/retention',)]
        self.assertEqual(suite.select_programs(runs, contracts, []), (runs, contracts))
        with self.assertRaisesRegex(ValueError, 'absent'):
            suite.select_programs(runs, contracts, ['absent'])
        self.assertEqual(suite.select_programs(runs, contracts, ['cite', 'library/cite', 'replay']),
                         (runs[:3], contracts[:1]))
        with self.assertRaisesRegex(ValueError, 'absent'):
            suite.select_programs(runs, contracts, ['cite', 'absent'])

    def test_variant_paths_exist(self):
        for name, paths in suite.VARIANTS.items():
            for path in paths:
                with self.subTest(variant=name, path=path):
                    self.assertTrue((ROOT / path).is_file())

    def test_every_test_has_run_and_main(self):
        for path in sorted(ROOT.glob('tests/**/test_*.mojo')):
            with self.subTest(path=str(path.relative_to(ROOT))):
                text = path.read_text()
                self.assertRegex(text, r'(?m)^def main\(\) raises:')
                if suite.entrypoint(path) == 'run':
                    self.assertRegex(text, r'(?m)^def run\(\) raises:')
                    self.assertRegex(text, r'(?m)^def main\(\) raises:\n    run\(\)$')

    def test_driver_source_imports_and_reports_each_test(self):
        source = suite.object_source(['test_a', 'test_b'])
        self.assertEqual(re.findall(r'(?m)^import (\w+)$', source), ['test_a', 'test_b'])
        self.assertEqual(source.count('SUITE START'), 2)
        self.assertEqual(source.count('@no_inline\ndef _invoke_'), 2)
        main = suite.driver_source(['test_a', 'test_b'])
        self.assertNotIn('test_a.run()', main)
        self.assertIn('external_call["_invoke_test_a", Int32]()', main)


class CompileProgramTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / 'program.mojo'
        self.path.write_text('# output: expected\n')

    def test_compiler_diagnostics_are_separate_from_program_output(self):
        with patch.object(programs, 'run', side_effect=[Result(0, 'compiler diagnostic\n', 2), Result(0, 'expected\n', 1)]) as command:
            outcome = suite.run_compile(self.path, 10)
        self.assertTrue(outcome.ok)
        self.assertIn('compiler diagnostic', outcome.detail)
        self.assertEqual(command.call_args_list[0].args[0][:2], ['mojo', 'build'])
        self.assertAlmostEqual(command.call_args_list[1].args[1].remaining(), 8, delta=0.1)

    def test_compile_failure_does_not_execute(self):
        with patch.object(programs, 'run', return_value=Result(1, 'invalid program', 1)) as command:
            outcome = suite.run_compile(self.path)
        self.assertFalse(outcome.ok)
        self.assertIn('compil', outcome.detail)
        self.assertEqual(command.call_count, 1)

    def test_runtime_failures_and_extra_output_are_not_hidden(self):
        for result in (Result(1, 'expected\n', 1), Result(0, 'expected\nwarning', 1), Result(None, '', 8)):
            with self.subTest(result=result), patch.object(programs, 'run', side_effect=[Result(0, '', 2), result]):
                self.assertFalse(suite.run_compile(self.path, 10).ok)

    def test_compile_time_consumes_the_execution_deadline(self):
        with patch.object(programs, 'run', return_value=Result(0, '', 11)) as command:
            outcome = suite.run_compile(self.path, 10)
        self.assertFalse(outcome.ok)
        self.assertEqual(command.call_count, 1)

    def test_compile_fail_timeout_is_not_an_expected_rejection(self):
        self.path.write_text('# expect: expected error\n')
        with patch.object(suite, 'run', return_value=Result(None, 'expected error', 10)):
            self.assertFalse(suite.run_compile_fail(self.path, 10).ok)


class DriverCacheTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for path in ('tests/judgment_core/test_a.mojo', 'tests/support/helper.mojo', 'build/judgment_core.mojoc'):
            file = self.root / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text('from support.helper import helper\nfrom judgment_core import Kernel\n' if path.endswith('test_a.mojo') else 'original')
        self.d = Driver('d', (('a', self.root / 'tests/judgment_core/test_a.mojo'),), ())
        self.calls = []
        self.fail_compile = False

    def run_command(self, cmd, timeout, **options):
        self.calls.append(cmd)
        if cmd[:2] == ['mojo', 'build']:
            if self.fail_compile:
                return Result(1, 'compile error', 1.0)
            Path(cmd[cmd.index('-o') + 1]).write_text('complete executable')
            return Result(0, '', 1.0)
        self.assertEqual(Path(cmd[0]).read_text(), 'complete executable')
        return Result(0, 'SUITE START tests/judgment_core/test_a.mojo\nSUITE PASS tests/judgment_core/test_a.mojo 1\n', 0.1)

    def cache(self, identity='compiler v1'):
        return suite.DriverCache(self.root, identity)

    def test_reuses_compilation_but_runs_every_time(self):
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache = self.cache()
            for _ in range(2):
                self.assertEqual(cache.run(self.d, 10).returncode, 0)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)
        self.assertEqual(len(self.calls), 4)

    def test_filters_reuse_compilation_and_only_execute_requested_members(self):
        other = self.root / 'tests/judgment_core/test_b.mojo'
        other.write_text('')
        driver = self.d._replace(members=(*self.d.members, ('b', other)))
        executions = []
        def selected(command, timeout, **options):
            if command[:2] == ['mojo', 'build']:
                return self.run_command(command, timeout)
            executions.append([*command, *options["env"]["JUDGMENT_SUITE_SELECTION"].splitlines()])
            self.assertEqual(len(command), 1)
            identity = options["env"]["JUDGMENT_SUITE_SELECTION"]
            return Result(0, f'SUITE START {identity}\nSUITE PASS {identity} 1\n', 1)
        with patch.object(programs, 'run', side_effect=selected):
            cache = self.cache()
            for label in ('a', 'b'):
                filtered = driver._replace(selected=(label,))
                result = cache.run(filtered, 10)
                settled, again, alone, failure = settle(filtered, result, root=self.root)
                self.assertEqual(list(settled), [label])
                self.assertEqual((again, alone, failure), ([], [], None))
        self.assertEqual(sum(command[:2] == ['mojo', 'build'] and '--emit' not in command for command in self.calls), 1)
        self.assertEqual([command[1:] for command in executions], [['tests/judgment_core/test_a.mojo'], ['tests/judgment_core/test_b.mojo']])

    def test_crash_reuses_pinned_binary_even_after_cache_eviction(self):
        other = self.root / 'tests/judgment_core/test_b.mojo'
        other.write_text('')
        driver = self.d._replace(members=(*self.d.members, ('b', other)))
        executed = []
        def crashing(cmd, timeout, **options):
            if cmd[:2] == ['mojo', 'build']:
                return self.run_command(cmd, timeout)
            executed.append(cmd)
            if len(executed) == 1:
                for path in cache.cache.iterdir(): path.unlink()
                return Result(-11, 'SUITE START tests/judgment_core/test_a.mojo\ncrash', 1)
            self.assertEqual(cmd[1:], [])
            self.assertEqual(options['env']['JUDGMENT_SUITE_SELECTION'], 'tests/judgment_core/test_b.mojo')
            return Result(0, 'SUITE START tests/judgment_core/test_b.mojo\nSUITE PASS tests/judgment_core/test_b.mojo 1', 1)
        with patch.object(programs, 'run', side_effect=crashing):
            cache = self.cache()
            result = cache.run(driver, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)
        self.assertEqual(executed[0][0], executed[1][0])
        outcomes, stopped, _, _ = parse_driver(result.output, ['tests/judgment_core/test_a.mojo', 'tests/judgment_core/test_b.mojo'])
        self.assertIsNone(stopped)
        self.assertFalse(outcomes['tests/judgment_core/test_a.mojo'].ok)
        self.assertTrue(outcomes['tests/judgment_core/test_b.mojo'].ok)

    def test_filtered_crash_never_runs_unselected_members(self):
        members = list(self.d.members)
        for name in ('b', 'c'):
            path = self.root / ('tests/judgment_core/test_' + name + '.mojo')
            path.write_text('')
            members.append((name, path))
        driver = self.d._replace(members=tuple(members), selected=('a', 'c'))
        executions = []
        def crashing(command, timeout, **options):
            if command[:2] == ['mojo', 'build']:
                return self.run_command(command, timeout)
            executions.append([*command, *options["env"]["JUDGMENT_SUITE_SELECTION"].splitlines()])
            if len(executions) == 1:
                return Result(-11, 'SUITE START tests/judgment_core/test_a.mojo\n', 1)
            return Result(0, 'SUITE START tests/judgment_core/test_c.mojo\nSUITE PASS tests/judgment_core/test_c.mojo 1\n', 1)
        with patch.object(programs, 'run', side_effect=crashing):
            result = self.cache().run(driver, 10)
        self.assertEqual([command[1:] for command in executions], [
            ['tests/judgment_core/test_a.mojo', 'tests/judgment_core/test_c.mojo'],
            ['tests/judgment_core/test_c.mojo']])
        self.assertEqual(executions[0][0], executions[1][0])
        settled, again, alone, failure = settle(driver, result, root=self.root)
        self.assertEqual(set(settled), {'a', 'c'})
        self.assertFalse(settled['a'].ok)
        self.assertTrue(settled['c'].ok)
        self.assertEqual((again, alone, failure), ([], [], None))

    def test_ambiguous_sibling_helpers_are_refused_before_compiling(self):
        other = self.root / 'tests/other/test_a.mojo'
        other.parent.mkdir()
        other.write_text('from local_helper import value\n')
        self.d.members[0][1].write_text(other.read_text())
        for path in (other, self.d.members[0][1]):
            (path.parent / 'local_helper.mojo').write_text('def value() -> Int: return 1\n')
        driver = self.d._replace(members=(*self.d.members, ('b', other)))
        with patch.object(programs, 'run', side_effect=self.run_command):
            with self.assertRaisesRegex(ValueError, 'ambiguous import'):
                self.cache().run(driver, 10)
        self.assertEqual(self.calls, [])

    def test_malformed_import_source_is_a_normal_refusal(self):
        self.d.members[0][1].write_text('def main():\n    var x = (\n')
        with self.assertRaisesRegex(ValueError, 'cannot inspect test imports'):
            self.cache().run(self.d, 10)

    def test_crash_between_markers_runs_remaining_tests_and_preserves_failure(self):
        other = self.root / 'tests/judgment_core/test_b.mojo'
        other.write_text('')
        driver = self.d._replace(members=(*self.d.members, ('b', other)))
        executions = []
        def crashing(command, timeout, **options):
            if command[:2] == ['mojo', 'build']:
                return self.run_command(command, timeout)
            executions.append([*command, *options["env"]["JUDGMENT_SUITE_SELECTION"].splitlines()])
            if len(executions) == 1:
                return Result(-11, 'SUITE START tests/judgment_core/test_a.mojo\nSUITE PASS tests/judgment_core/test_a.mojo 1\n', 1)
            return Result(0, 'SUITE START tests/judgment_core/test_b.mojo\nSUITE PASS tests/judgment_core/test_b.mojo 1\n', 1)
        with patch.object(programs, 'run', side_effect=crashing):
            result = self.cache().run(driver, 10)
        settled, again, alone, failure = settle(driver, result, root=self.root)
        self.assertTrue(all(outcome.ok for outcome in settled.values()))
        self.assertEqual((again, alone), ([], []))
        self.assertIsNotNone(failure)
        self.assertEqual(len(executions), 2)
        self.assertEqual(executions[0][0], executions[1][0])
        self.assertEqual(executions[1][1:], ['tests/judgment_core/test_b.mojo'])

    def test_compile_diagnostics_keep_original_paths_after_staging_cleanup(self):
        def invalid(cmd, timeout, **options):
            staged = Path(cmd[2 + cmd[2:].index('-o') - 1]).parent
            aliases = list(staged.glob('_suite_*.mojo'))
            self.assertEqual(len(aliases), 1)
            return Result(1, f'{aliases[0]}:1:1: error: bad test', 1)
        with patch.object(programs, 'run', side_effect=invalid):
            result = self.cache().run(self.d, 10)
        self.assertIn(str(self.d.members[0][1]) + ':1:1: error:', result.output)
        self.assertNotIn('_suite_', result.output)

    def test_each_compilation_input_invalidates(self):
        with patch.object(programs, 'run', side_effect=self.run_command):
            self.cache().run(self.d, 10)
            for path in ('tests/judgment_core/test_a.mojo', 'tests/support/helper.mojo', 'build/judgment_core.mojoc'):
                file = self.root / path
                file.write_text(file.read_text() + '\n# changed\n')
                self.cache().run(self.d, 10)
            self.cache('compiler v2').run(self.d, 10)
            self.cache('compiler v2').run(self.d._replace(defines=('-D', 'TEST_VARIANT=regions')), 10)
            self.cache('compiler v2').run(self.d._replace(name='other_module'), 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 7)

    def test_package_selection_survives_generation_change(self):
        # A termbank driver has no dependency on judgment_core or apn_mojo.
        member = self.d.members[0][1]
        member.write_text('from termbank import TermBank\n')
        generations = []
        for name, judgment_core, bank in [('one', 'old', 'same'), ('two', 'new', 'same'), ('three', 'new', 'changed')]:
            folder = self.root / 'build' / '.generations' / name
            folder.mkdir(parents=True)
            (folder / 'termbank.mojoc').write_text(bank)
            (folder / 'termbank.stamp').write_text(bank + ' key')
            (folder / 'judgment_core.mojoc').write_text(judgment_core)
            generations.append(folder)
        with patch.object(programs, 'run', side_effect=self.run_command):
            for folder in generations[:2]:
                with patch.object(suite, 'BUILD', str(folder)):
                    self.cache().run(self.d, 10)
            self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)
            with patch.object(suite, 'BUILD', str(generations[2])):
                self.cache().run(self.d, 10)
            self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 2)
        self.assertIn(str(generations[0]), self.calls[0])

    def test_compiled_transitive_dependencies_invalidate(self):
        self.d.members[0][1].write_text('from judgment_core import Kernel\n')
        for name in ('termbank', 'apn_mojo'):
            (self.root / 'build' / f'{name}.mojoc').write_text('original')
        with patch.object(programs, 'run', side_effect=self.run_command):
            self.cache().run(self.d, 10)
            (self.root / 'build/termbank.mojoc').write_text('changed')
            self.cache().run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 2)

    def test_source_beside_compiled_package_invalidates(self):
        self.d.members[0][1].write_text('from judgment_core import Kernel\n')
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache = self.cache()
            cache.run(self.d, 10)
            (self.root / 'build/judgment_core.mojo').write_text('comptime Kernel = 1\n')
            with self.assertRaisesRegex(ValueError, 'ambiguous import'):
                cache.run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)

    def test_unknown_compiled_package_keeps_conservative_dependencies(self):
        self.d.members[0][1].write_text('from foreign import value\n')
        (self.root / 'build/foreign.mojoc').write_text('foreign')
        with patch.object(programs, 'run', side_effect=self.run_command):
            self.cache().run(self.d, 10)
            (self.root / 'build/judgment_core.mojoc').write_text('could be imported by foreign')
            self.cache().run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 2)

    def test_source_shadow_before_compiled_package_invalidates(self):
        self.d.members[0][1].write_text('from judgment_core import Kernel\n')
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache = self.cache()
            cache.run(self.d, 10)
            shadow = self.d.members[0][1].parent / 'judgment_core.mojo'
            shadow.write_text('comptime Kernel = 1\n')
            with self.assertRaisesRegex(ValueError, 'ambiguous import'):
                cache.run(self.d, 10)
            shadow.unlink()
            cache.run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)

    def test_selected_package_is_read_from_pinned_directory(self):
        self.d.members[0][1].write_text('from termbank import TermBank\n')
        folder = self.root / 'pinned'
        folder.mkdir()
        (folder / 'termbank.mojoc').write_text('pinned')
        with patch.object(suite, 'BUILD', str(folder)), patch.object(programs, 'run', side_effect=self.run_command):
            self.cache().run(self.d, 10)
            # A moving compatibility alias and unrelated test are not inputs.
            (self.root / 'build/termbank.mojoc').write_text('unrelated current generation')
            (self.root / 'tests/support/helper.mojo').write_text('unrelated')
            self.cache().run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)

    def test_failed_compile_is_never_cached(self):
        with patch.object(programs, 'run', side_effect=self.run_command):
            self.fail_compile = True
            self.assertEqual(self.cache().run(self.d, 10).returncode, 1)
            self.fail_compile = False
            self.assertEqual(self.cache().run(self.d, 10).returncode, 0)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)

    def test_failed_link_reuses_objects_without_publishing_executable(self):
        fail_link = True
        def linking(command, timeout, **options):
            if command[:2] == ['mojo', 'build'] and '--emit' not in command and fail_link:
                self.calls.append(command)
                return Result(1, 'link failed', 1)
            return self.run_command(command, timeout)
        cache = self.cache()
        with patch.object(programs, 'run', side_effect=linking):
            self.assertEqual(cache.run(self.d, 10).returncode, 1)
            self.assertEqual(len(list(cache.cache.iterdir())), 1)
            fail_link = False
            self.assertEqual(cache.run(self.d, 10).returncode, 0)
        self.assertEqual(sum('--emit' in command for command in self.calls), 1)
        self.assertEqual(sum(command[:2] == ['mojo', 'build'] and '--emit' not in command for command in self.calls), 2)

    def test_edit_rebuilds_only_affected_component_object(self):
        other = self.root / 'tests/store/test_b.mojo'
        other.parent.mkdir()
        other.write_text('')
        driver = self.d._replace(members=(*self.d.members, ('b', other)))
        def complete(command, timeout, **options):
            result = self.run_command(command, timeout)
            if command[:2] != ['mojo', 'build']:
                return Result(0, '\n'.join(f'SUITE START {p.relative_to(self.root)}\nSUITE PASS {p.relative_to(self.root)} 1' for _, p in driver.members), 1)
            return result
        with patch.object(programs, 'run', side_effect=complete):
            cache = self.cache()
            self.assertEqual(cache.run(driver, 10).returncode, 0)
            other.write_text('# changed Store test\n')
            self.assertEqual(cache.run(driver, 10).returncode, 0)
        objects = [Path(command[command.index('-o') - 1]).name for command in self.calls if '--emit' in command]
        self.assertEqual(objects.count('d_judgment_core_0.mojo'), 1)
        self.assertEqual(objects.count('d_store_0.mojo'), 2)

    def test_source_change_during_link_refuses_mixed_executable(self):
        def editing(command, timeout, **options):
            result = self.run_command(command, timeout)
            if command[:2] == ['mojo', 'build'] and '--emit' not in command:
                self.d.members[0][1].write_text('changed during link')
            return result
        cache = self.cache()
        with patch.object(programs, 'run', side_effect=editing):
            result = cache.run(self.d, 10)
        self.assertEqual(result.returncode, 1)
        self.assertIn('changed during linking', result.output)
        self.assertEqual(len(list(cache.cache.iterdir())), 1)  # The independently valid object remains.
        self.assertTrue(all(command[:2] == ['mojo', 'build'] for command in self.calls))

    def test_object_and_standalone_compilers_share_job_limit(self):
        other = self.root / 'tests/store/test_b.mojo'
        other.parent.mkdir()
        other.write_text('')
        contract = self.root / 'reject.mojo'
        contract.write_text('# expect: rejected\n')
        driver = self.d._replace(members=(*self.d.members, ('b', other)))
        cache = suite.DriverCache(self.root, 'compiler v1', jobs=2)
        release, standalone, objects, excess = (threading.Event() for _ in range(4))
        lock = threading.Lock()
        active = attempts = 0
        original_compile = cache.compile
        def attempted(*arguments):
            nonlocal attempts
            with lock:
                attempts += 1
                if attempts >= 2: objects.set()
            return original_compile(*arguments)
        def observed(command, timeout, **options):
            nonlocal active
            if command[:2] != ['mojo', 'build']:
                return Result(0, '\n'.join(f'SUITE START {p.relative_to(self.root)}\nSUITE PASS {p.relative_to(self.root)} 1' for _, p in driver.members), 0)
            with lock:
                active += 1
                if active > 2: excess.set()
            try:
                if str(contract) in command: standalone.set()
                if not release.wait(5): raise AssertionError('compiler test did not release workers')
                if str(contract) in command: return Result(1, 'rejected', 0)
                return self.run_command(command, timeout)
            finally:
                with lock: active -= 1
        with patch.object(cache, 'compile', side_effect=attempted), patch.object(programs, 'run', side_effect=observed), patch.object(suite, 'run', side_effect=observed), ThreadPoolExecutor(max_workers=2) as pool:
            check = suite._launch(pool, 'other', ('reject', suite.run_compile_fail, contract), None, {}, 10, cache.slots)
            try:
                self.assertTrue(standalone.wait(5))
                built = suite._launch(pool, 'driver', driver, lambda d: cache.run(d, 10), {}, 10, cache.slots)
                self.assertTrue(objects.wait(5))
                self.assertFalse(excess.wait(0.1))
            finally:
                release.set()
            self.assertTrue(check.result().ok)
            self.assertEqual(built.result().returncode, 0)
        self.assertFalse(excess.is_set())

    def test_linked_build_has_fresh_bounded_budgets_for_each_step(self):
        remaining = []
        def measured(command, timeout, **options):
            remaining.append(timeout.remaining())
            result = self.run_command(command, timeout)
            return result._replace(seconds=9 if command[:2] == ['mojo', 'build'] else 1)
        with patch.object(programs, 'run', side_effect=measured):
            self.assertEqual(self.cache().run(self.d, 10).returncode, 0)
        self.assertEqual(len(remaining), 3)  # Object, executable link, execution.
        self.assertTrue(all(9 < value <= 10 for value in remaining))

    def test_over_budget_object_is_not_published_or_linked(self):
        def too_slow(command, timeout, **options):
            return self.run_command(command, timeout)._replace(seconds=11)
        cache = self.cache()
        with patch.object(programs, 'run', side_effect=too_slow):
            self.assertIsNone(cache.run(self.d, 10).returncode)
        self.assertEqual(len(self.calls), 1)
        self.assertEqual(list(cache.cache.iterdir()), [])

    def test_cached_driver_startup_failure_is_an_execution_failure(self):
        def failing(cmd, timeout, **options):
            result = self.run_command(cmd, timeout)
            return result if cmd[:2] == ['mojo', 'build'] else Result(-11, 'startup crashed', 0.1)
        with patch.object(programs, 'run', side_effect=failing):
            for _ in range(2):
                result = self.cache().run(self.d, 10)
                settled, again, alone, failure = settle(self.d, result, root=self.root)
                self.assertIn('exited with status -11 before its first test', settled['a'].detail)
                self.assertEqual((again, alone, failure), ([], [], None))
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)

    def test_source_change_during_build_is_not_published(self):
        def editing(cmd, timeout, **options):
            result = self.run_command(cmd, timeout)
            if cmd[:2] == ['mojo', 'build']:
                (self.root / 'tests/support/helper.mojo').write_text('edited during build')
            return result
        with patch.object(programs, 'run', side_effect=editing):
            self.assertEqual(self.cache().run(self.d, 10).returncode, 1)
        self.assertEqual(list((self.root / '.cache/drivers/bin').glob('*')), [])

    def test_source_changed_then_restored_during_build_is_not_published(self):
        def editing(cmd, timeout, **options):
            result = self.run_command(cmd, timeout)
            if cmd[:2] == ['mojo', 'build']:
                path = self.root / 'tests/support/helper.mojo'
                old = path.read_text()
                path.write_text('transient content')
                path.write_text(old)
            return result
        with patch.object(programs, 'run', side_effect=editing):
            self.cache().run(self.d, 10)
        self.assertEqual(list((self.root / '.cache/drivers/bin').glob('*')), [])

    def test_concurrent_compilers_publish_only_complete_binaries(self):
        barrier = threading.Barrier(2)
        def concurrent(cmd, timeout, **options):
            if cmd[:2] == ['mojo', 'build']:
                barrier.wait(timeout=5)
            return self.run_command(cmd, timeout)
        with patch.object(programs, 'run', side_effect=concurrent), ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(lambda _: self.cache().run(self.d, 10), range(2)))
        self.assertTrue(all(r.returncode == 0 for r in results))
        self.assertEqual(len(list((self.root / '.cache/drivers/bin').glob('*'))), 2)

    def test_unrelated_source_does_not_recompile_but_transitive_source_does(self):
        helper = self.root / 'tests/support/helper.mojo'
        helper.write_text('from .leaf import value\n')
        leaf = helper.with_name('leaf.mojo')
        leaf.write_text('comptime value = 1\n')
        unrelated = helper.with_name('unrelated.mojo')
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache = self.cache()
            cache.run(self.d, 10)
            unrelated.write_text('comptime unused = 1\n')
            cache.run(self.d, 10)
            self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)
            leaf.write_text('comptime value = 2\n')
            cache.run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 2)

    def test_unknown_import_falls_back_to_all_test_sources(self):
        self.d.members[0][1].write_text('import unknown\n')
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache = self.cache()
            cache.run(self.d, 10)
            (self.root / 'tests/support/helper.mojo').write_text('changed')
            cache.run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 2)

    def test_transient_shadow_during_compilation_is_not_published(self):
        def transient(cmd, timeout, **options):
            result = self.run_command(cmd, timeout)
            if cmd[:2] == ['mojo', 'build']:
                shadow = self.root / 'tests/judgment_core/support/helper.mojo'
                shadow.parent.mkdir()
                shadow.write_text('used only during this compilation')
                shadow.unlink()
                shadow.parent.rmdir()
            return result
        with patch.object(programs, 'run', side_effect=transient):
            cache = self.cache()
            cache.run(self.d, 10)
        self.assertEqual(list(cache.cache.iterdir()), [])

    def test_deleted_input_after_compilation_runs_without_publication(self):
        def deleting(cmd, timeout, **options):
            result = self.run_command(cmd, timeout)
            if cmd[:2] == ['mojo', 'build']:
                self.d.members[0][1].unlink()
            return result
        with patch.object(programs, 'run', side_effect=deleting):
            cache = self.cache()
            self.assertEqual(cache.run(self.d, 10).returncode, 1)
        self.assertEqual(list(cache.cache.iterdir()), [])

    def test_new_shadow_module_invalidates_resolution(self):
        self.d.members[0][1].write_text('import support.helper\n')
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache = self.cache()
            cache.run(self.d, 10)
            shadow = self.root / 'tests/judgment_core/support/helper.mojo'
            shadow.parent.mkdir(parents=True)
            shadow.write_text('comptime shadow = 1\n')
            with self.assertRaisesRegex(ValueError, 'ambiguous import'):
                cache.run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)

    def test_initializer_binding_precedes_child_module(self):
        self.d.members[0][1].write_text('from support import helper\n')
        init = self.root / 'tests/support/__init__.mojo'
        init.write_text('comptime helper = 1\n')
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache = self.cache()
            cache.run(self.d, 10)
            (init.parent / 'helper.mojo').write_text('changed irrelevant child')
            cache.run(self.d, 10)
            self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 1)
            init.write_text('')
            cache.run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 2)

    def test_conditional_initializer_binding_cannot_hide_child_dependency(self):
        self.d.members[0][1].write_text('from support import helper\n')
        init = self.root / 'tests/support/__init__.mojo'
        init.write_text('comptime if False:\n    comptime helper = 1\n')
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache = self.cache()
            cache.run(self.d, 10)
            (init.parent / 'helper.mojo').write_text('changed child')
            cache.run(self.d, 10)
        self.assertEqual(sum(c[:2] == ['mojo', 'build'] and '--emit' not in c for c in self.calls), 2)

    def test_fingerprints_share_reads_and_detect_edit_then_restore(self):
        cache = self.cache()
        path = self.d.members[0][1]
        original = Path.read_bytes
        with patch.object(Path, 'read_bytes', autospec=True, side_effect=original) as read:
            cache.inputs(self.d, ['build', 'tests', 'tests/judgment_core'])
            cache.inputs(self.d, ['build', 'tests', 'tests/judgment_core'])
            self.assertEqual(sum(c.args[0] == path for c in read.call_args_list), 1)
            content = path.read_text()
            path.write_text(content + '# transient\n')
            path.write_text(content)
            cache.inputs(self.d, ['build', 'tests', 'tests/judgment_core'])
            self.assertEqual(sum(c.args[0] == path for c in read.call_args_list), 2)

    def test_eviction_never_removes_the_executable_in_use(self):
        cache = self.cache()
        cache.MAX_ENTRIES = 0
        with patch.object(programs, 'run', side_effect=self.run_command):
            self.assertEqual(cache.run(self.d, 10).returncode, 0)
        self.assertEqual(list(cache.cache.iterdir()), [])

    def test_concurrent_eviction_keeps_both_private_executables(self):
        cache = self.cache()
        cache.MAX_ENTRIES = 1
        rendezvous = threading.Barrier(2)
        def concurrent(cmd, timeout, **options):
            if cmd[:2] != ['mojo', 'build']:
                rendezvous.wait(timeout=5)
            return self.run_command(cmd, timeout)
        with patch.object(programs, 'run', side_effect=concurrent), ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(lambda i: cache.run(self.d._replace(name=f'd{i}'), 10), range(2)))
        self.assertTrue(all(r.returncode == 0 for r in results))
        self.assertEqual(len(list(cache.cache.iterdir())), 1)

    def test_cache_is_bounded_by_count_and_size(self):
        cache = self.cache()
        cache.MAX_ENTRIES = 2
        with patch.object(programs, 'run', side_effect=self.run_command):
            for i in range(4):
                cache.run(self.d._replace(name=f'd{i}'), 10)
        self.assertEqual(len(list(cache.cache.iterdir())), 2)
        cache.MAX_BYTES = 1
        with patch.object(programs, 'run', side_effect=self.run_command):
            cache.run(self.d, 10)
        self.assertEqual(list(cache.cache.iterdir()), [])


@unittest.skipUnless(shutil.which('mojo'), 'native runner regression requires Mojo')
class NativeDriverTests(unittest.TestCase):
    def test_duplicate_modules_helpers_and_crash_recovery_share_one_binary(self):
        self.qualify_objects()

    @unittest.skipUnless((ROOT / 'build/judgment_core.mojoc').is_file(), 'kernel object integration requires built packages')
    def test_kernel_and_shared_generic_helpers_link_across_objects(self):
        self.qualify_objects(kernel=True)

    def qualify_objects(self, kernel=False):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'build').mkdir()
            if kernel:
                # The kernel and every package it imports, as the package graph states them.
                for name in ('judgment_core', *sorted(GRAPH['judgment_core'])):
                    for suffix in ('mojoc', 'stamp'):
                        original = ROOT / 'build' / (name + '.' + suffix)
                        if original.is_file():
                            (root / 'build' / original.name).symlink_to(original.resolve())
            (root / 'tests').mkdir()
            imports = 'from judgment_core import core_prefix\nfrom termbank import Budget\nfrom termbank.dag import DagBank\n' if kernel else ''
            body = '    var bank = DagBank()\n    var budget = Budget(100000)\n    var w = bank.writer()\n    _ = core_prefix(w, budget)\n' if kernel else ''
            (root / 'tests/shared.mojo').write_text(imports + 'from std.sys import argv\n\n@no_inline\ndef shared[n: Int](value: Int) raises -> Int:\n' + body + '    return value + n + len(argv())\n')
            members = []
            for directory, helper, value in [('library/a', 'help_a', 1), ('store/b', 'help_b', 2)]:
                folder = root / 'tests' / directory
                folder.mkdir(parents=True)
                (folder / (helper + '.mojo')).write_text(f'def value() -> Int:\n    return {value}\n')
                path = folder / 'test_same.mojo'
                path.write_text(f'from {helper} import value\nfrom shared import shared\nfrom std.sys import argv\nfrom std.testing import assert_equal, TestSuite\n\ndef test_body() raises:\n    assert_equal(len(argv()), 1)\n    assert_equal(value(), {value})\n    assert_equal(shared[7](value()), {value} + 7 + len(argv()))\n\ndef main() raises:\n    TestSuite.discover_tests[__functions_in_module()]().run()\n')
                members.append((str(path.relative_to(root)), path))
            crash = root / 'tests/judgment_core/test_crash.mojo'
            crash.parent.mkdir()
            crash.write_text('from std.ffi import external_call, c_int\n\ndef run() raises:\n    _ = external_call["exit", c_int](c_int(17))\n\ndef main() raises:\n    run()\n')
            members.insert(0, (str(crash.relative_to(root)), crash))
            failure_path = root / 'tests/library/a/test_failure.mojo'
            failure_path.write_text('from std.testing import assert_equal\n\ndef main() raises:\n    assert_equal(1, 2)\n')
            members.append((str(failure_path.relative_to(root)), failure_path))
            driver = Driver('native_combined', tuple(members), ())
            cache = suite.DriverCache(root, suite.compiler_identity(), jobs=2)
            cache.MAX_ENTRIES = 1  # Objects must stay pinned through linking, then the executable alone suffices.
            commands = []
            original_run = programs.run
            def observed(command, timeout, **options):
                commands.append([*command, *options.get('env', {}).get('JUDGMENT_SUITE_SELECTION', '').splitlines()])
                return original_run(command, timeout, **options)
            with patch.object(programs, 'run', side_effect=observed), patch.object(suite, 'BUILD', 'build'):
                # A cold optimized Kernel object can take several minutes; the replay uses the linked binary.
                for timeout in (1200 if kernel else 120, 120):
                    result = cache.run(driver, timeout)
                    settled, again, alone, failure = settle(driver, result, root=root)
                    self.assertEqual((again, alone, failure), ([], [], None), result.output)
                    self.assertFalse(settled[members[0][0]].ok)
                    self.assertIn('status 17', settled[members[0][0]].detail)
                    self.assertTrue(all(settled[label].ok for label, _ in members[1:-1]), result.output)
                    self.assertFalse(settled[members[-1][0]].ok)
                    self.assertNotIn('driver exited', settled[members[-1][0]].detail)
                filtered = driver._replace(selected=(members[1][0],))
                result = cache.run(filtered, 120)
                settled, again, alone, failure = settle(filtered, result, root=root)
                self.assertEqual(list(settled), [members[1][0]])
                self.assertTrue(settled[members[1][0]].ok, result.output)
                self.assertEqual((again, alone, failure), ([], [], None))
            compilations = [command for command in commands if command[:2] == ['mojo', 'build']]
            executions = [command for command in commands if command[:2] != ['mojo', 'build']]
            self.assertEqual(sum('--emit' in command for command in compilations), 3)
            self.assertEqual(sum('--emit' not in command for command in compilations), 1)
            self.assertEqual(len(executions), 5)
            self.assertEqual(executions[-1][1:], [members[1][0]])
            for first, resumed in (executions[:2], executions[2:4]):
                self.assertEqual(first[0], resumed[0])
                self.assertEqual(resumed[1:], [label for label, _ in members[1:]])


if __name__ == '__main__':
    unittest.main()
