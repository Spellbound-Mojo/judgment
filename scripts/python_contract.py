"""Run a unittest contract in a subprocess and report coverage as structured data.

The suite consumes this private report, never human-readable unittest output.
Plain assertion scripts must expose a TestCase so discovery cannot omit them.
"""
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest


class CoverageResult(unittest.TextTestResult):
    """Keep successful tests and subtests distinct from omissions."""
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.successes = 0
        self.successful_subtests = 0

    def addSuccess(self, test):
        super().addSuccess(test)
        self.successes += 1

    def addSubTest(self, test, subtest, error):
        super().addSubTest(test, subtest, error)
        if error is None:
            self.successful_subtests += 1


def coverage(result, selected):
    """Preserve failures first; skipped or unexecuted assertions never qualify."""
    counts = dict(selected=selected, tests_run=result.testsRun,
                  successes=result.successes, successful_subtests=result.successful_subtests,
                  failures=len(result.failures), errors=len(result.errors), skips=len(result.skipped),
                  expected_failures=len(result.expectedFailures),
                  unexpected_successes=len(result.unexpectedSuccesses))
    return dict(version=1, counts=counts,
                skipped=[dict(test=test.id(), reason=reason) for test, reason in result.skipped])


def classify(report):
    """Validate private runner metadata before assigning a program outcome."""
    fields = {'selected', 'tests_run', 'successes', 'successful_subtests', 'failures', 'errors',
              'skips', 'expected_failures', 'unexpected_successes'}
    if not isinstance(report, dict) or type(report.get('version')) is not int or report['version'] != 1:
        raise ValueError('unsupported Python contract report')
    counts = report.get('counts')
    if not isinstance(counts, dict) or set(counts) != fields:
        raise ValueError('invalid Python contract counts')
    if any(type(value) is not int or value < 0 for value in counts.values()):
        raise ValueError('Python contract counts must be nonnegative integers')
    if counts['successes'] > counts['tests_run'] or counts['tests_run'] > counts['selected']:
        raise ValueError('inconsistent Python contract test counts')
    skipped = report.get('skipped')
    if (not isinstance(skipped, list) or len(skipped) != counts['skips'] or
            any(not isinstance(item, dict) or set(item) != {'test', 'reason'} or
                any(not isinstance(value, str) for value in item.values()) for item in skipped)):
        raise ValueError('invalid Python contract skip details')
    if counts['failures'] or counts['errors'] or counts['unexpected_successes']:
        return 'failed'
    if counts['expected_failures']:
        return 'incomplete'
    if counts['skips']:
        return 'incomplete' if counts['successes'] or counts['successful_subtests'] else 'skipped'
    if not counts['tests_run'] or counts['tests_run'] < counts['selected']:
        return 'incomplete'
    if counts['successes'] != counts['tests_run']:
        return 'incomplete'
    return 'passed'


def write_report(path, report):
    """Publish a complete result atomically; interruption leaves no false pass."""
    with tempfile.NamedTemporaryFile(mode='w', dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            json.dump(report, stream, indent=2)
            stream.write('\n')
            stream.flush()
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)


def main(argv=None):
    path, output = map(Path, sys.argv[1:] if argv is None else argv)
    path = path.resolve()
    # Match ordinary script imports and argv while keeping unittest.main out
    # of import time. Register the module for dataclasses and load_tests hooks.
    sys.path.insert(0, str(path.parent))
    sys.argv = [str(path)]
    spec = importlib.util.spec_from_file_location('_judgment_contract', path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    suite = unittest.defaultTestLoader.loadTestsFromModule(module)
    selected = suite.countTestCases()
    result = unittest.TextTestRunner(resultclass=CoverageResult, verbosity=2).run(suite)
    report = coverage(result, selected)
    write_report(output, report)
    return 1 if classify(report) == 'failed' else 0


if __name__ == '__main__':
    sys.exit(main())
