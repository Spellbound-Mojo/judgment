"""Build the packages, then run every test program, compile program, compile-fail program, and variant (T1.1).

Programs, each kind in sorted path order (G1):

1. tests/**/test_*.mojo, compiled against the packages and run; a test
   passes when it exits with status 0;
2. tests/compile/*.mojo, which must compile, run, and print exactly the text
   of their first line, `# output: ...`;
3. tests/compile_fail/*.mojo, which must fail to compile with an error
   containing the text of their first line, `# expect: ...`.

A variant is a test build: its tests are compiled with
`-D TEST_VARIANT=NAME` against the same packages (`mojo precompile` takes
no `-D`; the define reaches code in a precompiled package). Without
`--variant`, every program and every variant runs; with it, only that
variant's tests run. The runner prints each program's result as its batch
finishes, and exits with status 1 when any fails.

Runtime tests share bounded, cached drivers per build configuration. Stable
private module aliases disambiguate equal filenames without changing test sources.
Path filters select compilation as well as execution; --plan shows the selection
without building anything. --report records build and execution costs separately,
publishing incomplete snapshots after each batch and a complete report at the end.
Every invocation runs the selected tests; --single is a debugging escape hatch.
Compiler-rejection and standalone
compile contracts remain separate. Crashed tests fail individually; remaining
tests resume through the same pinned executable, without recompilation.
"""
import argparse
from dataclasses import dataclass
from enum import Enum
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import hashlib
import fcntl
import os
from pathlib import Path
import re
import sys
import tempfile
import time
import threading
import tokenize
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import build  # noqa: E402
from packages import ROOT, build_packages  # noqa: E402
from commands import Deadline, Result, cpu_jobs, run  # noqa: E402
import programs  # noqa: E402
from python_contract import classify as classify_python  # noqa: E402
from store.fixtures import inspect as fixture_issues  # noqa: E402
from artifacts import pin, toolchain_identity as compiler_identity  # noqa: E402
from mojo_dependencies import Fingerprints, dependencies, logical_path  # noqa: E402
from mojo_source import scan  # noqa: E402

BUILD = 'build'
TIMES = ROOT / '.cache' / 'suite_times.json'
CHUNK = 16
"""Runtime tests per driver, each split into per-component objects of at most this many; 16 keeps the compiler
under about 10 GiB (one build-wide driver, with objects of up to 64, exceeded 13.7 GB). Zero uses one driver per build."""
TIMEOUT = 1800
COMPONENT_TESTS = ('library', 'scalar_tests', 'store', 'judgment_mathlib')
STORE_TESTS = frozenset({
    'tests/scalar_tests/integration/test_checked_library.mojo',
    'tests/scalar_tests/scalar/test_h2_source_checks.mojo',
    'tests/scalar_tests/integration/test_store_scalar_library.mojo',
    'tests/scalar_tests/integration/test_judgment_mathlib_dag.mojo',
    'tests/scalar_tests/integration/test_dag_model.mojo',
    'tests/scalar_tests/integration/test_dag_model_cases.mojo',
    'tests/scalar_tests/integration/test_dag_h2_images.mojo',
    'tests/scalar_tests/integration/test_dag_h2_full_bootstrap.mojo',
    'tests/scalar_tests/integration/test_dag_model_stub.mojo',
})
"""Seconds a program may take, compiling and running, by default."""
LIBRARY_PROGRAMS = frozenset({
    'tests/scalar_tests/scalar/test_library_reference.mojo',
    'tests/scalar_tests/integration/test_checked_library.mojo',
    'tests/scalar_tests/integration/test_store_scalar_library.mojo',
})
"""Programs that outlast the driver limit: the shared checked library fixture, the full Scalar library round trip,
and the library reference-page generator.
Never in the default inventory; run when a pattern names them
(`--single` with a longer `--timeout`) and by `test-scalar-integration` (scripts/scalar/test_integration.py)."""
# Each variant's tests, by path relative to the repository root.
VARIANTS = {
    'weak_hash': [
        'tests/termbank/dag/test_dag_dedup.mojo',
        'tests/termbank/dag/test_dag_workspace.mojo',
        'tests/termbank/dag/test_dag_commit.mojo',
        'tests/termbank/dag/test_dag_stress.mojo',
        *sorted(str(p.relative_to(ROOT)) for p in ROOT.glob('tests/judgment_core/checker/test_*.mojo')),
        'tests/judgment_core/testing/test_reference_closure.mojo',
    ],
}


class OutcomeStatus(str, Enum):
    PASSED = 'passed'
    FAILED = 'failed'
    SKIPPED = 'skipped'
    INCOMPLETE = 'incomplete'


@dataclass(frozen=True)
class Outcome:
    """A settled program outcome; omitted coverage is never a pass."""
    status: OutcomeStatus
    detail: str
    seconds: float
    coverage: dict | None = None

    @property
    def ok(self):
        return self.status is OutcomeStatus.PASSED

    def report(self):
        return dict(status=self.status.value, ok=self.ok, detail=self.detail,
                    seconds=self.seconds, coverage=self.coverage)


class Driver(NamedTuple):
    """Tests compiled into one program: its name, its tests as (label, path), and the build's defines."""
    name: str
    members: tuple
    defines: tuple
    selected: tuple | None = None

    def active(self):
        """Execution selection; full membership still determines compilation."""
        return self.members if self.selected is None else tuple(m for m in self.members if m[0] in self.selected)


def _mojo(*args):
    return ['mojo', *args]


def _tail(text, lines=40):
    return '\n'.join(text.strip().splitlines()[-lines:])


def shown(detail, lines=40):
    """The part of a failure's detail to print: all of it, or its first line and its last lines.

    A detail begins with the reason a test or driver failed, followed by the
    output that led there, such as the end of the compiler's output. Cutting
    a long detail keeps the reason and says how much was left out.
    """
    parts = detail.splitlines()
    if len(parts) <= lines + 1:
        return parts
    return [parts[0], f'... {len(parts) - 1 - lines} lines omitted ...', *parts[-lines:]]


def _first_line(path, prefix):
    lines = path.read_text().splitlines()
    if not lines or not lines[0].startswith(prefix):
        return None
    return lines[0][len(prefix):].strip()


def run_test(path, defines=(), timeout=TIMEOUT):
    """Compile a test against the packages and run it; it passes when it exits with status 0."""
    result = build_and_run(path, [*defines, '-I', BUILD, '-I', 'tests'], timeout)
    if result.compile_output.strip():
        print(f'{path}: compiler diagnostics:\n{result.compile_output}', file=sys.stderr)
    if result.returncode == 0:
        return Outcome(OutcomeStatus.PASSED, result.compile_output, result.seconds)
    if result.returncode is None:
        return Outcome(OutcomeStatus.FAILED, f'timed out after {timeout} s\n' + _tail(result.output), result.seconds)
    return Outcome(OutcomeStatus.FAILED, result.output.strip(), result.seconds)


def build_and_run(path, flags, timeout):
    """Compile into private temporary storage, then run only after successful compilation."""
    with tempfile.TemporaryDirectory(prefix='judgment_core-program-') as temp:
        binary = Path(temp) / 'program'
        return programs.build_and_run(path, binary, flags, timeout)


def entrypoint(path, root=ROOT):
    """Keep each imported suite's original public entry point."""
    relative = path.relative_to(root)
    return 'main' if len(relative.parts) > 1 and relative.parts[1] in COMPONENT_TESTS else 'run'


def enabled(label, *, with_store=False, with_nat=False, with_search=False):
    """Select optional integration programs without depending on leftover build artifacts."""
    path = label.split(' [', 1)[0]
    # The judgment_mathlib tests read the library through the Store.
    store = path.startswith('tests/store/') or path.startswith('tests/judgment_mathlib/') or path in STORE_TESTS
    nat = path.startswith('tests/nat/')
    search = path.startswith('tests/search/')
    return (with_store or not store) and (with_nat or not nat) and (with_search or not search)


def object_source(stems, entrypoints=None, identities=None):
    """Export isolated test bodies with a fixed non-throwing C boundary."""
    lines = ['"""Generated test object; exceptions remain inside each export."""',
             'from std.time import perf_counter_ns']
    lines += [f'import {s}' for s in stems]
    for s in stems:
        identity = (identities or {}).get(s, s)
        lines += [
            '', '', '@export', '@no_inline', f'def _invoke_{s}() abi("C") -> Int32:',
            f'    print("SUITE START {identity}", flush=True)',
            '    var start = perf_counter_ns()',
            '    try:',
            f'        {s}.{(entrypoints or {}).get(s, "run")}()',
            f'        print("SUITE PASS {identity}", perf_counter_ns() - start, flush=True)',
            '    except e:',
            f'        print("SUITE FAIL {identity}", perf_counter_ns() - start, e, flush=True)',
            '    return 0',
        ]
    return '\n'.join(lines) + '\n'


def driver_source(stems, entrypoints=None, identities=None):
    """Select exported test bodies from one linked executable."""
    lines = ['"""Generated test dispatcher; test objects are linked, not inlined."""',
             'from std.os import getenv', 'from std.ffi import external_call',
             '', '', 'def main():',
             '    var selection = getenv("JUDGMENT_SUITE_SELECTION", "*")',
             '    var names = selection.split("\\n")', '    var selected: Bool']
    for s in stems:
        identity = (identities or {}).get(s, s)
        lines += ['    selected = selection == "*"',
                  '    for name in names:',
                  f'        if name == "{identity}": selected = True',
                  '    if selected:',
                  f'        _ = external_call["_invoke_{s}", Int32]()']
    return '\n'.join(lines) + '\n'


OBJECT_SIZES = {'scalar_tests': 12}
"""Tests per object for components whose tests compile large: 53 Scalar tests in one object exceeded 13 GiB."""


def object_parts(driver, root, size=64):
    """Stable component groups bound optimization units without splitting binaries."""
    groups = {}
    for label, path in driver.members:
        groups.setdefault(path.relative_to(root).parts[1], []).append((label, path))
    return [Driver(f'{driver.name}_{component}_{i // step}', tuple(members[i:i + step]), driver.defines)
            for component, members in sorted(groups.items())
            for step in [OBJECT_SIZES.get(component, size)]
            for i in range(0, len(members), step)]


def parse_driver(output, stems):
    """Read a driver's output: each test's Outcome, or None when it was not reported, and the test it stopped in, if any.

    A test's detail is what it printed between its markers and the message
    of its failure; the lines after a failure, up to the next test, belong
    to it too.
    """
    outcomes = {s: None for s in stems}
    current, lines, failed, started = None, [], None, False
    for line in output.splitlines():
        if line.startswith('SUITE START '):
            current, lines, failed, started = line[len('SUITE START '):], [], None, True
            continue
        m = re.match(r'SUITE (PASS|FAIL) (\S+) (\d+) ?(.*)$', line)
        if m and m[2] == current and current in outcomes:
            seconds = int(m[3]) / 1e9
            if m[1] == 'PASS':
                outcomes[current] = Outcome(OutcomeStatus.PASSED, '', seconds)
            else:
                outcomes[current] = Outcome(OutcomeStatus.FAILED, '\n'.join(lines + [m[4]]), seconds)
                failed = current
            current = None
        elif current is not None:
            lines.append(line)
        elif failed is not None:
            o = outcomes[failed]
            outcomes[failed] = Outcome(OutcomeStatus.FAILED, o.detail + '\n' + line, o.seconds)
    stopped = current if current in outcomes else None
    return outcomes, stopped, started, '\n'.join(lines) if stopped else ''


def named_tests(output, members):
    """The tests of a driver that its compile errors name, or none when an error lies outside its tests.

    An error in a package or a support module shows up in the tests that
    use it too; it is the driver's error, not theirs.
    """
    named = set()
    for m in re.finditer(r'^(\S+\.mojo):\d+:\d+: error:', output, re.M):
        path = Path(m[1])
        named.add((path if path.is_absolute() else ROOT / path).resolve())
    tests = {path.resolve() for _, path in members}
    if not named <= tests:
        return []
    return [(label, path) for label, path in members if path.resolve() in named]


def settle(driver, result, root=ROOT):
    """Decide what a driver's run settled: (outcomes by label, tests to run in a driver again, tests to run alone, a driver failure or None)."""
    members = driver.active()
    by_stem = {str(p.relative_to(root)): (label, p) for label, p in members}
    runtime_output = result.output if getattr(result, 'compiled', None) is not False else ''
    outcomes, stopped, started, stopped_lines = parse_driver(runtime_output, list(by_stem))
    settled = {}
    if not started:
        if getattr(result, 'compiled', False):
            why = 'timed out before its first test' if result.returncode is None else f'exited with status {result.returncode} before its first test'
            reason = f'the compiled driver {driver.name} {why}:\n' + _tail(result.output)
            return {label: Outcome(OutcomeStatus.FAILED, reason, 0.0) for label, _ in members}, [], [], None
        if result.returncode is None:
            reason = f'timed out compiling the driver {driver.name}\n' + _tail(result.output)
            return {label: Outcome(OutcomeStatus.FAILED, reason, 0.0) for label, _ in members}, [], [], None
        # A compile error in an unselected test still prevents this shared build.
        alone = named_tests(result.output, members)
        if alone:
            return {}, [m for m in members if m not in alone], alone, None
        reason = f'the driver {driver.name} did not compile, and its errors name none of its tests:\n' + _tail(result.output)
        return {label: Outcome(OutcomeStatus.FAILED, reason, 0.0) for label, _ in members}, [], [], None
    for stem, outcome in outcomes.items():
        if outcome is not None:
            settled[by_stem[stem][0]] = outcome
    if stopped is not None:
        why = 'timed out' if result.returncode is None else f'the driver stopped with status {result.returncode}'
        settled[by_stem[stopped][0]] = Outcome(OutcomeStatus.FAILED, (stopped_lines + '\n' + why).strip(), 0.0)
    again = [by_stem[s] for s, o in outcomes.items() if o is None and s != stopped]
    failure = None
    if not again and stopped is None and result.returncode != 0:
        failure = f'every test reported, but the driver exited with status {result.returncode}:\n' + _tail(result.output)
    return settled, again, [], failure


def run_compile(path, timeout=TIMEOUT):
    """Run a program that must compile and print exactly its `# output:` line."""
    expected = _first_line(path, '# output:')
    if expected is None:
        return Outcome(OutcomeStatus.FAILED, 'first line is not "# output: ..."', 0.0)
    result = build_and_run(path, ['-I', BUILD], timeout)
    printed = result.output.strip()
    if not result.compiled:
        return Outcome(OutcomeStatus.FAILED, 'compilation failed:\n' + printed, result.seconds)
    if result.compile_output.strip():
        print(f'{path}: compiler diagnostics:\n{result.compile_output}', file=sys.stderr)
    if result.returncode != 0:
        return Outcome(OutcomeStatus.FAILED, printed if result.returncode is not None else f'timed out after {timeout} s', result.seconds)
    if printed != expected:
        return Outcome(OutcomeStatus.FAILED, f'printed {printed!r}, expected {expected!r}', result.seconds)
    return Outcome(OutcomeStatus.PASSED, result.compile_output, result.seconds)


def run_compile_fail(path, timeout=TIMEOUT):
    """Compile a program that must fail with an error containing its `# expect:` line."""
    expected = _first_line(path, '# expect:')
    if expected is None:
        return Outcome(OutcomeStatus.FAILED, 'first line is not "# expect: ..."', 0.0)
    with tempfile.TemporaryDirectory(prefix='judgment_core-compile-fail-') as temp:
        result = run(_mojo('build', '-I', BUILD, '-I', 'tests', str(path), '-o', str(Path(temp) / 'program')), timeout)
    if result.returncode is None:
        return Outcome(OutcomeStatus.FAILED, f'timed out compiling after {timeout} s\n' + _tail(result.output), result.seconds)
    if result.returncode == 0:
        return Outcome(OutcomeStatus.FAILED, 'compiled, but must not', result.seconds)
    if expected not in result.output:
        return Outcome(OutcomeStatus.FAILED, f'error does not contain {expected!r}:\n{result.output.strip()}', result.seconds)
    return Outcome(OutcomeStatus.PASSED, '', result.seconds)


def tests_of(variant):
    """The test programs to run: (label, path, defines)."""
    if variant is not None:
        if variant not in VARIANTS:
            raise SystemExit(f'unknown variant {variant!r}; known: {", ".join(sorted(VARIANTS))}')
        names = [variant]
        plain = []
    else:
        names = sorted(VARIANTS)
        plain = sorted(ROOT.glob('tests/**/test_*.mojo'))
    result = [(str(p.relative_to(ROOT)), p, ()) for p in plain]
    for name in names:
        result += [(f'{p} [{name}]', ROOT / p, ('-D', f'TEST_VARIANT={name}')) for p in sorted(VARIANTS[name])]
    return result


def others_of(variant):
    """The compile and compile-fail programs: (label, function, path); none when a variant is selected."""
    if variant is not None:
        return []
    rel = lambda p: str(p.relative_to(ROOT))
    roots = [ROOT / 'tests', *(ROOT / 'tests' / name for name in (*COMPONENT_TESTS, 'search'))]
    result = [(rel(p), run_compile, p) for root in roots for p in sorted((root / 'compile').glob('*.mojo'))]
    result += [(rel(p), run_compile_fail, p) for root in roots for p in sorted((root / 'compile_fail').glob('*.mojo'))]
    result += [(rel(p), run_python, p) for name in COMPONENT_TESTS
               for p in sorted((ROOT / 'tests' / name).rglob('test_*.py'))]
    return result


def run_python(path, timeout=TIMEOUT):
    """Run unittest contracts with private coverage metadata and the usual process deadline."""
    with tempfile.TemporaryDirectory(prefix='judgment-python-contract-') as directory:
        report = Path(directory) / 'result.json'
        result = run([sys.executable, str(ROOT / 'scripts/python_contract.py'), str(path), str(report)], timeout)
        if result.returncode is None:
            return Outcome(OutcomeStatus.FAILED, f'timed out after {timeout} s\n' + result.output, result.seconds)
        try:
            coverage = json.loads(report.read_text())
            status = OutcomeStatus(classify_python(coverage))
        except (OSError, ValueError, TypeError) as error:
            return Outcome(OutcomeStatus.FAILED, f'Python contract report unavailable or invalid: {error}\n' +
                           result.output, result.seconds)
        if result.returncode != 0:
            status = OutcomeStatus.FAILED
        return Outcome(status, result.output, result.seconds, coverage)


def drivers_of(tests):
    """Use one stable driver per define set; chunk only when explicitly requested."""
    groups = {}
    for label, path, defines in tests:
        groups.setdefault(defines, []).append((label, path))
    result = []
    for defines, members in sorted(groups.items()):
        tag = 'runtime_' + (defines[1].split('=')[1] if defines else 'default')
        ordered = sorted(members)
        size = CHUNK or len(ordered)
        result += [Driver(f'{tag}_{i // size}', tuple(ordered[i:i + size]), defines)
                   for i in range(0, len(ordered), size)]
    return result


def planned_units(tests, contracts, *, single=False):
    """Compile exactly the selected tests; unrelated inventory neighbors never enter a driver."""
    units = ([('test', (label, path)) for label, path, _ in tests] if single else
             [('driver', driver) for driver in drivers_of(tests)])
    return units + [('other', contract) for contract in contracts]


def describe_plan(units, jobs):
    """A compiler-free inventory of execution and compilation membership."""
    entries = []
    for kind, item in units:
        entries.append(dict(kind=kind, name=item.name if kind == 'driver' else item[0],
                            programs=unit_labels(kind, item),
                            compilation_members=([label for label, _ in item.members]
                                                 if kind == 'driver' else [item[0]])))
    return dict(compiler_jobs=jobs,
                runtime_programs=sum(len(e['programs']) for e in entries if e['kind'] != 'other'),
                standalone_programs=sum(e['kind'] == 'other' for e in entries),
                units=entries)


def measured_unit(kind, item, result):
    """Keep driver compilation separate from execution instead of charging it to individual tests."""
    record = dict(kind=kind, name=item.name if kind == 'driver' else item[0],
                  programs=unit_labels(kind, item), seconds=result.seconds)
    if kind == 'driver':
        record.update(compilation_seconds=result.compilation.seconds if result.compilation else 0.0,
                      execution_seconds=result.execution.seconds if result.execution else 0.0,
                      reused_executable=result.compilation is None)
    # Standalone Outcome values combine compilation and execution; do not invent a split.
    return record


def write_report(path, data):
    """Atomically replace a report so concurrent readers never see partial JSON."""
    if path is not None:
        path.parent.mkdir(parents=True, exist_ok=True)
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent,
                                             prefix=f'.{path.name}.', delete=False) as output:
                temporary = Path(output.name)
                json.dump(data, output, indent=2)
                output.write('\n')
            os.replace(temporary, path)
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)


def show_outcome(label, outcome):
    """Print a settled test immediately, including its failure diagnostics."""
    labels = {OutcomeStatus.PASSED: 'PASS', OutcomeStatus.FAILED: 'FAIL',
              OutcomeStatus.SKIPPED: 'SKIP', OutcomeStatus.INCOMPLETE: 'INCOMPLETE'}
    print(labels[outcome.status] + ' ' + label, flush=True)
    if not outcome.ok:
        print('\n'.join('    ' + line for line in shown(outcome.detail)), flush=True)


def select_programs(runtimes, contracts, patterns):
    """Select the union of path filters from already-enabled programs, preserving inventory order."""
    if not patterns:
        return runtimes, contracts
    def matches(entry):
        return any(pattern in entry[0] for pattern in patterns)
    tests = list(filter(matches, runtimes))
    others = list(filter(matches, contracts))
    labels = [entry[0] for entry in tests] + [entry[0] for entry in others]
    missing = [pattern for pattern in patterns if not any(pattern in label for label in labels)]
    if missing:
        raise ValueError('no enabled program matches: ' + ', '.join(missing))
    return tests, others


def check_alias_imports(members, includes, root, fingerprints):
    """Refuse staging that could change a source-relative import's meaning.

    Mojo permits main() in bare modules but not package imports. Private symlinks
    retain bare modules; their parent changes, so local imports must resolve to
    the same unique source through the explicit include paths. Never silently
    select another test directory's helper. --single preserves original context.
    """
    search = [root / directory for directory in includes]
    for _, path in members:
        try:
            imports = scan(fingerprints.read(path)[1].decode()).imports
        except (UnicodeError, tokenize.TokenError, IndentationError) as error:
            raise ValueError(f'{path}: cannot inspect test imports: {error}') from error
        for imp in imports:
            if imp.module.startswith('.'):
                raise ValueError(f'{path}: relative import {imp.module!r} needs --single')
            choices = set()
            for base in dict.fromkeys([path.parent, *search]):
                target = base / imp.module.replace('.', '/')
                artifact = base / (imp.module.split('.')[0] + '.mojoc')
                sources = [target.with_suffix('.mojo'), target / '__init__.mojo']
                found = [p.resolve() for p in sources if p.is_file()]
                if artifact.is_file():
                    choices.update(found)
                    choices.add(artifact.resolve())
                    break
                choices.update(found or ([target.resolve()] if target.is_dir() else []))
            if len(choices) > 1:
                raise ValueError(f'{path}: ambiguous import {imp.module!r} in combined driver; use --single or qualify the helper')


def execute_driver(binary, driver, root, timeout, deadline, compilation=None):
    """Resume after a crash through the same live executable, never a new build."""
    remaining = [str(path.relative_to(root)) for _, path in driver.active()]
    initial_count = len(remaining)
    chunks, elapsed = [], 0.0
    unattributed_failure = False
    while remaining:
        result = programs.execute_program(
            binary, deadline, compilation,
            env={'JUDGMENT_SUITE_SELECTION': '\n'.join(remaining)})
        execution = result.execution
        chunks.append(execution.output)
        elapsed += execution.seconds
        outcomes, stopped, started, _ = parse_driver(execution.output, remaining)
        missing = [name for name, outcome in outcomes.items() if outcome is None]
        if not missing:
            code = 1 if unattributed_failure and execution.returncode == 0 else execution.returncode
            return programs.ProgramResult(compilation, Result(code, '\n'.join(chunks), elapsed))
        if stopped is None:
            if len(missing) < len(remaining):
                # A destructor or process failure can occur between markers.
                # Keep that failure visible, but still run every remaining test.
                unattributed_failure = True
                why = 'timed out' if execution.returncode is None else f'exited with status {execution.returncode}'
                chunks.append(f'driver {why} between test reports')
                remaining = missing
                deadline = Deadline(timeout)
                continue
            # Startup/protocol failures cannot make progress; do not retry.
            if not started and len(remaining) == initial_count:
                return programs.ProgramResult(compilation, execution)
            for name in missing:
                chunks.append(f'SUITE START {name}\nSUITE FAIL {name} 0 driver exited without reporting this test')
            return programs.ProgramResult(compilation, Result(execution.returncode, '\n'.join(chunks), elapsed))
        why = 'timed out' if execution.returncode is None else f'exited with status {execution.returncode}'
        chunks.append(f'SUITE FAIL {stopped} 0 driver {why}')
        remaining = [name for name in missing if name != stopped]
        # Each retry removes the crashed test; at most one attempt per member.
        deadline = Deadline(timeout)
    return programs.ProgramResult(compilation, Result(1 if unattributed_failure else 0, '\n'.join(chunks), elapsed))


class DriverCache:
    """Cache compilation by transitive inputs; always execute in private storage.

    A short publication lock protects linking and bounded eviction. Executions
    retain a hard link, so another runner may safely evict the cached name.
    """
    MAX_ENTRIES = 128
    MAX_BYTES = 1024 * 1024 * 1024

    def __init__(self, root, compiler_identity, jobs=1, progress=None):
        self.jobs = max(1, jobs)
        self.slots = threading.BoundedSemaphore(self.jobs)
        self.progress = progress or (lambda message: None)
        self.root = root
        self.identity = compiler_identity
        self.cache = root / '.cache' / 'drivers' / 'bin'
        self.cache.mkdir(parents=True, exist_ok=True)
        self.fingerprints = Fingerprints()

    def inputs(self, driver, includes):
        digest = hashlib.sha256(self.identity.encode())
        compiled = self.root / BUILD
        paths, resolution, directories = dependencies(self.root, [p for _, p in driver.members], includes, self.fingerprints, compiled)
        digest.update(json.dumps(resolution).encode())
        observations = list(directories)
        for path in sorted(paths):
            stamp, _, fingerprint = self.fingerprints.read(path)
            observations.append((str(path), stamp))
            digest.update(json.dumps(logical_path(path, self.root, compiled)).encode() + b'\0' + fingerprint)
        return digest.hexdigest(), observations

    def retain(self, binary, private, publish=None):
        """Link a complete executable and prune least recently used cached names."""
        with (self.cache.parent / 'lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if publish is not None:
                os.replace(publish, binary)
            if not binary.is_file():
                return False
            os.link(binary, private)
            stat = binary.stat()
            os.utime(binary, ns=(time.time_ns(), stat.st_mtime_ns))
            entries = sorted(((p.stat().st_atime_ns, p.name, p.stat().st_size, p) for p in self.cache.iterdir() if p.is_file()), reverse=True)
            total = 0
            for index, (_, _, size, path) in enumerate(entries):
                total += size
                if index >= self.MAX_ENTRIES or total > self.MAX_BYTES:
                    path.unlink()
            return True

    def aliases(self, driver):
        return {'_suite_' + hashlib.sha256(str(p.relative_to(self.root)).encode()).hexdigest(): p
                for _, p in driver.members}

    def source(self, driver, *, object=False):
        aliases = self.aliases(driver)
        generate = object_source if object else driver_source
        return generate(list(aliases), {a: entrypoint(p, self.root) for a, p in aliases.items()},
                        {a: str(p.relative_to(self.root)) for a, p in aliases.items()})

    def compile(self, source, binary, flags, timeout):
        with self.slots:
            deadline = Deadline(timeout)
            result = programs.compile_program(source, binary, flags, deadline)
            if result.returncode == 0 and deadline.remaining() <= 0:
                return result._replace(returncode=None, stderr=result.stderr + '\ncompilation deadline exhausted\n')
            return result

    def object(self, part, source, key, inputs, observations, includes, flags, folder, timeout):
        folder.mkdir()
        private = folder / 'pinned.o'
        if self.retain(self.cache / key, private):
            self.progress(f'{part.name}: cached object ({len(part.members)} tests)')
            return private, Result(0, '', 0.0)
        aliases = self.aliases(part)
        for alias, original in aliases.items():
            (folder / (alias + '.mojo')).symlink_to(original)
        path = folder / (part.name + '.mojo')
        path.write_text(source)
        built = folder / 'object.o'
        self.progress(f'{part.name}: compiling object ({len(part.members)} tests)')
        result = self.compile(path, built, [*flags, '--emit', 'object'], timeout)
        def remap(text):
            for alias, original in aliases.items():
                text = text.replace(str(folder / (alias + '.mojo')), str(original))
            return text
        result = result._replace(stdout=remap(result.stdout), stderr=remap(result.stderr))
        if result.returncode != 0:
            return None, result
        try:
            stable = self.inputs(part, includes) == (inputs, observations)
        except OSError:
            stable = False
        if not stable:
            return None, Result(1, result.stdout, result.seconds, result.stderr + '\ntest inputs changed during object compilation; retry\n')
        self.retain(self.cache / key, private, built)
        return private, result

    def run(self, driver, timeout):
        source = self.source(driver)
        includes = [BUILD, 'tests', *sorted({str(p.parent.relative_to(self.root)) for _, p in driver.members})]
        flags = [*driver.defines, *[a for directory in includes for a in ('-I', str(self.root / directory))]]
        logical_flags = [*driver.defines, *[a for directory in ['<compiled-packages>', *includes[1:]] for a in ('-I', directory)]]
        check_alias_imports(driver.members, includes, self.root, self.fingerprints)
        inputs, observations = self.inputs(driver, includes)
        recipes = []
        for part in object_parts(driver, self.root):
            part_source = self.source(part, object=True)
            part_inputs, part_observations = self.inputs(part, includes)
            key = hashlib.sha256(json.dumps(['test-object-v1', self.identity, str(self.root.resolve()),
                part_inputs, part.name, part_source, logical_flags, '--emit', 'object']).encode()).hexdigest()
            recipes.append((part, part_source, key, part_inputs, part_observations))
        # Ordered object build identities include exact source, membership,
        # dependencies, target/toolchain and flags. A complete executable can
        # remain reusable even if its intermediate objects have been evicted.
        key = hashlib.sha256(json.dumps(['linked-driver-v1', self.identity, str(self.root.resolve()), inputs,
            driver.name, source, logical_flags, ['-Xlinker', *[r[2] for r in recipes]]]).encode()).hexdigest()
        binary = self.cache / key
        with tempfile.TemporaryDirectory(prefix='compile-', dir=self.cache.parent) as temp:
            folder = Path(temp)
            private = folder / 'execute'
            if self.retain(binary, private):
                self.progress(f'{driver.name}: cached executable')
                return execute_driver(private, driver, self.root, timeout, Deadline(timeout))
            start = time.monotonic()
            def build_object(recipe):
                part, text, part_key, part_inputs, part_observations = recipe
                return self.object(part, text, part_key, part_inputs, part_observations,
                                   includes, flags, folder / part.name, timeout)
            with ThreadPoolExecutor(max_workers=self.jobs) as pool:
                built = list(pool.map(build_object, recipes))
            results = [result for _, result in built]
            def combined(code):
                return Result(code, ''.join(r.stdout for r in results), time.monotonic() - start,
                              ''.join(r.stderr for r in results))
            failures = [r for r in results if r.returncode != 0]
            if failures:
                return programs.ProgramResult(combined(failures[0].returncode), None)
            def stable():
                try:
                    return self.inputs(driver, includes) == (inputs, observations)
                except OSError:
                    return False
            if not stable():
                results.append(Result(1, 'test inputs changed across object builds; retry\n', 0.0))
                return programs.ProgramResult(combined(1), None)
            path = folder / (driver.name + '.mojo')
            path.write_text(source)
            linked = folder / 'driver'
            link_flags = [*flags, *[arg for object, _ in built for arg in ('-Xlinker', str(object))]]
            self.progress(f'{driver.name}: linking one executable from {len(built)} objects')
            results.append(self.compile(path, linked, link_flags, timeout))
            compilation = combined(results[-1].returncode)
            if compilation.returncode != 0:
                return programs.ProgramResult(compilation, None)
            if not stable():
                results.append(Result(1, 'test inputs changed during linking; retry\n', 0.0))
                return programs.ProgramResult(combined(1), None)
            self.retain(binary, private, linked)
            if compilation.output.strip():
                print(f'{driver.name}: compiler diagnostics:\n{compilation.output}', file=sys.stderr)
            return execute_driver(private, driver, self.root, timeout, Deadline(timeout), compilation)


def _load_times():
    try:
        return {k: float(v) for k, v in json.loads(TIMES.read_text()).items()}
    except (OSError, ValueError, AttributeError):
        return {}


def main(argv=None):
    global BUILD, CHUNK
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--variant', help='run only this variant\'s tests')
    parser.add_argument('--no-build', action='store_true', help='use the packages already in build/')
    parser.add_argument('--runtime-only', action='store_true', help='Run runtime tests without standalone compiler/reference contracts')
    parser.add_argument('--single', action='store_true', help='compile every test as its own program')
    parser.add_argument('--jobs', type=int, default=1, help='programs compiled at once; large proofs require several GiB')
    parser.add_argument('--plan', action='store_true', help='print the exact selection as JSON without building or running')
    parser.add_argument('--report', type=Path, help='write results and separate driver compilation/runtime timings as JSON')
    parser.add_argument('--timeout', type=int, default=TIMEOUT, help='seconds per driver compilation/link/execution step; standalone contracts share a program budget')
    parser.add_argument('--with-store', action='store_true', help='Include Store and integration tests that depend on it')
    parser.add_argument('--with-nat', action='store_true', help='Include the optional natural-number package and its tests')
    parser.add_argument('--with-search', action='store_true', help='Include the optional proof-search package and its tests')
    parser.add_argument('--chunk', type=int, default=CHUNK, help='Runtime tests per driver (default 16), split into per-component objects; 0 uses one driver per build')
    parser.add_argument('--shard', help='run only part I of N, given as I/N: drivers and programs alternate between parts in a fixed order, so N runs with equal other options run everything once')
    parser.add_argument('patterns', metavar='pattern', nargs='*',
                        help='run programs matching any of these path substrings, once per variant')
    args = parser.parse_intermixed_args(argv)
    if args.chunk < 0: parser.error('--chunk must be nonnegative')
    if args.jobs < 1: parser.error('--jobs must be positive')
    shard = None
    if args.shard is not None:
        try:
            shard = tuple(int(part) for part in args.shard.split('/'))
        except ValueError:
            shard = ()
        if len(shard) != 2 or not 1 <= shard[0] <= shard[1]:
            parser.error('--shard takes I/N with 1 <= I <= N')
    CHUNK = args.chunk
    options = dict(with_store=args.with_store, with_nat=args.with_nat, with_search=args.with_search)
    inventory = [t for t in tests_of(args.variant) if enabled(t[0], **options)
                 and (t[0].split(' [', 1)[0] not in LIBRARY_PROGRAMS or any(p in t[0] for p in args.patterns))]
    contracts = [] if args.runtime_only else [o for o in others_of(args.variant) if enabled(o[0], **options)]
    try:
        tests, others = select_programs(inventory, contracts, args.patterns)
    except ValueError as error:
        parser.error(str(error))
    units = planned_units(tests, others, single=args.single)
    if shard is not None:
        units = shard_of(units, *shard)
        kept = {label for kind, item in units for label in unit_labels(kind, item)}
        tests = [t for t in tests if t[0] in kept]
        others = [o for o in others if o[0] in kept]
    plan = describe_plan(units, args.jobs)
    if args.plan:
        print(json.dumps(plan, indent=2))
        return 0
    report = dict(plan=plan, passed=False, status='incomplete', units=[], results={}, driver_failures=[])
    write_report(args.report, report)
    setup_start = time.monotonic()
    try:
        labels = [label for kind, item in units for label in unit_labels(kind, item)]
        if not labels:
            report.update(incomplete_reason='the selection contains no checks',
                          setup_seconds=time.monotonic() - setup_start)
            write_report(args.report, report)
            print('INCOMPLETE: the selection contains no checks; nothing was built or run.')
            return 1
        issues = fixture_issues(labels, ROOT)
        if issues:
            report.update(status='blocked', preflight_issues=issues, not_run=sorted(labels),
                          setup_seconds=time.monotonic() - setup_start)
            write_report(args.report, report)
            print('BLOCKED: required Store fixtures are incomplete; no selected checks were built or run.')
            for issue in issues:
                print(f"    {issue['path']}: {issue['reason']}\n    {issue['remedy']}")
            return 1
        if not args.no_build:
            build(ROOT / BUILD, with_store=args.with_store, with_nat=args.with_nat, with_search=args.with_search)
        required = build_packages(with_store=args.with_store, with_nat=args.with_nat, with_search=args.with_search)
        BUILD = str(pin(ROOT / BUILD, required))
        cache = DriverCache(ROOT, compiler_identity(), jobs=args.jobs,
                            progress=lambda message: print(message, file=sys.stderr, flush=True))
    except (Exception, SystemExit) as error:
        report.update(status='setup_failed', setup_error=str(error), setup_seconds=time.monotonic() - setup_start)
        write_report(args.report, report)
        raise
    defines_of = {label: defines for label, _, defines in tests}
    times = _load_times()
    default = sorted(times.values())[len(times) // 2] if times else 30.0
    cost = lambda label: times.get(label, default)
    results, failures, recorded, measurements = {}, [], {}, []
    setup_seconds = time.monotonic() - setup_start
    start = time.monotonic()

    def publish_progress(status='incomplete'):
        counts = {state.value: sum(o.status is state for o in results.values()) for state in OutcomeStatus}
        counts[OutcomeStatus.INCOMPLETE.value] += len(set(labels) - results.keys())
        report.update(status=status,
                      passed=status == 'complete' and not failures and bool(labels) and results.keys() == set(labels)
                      and all(o.ok for o in results.values()),
                      setup_seconds=setup_seconds, test_seconds=time.monotonic() - start,
                      units=sorted(measurements, key=lambda m: (m['kind'], m['name'])),
                      counts=counts,
                      unreported=sorted(set(labels) - results.keys()),
                      results={label: value.report() for label, value in sorted(results.items())},
                      driver_failures=[dict(name=name, detail=detail) for name, detail in failures])
        write_report(args.report, report)

    def run_driver(driver):
        try:
            return cache.run(driver, args.timeout)
        except ValueError as error:
            return programs.ProgramResult(Result(1, str(error), 0.0), None)

    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        jobs = {}
        # (kind, item, estimated seconds); the longest start first.
        initial = [(kind, item, sum(cost(label) for label in unit_labels(kind, item))) for kind, item in units]
        for kind, item, _ in sorted(initial, key=lambda j: (-j[2], str(j[1][0]))):
            jobs[_launch(pool, kind, item, run_driver, defines_of, args.timeout, cache.slots)] = (kind, item)
        while jobs:
            done, _ = wait(list(jobs), return_when=FIRST_COMPLETED)
            for future in done:
                kind, item = jobs.pop(future)
                if kind == 'driver':
                    result = future.result()
                    measurements.append(measured_unit(kind, item, result))
                    settled, again, alone, failure = settle(item, result)
                    results.update(settled)
                    for label, outcome in settled.items():
                        show_outcome(label, outcome)
                    ran = [o.seconds for o in settled.values()]
                    share = max(0.0, result.seconds - sum(ran)) / max(1, len(settled))
                    recorded.update({label: o.seconds + share for label, o in settled.items() if o.seconds > 0})
                    if failure:
                        failures.append((item.name, failure))
                        print(f'FAIL driver {item.name}', flush=True)
                        print('\n'.join('    ' + line for line in failure.splitlines()), flush=True)
                    if again:
                        follow = Driver(item.name + 'r', tuple(again), item.defines)
                        jobs[_launch(pool, 'driver', follow, run_driver, defines_of, args.timeout, cache.slots)] = ('driver', follow)
                    for member in alone:
                        jobs[_launch(pool, 'test', member, run_driver, defines_of, args.timeout, cache.slots)] = ('test', member)
                    print(f'[{time.monotonic() - start:6.0f} s] {item.name}: {len(settled)} reported', file=sys.stderr, flush=True)
                else:
                    label = item[0]
                    results[label] = future.result()
                    show_outcome(label, results[label])
                    measurements.append(measured_unit(kind, item, results[label]))
                    recorded[label] = results[label].seconds
                publish_progress()
    try:
        TIMES.write_text(json.dumps({**times, **recorded}, indent=1, sort_keys=True) + '\n')
    except OSError:
        pass
    counts = {state: sum(o.status is state for o in results.values()) for state in OutcomeStatus}
    seconds = time.monotonic() - start
    missing = set(labels) - results.keys()
    counts[OutcomeStatus.INCOMPLETE] += len(missing)
    publish_progress('incomplete' if missing else 'complete')
    print(f"{counts[OutcomeStatus.PASSED]} passed, {counts[OutcomeStatus.FAILED] + len(failures)} failed, "
          f"{counts[OutcomeStatus.SKIPPED]} skipped, {counts[OutcomeStatus.INCOMPLETE]} incomplete ({seconds:.0f} s)")
    return 0 if report['passed'] else 1


def unit_labels(kind, item):
    """The labels one unit of work reports: a driver's selected tests, or one program."""
    return [label for label, _ in item.active()] if kind == 'driver' else [item[0]]


def shard_of(units, index, count):
    """Part `index` of `count` (from 1): every count-th unit, so the parts are disjoint and cover all units."""
    return units[index - 1::count]


def _launch(pool, kind, item, run_driver, defines_of, timeout, slots=None):
    def bounded(function, *arguments):
        if slots is None:
            return function(*arguments)
        with slots:
            return function(*arguments)
    if kind == 'driver':
        return pool.submit(run_driver, item)
    if kind == 'test':
        label, path = item
        return pool.submit(bounded, run_test, path, defines_of[label], timeout)
    _, function, path = item
    return pool.submit(bounded, function, path, timeout)


if __name__ == '__main__':
    raise SystemExit(main())
