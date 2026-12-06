"""Compile and execute the exact documentation programs on both import routes.

Every Mojo program in docs/examples.json is built from source (`-I src`) and
against packages it precompiles from `src/` (APN and FP Mojo come from the pixi environment), at O0 and O3 with `--Werror`, run from the
repository root, and its standard output compared with the expected output.
Python examples (`docs/examples/python/`) run against the prebuilt core
through the Python client (`bindings/python`) when the core is built and
current; without a core they are reported as skipped (`--require-python`
blocks the run instead), and a stale core is an error. Skips and empty selections
are non-passing. Use `--only .mojo` to qualify just the Mojo examples. The Store's Python examples
(`docs/examples/python/store/`) run against the Store variant
(`libjudgment_store`), on the library that `load_library.mojo`'s
`publish_example` publishes (`bindings/python/tests/example_library.mojo`),
for the loading example; publication examples create their own libraries. An atomic JSON report preserves
each settled result and identifies pending checks during setup, execution and interruption.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from enum import Enum
import os
from pathlib import Path
import sys
import threading

from packages import precompile_command, build_packages
from commands import cpu_jobs, run
from programs import build_and_run
from docs_contract import ROOT, data
from reports import write_report


class Status(str, Enum):
    PASSED = 'passed'
    FAILED = 'failed'
    SKIPPED = 'skipped'
    INCOMPLETE = 'incomplete'


def _record(task, status, **details):
    path, route, level = task
    return dict(source=path, route=route, optimization=level, status=status.value,
                passed=status is Status.PASSED, skipped=status is Status.SKIPPED, **details)


def _label(task):
    path, route, level = task
    return path if route == 'core' else path.replace('/', '_').removesuffix('.mojo') + f'-{route}-O{level}'


class _Report:
    """One lock owns publication; workers settle checks, only the coordinator finishes the run."""
    def __init__(self, path):
        self.path = path
        self.lock = threading.Lock()
        self.records = {}
        self.data = dict(status='incomplete', stage='planning')
        self.publish()

    def plan(self, tasks):
        with self.lock:
            self.records = {task: _record(task, Status.INCOMPLETE) for task in tasks}
            self._write()

    def settle(self, task, status, **details):
        with self.lock:
            self.records[task] = _record(task, status, **details)
            self._write()
        labels = {Status.PASSED: 'PASS', Status.FAILED: 'FAIL', Status.SKIPPED: 'SKIP', Status.INCOMPLETE: 'INCOMPLETE'}
        print(labels[status], _label(task), details.get('reason', details.get('error', '')), flush=True)

    def publish(self, **updates):
        with self.lock:
            self.data.update(updates)
            self._write()

    def _write(self):
        records = list(self.records.values())
        counts = {status.value: sum(record['status'] == status.value for record in records) for status in Status}
        self.data.update(records=records, counts=counts, selected=len(records), skipped=counts['skipped'],
                         passed=self.data['status'] == 'complete' and bool(records)
                         and counts['passed'] == len(records))
        write_report(self.path, self.data)


def _run_isolated(cmd, timeout, env):
    """Run with exactly `env` (no inherited variables), capturing streams as `commands.run` does."""
    import subprocess
    import time
    from commands import Result
    start = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, errors='replace', timeout=timeout)
        return Result(p.returncode, p.stdout, time.monotonic() - start, p.stderr)
    except subprocess.TimeoutExpired as e:
        def decoded(value):
            return value.decode(errors='replace') if isinstance(value, bytes) else value or ''
        return Result(None, decoded(e.stdout), time.monotonic() - start, decoded(e.stderr) + '\ntimeout')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, help='A fresh report directory')
    parser.add_argument('--only', action='append', help='Run matching paths; may be repeated')
    parser.add_argument('--compile-timeout', type=int, default=300, help='Shared seconds for each compilation and execution')
    parser.add_argument('--jobs', type=int, default=cpu_jobs(), help='Concurrent compilations')
    parser.add_argument('--with-store', action='store_true', help='Compile the optional Store component too')
    parser.add_argument('--with-nat', action='store_true', help='Compile the optional natural-number package too')
    parser.add_argument('--with-search', action='store_true', help='Compile the optional proof-search package too')
    parser.add_argument('--skip-python', action='store_true',
                        help='Record selected Python examples as skipped (non-passing); use --only .mojo for a Mojo-only gate')
    parser.add_argument('--require-python', action='store_true',
                        help='Fail instead of skipping the Python examples when the prebuilt core is not built')
    parser.add_argument('--example-library', type=Path,
                        help='Reuse a library published by bindings/python/tests/example_library.mojo')
    args = parser.parse_args()
    folder = Path(args.output).resolve()
    folder.mkdir(parents=True, exist_ok=False)
    report = _Report(folder / 'report.json')
    try:
        return _verify(args, folder, report)
    except KeyboardInterrupt:
        report.publish(status='incomplete', error='interrupted')
        print('DOCUMENTATION EXAMPLES INTERRUPTED', flush=True)
        return 130
    except Exception as error:
        status = 'incomplete' if report.data['stage'] == 'execution' else 'blocked'
        report.publish(status=status, error=str(error))
        print('DOCUMENTATION EXAMPLES ' + status.upper() + ': ' + str(error), flush=True)
        return 1


def _verify(args, folder, report):
    declared = data('examples.json')['examples']
    selected = {p: s for p, s in declared.items() if not args.only or any(part in p for part in args.only)}
    tasks = [(path, route, level) for path in selected if path.endswith('.mojo')
             for route in ('source', 'package') for level in (0, 3)]
    tasks += [(path, 'core', None) for path in selected if path.endswith('.py')]
    report.plan(tasks)
    if not selected:
        report.publish(error='the selection contains no checks')
        print('DOCUMENTATION EXAMPLES INCOMPLETE: the selection contains no checks.')
        return 1
    unsupported = sorted(path for path in selected if not path.endswith(('.mojo', '.py')))
    if unsupported:
        raise ValueError('Unsupported documentation programs: ' + ', '.join(unsupported))
    report.publish(stage='setup')
    lib = ROOT / '.cache' / 'prebuilt-core' / 'lib'
    ext = '.dylib' if sys.platform == 'darwin' else '.so'
    cores = {'default': lib / f'libjudgment{ext}', 'store': lib / f'libjudgment_store{ext}'}
    skip_reasons = {}
    variants = {'store' if p.startswith('docs/examples/python/store/') else 'default'
                for p, route, _ in tasks if route == 'core'}
    if variants:
        sys.path.insert(0, str(ROOT / 'bindings'))
        from build_core import core_status
    for variant in sorted(variants):
        status = 'skipped' if args.skip_python else core_status(variant)
        task = 'build-core-store' if variant == 'store' else 'build-core'
        if status == 'stale':
            raise RuntimeError(f'The prebuilt core ({cores[variant].name}) is older than its sources, packages or '
                               f'toolchain: rebuild it with `pixi run {task}` before checking the Python examples')
        if status in ('missing', 'skipped'):
            if args.require_python:
                raise RuntimeError(f'Python examples need the prebuilt core: `pixi run {task}` ({cores[variant]})')
            skip_reasons[variant] = ('--skip-python' if status == 'skipped'
                                     else f'no prebuilt core (`pixi run {task}`; `pixi run core-test` checks them)')
        elif status != 'current':
            raise RuntimeError(f'Unknown prebuilt core status: {status}')
    pending = []
    for task in tasks:
        path, route, _ = task
        variant = 'store' if path.startswith('docs/examples/python/store/') else 'default'
        if route == 'core' and variant in skip_reasons:
            report.settle(task, Status.SKIPPED, reason=skip_reasons[variant])
        else:
            pending.append(task)

    package = folder / 'package'
    package.mkdir()
    # Store examples import the optional Store component, so selecting one builds it.
    with_store = args.with_store or any(p.startswith('docs/examples/store/') for p in selected)
    mojo_selected = any(p.endswith('.mojo') for p in selected)
    for name in (build_packages(with_store=with_store, with_nat=args.with_nat, with_search=args.with_search)
                 if mojo_selected else ()):
        built = run(precompile_command(f'src/{name}', package / f'{name}.mojoc', includes=[package], flags=['--Werror']),
                    args.compile_timeout)
        if built.returncode != 0:
            report.publish(setup_failure=dict(package=name, compile=built.report()))
            raise RuntimeError(f'Package compilation failed for {name}:\n' + built.output)
    fixture = {}
    fixture_lock = threading.Lock()

    def example_library():
        """The library the Store's Python examples read, published once by the Mojo example's own code."""
        with fixture_lock:
            return _example_library()

    def _example_library():
        if 'path' not in fixture:
            if args.example_library is not None:
                fixture['path'] = str(args.example_library.resolve())
                return fixture['path']
            target = folder / 'example-library'
            binary = folder / 'bin' / 'example_library'
            binary.parent.mkdir(exist_ok=True)
            built = run(['mojo', 'build', '-I', str(ROOT / 'build'), '-I', str(ROOT / 'docs' / 'examples' / 'store'),
                         str(ROOT / 'bindings' / 'python' / 'tests' / 'example_library.mojo'), '-o', str(binary)],
                        args.compile_timeout)
            if built.returncode != 0:
                raise RuntimeError('Building the example library publisher failed:\n' + built.output)
            published = run([str(binary), str(target)], args.compile_timeout)
            if published.returncode != 0:
                raise RuntimeError('Publishing the example library failed:\n' + published.output)
            fixture['path'] = str(target)
        return fixture['path']

    def execute_python(path):
        # A Python example runs against the prebuilt core through the Python client, from the repository root,
        # with exactly the checked library and no inherited Python settings (PYTHONOPTIMIZE would strip asserts).
        variant = 'store' if path.startswith('docs/examples/python/store/') else 'default'
        env = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON')
               and k not in ('JUDGMENT_CORE', 'JUDGMENT_EXAMPLE_LIBRARY')}
        env['PYTHONPATH'] = os.pathsep.join([str(ROOT / 'bindings' / 'python'), str((ROOT / path).parent)])
        env['JUDGMENT_CORE'] = str(cores[variant])
        if path == 'docs/examples/python/store/load_library.py':
            env['JUDGMENT_EXAMPLE_LIBRARY'] = example_library()
        executed = _run_isolated([sys.executable, path], args.compile_timeout, env)
        passed = executed.returncode == 0 and executed.stdout == selected[path]['stdout']
        return dict(status=Status.PASSED if passed else Status.FAILED, run=executed.report())

    def execute(task):
        path, route, level = task
        if route == 'core':
            return execute_python(path)
        name = _label(task)
        binary = folder / 'bin' / name
        binary.parent.mkdir(exist_ok=True)
        include = 'src' if route == 'source' else str(package)
        result = build_and_run(path, binary, ['--Werror', f'-O{level}', '-I', include], args.compile_timeout)
        compiled, executed = result.compilation, result.execution
        passed = bool(executed) and executed.returncode == 0 and executed.stdout == selected[path]['stdout']
        return dict(status=Status.PASSED if passed else Status.FAILED, compile=compiled.report(),
                    run=executed.report() if executed else None)

    def settle(task):
        try:
            result = execute(task)
        except Exception as error:
            result = dict(status=Status.FAILED, error=str(error))
        report.settle(task, **result)

    report.publish(stage='execution')
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as executor:
        futures = []
        try:
            for task in pending:
                futures.append(executor.submit(settle, task))
            for future in as_completed(futures):
                future.result()
        except BaseException:
            for future in futures:
                future.cancel()
            report.publish(status='incomplete', error='execution interrupted; running checks are draining')
            raise
    report.publish(status='complete')
    counts = report.data['counts']
    print(f"DOCUMENTATION EXAMPLES: {counts['passed']} passed, {counts['failed']} failed, "
          f"{counts['skipped']} skipped, {counts['incomplete']} incomplete", flush=True)
    return 0 if report.data['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
