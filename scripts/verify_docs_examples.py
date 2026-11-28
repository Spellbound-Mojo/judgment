"""Compile and execute the exact documentation programs on both import routes.

Every Mojo program in docs/examples.json is built from source (`-I src`) and
against packages it precompiles from `src/` (APN and FP Mojo come from the pixi environment), at O0 and O3 with `--Werror`, run from the
repository root, and its standard output compared with the expected output.
Python examples (`docs/examples/python/`) run against the prebuilt core
through the Python client (`bindings/python`) when the core is built and
current; without a core they are reported as skipped (`--require-python`
fails instead), and a stale core is an error. The Store's Python examples
(`docs/examples/python/store/`) run against the Store variant
(`libjudgment_store`), on the library that `load_library.mojo`'s
`publish_example` publishes (`bindings/python/tests/example_library.mojo`),
for the loading example; publication examples create their own libraries. A JSON report is written to the
output directory.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import sys
import threading

from packages import precompile_command, build_packages
from commands import cpu_jobs, run
from programs import build_and_run
from docs_contract import ROOT, data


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
        return Result(None, e.stdout or '', time.monotonic() - start, 'timeout')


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
                        help='Skip the Python examples, which need the prebuilt core (`pixi run build-core`)')
    parser.add_argument('--require-python', action='store_true',
                        help='Fail instead of skipping the Python examples when the prebuilt core is not built')
    parser.add_argument('--example-library', type=Path,
                        help='Reuse a library published by bindings/python/tests/example_library.mojo')
    args = parser.parse_args()
    folder = Path(args.output).resolve()
    folder.mkdir(parents=True, exist_ok=False)
    declared = data('examples.json')['examples']
    selected = {p: s for p, s in declared.items() if not args.only or any(part in p for part in args.only)}
    if not selected:
        print('No documentation programs to run.')
        (folder / 'report.json').write_text(json.dumps(dict(passed=True, records=[]), indent=2))
        return 0

    package = folder / 'package'
    package.mkdir()
    # Store examples import the optional Store component, so selecting one builds it.
    with_store = args.with_store or any(p.startswith('docs/examples/store/') for p in selected)
    mojo_selected = any(p.endswith('.mojo') for p in selected)
    for name in (build_packages(with_store=with_store, with_nat=args.with_nat, with_search=args.with_search)
                 if mojo_selected else ()):
        built = run(precompile_command(f'src/{name}', package / f'{name}.mojoc', includes=[package], flags=['--Werror']),
                    args.compile_timeout)
        assert built.returncode == 0, f'Package compilation failed for {name}:\n' + built.output

    tasks = [(path, route, level) for path in selected if path.endswith('.mojo')
             for route in ('source', 'package') for level in (0, 3)]
    tasks += [(path, 'core', None) for path in selected if path.endswith('.py')]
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
            raise SystemExit(f'The prebuilt core ({cores[variant].name}) is older than its sources, packages or '
                             f'toolchain: rebuild it with `pixi run {task}` before checking the Python examples, or '
                             'pass --skip-python')
        if status in ('missing', 'skipped'):
            assert not args.require_python, f'Python examples need the prebuilt core: `pixi run {task}` ({cores[variant]})'
            skip_reasons[variant] = ('--skip-python' if status == 'skipped'
                                     else f'no prebuilt core (`pixi run {task}`; `pixi run core-test` checks them)')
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
            assert built.returncode == 0, 'Building the example library publisher failed:\n' + built.output
            published = run([str(binary), str(target)], args.compile_timeout)
            assert published.returncode == 0, 'Publishing the example library failed:\n' + published.output
            fixture['path'] = str(target)
        return fixture['path']

    def execute_python(path):
        # A Python example runs against the prebuilt core through the Python client, from the repository root,
        # with exactly the checked library and no inherited Python settings (PYTHONOPTIMIZE would strip asserts).
        variant = 'store' if path.startswith('docs/examples/python/store/') else 'default'
        if variant in skip_reasons:
            print('SKIP', path, f'({skip_reasons[variant]})', flush=True)
            return dict(source=path, route='core', optimization=None, passed=True, skipped=True)
        env = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON')
               and k not in ('JUDGMENT_CORE', 'JUDGMENT_EXAMPLE_LIBRARY')}
        env['PYTHONPATH'] = os.pathsep.join([str(ROOT / 'bindings' / 'python'), str((ROOT / path).parent)])
        env['JUDGMENT_CORE'] = str(cores[variant])
        if path == 'docs/examples/python/store/load_library.py':
            env['JUDGMENT_EXAMPLE_LIBRARY'] = example_library()
        executed = _run_isolated([sys.executable, path], args.compile_timeout, env)
        passed = executed.returncode == 0 and executed.stdout == selected[path]['stdout']
        print('PASS' if passed else 'FAIL', path, flush=True)
        return dict(source=path, route='core', optimization=None, passed=passed, run=executed.report())

    def execute(task):
        path, route, level = task
        if route == 'core':
            return execute_python(path)
        name = path.replace('/', '_').removesuffix('.mojo') + f'-{route}-O{level}'
        binary = folder / 'bin' / name
        binary.parent.mkdir(exist_ok=True)
        include = 'src' if route == 'source' else str(package)
        result = build_and_run(path, binary, ['--Werror', f'-O{level}', '-I', include], args.compile_timeout)
        compiled, executed = result.compilation, result.execution
        passed = bool(executed) and executed.returncode == 0 and executed.stdout == selected[path]['stdout']
        print('PASS' if passed else 'FAIL', name, flush=True)
        return dict(source=path, route=route, optimization=level, passed=passed, compile=compiled.report(), run=executed.report() if executed else None)

    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as executor:
        records = list(executor.map(execute, tasks))
    passed = all(r['passed'] for r in records)
    skipped = sum(1 for r in records if r.get('skipped'))
    (folder / 'report.json').write_text(json.dumps(dict(passed=passed, skipped=skipped, records=records), indent=2))
    if passed and skipped:
        print(f'DOCUMENTATION EXAMPLES PASS, {skipped} Python examples SKIPPED (no prebuilt core checked)', flush=True)
    else:
        print('DOCUMENTATION EXAMPLES PASS' if passed else 'FAILED', flush=True)
    return not passed


if __name__ == '__main__':
    raise SystemExit(main())
