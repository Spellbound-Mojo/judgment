"""The prebuilt core's gate: build (or reuse) both core variants, then the clients' tests and examples.

    pixi run core-test

Kept out of the default suite and CI's default job: building the cores takes
about 45 minutes the first time. Steps:

1. build or reuse `libjudgment` and `libjudgment_store`;
2. the Python client's tests on the default core;
3. publish the shared Store reading fixture (`bindings/python/tests/example_library.mojo`), then run the
   Python client's reading, publication and OpenTheory tests on the Store variant;
4. the Mojo client's tests (`bindings/mojo_client/tests/`): handles, exact numbers and Scalar, the Store, and the
   work both clients charge for the same calls (`work_parity.mojo` and `work_parity.py` print the same), and the
   refusals the client reports, kernel kinds included (`refusal_parity.mojo` against the facade and the client);
5. the Python ports of the documentation examples.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from build_core import CLIENT, SHLIB_EXT, link_flags

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / '.cache' / 'prebuilt-core' / 'lib'


def step(title, cmd, env=None):
    print(f'== {title}', flush=True)
    r = subprocess.run(cmd, cwd=ROOT, env=env)
    if r.returncode != 0:
        sys.exit(f'core-test failed at: {title}')


def python_env(core, library=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith('PYTHON') and k not in ('JUDGMENT_CORE',
                                                                                         'JUDGMENT_EXAMPLE_LIBRARY')}
    env['PYTHONPATH'] = str(ROOT / 'bindings' / 'python')
    env['JUDGMENT_CORE'] = str(LIB / core)
    if library:
        env['JUDGMENT_EXAMPLE_LIBRARY'] = library
    return env


def compile_client(title, source, binary, includes=()):
    """Compile against the cores already prepared by this gate; execution is a separate assertion."""
    flags = [arg for directory in includes for arg in ('-I', str(ROOT / directory))]
    step(title, ['mojo', 'build', '-O3', '-I', str(CLIENT), *flags,
                 str(ROOT / source), '-o', binary, *link_flags()])


def main():
    step('build or reuse both cores', [sys.executable, 'bindings/build_core.py', '--variant', 'all'])
    unittest = [sys.executable, '-m', 'unittest', 'discover', '-s', 'bindings/python/tests', '-p', 'test_*.py']
    step('Python client tests (libjudgment)', unittest, python_env(f'libjudgment{SHLIB_EXT}'))
    with tempfile.TemporaryDirectory(prefix='core-test-') as folder:
        library = str(Path(folder) / 'example-library')
        publisher = str(Path(folder) / 'example_library')
        step('build the Store example publisher', ['mojo', 'build', '-I', 'build', '-I', 'docs/examples/store',
                                                   'bindings/python/tests/example_library.mojo', '-o', publisher])
        step('publish the Store example library', [publisher, library])
        step('Python client tests (libjudgment_store)', unittest, python_env(f'libjudgment_store{SHLIB_EXT}', library))
        run = [sys.executable, 'bindings/build_core.py', '--run']
        step('Mojo client: handles', run + ['bindings/mojo_client/tests/test_handles.mojo', '-o',
                                            str(Path(folder) / 'test_handles')])
        step('Mojo client: exact numbers and Scalar', run + ['bindings/mojo_client/tests/test_exact.mojo', '--include',
                                                             'docs/examples', '-o', str(Path(folder) / 'test_exact')])
        parity = str(Path(folder) / 'work_parity')
        compile_client('build work parity client', 'bindings/mojo_client/tests/work_parity.mojo', parity,
                       includes=['docs/examples'])
        mojo_out = subprocess.run([parity], capture_output=True, text=True, check=True).stdout
        env = python_env(f'libjudgment{SHLIB_EXT}')
        env['PYTHONPATH'] += os.pathsep + str(ROOT / 'docs' / 'examples' / 'python')
        python_out = subprocess.run([sys.executable, 'bindings/python/tests/work_parity.py'], cwd=ROOT, env=env,
                                    capture_output=True, text=True, check=True).stdout
        if mojo_out != python_out:
            sys.exit(f'core-test failed at: work parity (G1)\nMojo:\n{mojo_out}Python:\n{python_out}')
        print('work parity: the Mojo and Python clients charge the same work', flush=True)
        facade_bin, client_bin = str(Path(folder) / 'parity_facade'), str(Path(folder) / 'parity_client')
        step('refusal parity: build against the facade', ['mojo', 'build', '-O3', '-I', 'build',
                                                          'bindings/mojo_client/tests/refusal_parity.mojo', '-o',
                                                          facade_bin])
        compile_client('refusal parity: build against the client',
                       'bindings/mojo_client/tests/refusal_parity.mojo', client_bin)
        facade_out = subprocess.run([facade_bin], capture_output=True, text=True, check=True).stdout
        client_out = subprocess.run([client_bin], capture_output=True, text=True, check=True).stdout
        if facade_out != client_out:
            sys.exit(f'core-test failed at: refusal parity\nfacade:\n{facade_out}client:\n{client_out}')
        print('refusal parity: the client reports what the facade reports, kernel kinds included', flush=True)
        step('Mojo client: the Store', [sys.executable, 'bindings/build_core.py', '--variant', 'store', '--run',
                                        'bindings/mojo_client/tests/test_store_client.mojo', '-o',
                                        str(Path(folder) / 'test_store_client'), library])
        client_pkg = Path(folder) / 'client-pkg'
        client_pkg.mkdir()
        step('Mojo client: precompile judgment.mojoc',
             ['mojo', 'precompile', '-I', str(CLIENT), str(CLIENT / 'judgment'), '-o',
              str(client_pkg / 'judgment.mojoc')])
        dl_env = {**os.environ, 'JUDGMENT_CORE': str(LIB / f'libjudgment_store{SHLIB_EXT}')}
        step('Mojo client: zero-flag mojo run via dlopen',
             ['mojo', 'run', '-I', str(client_pkg), 'docs/examples/library/quick_start_goal.mojo'], dl_env)
        dl_bin = str(Path(folder) / 'quick_start_dlopen')
        step('Mojo client: zero-flag mojo build via dlopen',
             ['mojo', 'build', '-I', str(client_pkg), 'docs/examples/library/quick_start_goal.mojo', '-o', dl_bin])
        step('Mojo client: run zero-flag binary via dlopen', [dl_bin], dl_env)
        raw_plugin = str(Path(folder) / f'libraw_handles_plugin{SHLIB_EXT}')
        step('Mojo client: raw handles plugin via dlopen',
             ['mojo', 'build', '--emit', 'shared-lib', '-I', str(client_pkg),
              'bindings/mojo_client/tests/_raw_handles_plugin.mojo', '-o', raw_plugin])
        step('Mojo client: raw handles',
             run + ['bindings/mojo_client/tests/test_raw_handles.mojo', '-o',
                    str(Path(folder) / 'test_raw_handles'), raw_plugin])
        step('Python documentation examples', [sys.executable, 'scripts/verify_docs_examples.py', '--output',
                                               str(Path(folder) / 'report'), '--only', 'docs/examples/python',
                                               '--require-python', '--example-library', library])
    print('CORE TEST PASS')


if __name__ == '__main__':
    main()
