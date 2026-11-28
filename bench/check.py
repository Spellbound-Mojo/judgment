"""Compile every bench program, so that none stops building unnoticed: `pixi run bench-check`.

Each `bench/*.mojo` is built with `mojo build --Werror -I build -I tests`, as the bench tasks and the dual-run tests
build theirs, into a temporary directory; nothing is run. The heap benches (`bench_dag`, `bench_check_heap`) link
`bench/heap_marker.c`'s no-op markers, as their docstrings describe. Needs the Store build (`pixi run build-store`).
Prints one line per program and exits 1 when any fails.
"""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
HEAP = {'bench_dag', 'bench_check_heap'}


def main():
    failed = []
    with tempfile.TemporaryDirectory(prefix='bench-check.') as out:
        marker = pathlib.Path(out) / 'libheap_marker.so'
        subprocess.run(['cc', '-shared', '-fPIC', '-O2', str(ROOT / 'bench' / 'heap_marker.c'), '-o', str(marker)],
                       check=True)
        for source in sorted((ROOT / 'bench').glob('*.mojo')):
            command = ['mojo', 'build', '--Werror', '-I', 'build', '-I', 'tests']
            if source.stem in HEAP:
                command += ['-Xlinker', '-L' + out, '-Xlinker', '-lheap_marker']
            command += [str(source), '-o', str(pathlib.Path(out) / source.stem)]
            r = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
            print('%s %s' % ('PASS' if r.returncode == 0 else 'FAIL', source.relative_to(ROOT)), flush=True)
            if r.returncode != 0:
                failed.append(source)
                sys.stdout.write(r.stdout + r.stderr)
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
