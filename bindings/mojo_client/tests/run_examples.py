"""Build the documentation examples against the Mojo client and compare their output with the manifest.

An example is ported when every module it imports, directly or through a
sibling example module, is `std`, `judgment`, or `judgment_shell` names the
client exports. Ported examples compile unchanged, except that their
`judgment_shell` imports read `judgment`. Each one must print exactly the
`stdout` that `docs/examples.json` records for the Mojo example.

    python bindings/mojo_client/tests/run_examples.py [--jobs N] [FILTER...]

The core must be built (`pixi run build-core`).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
CLIENT = ROOT / 'bindings' / 'mojo_client'
LIB = ROOT / '.cache' / 'prebuilt-core' / 'lib'
WORK = ROOT / '.cache' / 'prebuilt-core' / 'examples'
KNOWN = {
    **{f'docs/examples/library/{n}.mojo':
       'fails identically against the facade (KERNEL: rebuilding the rewritten term: an authored + the session '
       'cannot rebuild): the arithmetic_setup examples are broken on main'
       for n in ('deferred_rewrites', 'inferred_rewrites', 'long_algebra', 'reusable_algebra', 'sum_squared')},
    'docs/examples/library/theory_branches.mojo':
        'does not compile against the facade either: Session.merge takes a Session, not a TheorySnapshot',
}
"""Examples that differ for a stated reason; they are reported, not counted as failures."""
IMPORT = re.compile(r'^from (\S+) import \(?((?:[^()\n]|\n(?=\s))*?)\)?\s*$', re.M)


def client_names():
    text = (CLIENT / 'judgment' / '__init__.mojo').read_text()
    blocks = re.findall(r'import \(([^)]*)\)', text) + re.findall(r'import ([^(\n]+)\n', text)
    return {n.strip() for block in blocks for n in block.replace('\n', ' ').split(',') if n.strip()}


def imports(path):
    return [(m, [n.strip() for n in ns.replace('\n', ' ').split(',') if n.strip()]) for m, ns in IMPORT.findall(path.read_text())]


def portable(path, names, seen=None):
    """Whether `path` and its sibling modules reach only the client; the reason when not."""
    seen = seen or set()
    if path in seen:
        return None
    seen.add(path)
    for module, items in imports(path):
        top = module.split('.')[0]
        if top in ('std', 'judgment'):
            if top == 'judgment' and not set(items) <= names:
                return f'judgment names outside the client: {sorted(set(items) - names)}'
            continue
        if top == 'judgment_shell':
            if module != 'judgment_shell' or not set(items) <= names:
                return f'judgment_shell names outside the client: {sorted(set(items) - names)}'
            continue
        sibling = path.parent / f'{top}.mojo'
        if sibling.is_file():
            why = portable(sibling, names, seen)
            if why:
                return f'via {sibling.name}: {why}'
            continue
        return f'imports {module}'
    return None


def port(path, target_dir):
    """Copy the example and its sibling modules, reading `judgment_shell` imports from `judgment`."""
    for source in path.parent.glob('*.mojo'):
        text = source.read_text()
        text = re.sub(r'^from judgment_shell import', 'from judgment import', text, flags=re.M)
        (target_dir / source.name).write_text(text)
    return target_dir / path.name


def run(entry):
    path, expected = entry
    target_dir = WORK / path.parent.relative_to(ROOT / 'docs' / 'examples')
    ported = target_dir / path.name
    binary = ported.with_suffix('')
    r = subprocess.run(['mojo', 'build', '-O3', '-I', str(CLIENT), '-I', str(target_dir), str(ported), '-o', str(binary),
                        '-Xlinker', f'-L{LIB}', '-Xlinker', '-ljudgment', '-Xlinker', '-rpath', '-Xlinker', str(LIB)],
                       capture_output=True, text=True)
    if r.returncode != 0:
        errors = [l for l in (r.stdout + r.stderr).splitlines() if 'error' in l][:6]
        return path, 'BUILD', '\n'.join(errors)
    out = subprocess.run([str(binary)], capture_output=True, text=True, timeout=600)
    binary.unlink(missing_ok=True)
    if out.returncode != 0:
        return path, 'RUN', out.stderr[-800:]
    if out.stdout != expected:
        return path, 'DIFF', f'expected:\n{expected}\ngot:\n{out.stdout}'
    return path, 'PASS', ''


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('filters', nargs='*')
    args = parser.parse_args()
    names = client_names()
    manifest = json.loads((ROOT / 'docs' / 'examples.json').read_text())['examples']
    shutil.rmtree(WORK, ignore_errors=True)
    todo, skipped = [], []
    for rel, info in sorted(manifest.items()):
        if not rel.endswith('.mojo'):
            continue
        path = ROOT / rel
        if args.filters and not any(f in rel for f in args.filters):
            continue
        if 'stdout' not in info:
            skipped.append((rel, 'no recorded stdout'))
            continue
        why = portable(path, names)
        if why:
            skipped.append((rel, why))
            continue
        target_dir = WORK / path.parent.relative_to(ROOT / 'docs' / 'examples')
        target_dir.mkdir(parents=True, exist_ok=True)
        port(path, target_dir)
        todo.append((path, info['stdout']))
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(run, todo))
    failed = 0
    known = 0
    for path, status, detail in results:
        rel = str(path.relative_to(ROOT))
        if status != 'PASS' and rel in KNOWN:
            known += 1
            print(f'KNOWN {rel} ({status}): {KNOWN[rel]}')
            continue
        print(f'{status:5} {rel}')
        if status != 'PASS':
            failed += 1
            print('      ' + detail.replace('\n', '\n      '))
    for rel, why in skipped:
        print(f'SKIP  {rel}: {why}')
    print(f'{len(results) - failed - known} of {len(results)} ported examples print the recorded output; {known} known '
          f'differences; {len(skipped)} not ported')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
