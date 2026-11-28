"""Run the pinned bridge in this repository's own build and Isabelle home directories.

``install`` verifies and unpacks the official Linux distribution; ``build``
compiles an exact source copy of the pinned bridge. ``run ARGS`` delegates to
its isolated launcher. Neither operation writes to dependency checkouts.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

from packages import ROOT, installed_module

BRIDGE = dict(url='https://github.com/anatolvitold/isabelle_bridge.git', commit='a0b506162d9ec830ba2fea331582635621355cef')
"""The exact Isabelle bridge revision that exports judgment_mathlib's theories."""

RELEASE = 'Isabelle2025-2'
ARCHIVE = RELEASE + '_linux.tar.gz'
URL = f'https://isabelle.in.tum.de/website-{RELEASE}/dist/{ARCHIVE}'
SHA256 = 'a20a507bc7c1270d8be96a9f3fbec06345387789d2dc2c4d3df6260d47bfb33c'
CACHE = ROOT / '.cache'
INSTALL = CACHE / 'isabelle' / RELEASE


def fingerprint(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def install():
    """Install the exact official release under this repository's cache."""
    if (INSTALL / '.scalar-archive-sha256').is_file():
        if (INSTALL / '.scalar-archive-sha256').read_text().strip() == SHA256:
            return INSTALL / 'bin/isabelle'
        raise RuntimeError('Existing Isabelle installation has a different archive stamp')
    download = CACHE / 'isabelle-download' / ARCHIVE
    download.parent.mkdir(parents=True, exist_ok=True)
    if not download.is_file() or fingerprint(download) != SHA256:
        partial = download.with_suffix('.partial')
        subprocess.run(['curl', '-fL', '--retry', '2', '--max-time', '1800',
                        URL, '-o', str(partial)], check=True)
        if fingerprint(partial) != SHA256:
            raise RuntimeError('Isabelle distribution SHA-256 mismatch')
        partial.replace(download)
    INSTALL.parent.mkdir(parents=True, exist_ok=True)
    with tarfile.open(download) as archive:
        archive.extractall(INSTALL.parent, filter='data')
    (INSTALL / '.scalar-archive-sha256').write_text(SHA256 + '\n')
    return INSTALL / 'bin/isabelle'


def checkout(name, spec):
    """Fetch an exact revision into a private cache and reject modified sources."""
    folder = CACHE / 'deps' / name
    folder.mkdir(parents=True, exist_ok=True)
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=folder, text=True).strip()
    if not (folder / '.git').is_dir():
        git('init', '-q')
        git('remote', 'add', 'origin', spec['url'])
    else:
        if git('status', '--porcelain', '--untracked-files=all'):
            raise SystemExit(f'{name}: dependency cache has local changes; use a clean cache')
        git('remote', 'set-url', 'origin', spec['url'])
    head = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=folder, text=True, capture_output=True)
    if head.returncode or head.stdout.strip() != spec['commit']:
        git('fetch', '-q', '--depth', '1', 'origin', spec['commit'])
        git('checkout', '-q', '--detach', 'FETCH_HEAD')
    if git('rev-parse', 'HEAD') != spec['commit']:
        raise SystemExit(f'{name}: fetched revision does not match its pin')
    return folder


def pins():
    """The exact external inputs of a native run: the bridge revision and each installed Mojo package."""
    found = {'isabelle_bridge': BRIDGE['commit']}
    for module in ('apn_mojo', 'fp'):
        found[module] = hashlib.sha256(installed_module(module).read_bytes()).hexdigest()
    return found


def component():
    """Materialize only tracked files from the exact bridge commit."""
    spec = BRIDGE
    source = checkout('isabelle_bridge', spec)
    target = CACHE / 'isabelle-components' / spec['commit']
    stamp = target / '.scalar-source-commit'
    if stamp.is_file() and stamp.read_text().strip() == spec['commit']:
        return target
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as folder:
        staged = Path(folder) / 'component'
        staged.mkdir()
        with tempfile.TemporaryFile() as stream:
            subprocess.run(['git', 'archive', spec['commit']], cwd=source,
                           stdout=stream, check=True)
            stream.seek(0)
            with tarfile.open(fileobj=stream) as archive:
                archive.extractall(staged, filter='data')
        (staged / '.scalar-source-commit').write_text(spec['commit'] + '\n')
        staged.rename(target)
    return target


def _retire_components(current):
    """Unregister older repository-owned bridge copies before Isabelle loads options."""
    components = CACHE / 'isabelle-home' / '.isabelle' / RELEASE / 'etc/components'
    if not components.is_file():
        return
    owned = CACHE / 'isabelle-components'
    lines = components.read_text().splitlines(keepends=True)
    retained = []
    for line in lines:
        path = Path(line.strip())
        pinned = (path.parent == owned and len(path.name) == 40
                  and all(c in '0123456789abcdef' for c in path.name))
        if not pinned or path == current:
            retained.append(line)
    if retained != lines:
        components.write_text(''.join(retained))


def launcher():
    """Use the upstream isolation implementation against a private build copy."""
    executable = INSTALL / 'bin/isabelle'
    if not executable.is_file():
        candidate = shutil.which('isabelle')
        if not candidate:
            raise RuntimeError('Isabelle is missing; run pixi run isabelle-install')
        executable = Path(candidate)
    os.environ['PATH'] = str(executable.parent) + os.pathsep + os.environ.get('PATH', '')
    root = component()
    _retire_components(root)
    spec = importlib.util.spec_from_file_location('judgment_mathlib_pinned_isabelle', root / 'scripts/isabelle.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.ISOLATED_HOME = CACHE / 'isabelle-home'
    settings = module.ISOLATED_HOME / '.isabelle' / RELEASE / 'etc/settings'
    if not settings.exists():
        settings.parent.mkdir(parents=True, exist_ok=True)
        settings.write_text('# judgment_mathlib export defaults; local overrides may edit this file.\n'
                            'ISABELLE_TOOL_JAVA_OPTIONS="-Djava.awt.headless=true -Xms512m -Xmx2560m -Xss16m"\n'
                            'ML_OPTIONS="--minheap 500 --maxheap 6500"\n')
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['install', 'check', 'build', 'run'])
    parser.add_argument('arguments', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.command == 'install':
        print(install())
        return 0
    bridge = launcher()
    if args.command == 'check':
        bridge.check()
    elif args.command == 'build':
        bridge.build()
    else:
        bridge.check(report=False)
        return bridge.isabelle(*args.arguments, check=False).returncode
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
