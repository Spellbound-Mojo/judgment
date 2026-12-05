"""Install the pinned FP source package for every compiler entry point in Pixi."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

from artifacts import GenerationStore, package_key, source_files, toolchain_identity
from compilation import compile_package
from packages import ROOT


def configuration(root=ROOT):
    pin = tomllib.loads((root / 'dependencies.toml').read_text())['fp_mojo']
    if not re.fullmatch('[0-9a-f]{40}', pin['revision']):
        raise ValueError('fp_mojo requires a full commit SHA')
    return pin


def git(path, *arguments):
    return subprocess.check_output(['git', '-C', str(path), *arguments], text=True).strip()


def checkout(pin, cache):
    """Fetch an absent immutable revision and reject changes to cached sources."""
    destination = cache / pin['revision']
    if not destination.exists():
        with tempfile.TemporaryDirectory(dir=cache) as temporary:
            stage = Path(temporary)
            git(stage, 'init', '-q')
            git(stage, 'fetch', '--depth', '1', pin['repository'], pin['revision'])
            git(stage, 'checkout', '-q', '--detach', 'FETCH_HEAD')
            os.rename(stage, destination)
    if git(destination, 'rev-parse', 'HEAD') != pin['revision']:
        raise SystemExit(f'Unexpected fp_mojo revision in {destination}')
    if git(destination, 'status', '--porcelain', '--untracked-files=all', '--ignored'):
        raise SystemExit(f'Pinned fp_mojo source has local changes: {destination}')
    return destination


def install(prefix, root=ROOT):
    """Publish a checksummed module and provenance after successful compilation."""
    pin = configuration(root)
    cache = root / '.cache' / 'dependencies' / 'fp_mojo'
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / '.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if list((prefix / 'conda-meta').glob('fp_mojo-*.json')):
            raise SystemExit('Remove the old fp_mojo package with pixi install before activating the source pin')
        version = subprocess.check_output(['mojo', '--version'], text=True).strip()
        if version != pin['compiler']:
            raise SystemExit(f"Expected {pin['compiler']}, found {version}")
        source = checkout(pin, cache)
        sources = source_files(source / 'src' / 'fp')
        # The artifact being installed cannot be an input to its own build key.
        key = package_key(toolchain_identity(exclude_modules=('fp',)), (), sources, [pin['revision']])
        with GenerationStore(cache / 'build') as store:
            compile_package(store, 'fp', key, sources, commit=pin['revision'])
            generation = store.publish()
        if source_files(source / 'src' / 'fp') != sources:
            raise SystemExit('FP sources changed while compiling')
        checkout(pin, cache)
        target = prefix / 'lib' / 'mojo'
        target.mkdir(parents=True, exist_ok=True)
        data = (generation / 'fp.mojoc').read_bytes()
        license_data = (source / 'LICENSE').read_bytes()
        provenance = dict(repository=pin['repository'], revision=pin['revision'], compiler=version,
                          sha256=hashlib.sha256(data).hexdigest(),
                          license_sha256=hashlib.sha256(license_data).hexdigest())
        # Readers verify the sidecar digest. Interrupted publication is detected
        # and repaired on the next activation, before any command is started.
        for name, contents in [('fp.mojoc', data), ('fp.LICENSE', license_data),
                               ('fp.source.json', (json.dumps(provenance, sort_keys=True) + '\n').encode())]:
            path = target / name
            if path.is_file() and path.read_bytes() == contents:
                continue
            with tempfile.NamedTemporaryFile(dir=target, delete=False) as output:
                temporary = Path(output.name)
                output.write(contents)
            os.replace(temporary, path)
        source_external(prefix, pin)


def source_external(prefix, pin=None):
    """Verify the installed source dependency before packaging or cache reuse."""
    pin = configuration() if pin is None else pin
    folder = prefix / 'lib' / 'mojo'
    provenance = json.loads((folder / 'fp.source.json').read_text())
    data = (folder / 'fp.mojoc').read_bytes()
    license_data = (folder / 'fp.LICENSE').read_bytes()
    if (any(provenance.get(key) != pin[key] for key in ('repository', 'revision', 'compiler'))
            or provenance.get('sha256') != hashlib.sha256(data).hexdigest()
            or provenance.get('license_sha256') != hashlib.sha256(license_data).hexdigest()):
        raise SystemExit('Installed fp failed its source revision or checksum check; reactivate the environment')
    return dict(module='fp', data=data, license=license_data, provenance=provenance)


if __name__ == '__main__':
    install(Path(os.environ['CONDA_PREFIX']))
