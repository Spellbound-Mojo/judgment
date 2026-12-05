"""Immutable package generations, toolchain-aware keys, and atomic publication.

Writers serialize on the output's lock. Readers resolve .current once and
keep that immutable directory for their entire compilation. Old generations
remain available until the developer removes the build directory while idle.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import tempfile
import uuid

from commands import run


PACKAGE_METADATA = (
    ('stamp', 'key', True),
    ('docstrings', 'docs', True),
    ('commit', 'commit', False),
    ('distribution', 'distribution', False),
)
"""Sidecar suffix, completion input, and whether every package requires it."""


def package_files(name, available=()):
    """List a package's required files and any present optional provenance."""
    return [f'{name}.mojoc', *(f'{name}.{suffix}' for suffix, _, required in PACKAGE_METADATA
                               if required or f'{name}.{suffix}' in available)]


def complete_packages(files):
    """Require at least one compiled package and all its mandatory sidecars."""
    files = set(files)
    packages = [Path(name).stem for name in files if name.endswith('.mojoc')]
    return bool(packages) and all(set(package_files(name)) <= files for name in packages)


def complete_metadata(folder, name, *, key, docs, commit=None, distribution=None):
    """Write the declared sidecars after compilation and diagnostic acceptance."""
    values = dict(key=key + '\n', docs=docs, commit=commit + '\n' if commit is not None else None,
                  distribution=distribution)
    for suffix, field, required in PACKAGE_METADATA:
        value = values[field]
        if required or value is not None:
            (folder / f'{name}.{suffix}').write_text(value)


def toolchain_identity(*, exclude_modules=()):
    """Hash compiler, target, and activation inputs without recording secrets."""
    version = run(['mojo', '--version'])
    if version.returncode != 0:
        raise SystemExit('Mojo toolchain unavailable:\n' + version.output)
    executable = Path(shutil.which('mojo')).resolve()
    environment = {k: v for k, v in os.environ.items() if k.startswith(('MOJO_', 'MODULAR_')) or k in ('CONDA_PREFIX', 'LD_LIBRARY_PATH', 'PYTHONPATH')}
    cpu = Path('/proc/cpuinfo')
    features = sorted(set(line for line in cpu.read_text().splitlines() if line.startswith(('flags', 'Features', 'model name')))) if cpu.is_file() else []
    # Mojo packages that pixi installs (APN, FP Mojo) resolve from the environment.
    installed = Path(os.environ.get('CONDA_PREFIX', executable.parent.parent)) / 'lib' / 'mojo'
    packages = [(p.name, hashlib.sha256(p.read_bytes()).hexdigest()) for p in sorted(installed.glob('*.mojoc'))
                if p.stem not in exclude_modules]
    inputs = [version.output, str(executable), hashlib.sha256(executable.read_bytes()).hexdigest(), platform.platform(), features, environment, packages]
    return hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()


def package_key(toolchain, flags, sources, dependencies=()):
    """Hash source contents and every input that can change a precompiled package."""
    inputs = ['judgment_core-package-v1', toolchain, list(flags), list(dependencies),
              [(str(path), hashlib.sha256(data).hexdigest()) for path, data in sources]]
    return hashlib.sha256(json.dumps(inputs).encode()).hexdigest()


def source_files(folder):
    """A deterministic source snapshot, used both for hashing and compilation."""
    return [(str(p.relative_to(folder)), p.read_bytes()) for p in sorted(folder.rglob('*.mojo'))]


def content_matches(folder, manifest):
    """Verify a complete immutable directory against its expected file digests."""
    try:
        return all(hashlib.sha256((folder / name).read_bytes()).hexdigest() == digest for name, digest in manifest.items())
    except OSError:
        return False


def pin(output, required=(), *, verify=True):
    """Resolve a complete generation once, never returning the moving alias."""
    output = Path(output)
    try:
        generation = (output / '.current').resolve(strict=True)
        manifest = json.loads((generation / 'manifest.json').read_text())
        if not isinstance(manifest, dict) or not manifest:
            raise ValueError('invalid generation manifest')
        if not complete_packages(manifest):
            raise ValueError('generation metadata is incomplete')
        if not all(f'{name}.mojoc' in manifest for name in required):
            raise ValueError('required packages are absent')
        if not all((generation / name).is_file() for name in manifest) or (verify and not content_matches(generation, manifest)):
            raise ValueError('generation is incomplete or corrupt')
        return generation
    except (OSError, ValueError) as error:
        raise SystemExit(f'No complete build generation in {output}; run pixi run build ({error})') from error


class GenerationStore:
    """One serialized build transaction; publication is the last operation."""
    def __init__(self, output):
        self.output = Path(output).resolve()

    def __enter__(self):
        self.output.mkdir(parents=True, exist_ok=True)
        self.lock = (self.output / '.lock').open('a')
        fcntl.flock(self.lock, fcntl.LOCK_EX)
        try:
            self.generations = self.output / '.generations'
            self.generations.mkdir(exist_ok=True)
            try:
                self.previous = pin(self.output, verify=False) if (self.output / '.current').exists() else None
            except SystemExit:
                self.previous = None  # Rebuild damaged metadata without overwriting pinned readers.
            self.stage = Path(tempfile.mkdtemp(prefix='.stage-', dir=self.output))
            return self
        except BaseException:
            self.lock.close()
            raise

    def snapshot(self, package, sources):
        """Retain immutable source files at stable paths for compiler diagnostics."""
        manifest = {str(Path(package) / name): hashlib.sha256(data).hexdigest() for name, data in sources}
        key = hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest()
        root = self.output / '.sources'
        root.mkdir(exist_ok=True)
        target = root / key
        if target.exists() and source_files(target / package) == sources:
            return target / package
        if target.exists():
            target = root / f'{key}-{uuid.uuid4().hex}'
        with tempfile.TemporaryDirectory(prefix='.source-', dir=root) as temporary:
            stage = Path(temporary) / 'complete'
            stage.mkdir()
            for relative, data in sources:
                path = stage / package / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            os.rename(stage, target)
        return target / package

    def reuse(self, name, key, *, required=()):
        """Copy matching artifacts without mutating a published inode's metadata."""
        if self.previous is None:
            return False
        stamp = self.previous / f'{name}.stamp'
        if not stamp.is_file() or stamp.read_text().strip() != key:
            return False
        manifest = json.loads((self.previous / 'manifest.json').read_text())
        files = package_files(name, [*manifest, *(f'{name}.{suffix}' for suffix in required)])
        for file in files:
            path = self.previous / file
            if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != manifest.get(file):
                return False
        for file in files:
            shutil.copyfile(self.previous / file, self.stage / file)
        return True

    def publish(self):
        """Publish packages, keys, diagnostics, and provenance in one pointer swap."""
        if not complete_packages(p.name for p in self.stage.iterdir() if p.is_file()):
            raise ValueError('cannot publish incomplete package metadata')
        manifest = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(self.stage.iterdir()) if p.is_file()}
        content = json.dumps(manifest, indent=2, sort_keys=True) + '\n'
        (self.stage / 'manifest.json').write_text(content)
        target = self.generations / hashlib.sha256(content.encode()).hexdigest()
        valid_target = content_matches(target, {**manifest, 'manifest.json': hashlib.sha256(content.encode()).hexdigest()})
        if target.exists() and not valid_target:
            # Never overwrite a directory a reader may have pinned, including
            # a damaged one. Repair by publishing a fresh immutable generation.
            target = self.generations / f'{target.name}-{uuid.uuid4().hex}'
        if not target.exists():
            os.rename(self.stage, target)
        # Compatibility paths for interactive -I build commands. Automated
        # clients pin the directory; they never compile through these aliases.
        for name in manifest:
            alias = self.output / name
            if alias.is_symlink() and os.readlink(alias) == f'.current/{name}':
                continue
            link = self.output / f'.link-{name}'
            link.unlink(missing_ok=True)
            link.symlink_to(f'.current/{name}')
            os.replace(link, alias)
        link = self.output / '.next'
        link.unlink(missing_ok=True)
        link.symlink_to(target.relative_to(self.output), target_is_directory=True)
        os.replace(link, self.output / '.current')
        return target

    def __exit__(self, *exc):
        shutil.rmtree(self.stage, ignore_errors=True)
        self.lock.close()
