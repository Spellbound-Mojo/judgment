"""Create one reproducible local binary bundle from an immutable package generation."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import tarfile
import tempfile
import tomllib

from artifacts import toolchain_identity
from build import build
from packages import ROOT, build_packages
from source_dependencies import source_external

EXTERNAL = {'apn_mojo': 'apn_mojo', 'fp_mojo': 'fp'}
"""Runtime dependencies bundled with the packages: dependency name and module."""


def installed_externals(prefix):
    """Each dependency's installed module, verified source or channel provenance, and license."""
    externals = {}
    for dependency, module in EXTERNAL.items():
        if dependency == 'fp_mojo':
            externals[dependency] = source_external(prefix)
            continue
        records = sorted((prefix / 'conda-meta').glob(f'{dependency}-*.json'))
        if len(records) != 1:
            raise SystemExit(f'{dependency} is not installed unambiguously; run pixi install')
        record = json.loads(records[0].read_text())
        relative = f'lib/mojo/{module}.mojoc'
        data = (prefix / relative).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if not any(p['_path'] == relative and p.get('sha256') == digest for p in record['paths_data']['paths']):
            raise SystemExit(f'Installed {module} failed its package checksum; reinstall the pixi environment')
        license = (Path(record['extracted_package_dir']) / 'info' / 'licenses' / 'LICENSE').read_bytes()
        externals[dependency] = dict(module=module, data=data, license=license,
                                     provenance={k: record[k] for k in ('version', 'build', 'url', 'sha256')})
    return externals


def write_bundle(generation, destination, *, version, toolchain, externals, with_store=False, licenses=None):
    """Bundle selected modules with exact hashes, provenance, and reproducible archive metadata."""
    modules = build_packages(with_store=with_store)
    files = {f'lib/mojo/{name}.mojoc': (generation / f'{name}.mojoc').read_bytes() for name in modules}
    recorded = json.loads((generation / 'manifest.json').read_text())
    for name in modules:
        if recorded.get(name + '.mojoc') != hashlib.sha256(files[f'lib/mojo/{name}.mojoc']).hexdigest():
            raise ValueError(f'Compiled module differs from its immutable generation: {name}')
    if set(externals) != set(EXTERNAL):
        raise ValueError('The bundle needs exactly the runtime dependencies ' + ', '.join(sorted(EXTERNAL)))
    for dependency, external in sorted(externals.items()):
        files[f'lib/mojo/{external["module"]}.mojoc'] = external['data']
        files[f'licenses/{dependency}/LICENSE'] = external['license']
    for name, contents in (licenses or {}).items():
        files[f'licenses/{name}'] = contents
    files['README.txt'] = (
        'judgment ' + version + '\n\n'
        'Use Mojo 1.2.0 and compile with -I <extracted-directory>/lib/mojo.\n'
        'Import Session from judgment; low-level kernel APIs are in judgment_core.\n'
        'APN and the pinned FP Mojo source build are recorded in manifest.json.\n'
        'This bundle contains no external polynomial algorithms or native Isabelle installation.\n'
    ).encode()
    manifest = dict(name='judgment', version=version, toolchain=toolchain,
                    platform=platform.system().lower(), architecture=platform.machine(),
                    optional_components=['judgment_store'] if with_store else [],
                    external_dependencies={dependency: externals[dependency]['provenance'] for dependency in sorted(externals)},
                    files={name: hashlib.sha256(data).hexdigest() for name, data in sorted(files.items())})
    files['manifest.json'] = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode()
    destination = Path(destination)
    destination.parent.mkdir(parents=True, exist_ok=True)
    # Publication is atomic; an interrupted writer leaves any prior bundle intact.
    with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
        staged = Path(temporary) / 'bundle.tar.gz'
        with staged.open('wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb', filename='', mtime=0) as zipped:
            with tarfile.open(fileobj=zipped, mode='w') as archive:
                for name, data in sorted(files.items()):
                    member = tarfile.TarInfo(name)
                    member.size = len(data)
                    member.mode = 0o644
                    member.mtime = 0
                    archive.addfile(member, io.BytesIO(data))
        staged.replace(destination)
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--with-store', action='store_true', help='Include optional persistence and proof imports')
    parser.add_argument('--output', type=Path, help='Archive path; defaults to dist/ with version and platform')
    args = parser.parse_args()
    version = tomllib.loads((ROOT / 'pixi.toml').read_text())['workspace']['version']
    generation = build(ROOT / 'build', with_store=args.with_store)
    suffix = '-with-store' if args.with_store else ''
    destination = args.output or ROOT / 'dist' / f'judgment-{version}-mojo1.2.0-{platform.system().lower()}-{platform.machine()}{suffix}.tar.gz'
    externals = installed_externals(Path(os.environ['CONDA_PREFIX']))
    licenses = {}
    for path in sorted(ROOT.glob('LICENSE*')):
        if path.is_file():
            licenses['judgment/' + path.name] = path.read_bytes()
    manifest = write_bundle(generation, destination, version=version, toolchain=toolchain_identity(),
                            externals=externals, with_store=args.with_store, licenses=licenses)
    print(destination)
    print(f'{len(manifest["files"]) + 1} files; sha256 {hashlib.sha256(destination.read_bytes()).hexdigest()}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
