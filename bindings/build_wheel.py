"""Build a relocatable PEP 427 wheel for `judgment-prover` from the prebuilt core.

Usage:
    python bindings/build_wheel.py [--lib PATH] [--out DIR] [--platform-tag TAG]

The resulting `py3-none-<platform>` wheel bundles the Python `judgment` package
and `libjudgment_store.{so,dylib}` with relocatable loader paths pointing at
Modular's `mojo-compiler` PyPI wheel (`site-packages/modular/lib/`), without
redistributing Modular's proprietary runtime libraries.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import zipfile

ROOT = Path(__file__).resolve().parent.parent
DIST_NAME = 'judgment-prover'
DIST_NORM = 'judgment_prover'


def default_platform_tag() -> str:
    machine = platform.machine().lower()
    if sys.platform == 'darwin':
        if machine in ('arm64', 'aarch64'):
            return 'macosx_13_0_arm64'
        raise SystemExit(f'Unsupported macOS architecture: {machine}')
    if sys.platform.startswith('linux'):
        if machine in ('x86_64', 'amd64'):
            return 'manylinux_2_34_x86_64'
        if machine in ('aarch64', 'arm64'):
            return 'manylinux_2_34_aarch64'
        raise SystemExit(f'Unsupported Linux architecture: {machine}')
    raise SystemExit(f'Unsupported platform: {sys.platform}')


def _check_glibc_ceiling(lib_path: Path, platform_tag: str) -> None:
    match = re.match(r'^manylinux_(\d+)_(\d+)_', platform_tag)
    if not match or not shutil.which('readelf'):
        return
    ceiling = (int(match.group(1)), int(match.group(2)))
    out = subprocess.check_output(['readelf', '-sW', '--dyn-syms', str(lib_path)], text=True)
    versions = sorted({tuple(int(x) for x in v.split('.')) for v in re.findall(r'GLIBC_(\d+\.\d+)', out)})
    if versions and versions[-1] > ceiling:
        found = '.'.join(map(str, versions[-1]))
        limit = '.'.join(map(str, ceiling))
        raise SystemExit(f'{lib_path.name} requires GLIBC_{found}, exceeding {platform_tag} (GLIBC_{limit})')


def patch_rpath(lib_path: Path, platform_tag: str, patchelf: str | None) -> None:
    if sys.platform == 'darwin':
        # Rewrite any non-system absolute dylib references (e.g. build-prefix libKGENCompilerRTShared)
        # to @rpath/<basename> and replace build-prefix LC_RPATH entries with relocatable paths.
        deps = subprocess.check_output(['otool', '-L', str(lib_path)], text=True).splitlines()[1:]
        for line in deps:
            dep = line.strip().split(' (', 1)[0].strip()
            if not dep or dep.startswith(('/usr/lib/', '/System/Library/', '@rpath/', '@loader_path/')):
                continue
            base = Path(dep).name
            if base == lib_path.name:
                subprocess.run(['install_name_tool', '-id', f'@rpath/{base}', str(lib_path)], check=True)
            else:
                subprocess.run(['install_name_tool', '-change', dep, f'@rpath/{base}', str(lib_path)], check=True)
        subprocess.run(['install_name_tool', '-id', f'@rpath/{lib_path.name}', str(lib_path)], check=True)

        out = subprocess.check_output(['otool', '-l', str(lib_path)], text=True)
        lines = out.splitlines()
        seen_rpaths: set[str] = set()
        for i, line in enumerate(lines):
            if 'cmd LC_RPATH' in line:
                for j in range(i + 1, min(i + 5, len(lines))):
                    if 'path ' in lines[j]:
                        old = lines[j].split('path ', 1)[1].split(' (offset', 1)[0].strip()
                        if old not in seen_rpaths:
                            seen_rpaths.add(old)
                            subprocess.run(['install_name_tool', '-delete_rpath', old, str(lib_path)], check=True)
        for rp in ('@loader_path', '@loader_path/../../modular/lib'):
            subprocess.run(['install_name_tool', '-add_rpath', rp, str(lib_path)], check=True)
        subprocess.run(['codesign', '--force', '--sign', '-', str(lib_path)], check=True)
    else:
        _check_glibc_ceiling(lib_path, platform_tag)
        cmd = patchelf or shutil.which('patchelf')
        if not cmd:
            raise SystemExit('patchelf is required on Linux to rewrite RUNPATH')
        subprocess.run([cmd, '--force-rpath', '--set-rpath', '$ORIGIN:$ORIGIN/../../modular/lib', str(lib_path)],
                       check=True)


def record_entry(arcname: str, data: bytes) -> str:
    digest = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b'=').decode('ascii')
    return f'{arcname},sha256={digest},{len(data)}'


def build_wheel(repo: Path, out_dir: Path, platform_tag: str, lib_override: Path | None = None,
                patchelf: str | None = None, mojo_spec: str = 'mojo-compiler>=1.2.0,<1.3.0') -> Path:
    pixi = tomllib.loads((repo / 'pixi.toml').read_text(encoding='utf-8'))
    version = pixi['workspace']['version']
    ext = '.dylib' if sys.platform == 'darwin' else '.so'
    src_lib = lib_override.resolve() if lib_override else (
        repo / '.cache' / 'prebuilt-core' / 'lib' / f'libjudgment_store{ext}')
    if not src_lib.is_file():
        raise SystemExit(f'Prebuilt library not found: {src_lib}')

    out_dir.mkdir(parents=True, exist_ok=True)
    wheel_name = f'{DIST_NORM}-{version}-py3-none-{platform_tag}.whl'
    wheel_path = out_dir / wheel_name
    dist_info = f'{DIST_NORM}-{version}.dist-info'

    readme = (repo / 'README.md').read_text(encoding='utf-8')
    metadata = '\n'.join([
        'Metadata-Version: 2.4',
        f'Name: {DIST_NAME}',
        f'Version: {version}',
        'Summary: Checked symbolic proofs, mathematical profiles, and optional persistence for Python',
        'Author-email: Anatoly Vitold Stankyavichyus <anatolyvitold@outlook.com>',
        'License-Expression: Apache-2.0 WITH LLVM-exception',
        'License-File: LICENSE',
        'Project-URL: Homepage, https://spellbound-mojo.github.io/judgment/',
        'Project-URL: Documentation, https://spellbound-mojo.github.io/judgment/',
        'Project-URL: Repository, https://github.com/Spellbound-Mojo/judgment',
        'Requires-Python: >=3.10',
        f'Requires-Dist: {mojo_spec}',
        'Description-Content-Type: text/markdown',
        '',
        readme,
    ]).encode('utf-8')

    wheel_meta = '\n'.join([
        'Wheel-Version: 1.0',
        'Generator: judgment-build-wheel',
        'Root-Is-Purelib: false',
        f'Tag: py3-none-{platform_tag}',
        '',
    ]).encode('utf-8')

    entry_points = '\n'.join([
        '[console_scripts]',
        'judgment-fetch-mathlib = judgment._mathlib:main',
        '',
    ]).encode('utf-8')

    py_dir = repo / 'bindings' / 'python' / 'judgment'
    py_files = ['__init__.py', '_abi.py', '_api.py', '_core.py', '_mathlib.py']

    with tempfile.TemporaryDirectory(prefix='judgment-wheel-') as tmp:
        patched_lib = Path(tmp) / f'libjudgment_store{ext}'
        shutil.copy2(src_lib, patched_lib)
        patch_rpath(patched_lib, platform_tag, patchelf)

        records: list[str] = []
        with zipfile.ZipFile(wheel_path, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
            def add_bytes(arcname: str, data: bytes, mode: int = 0o644) -> None:
                info = zipfile.ZipInfo(arcname, date_time=(2026, 11, 28, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = (mode & 0xFFFF) << 16
                zf.writestr(info, data)
                records.append(record_entry(arcname, data))

            for name in py_files:
                add_bytes(f'judgment/{name}', (py_dir / name).read_bytes())

            add_bytes(f'judgment/_lib/libjudgment_store{ext}', patched_lib.read_bytes(), mode=0o755)
            add_bytes(f'{dist_info}/METADATA', metadata)
            add_bytes(f'{dist_info}/WHEEL', wheel_meta)
            add_bytes(f'{dist_info}/entry_points.txt', entry_points)
            add_bytes(f'{dist_info}/licenses/LICENSE', (repo / 'LICENSE').read_bytes())

            record_name = f'{dist_info}/RECORD'
            records.append(f'{record_name},,')
            info = zipfile.ZipInfo(record_name, date_time=(2026, 11, 28, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            zf.writestr(info, ('\n'.join(records) + '\n').encode('utf-8'))

    return wheel_path


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--lib', type=Path, default=None,
                        help='Explicit path to prebuilt libjudgment_store.{so,dylib}')
    parser.add_argument('--out', type=Path, default=ROOT / 'dist')
    parser.add_argument('--platform-tag', default=default_platform_tag())
    parser.add_argument('--patchelf', default=None)
    parser.add_argument('--mojo-spec', default='mojo-compiler>=1.2.0,<1.3.0')
    args = parser.parse_args()
    whl = build_wheel(args.repo, args.out, args.platform_tag, args.lib, args.patchelf, args.mojo_spec)
    size_mb = whl.stat().st_size / (1024 * 1024)
    print(f'Built {whl} ({size_mb:.2f} MiB)')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
