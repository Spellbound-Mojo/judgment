#!/usr/bin/env python3
"""Fetch judgment_mathlib into its default directory and verify it.

The library is the format-2.2 proof-DAG library of the version-6 article, the
library used by Scalar's HOL model and bridges. It is too large for the repository, so it is
published as an archive (stored with Git LFS) in the tree of a tag of this
repository. This script fetches that tag and the archive into a temporary bare
repository (the checkout's own object store is not touched; it needs git-lfs),
checks the archive against its `SHA256SUMS`, extracts
it, checks every file against `library-files.sha256`, checks that `CURRENT`
names the pinned version, and moves the library into place:
`$JUDGMENT_MATHLIB` when it is set, else `$XDG_DATA_HOME/judgment_mathlib`,
else `$HOME/.local/share/judgment_mathlib`.

A directory that already holds the pinned version is verified and kept.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TAG = 'isabelle-186-root-v6-binary-f2-20261126'
VERSION = 'dde4c488c83cd03f33345666297fbf42ed7087c7fd6998f1f198970fd4131652'
ARCHIVE_PREFIX = 'retained-lib6/'


def default_path():
    """`$JUDGMENT_MATHLIB`, else the default directory under the user's data directory."""
    explicit = os.environ.get('JUDGMENT_MATHLIB', '')
    if explicit:
        return Path(explicit)
    data = os.environ.get('XDG_DATA_HOME', '') or str(Path.home() / '.local' / 'share')
    return Path(data) / 'judgment_mathlib'


def sha256(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def sums(text):
    """`{name: digest}` from sha256sum output."""
    out = {}
    for line in text.splitlines():
        if line.strip():
            digest, name = line.split(None, 1)
            out[name.strip().lstrip('*')] = digest
    return out


def verify(library, listing):
    """Every listed file is present with its digest, and CURRENT names the pinned version."""
    for name, digest in listing.items():
        if not name.startswith(ARCHIVE_PREFIX):
            raise SystemExit(f'unexpected entry in library-files.sha256: {name}')
        path = library / name[len(ARCHIVE_PREFIX):]
        if not path.is_file() or sha256(path) != digest:
            raise SystemExit(f'library file missing or changed: {path}')
    current = (library / 'CURRENT').read_text().strip()
    if current != VERSION:
        raise SystemExit(f'CURRENT names {current}, not the pinned version {VERSION}')


def git(*args, **kwargs):
    return subprocess.run(['git', *args], check=True, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--dest', type=Path, default=None, help='the library directory (default: see above)')
    args = parser.parse_args()
    dest = args.dest or default_path()
    url = subprocess.run(['git', '-C', str(ROOT), 'remote', 'get-url', 'origin'], check=True, capture_output=True,
                         text=True).stdout.strip()
    with tempfile.TemporaryDirectory(prefix='judgment_mathlib-', dir=dest.parent if dest.parent.is_dir() else None) as tmp:
        tmp = Path(tmp)
        repo = tmp / 'repo.git'
        git('init', '-q', '--bare', str(repo))
        print(f'fetching tag {TAG}')
        git('-C', str(repo), 'fetch', '-q', '--depth', '1', url, f'refs/tags/{TAG}:refs/tags/{TAG}')

        def blob(name):
            return subprocess.run(['git', '-C', str(repo), 'show', f'{TAG}:{name}'], check=True,
                                  capture_output=True).stdout

        listing = sums(blob('library-files.sha256').decode())
        if (dest / 'CURRENT').is_file():
            verify(dest, listing)
            print(f'{dest}: the pinned version {VERSION[:12]} is present and verified')
            return
        archive_sums = sums(blob('SHA256SUMS').decode())
        archive = tmp / 'library.tar.zst'
        pointer = blob('library.tar.zst')
        if pointer.startswith(b'version https://git-lfs'):
            # The archive is stored with Git LFS: fetch its object for the tag, then smudge the pointer.
            print('downloading the archive (Git LFS)')
            git('-C', str(repo), 'remote', 'add', 'origin', url)
            git('-C', str(repo), 'lfs', 'fetch', 'origin', f'refs/tags/{TAG}')
            with open(archive, 'wb') as f:
                subprocess.run(['git', '-C', str(repo), 'lfs', 'smudge', 'library.tar.zst'], input=pointer, check=True,
                               stdout=f)
        else:
            archive.write_bytes(pointer)
        shutil.rmtree(repo)
        if sha256(archive) != archive_sums['library.tar.zst']:
            raise SystemExit('library.tar.zst does not match SHA256SUMS')
        extract = tmp / 'extract'
        extract.mkdir()
        subprocess.run(['tar', '--zstd', '-xf', str(archive), '-C', str(extract)], check=True)
        archive.unlink()
        library = extract / ARCHIVE_PREFIX.rstrip('/')
        verify(library, listing)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.exists():
            raise SystemExit(f'{dest} exists without a library; remove it first')
        os.replace(library, dest)
    print(f'{dest}: the pinned version {VERSION[:12]} is installed and verified')


if __name__ == '__main__':
    sys.exit(main())
