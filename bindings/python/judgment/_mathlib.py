"""Download and verify the pinned `judgment_mathlib` proof library.

The library is the format-2.2 proof-DAG library of Isabelle2025-2 theorems used
by Scalar's HOL model and bridges (591 MiB unpacked, 118 proof partitions). It
is distributed separately from the conda package as release assets on
`Spellbound-Mojo/judgment` so users download it once on demand rather than on
every package install or upgrade.

Both Python (`judgment.fetch_mathlib()`) and Mojo (`judgment.fetch_mathlib()`)
share this implementation, as does the `judgment-fetch-mathlib` CLI.
"""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.error
import urllib.request

MATHLIB_TAG = 'mathlib-20261126'
MATHLIB_VERSION = 'dde4c488c83cd03f33345666297fbf42ed7087c7fd6998f1f198970fd4131652'
ARCHIVE_PREFIX = 'retained-lib6/'
ARCHIVE_NAME = 'library.tar.zst'
ARCHIVE_SUMS_NAME = 'SHA256SUMS'
FILES_SUMS_NAME = 'library-files.sha256'
DEFAULT_BASE_URL = f'https://github.com/Spellbound-Mojo/judgment/releases/download/{MATHLIB_TAG}'


def default_mathlib_path() -> Path:
    """Return `$JUDGMENT_MATHLIB`, else `$XDG_DATA_HOME/judgment_mathlib`, else `~/.local/share/judgment_mathlib`."""
    explicit = os.environ.get('JUDGMENT_MATHLIB', '').strip()
    if explicit:
        return Path(explicit).expanduser()
    data = os.environ.get('XDG_DATA_HOME', '').strip() or str(Path.home() / '.local' / 'share')
    return Path(data).expanduser() / 'judgment_mathlib'


def _base_url() -> str:
    override = os.environ.get('JUDGMENT_MATHLIB_URL', '').strip()
    return (override or DEFAULT_BASE_URL).rstrip('/')


def _sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def _parse_sums(text: str) -> dict[str, str]:
    """Parse `sha256sum` output into `{filename: hex_digest}`."""
    out: dict[str, str] = {}
    for line in text.splitlines():
        if line.strip():
            parts = line.split(None, 1)
            if len(parts) != 2:
                raise ValueError(f'malformed checksum line: {line!r}')
            digest, name = parts
            out[name.strip().lstrip('*')] = digest.lower()
    return out


def _verify_library(library: Path, listing: dict[str, str]) -> None:
    """Verify every file in `listing` matches its SHA-256 and `CURRENT` names the pinned version."""
    if not listing:
        raise ValueError('library-files.sha256 is empty')
    for name, digest in listing.items():
        if not name.startswith(ARCHIVE_PREFIX):
            raise ValueError(f'unexpected entry in {FILES_SUMS_NAME}: {name}')
        rel = name[len(ARCHIVE_PREFIX):]
        target = (library / rel).resolve()
        if not target.is_relative_to(library.resolve()):
            raise ValueError(f'entry escapes library directory: {name}')
        if not target.is_file() or _sha256(target) != digest:
            raise ValueError(f'library file missing or changed: {library / rel}')
    current_file = library / 'CURRENT'
    if not current_file.is_file():
        raise ValueError(f'missing CURRENT in {library}')
    current = current_file.read_text().strip()
    if current != MATHLIB_VERSION:
        raise ValueError(f'CURRENT names {current}, expected {MATHLIB_VERSION}')


def _read_text_url(url: str) -> str:
    req = urllib.request.Request(url, headers={'User-Agent': 'judgment-fetch-mathlib'})
    try:
        with urllib.request.urlopen(req) as response:
            return response.read().decode('utf-8')
    except urllib.error.URLError as exc:
        raise RuntimeError(f'failed to download {url}: {exc}') from exc


def _download_file(url: str, dest: Path, *, show_progress: bool = True) -> str:
    """Stream `url` to `dest` and return its SHA-256 hex digest."""
    req = urllib.request.Request(url, headers={'User-Agent': 'judgment-fetch-mathlib'})
    digest = hashlib.sha256()
    try:
        with urllib.request.urlopen(req) as response, open(dest, 'wb') as out:
            total_header = response.headers.get('Content-Length') if response.headers else None
            total = int(total_header) if total_header and total_header.isdigit() else None
            received = 0
            last_pct = -1
            report = show_progress and total is not None and total >= (1 << 20)
            while True:
                chunk = response.read(1 << 20)
                if not chunk:
                    break
                out.write(chunk)
                digest.update(chunk)
                received += len(chunk)
                if report:
                    pct = int(received * 100 // total)
                    if pct >= last_pct + 5 or received == total:
                        last_pct = pct
                        print(f'downloading {ARCHIVE_NAME}: {received / (1 << 20):.1f} / '
                              f'{total / (1 << 20):.1f} MiB ({pct}%)', file=sys.stderr, flush=True)
    except urllib.error.URLError as exc:
        raise RuntimeError(f'failed to download {url}: {exc}') from exc
    return digest.hexdigest()


def _extract_tar_zst(archive: Path, extract_dir: Path) -> None:
    """Extract a `.tar.zst` archive using Python 3.14's built-in zstd or `tar --zstd` fallback."""
    try:
        import compression.zstd  # noqa: F401
        native_zstd = True
    except ImportError:
        native_zstd = False

    if native_zstd:
        with tarfile.open(archive, 'r:zst') as tf:
            tf.extractall(extract_dir, filter='data')
        return

    tar = shutil.which('tar')
    if not tar:
        raise RuntimeError('extracting library.tar.zst requires Python 3.14+ or `tar` with zstd support')
    result = subprocess.run([tar, '--zstd', '-xf', str(archive), '-C', str(extract_dir)],
                            capture_output=True, text=True)
    if result.returncode != 0:
        raise RuntimeError(f'tar --zstd failed ({result.returncode}): {result.stderr.strip()}')


def fetch_mathlib(dest: str | os.PathLike[str] | None = None) -> Path:
    """Download and verify the pinned `judgment_mathlib` proof library.

    Args:
        dest: Target directory for the library, or `None` to use `$JUDGMENT_MATHLIB`,
            else `$XDG_DATA_HOME/judgment_mathlib`, else `~/.local/share/judgment_mathlib`.

    Returns:
        The `Path` to the installed and verified library directory.
    """
    target = Path(dest).expanduser() if dest is not None else default_mathlib_path()
    if target.exists() and not (target / 'CURRENT').is_file():
        raise FileExistsError(f'{target} exists without a library; remove it first')
    base = _base_url()

    listing = _parse_sums(_read_text_url(f'{base}/{FILES_SUMS_NAME}'))
    if (target / 'CURRENT').is_file():
        _verify_library(target, listing)
        return target

    archive_sums = _parse_sums(_read_text_url(f'{base}/{ARCHIVE_SUMS_NAME}'))
    expected_archive = archive_sums.get(ARCHIVE_NAME)
    if not expected_archive:
        raise ValueError(f'{ARCHIVE_SUMS_NAME} does not list {ARCHIVE_NAME}')

    tmp_parent = target.parent if target.parent.is_dir() else None
    with tempfile.TemporaryDirectory(prefix='judgment_mathlib-', dir=tmp_parent) as tmp_str:
        tmp = Path(tmp_str)
        archive = tmp / ARCHIVE_NAME
        got_digest = _download_file(f'{base}/{ARCHIVE_NAME}', archive)
        if got_digest != expected_archive:
            raise ValueError(f'{ARCHIVE_NAME} digest mismatch: got {got_digest}, expected {expected_archive}')

        extract_dir = tmp / 'extract'
        extract_dir.mkdir()
        _extract_tar_zst(archive, extract_dir)
        archive.unlink()

        library = extract_dir / ARCHIVE_PREFIX.rstrip('/')
        if not library.is_dir():
            raise ValueError(f'{ARCHIVE_NAME} did not contain {ARCHIVE_PREFIX}')
        _verify_library(library, listing)

        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            raise FileExistsError(f'{target} exists without a library; remove it first')
        try:
            os.replace(library, target)
        except OSError:
            shutil.move(str(library), str(target))
    return target


def main(argv: list[str] | None = None) -> int:
    """CLI entry point (`judgment-fetch-mathlib` / `python -m judgment._mathlib`)."""
    parser = argparse.ArgumentParser(
        prog='judgment-fetch-mathlib',
        description='Download and verify the pinned judgment_mathlib proof library.',
    )
    parser.add_argument('--dest', default=None,
                        help='Destination directory (default: $JUDGMENT_MATHLIB or ~/.local/share/judgment_mathlib)')
    parser.add_argument('--print-path', action='store_true',
                        help='Print only the resolved library directory path to stdout')
    args = parser.parse_args(argv)
    try:
        installed = fetch_mathlib(args.dest)
    except Exception as exc:
        print(f'judgment-fetch-mathlib: {exc}', file=sys.stderr)
        return 1
    if args.print_path:
        print(str(installed))
    else:
        print(f'{installed}: judgment_mathlib {MATHLIB_VERSION[:12]} is installed and verified')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
