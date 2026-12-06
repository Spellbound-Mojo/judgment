"""Fetch bounded, hash-pinned OpenTheory bool packages and retain their licenses."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import tarfile
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / 'tests/store/opentheory/packages.json'
CACHE = ROOT / '.cache/opentheory'
MAX_ARCHIVE = 4 * 1024 * 1024
MAX_MEMBER = 16 * 1024 * 1024
MAX_TOTAL = 32 * 1024 * 1024


def download(url, attempts=6):
    """Read one bounded archive, retrying transient network failures with exponential backoff."""
    for attempt in range(attempts):
        try:
            with urllib.request.urlopen(url, timeout=30) as response:
                return response.read(MAX_ARCHIVE + 1)
        except (urllib.error.URLError, ConnectionError, TimeoutError) as error:
            if attempt + 1 == attempts:
                raise
            print(f'{url}: {error}; retrying', file=sys.stderr, flush=True)
            time.sleep(2 ** attempt)


def archive_files(package, data):
    """Authenticate and safely decode one bounded pinned archive."""
    name = package['name']
    if len(data) > MAX_ARCHIVE or hashlib.sha256(data).hexdigest() != package['sha256']:
        raise ValueError(f'{name}: archive size or SHA-256 mismatch')
    files = {}
    total = 0
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as tar:
        for i, member in enumerate(tar):
            if i >= 256:
                raise ValueError(f'{name}: too many archive entries')
            path = PurePosixPath(member.name)
            if path.is_absolute() or '..' in path.parts or member.issym() or member.islnk():
                raise ValueError(f'{name}: unsafe archive member')
            if not member.isfile():
                continue
            total += member.size
            if member.size > MAX_MEMBER or total > MAX_TOTAL:
                raise ValueError(f'{name}: expanded archive exceeds limits')
            if path.name in files:
                raise ValueError(f'{name}: duplicate archive basename')
            stream = tar.extractfile(member)
            body = stream.read(MAX_MEMBER + 1)
            if len(body) != member.size:
                raise ValueError(f'{name}: truncated member')
            files[path.name] = body
    return files


def fetch():
    manifest = json.loads(MANIFEST.read_text())
    CACHE.mkdir(parents=True, exist_ok=True)
    for package in manifest['packages']:
        name = package['name']
        archive = CACHE / f'{name}.tgz'
        if archive.exists():
            with archive.open('rb') as cached:
                data = cached.read(MAX_ARCHIVE + 1)
        else:
            data = download(f"{manifest['server']}/{name}/{name}.tgz")
        files = archive_files(package, data)
        archive.write_bytes(data)
        folder = CACHE / name
        folder.mkdir(exist_ok=True)
        for filename, body in files.items():
            (folder / filename).write_bytes(body)
        print(f'{name}: verified {len(files)} files')


if __name__ == '__main__':
    fetch()
