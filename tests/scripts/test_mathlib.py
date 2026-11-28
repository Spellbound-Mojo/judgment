"""Tests for `judgment.fetch_mathlib` (Python and Mojo client parity, verification, atomic install)."""

import hashlib
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'bindings' / 'python' / 'judgment'))
import _mathlib as mathlib  # noqa: E402


def _make_mirror(mirror_dir: Path, *, corrupt_archive_sum: bool = False) -> tuple[Path, dict[str, bytes]]:
    """Build a synthetic `library.tar.zst`, `SHA256SUMS`, and `library-files.sha256`."""
    files = {
        'CURRENT': (mathlib.MATHLIB_VERSION + '\n').encode('utf-8'),
        'manifests/' + mathlib.MATHLIB_VERSION: b'synthetic-manifest-bytes\n',
        'partitions/0000': b'synthetic-partition-bytes\n',
    }
    buf = io.BytesIO()
    try:
        import compression.zstd  # noqa: F401
        with tarfile.open(fileobj=buf, mode='w:zst') as tf:
            for rel, data in files.items():
                info = tarfile.TarInfo(mathlib.ARCHIVE_PREFIX + rel)
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
        archive_bytes = buf.getvalue()
    except ImportError:
        stage = mirror_dir / '_stage'
        for rel, data in files.items():
            p = stage / mathlib.ARCHIVE_PREFIX / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        archive_path = mirror_dir / mathlib.ARCHIVE_NAME
        subprocess.run(['tar', '--zstd', '-cf', str(archive_path), '-C', str(stage),
                        mathlib.ARCHIVE_PREFIX.rstrip('/')], check=True)
        archive_bytes = archive_path.read_bytes()
        shutil.rmtree(stage)

    archive_path = mirror_dir / mathlib.ARCHIVE_NAME
    archive_path.write_bytes(archive_bytes)

    file_lines = [f'{hashlib.sha256(data).hexdigest()}  {mathlib.ARCHIVE_PREFIX}{rel}\n'
                  for rel, data in sorted(files.items())]
    (mirror_dir / mathlib.FILES_SUMS_NAME).write_text(''.join(file_lines))

    archive_digest = hashlib.sha256(archive_bytes).hexdigest()
    if corrupt_archive_sum:
        archive_digest = '0' * 64
    (mirror_dir / mathlib.ARCHIVE_SUMS_NAME).write_text(f'{archive_digest}  {mathlib.ARCHIVE_NAME}\n')
    return archive_path, files


class MathlibTests(unittest.TestCase):
    def test_default_path_prefers_env_then_xdg(self):
        with patch.dict(os.environ, {'JUDGMENT_MATHLIB': '/custom/mathlib', 'XDG_DATA_HOME': '/xdg'}, clear=False):
            self.assertEqual(mathlib.default_mathlib_path(), Path('/custom/mathlib'))
        with patch.dict(os.environ, {'JUDGMENT_MATHLIB': '', 'XDG_DATA_HOME': '/xdg'}, clear=False):
            self.assertEqual(mathlib.default_mathlib_path(), Path('/xdg/judgment_mathlib'))

    def test_fetch_installs_verifies_and_skips_redownload(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            mirror = root / 'mirror'
            mirror.mkdir()
            archive, files = _make_mirror(mirror)
            dest = root / 'installed' / 'mathlib'
            with patch.dict(os.environ, {'JUDGMENT_MATHLIB_URL': mirror.as_uri()}):
                installed = mathlib.fetch_mathlib(dest)
                self.assertEqual(installed, dest)
                for rel, data in files.items():
                    self.assertEqual((dest / rel).read_bytes(), data)
                # Remove the archive from the mirror to prove a second call verifies without redownloading.
                archive.unlink()
                self.assertEqual(mathlib.fetch_mathlib(dest), dest)

    def test_fetch_refuses_corrupt_archive_atomically(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            mirror = root / 'mirror'
            mirror.mkdir()
            _make_mirror(mirror, corrupt_archive_sum=True)
            dest = root / 'dest'
            with patch.dict(os.environ, {'JUDGMENT_MATHLIB_URL': mirror.as_uri()}):
                with self.assertRaisesRegex(ValueError, 'digest mismatch'):
                    mathlib.fetch_mathlib(dest)
            self.assertFalse(dest.exists())

    def test_fetch_refuses_tampered_existing_file_and_non_library_dir(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            mirror = root / 'mirror'
            mirror.mkdir()
            _make_mirror(mirror)
            dest = root / 'dest'
            with patch.dict(os.environ, {'JUDGMENT_MATHLIB_URL': mirror.as_uri()}):
                mathlib.fetch_mathlib(dest)
                (dest / 'partitions' / '0000').write_bytes(b'corrupted')
                with self.assertRaisesRegex(ValueError, 'missing or changed'):
                    mathlib.fetch_mathlib(dest)
                non_lib = root / 'other'
                non_lib.mkdir()
                with self.assertRaises(FileExistsError):
                    mathlib.fetch_mathlib(non_lib)

    def test_cli_print_path_uses_default_and_explicit_dest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            mirror = root / 'mirror'
            mirror.mkdir()
            _make_mirror(mirror)
            default_dest = root / 'default_lib'
            env = {**os.environ, 'JUDGMENT_MATHLIB_URL': mirror.as_uri(), 'JUDGMENT_MATHLIB': str(default_dest)}
            result = subprocess.run([sys.executable, str(ROOT / 'bindings' / 'python' / 'judgment' / '_mathlib.py'),
                                     '--print-path'], env=env, capture_output=True, text=True, check=True)
            self.assertEqual(result.stdout.strip(), str(default_dest))
            self.assertTrue((default_dest / 'CURRENT').is_file())

    def test_mojo_fetch_mathlib_matches_python_api(self):
        if shutil.which('mojo') is None:
            self.skipTest('mojo not on PATH')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            mirror = root / 'mirror'
            mirror.mkdir()
            _make_mirror(mirror)
            default_dest = root / 'mojo_default'
            explicit_dest = root / 'mojo explicit dir'
            program = root / 'check_mathlib.mojo'
            program.write_text(
                'from judgment.mathlib import fetch_mathlib\n'
                'def main() raises:\n'
                '    var a = fetch_mathlib()\n'
                f'    var b = fetch_mathlib("{explicit_dest}")\n'
                '    print(a)\n'
                '    print(b)\n'
            )
            env = {**os.environ, 'JUDGMENT_MATHLIB_URL': mirror.as_uri(), 'JUDGMENT_MATHLIB': str(default_dest)}
            result = subprocess.run(['mojo', 'run', '-I', str(ROOT / 'bindings' / 'mojo_client'), str(program)],
                                    cwd=ROOT, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            lines = [line.strip() for line in result.stdout.splitlines() if line.strip()]
            self.assertEqual(lines[-2:], [str(default_dest), str(explicit_dest)])
            self.assertTrue((default_dest / 'CURRENT').is_file())
            self.assertTrue((explicit_dest / 'CURRENT').is_file())


if __name__ == '__main__':
    unittest.main()
