"""The Store's independent Python references verify their checked-in fixtures (docs/content/store/format/index.md)."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
REFERENCE = ROOT / 'tests' / 'store' / 'reference'
CHECKS = (
    ('identity_vectors.py', '--check'),
    ('container_vectors.py', '--output', 'tests/store/corpus', '--check'),
    ('deflate_vectors.py', '--check'),
    ('store_deflate.py',),
    ('st9_dag.py', '--check'),
)


class StoreReferenceTests(unittest.TestCase):
    def run_reference(self, *args):
        return subprocess.run([sys.executable, '-I', str(REFERENCE / args[0]), *args[1:]], cwd=ROOT,
                              capture_output=True, text=True, timeout=600)

    def test_every_reference_verifies_its_fixtures(self):
        for check in CHECKS:
            with self.subTest(reference=check[0]):
                result = self.run_reference(*check)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_sha256_vectors(self):
        result = self.run_reference('sha256_vectors.py')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, (REFERENCE / 'sha256_vectors.txt').read_text())


if __name__ == '__main__':
    unittest.main()
