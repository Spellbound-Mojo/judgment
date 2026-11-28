"""The termbank reference (tests/reference/termbank_reference.py) regenerates its committed vector file."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]


class TermbankReferenceTests(unittest.TestCase):
    def test_vector_file_is_current(self):
        result = subprocess.run([sys.executable, str(ROOT / 'tests' / 'reference' / 'termbank_reference.py'),
                                 '--check'], cwd=ROOT, capture_output=True, text=True, timeout=600)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
