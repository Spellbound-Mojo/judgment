"""X8's symbolic expected values stay synchronized with the independent corpus."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts/scalar'))
from generate_model_reference import source


class ModelReferenceTests(unittest.TestCase):
    def test_reference_agrees(self):
        assert (ROOT / 'tests/scalar_tests/support/model_reference.mojo').read_text() == source()
        print('Model arithmetic, power, exponential and 24 infinity rows agree with the independent references')


if __name__ == '__main__':
    unittest.main()
