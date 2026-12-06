"""X4 tables remain generated from the reference, with malformed input rejected."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts/scalar'))
from generate_elementary_tables import rows, source


class ElementaryTablesTests(unittest.TestCase):
    def test_reference_agrees(self):
        assert (ROOT / 'src/scalar/_elementary_tables.mojo').read_text() == source()
        reference = (ROOT / 'tests/scalar_tests/reference/elementary_reference.txt').read_text()
        assert len(rows(reference)) == 24
        for broken in [reference.replace('sin                         IND', 'missing                     IND', 1),
                       reference.replace('sin                         IND', 'sin                     UNKNOWN', 1)]:
            try:
                rows(broken)
            except ValueError:
                pass
            else:
                raise AssertionError('malformed or missing reference row accepted')
        print('24 elementary infinity rows checked; malformed inputs refused')


if __name__ == '__main__':
    unittest.main()
