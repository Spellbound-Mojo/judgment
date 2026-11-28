"""Check the X1 reference reader against the committed generator output."""
from decimal import Decimal
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scalar_tests.support.reference import DIRECTIONS, parse_reference, read_reference, parse_value


REFERENCE = Path(__file__).parent / 'reference' / 'elementary_reference.txt'


class ReferenceReaderTests(unittest.TestCase):
    def test_all_sections_and_rows(self):
        data = read_reference(REFERENCE)
        self.assertEqual(len(data.cuts), 28)
        self.assertEqual(len(data.special), 33)
        self.assertEqual(len(data.identities), 10)
        self.assertEqual(len(data.rays), 27)
        self.assertEqual(len(data.powers), 9)
        for table in (data.rays, data.powers):
            for row in table.values():
                self.assertEqual(tuple(row), DIRECTIONS)

    def test_decimals_are_not_binary_floats_or_exact_claims(self):
        data = read_reference(REFERENCE)
        # Preserve every printed digit, including rounding residue; XG2.
        for row in data.cuts + data.special:
            if row.value.kind == 'finite':
                value = row.value.value
                self.assertIsInstance(value.real, Decimal)
                self.assertIsInstance(value.imag, Decimal)
        line = next(line for line in REFERENCE.read_text().splitlines() if line.startswith('sqrt(-2.0)'))
        printed = line.split(' = ')[1].split('   [')[0]
        sample = next(row for row in data.cuts if row.function == 'sqrt')
        self.assertEqual(sample.value.value.real, Decimal(printed.split(' + ')[0]))
        self.assertNotEqual(sample.value.value.real, 0)

    def test_raw_power_limit_and_unresolved_values_stay_distinct(self):
        data = read_reference(REFERENCE)
        # The generator explicitly reports raw limits, not the 1^infinity exception.
        self.assertTrue(all(value.kind == 'finite' for value in data.powers['1'].values()))
        self.assertTrue(any(row.value.kind == 'unresolved' for row in data.special))
        self.assertTrue(any(row.value.kind == 'directed' for row in data.special))
        kinds = {value.kind for row in data.rays.values() for value in row.values()}
        self.assertEqual(kinds, {'finite', 'directed', 'complex_infinity', 'indeterminate'})

    def test_rejects_malformed_or_incomplete_input(self):
        text = REFERENCE.read_text()
        cases = [
            '', text.replace('== values on branch cuts', '== unknown section', 1),
            text.replace('[agrees with the above side]', '[agrees with the sideways side]', 1),
            text.replace('== values at special points', '== values on branch cuts', 1),
            text.replace('function ', 'wrong ', 1),
            text + '\nunknown row\n',
            text.replace('D(1.0)', 'D(NaN)', 1),
        ]
        for malformed in cases:
            with self.subTest(text=malformed[:80]):
                with self.assertRaises(ValueError):
                    parse_reference(malformed)
        lines = text.splitlines()
        ray = next(i for i, line in enumerate(lines) if line.startswith('exp ') and 'D(' in line)
        for change in [lines[ray] + ' IND', lines[ray].rsplit('IND', 1)[0], lines[ray] + '\n' + lines[ray]]:
            mutated = lines.copy()
            mutated[ray] = change
            with self.assertRaises(ValueError):
                parse_reference('\n'.join(mutated))

    def test_value_parser_rejects_unrecognized_data(self):
        for value in ['NaN', 'D(0.0)', '1.0junk', 'IND junk', '1.0 + i', 'D(1.0', '']:
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    parse_value(value)


if __name__ == '__main__':
    unittest.main()
