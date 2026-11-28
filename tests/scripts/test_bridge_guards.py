"""The checked bridge targets' guards agree with the independent reference samples (X8.3)."""
from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts' / 'scalar'))
import check_bridge_guards  # noqa: E402


class BridgeGuards(unittest.TestCase):
    def test_guards_agree_with_samples(self):
        records = json.loads(check_bridge_guards.SAMPLES.read_text())['samples']
        targets = check_bridge_guards.TARGETS.read_text()
        self.assertEqual(check_bridge_guards.check(targets, records), len(records))
        self.assertTrue(any(not r['guard'] for r in records), 'some samples lie outside a guard')

    def test_a_wrong_guard_is_caught(self):
        # Dropping one target's guard makes its out-of-guard samples disagree.
        records = json.loads(check_bridge_guards.SAMPLES.read_text())['samples']
        rows = check_bridge_guards.TARGETS.read_text().splitlines()
        guarded = next(r['bridge'] for r in records if not r['guard'])
        weakened = []
        for row in rows:
            name, statement = row.split('\t')
            if name == guarded:
                # Its guard's implication becomes a conjunction: the statement has no guard left.
                statement = statement.replace('→', '∧', 1)
            weakened.append(name + '\t' + statement)
        with self.assertRaises(AssertionError):
            check_bridge_guards.check('\n'.join(weakened), records)


if __name__ == '__main__':
    unittest.main()
