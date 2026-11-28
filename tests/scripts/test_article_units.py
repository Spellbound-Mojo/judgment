"""The article unit measurement (scripts/store/article_units.py) on a small hand-written article."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts' / 'store'))
from article_units import DEAD, EXPORT, SHARED, SPLIT, Units, calibration, scan, shape, simulate

# Eight steps s0..s7 (the scanner treats any name as a term):
#   s0, s1 = refl; s2 = trans(s0, s1), exported; s3 = sym(s2); s4 = trans(s2, s3), exported;
#   s5 = refl, used by s6 = sym(s5) and s7 = sym(s5), each exported.
ARTICLE = '''6
version
"t"
refl
"t"
refl
trans
0
def
sym
1
def
pop
0
ref
1
ref
trans
nil
"t"
thm
0
ref
nil
"t"
thm
"t"
refl
2
def
sym
nil
"t"
thm
2
ref
sym
nil
"t"
thm
'''


class _Calibration:
    conclusions, stack_machine, interning, decoding, publication = 8.0, 4.0, 1.0, 0.5, 0.5
    reference_steps = reference_commands = None


class ArticleUnits(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        path = Path(folder.name) / 'small.art'
        path.write_text(ARTICLE)
        self.graph = scan(path)

    def test_steps_and_operands(self):
        g = self.graph
        self.assertEqual(len(g.in0), 8)
        self.assertEqual([(g.in0[s], g.in1[s]) for s in range(8)],
                         [(-1, -1), (-1, -1), (0, 1), (2, -1), (2, 3), (-1, -1), (5, -1), (5, -1)])

    def test_units_roots_and_edges(self):
        units = Units(self.graph)
        # Roots in article order: s2 (export), s4 (export), s5 (shared by two exports), s6 and s7 (exports).
        self.assertEqual(list(units.roots), [2, 4, 5, 6, 7])
        self.assertEqual(list(units.kinds), [EXPORT, EXPORT, SHARED, EXPORT, EXPORT])
        self.assertEqual(list(units.steps), [3, 2, 1, 1, 1])
        # s4's unit uses the exported s2 (a soft edge); s6's and s7's units need the shared s5 (hard edges).
        self.assertEqual(units.soft, [[], [0], [], [], []])
        self.assertEqual(units.hard, [[], [], [], [2], [2]])

    def test_shape(self):
        report = shape(self.graph, Units(self.graph))
        self.assertEqual(report['steps'], 8)
        self.assertEqual(report['units_by_root'], {'export': 4, 'shared': 1})
        self.assertEqual(report['step_critical_path'], 4)       # s0 -> s2 -> s3 -> s4
        self.assertEqual(report['critical_path_steps_hard'], 3)  # s2's unit alone
        self.assertEqual(report['critical_path_steps_all'], 5)   # s2's unit, then s4's
        self.assertEqual((report['hard_edges'], report['soft_edges']), (2, 1))

    def test_split_roots_every_step_at_one(self):
        units = Units(self.graph, split=1)
        self.assertEqual(units.count, 8)
        self.assertNotIn(DEAD, list(units.kinds))
        self.assertIn(SPLIT, list(units.kinds))

    def test_more_workers_are_never_slower(self):
        units = Units(self.graph)
        cal = calibration(self.graph, _Calibration())
        one, _ = simulate(self.graph, units, 1, cal)
        four, _ = simulate(self.graph, units, 4, cal)
        self.assertGreater(one, 0)
        self.assertLessEqual(four, one)


if __name__ == '__main__':
    unittest.main()
