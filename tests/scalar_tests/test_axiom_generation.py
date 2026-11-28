"""Ensure table artifacts come from the reference generator and cover every row."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/scalar_tests/reference"))
from axiom_tables import clauses, exp_log_clauses, general_power_clauses, mojo_dag_source


class GeneratedTables(unittest.TestCase):
    def test_artifacts_are_current(self):
        self.assertEqual((ROOT / "src/scalar/_generated_dag_tables.mojo").read_text(), mojo_dag_source())

    def test_class_coverage_and_closed_variables(self):
        entries = list(clauses())
        self.assertEqual(sum(name.startswith("plus_") for name, *_ in entries), 4 ** 2 - 1)
        self.assertEqual(sum(name.startswith("times_") for name, *_ in entries), 5 ** 2 - 2 ** 2)
        self.assertEqual(sum(name.startswith("inv_") for name, *_ in entries), 4)
        entries += list(exp_log_clauses()) + list(general_power_clauses())
        names = [name for name, *_ in entries]
        self.assertEqual(len(set(names)), len(names))

        def free(expr):
            if isinstance(expr, str):
                return {expr} if expr in ("x", "y", "n") else set()
            return set().union(*(free(part) for part in expr[1:]))

        for name, binders, guards, left, right in entries:
            with self.subTest(name=name):
                self.assertEqual(len(binders), len(set(binders)))
                self.assertEqual(free(left) | free(right) | set().union(*(free(g) for g in guards)), set(binders))


if __name__ == "__main__":
    unittest.main()
