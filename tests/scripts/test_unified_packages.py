"""The public bundle and optional persistence component retain their boundaries."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from packages import ROOT, build_packages, dependency_closure, exports
from suite import enabled, entrypoint, LIBRARY_PROGRAMS, STORE_TESTS


class UnifiedPackages(unittest.TestCase):
    def test_default_bundle_is_complete_without_store(self):
        self.assertEqual(build_packages(), ['termbank', 'judgment_core', 'judgment_shell', 'scalar', 'judgment'])
        self.assertEqual(build_packages(with_store=True), [*build_packages(), 'judgment_store'])
        self.assertNotIn('judgment_store', dependency_closure(['judgment']))
        self.assertEqual(build_packages(with_nat=True), ['termbank', 'judgment_core', 'judgment_shell', 'judgment_nat', 'scalar', 'judgment'])
        self.assertNotIn('judgment_nat', dependency_closure(['judgment', 'scalar', 'judgment_store']))
        self.assertFalse(enabled('tests/nat/test_peano.mojo'))
        self.assertTrue(enabled('tests/nat/test_peano.mojo', with_nat=True))
        self.assertEqual(build_packages(with_search=True), ['termbank', 'judgment_core', 'judgment_shell', 'judgment_search', 'scalar', 'judgment'])
        self.assertNotIn('judgment_search', dependency_closure(['judgment', 'scalar', 'judgment_store', 'judgment_nat']))
        self.assertFalse(enabled('tests/search/test_first.mojo'))
        self.assertTrue(enabled('tests/search/test_first.mojo', with_search=True))

    def test_facade_uses_the_owning_declarations(self):
        public = exports('judgment')
        self.assertEqual(public['Session'], exports('judgment_shell')['Session'])
        self.assertEqual(public['build_scalar'], exports('scalar')['build_scalar'])
        self.assertNotIn('Kernel', public)
        self.assertNotIn('Store', public)

    def test_original_test_entry_points_are_preserved(self):
        for component in ('library', 'scalar_tests', 'store'):
            self.assertEqual(entrypoint(ROOT / 'tests' / component / 'test_example.mojo'), 'main')
        self.assertEqual(entrypoint(ROOT / 'tests/judgment_core/test_example.mojo'), 'run')

    def test_scalar_store_consumers_are_classified_as_optional_integration(self):
        for path in (ROOT / 'tests/scalar_tests').rglob('test_*.mojo'):
            if 'from judgment_store' in path.read_text() or 'import judgment_store' in path.read_text():
                label = path.relative_to(ROOT).as_posix()
                self.assertIn(label, STORE_TESTS)
                self.assertFalse(enabled(label))
                self.assertTrue(enabled(label, with_store=True))
        self.assertTrue(enabled('tests/scalar_tests/scalar/test_x1.mojo'))

    def test_library_programs_run_in_scalar_integration(self):
        # Long-running library programs run separately in test-scalar-integration.
        # Generating Scalar's reference page needs no Store or external judgment_mathlib.
        sys.path.insert(0, str(ROOT / 'scripts' / 'scalar'))
        from test_integration import GATES
        gates = {source for _, source in GATES}
        for label in LIBRARY_PROGRAMS:
            self.assertIn(label, gates)
            self.assertTrue((ROOT / label).exists(), label)
        reference = 'tests/scalar_tests/scalar/test_library_reference.mojo'
        self.assertIn(reference, LIBRARY_PROGRAMS)
        self.assertNotIn(reference, STORE_TESTS)
        self.assertTrue(enabled(reference))
        for label in LIBRARY_PROGRAMS - {reference}:
            self.assertIn(label, STORE_TESTS)


if __name__ == '__main__':
    unittest.main()
