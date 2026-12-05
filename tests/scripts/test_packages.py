"""The package graph and exported API are enforced without a Mojo installation."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from check_layering import api_findings, check, gate_failures
from packages import GRAPH, PACKAGES, exports, present


class PackageBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.scratch = tempfile.TemporaryDirectory()
        self.addCleanup(self.scratch.cleanup)
        self.root = Path(self.scratch.name)
        self.write('judgment_core/__init__.mojo', 'from .kernel import Kernel\n')
        self.write('judgment_shell/__init__.mojo', '')

    def write(self, path, text):
        path = self.root / 'src' / path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def test_api_gate_reads_public_signatures(self):
        # P5.2 item 5: a public symbol whose signature or public member names an old-kernel or storage type is found,
        # through the facade's re-export too; private members, unflagged types and the per-symbol exceptions are not.
        self.write('judgment_shell/__init__.mojo', 'from .api import Session, Clean, TheoremSource\n')
        self.write('judgment_shell/api.mojo', (
            'struct Session:\n'
            '    """S."""\n'
            '    var _kernel: Kernel\n'
            '    def acquire(mut kernel: Optional[Kernel], theory: TheoryId) -> Self:\n'
            '        """A."""\n'
            '        pass\n'
            '    def fact(self, name: String) -> Fact:\n'
            '        """F."""\n'
            '        pass\n'
            'struct Clean:\n'
            '    """C."""\n'
            '    var name: String\n'
            'trait TheoremSource:\n'
            '    """T."""\n'
            '    def declare(mut self, mut w: DagWriter) -> Int:\n'
            '        """D."""\n'
            '        ...\n'))
        self.write('judgment/__init__.mojo', 'from judgment_shell import Session, Clean\n')
        found = api_findings(self.root)
        self.assertEqual(found['judgment_shell'], [('Session', 'acquire', ['Kernel', 'TheoryId'])])
        self.assertEqual(found['judgment'], [('Session', 'acquire', ['Kernel', 'TheoryId'])])

    def test_port_access_admits_named_private_modules_only(self):
        # Until the switch a later package may import the private new-session modules PORT_ACCESS names for it, and
        # nothing else of the package below; another package gets no such access.
        self.write('scalar/__init__.mojo', '')
        self.write('judgment_shell/ws_session.mojo', '')
        self.write('judgment_shell/other.mojo', '')
        self.write('scalar/reader.mojo', 'from judgment_shell.ws_session import DagExpr\n')
        ports = {'scalar': frozenset({'judgment_shell.ws_session'})}
        self.assertEqual(check(self.root, ports), [])
        self.assertEqual(len(check(self.root, {})), 1)
        self.write('scalar/reader.mojo', 'from judgment_shell.other import helper\n')
        self.assertEqual(len(check(self.root, ports)), 1)

    def test_api_gate_follows_renamed_exports_through_modules_and_facade(self):
        self.write('judgment_shell/__init__.mojo', 'from .nested.bridge import Rebound as PublicHandle\n')
        self.write('judgment_shell/nested/bridge.mojo', 'from ..api import Exposure as Rebound\n')
        self.write('judgment_shell/api.mojo', (
            'struct Exposure:\n'
            '    """Handle."""\n'
            '    def raw(self) -> Kernel:\n'
            '        """Forbidden storage."""\n'
            '        pass\n'))
        self.write('judgment/__init__.mojo', 'from judgment_shell import PublicHandle as ClientHandle\n')
        found = api_findings(self.root)
        self.assertEqual(found['judgment_shell'], [('PublicHandle', 'raw', ['Kernel'])])
        self.assertEqual(found['judgment'], [('ClientHandle', 'raw', ['Kernel'])])
        self.assertEqual(exports('judgment', self.root), {'ClientHandle': 'src/judgment_shell/api.mojo'})

    def test_api_gate_accepts_a_resolved_clean_alias(self):
        self.write('judgment_shell/__init__.mojo', 'from .api import Original as Public\n')
        self.write('judgment_shell/api.mojo', 'struct Original:\n    """Value."""\n    var number: Int\n')
        self.assertEqual(gate_failures(api_findings(self.root), {}), [])

    def test_api_gate_reads_absolute_imports_within_the_owning_package(self):
        self.write('judgment_shell/__init__.mojo', 'from judgment_shell.api import Exposure as Public\n')
        self.write('judgment_shell/api.mojo', (
            'struct Exposure:\n    """Handle."""\n'
            '    def raw(self) -> Kernel:\n        """Storage."""\n        pass\n'))
        self.assertEqual(api_findings(self.root)['judgment_shell'], [('Public', 'raw', ['Kernel'])])

    def test_api_gate_rejects_missing_and_cyclic_exports(self):
        self.write('judgment_shell/api.mojo', 'struct Other:\n    """Other."""\n    pass\n')
        self.write('judgment_shell/left.mojo', 'from .right import Right as Left\n')
        self.write('judgment_shell/right.mojo', 'from .left import Left as Right\n')
        for statement in ('from .missing import Absent', 'from .api import Absent as Public',
                          'from .left import Left as Public'):
            with self.subTest(statement=statement):
                self.write('judgment_shell/__init__.mojo', statement + '\n')
                failures = gate_failures(api_findings(self.root), {})
                self.assertEqual(len(failures), 1)
                self.assertIn('unresolved public declaration', failures[0])

    def test_api_gate_refuses_conditional_aliases_with_different_targets(self):
        self.write('judgment_shell/clean.mojo', 'struct Clean:\n    """Clean."""\n    pass\n')
        self.write('judgment_shell/bad.mojo', (
            'struct Exposure:\n    """Handle."""\n'
            '    def raw(self) -> Kernel:\n        """Storage."""\n        pass\n'))
        conditional = ('comptime if FLAG:\n    from .clean import Clean as Public\n'
                       'else:\n    from .bad import Exposure as Public\n')
        for via_bridge in (False, True):
            with self.subTest(via_bridge=via_bridge):
                self.write('judgment_shell/bridge.mojo', conditional)
                self.write('judgment_shell/__init__.mojo',
                           'from .bridge import Public\n' if via_bridge else conditional)
                failures = gate_failures(api_findings(self.root), {})
                self.assertEqual(len(failures), 1)
                self.assertIn('ambiguous re-export', failures[0])

    def test_api_gate_checks_every_overload_of_a_renamed_function(self):
        self.write('judgment_shell/__init__.mojo', 'from .api import access as public_access\n')
        self.write('judgment_shell/api.mojo', (
            'def access(value: Int) -> Int:\n    """Safe."""\n    return value\n'
            'def access(value: Kernel) -> Kernel:\n    """Storage."""\n    return value\n'))
        self.assertEqual(api_findings(self.root)['judgment_shell'], [('public_access', '', ['Kernel'])])

    def test_api_gate_fails_while_port_access_remains(self):
        # The switch must empty PORT_ACCESS: the gate refuses any entry left, even with clean signatures.
        clean = {'judgment_shell': [], 'scalar': []}
        self.assertEqual(gate_failures(clean, {}), [])
        failures = gate_failures(clean, {'scalar': frozenset({'judgment_shell.ws_session'})})
        self.assertEqual(len(failures), 1)
        self.assertIn('PORT_ACCESS', failures[0])
        self.assertEqual(len(gate_failures({'scalar': [('S', '', ['Kernel'])]}, {})), 1)

    def test_public_exports_and_internal_relative_imports(self):
        self.write('judgment_shell/client.mojo', 'from judgment_core import (\n    Kernel as K,\n)\nfrom .helpers import helper\n')
        self.write('judgment_shell/nested/client.mojo', 'from ..helpers import helper\n')
        self.assertEqual(check(self.root), [])

    def test_private_module_imports(self):
        for statement in ('from judgment_core.typing import record_term', 'import judgment_core.kernel',
                          'import std.collections, judgment_core.typing as typing'):
            with self.subTest(statement=statement):
                self.write('judgment_shell/client.mojo', statement + '\n')
                self.assertEqual(len(check(self.root)), 1)

    def test_unexported_names_and_wildcards(self):
        for name in ('typing', 'KernelState', '*'):
            with self.subTest(name=name):
                self.write('judgment_shell/client.mojo', f'from judgment_core import {name}\n')
                self.assertEqual(len(check(self.root)), 1)

    def test_comments_do_not_hide_later_imports(self):
        self.write('judgment_shell/client.mojo', 'from judgment_core import (\n    Kernel, # public\n    typing,\n)\n')
        self.assertEqual(len(check(self.root)), 1)

    def test_every_statement_on_a_line_is_checked(self):
        for statement in ('from std.collections import List; import judgment_core.typing',
                          'from .helpers import helper; from judgment_core.typing import record_term'):
            with self.subTest(statement=statement):
                self.write('judgment_shell/client.mojo', statement + '\n')
                self.assertEqual(len(check(self.root)), 1)

    def test_docstrings_and_comments_are_not_imports(self):
        self.write('judgment_shell/client.mojo', '"""Example:\nfrom judgment_core.typing import record_term\n"""\n'
                   '# import judgment_core.kernel\nfrom judgment_core import Kernel\n')
        self.assertEqual(check(self.root), [])

    def test_continued_private_imports_are_checked(self):
        for statement in ('from \\\n    judgment_core.typing import record_term',
                          'import \\\n    judgment_core.typing',
                          'from judgment_core.typing \\\n    import record_term'):
            with self.subTest(statement=statement):
                self.write('judgment_shell/client.mojo', statement + '\n')
                self.assertEqual(len(check(self.root)), 1)

    def test_dotted_module_spacing_does_not_change_the_boundary(self):
        for statement in ('from judgment_core .typing import record_term',
                          'from judgment_core. typing import record_term', 'import judgment_core . typing'):
            with self.subTest(statement=statement):
                self.write('judgment_shell/client.mojo', statement + '\n')
                self.assertEqual(len(check(self.root)), 1)

    def test_entry_point_inventory_handles_statement_separators(self):
        self.write('judgment_core/__init__.mojo', 'from .kernel import Kernel; from .inspect import RuleTag\n')
        self.assertEqual(exports('judgment_core', self.root), {
            'Kernel': 'src/judgment_core/kernel.mojo', 'RuleTag': 'src/judgment_core/inspect.mojo',
        })

    def test_function_local_imports_are_not_package_exports(self):
        self.write('judgment_core/__init__.mojo', 'from .kernel import Kernel as Public\n'
                   'def helper(): from .state import KernelState\n')
        self.assertEqual(exports('judgment_core', self.root), {'Public': 'src/judgment_core/kernel.mojo'})

    def test_relative_import_cannot_leave_package(self):
        self.write('judgment_shell/client.mojo', 'from ..judgment_core.typing import record_term\n')
        self.assertEqual(len(check(self.root)), 1)

    def test_only_the_facade_and_the_literal_step_import_test_build_code(self):
        self.write('judgment_core/testing/br_format.mojo', 'from ..checker_base import Refusal\n')
        self.assertEqual(check(self.root), [])
        for path, statement in (('judgment_core/rules.mojo', 'from .testing.reference_checker import check_dag'),
                                ('judgment_core/checker_rules.mojo', 'from .testing.br_format import format_row')):
            with self.subTest(path=path):
                self.write(path, statement + '\n')
                self.assertEqual(len(check(self.root)), 1)
                self.write(path, '')

    def test_transitive_dependency_is_not_a_direct_import(self):
        self.write('scalar/__init__.mojo', 'from judgment_store import load_library\n')
        self.assertEqual(len(check(self.root)), 1)

    def test_fp_edge_does_not_widen_unrelated_permissions(self):
        for package in ('judgment',):  # termbank may import fp (scripts/packages.py)
            with self.subTest(package=package):
                self.write(f'{package}/__init__.mojo', 'from fp.effects.async_runtime import IORuntimeConfig\n')
                self.assertTrue(any(f'{package} may not import fp' in p for p in check(self.root)))
                self.write(f'{package}/__init__.mojo', '')

    def test_test_build_boundary_uses_resolved_modules(self):
        self.write('judgment_core/testing/fixture.mojo', '')
        for statement in ('from judgment_core.testing.fixture import f',
                          'import judgment_core.testing.fixture as f',
                          'from .testing import fixture as f',
                          'from judgment_core import testing',
                          'from judgment_core.testing import fixture'):
            with self.subTest(statement=statement):
                self.write('judgment_core/rules.mojo', statement + '\n')
                self.assertTrue(any('test-build code' in p for p in check(self.root)))
        self.write('judgment_core/rules.mojo', '')

    def test_allowed_test_build_import_can_use_absolute_or_package_form(self):
        self.write('judgment_core/testing/br_format.mojo', '')
        for statement in ('from judgment_core.testing.br_format import f',
                          'from .testing import br_format as v'):
            with self.subTest(statement=statement):
                self.write('judgment_core/checker_rules.mojo', statement + '\n')
                self.assertEqual(len(check(self.root)), 1)

    def test_internal_cycles_include_absolute_and_package_imports(self):
        self.write('judgment_core/a.mojo', 'from . import b\n')
        self.write('judgment_core/b.mojo', 'from judgment_core.a import f\n')
        problems = check(self.root)
        self.assertEqual(len(problems), 1)
        self.assertIn('cycle: judgment_core.a -> judgment_core.b -> judgment_core.a', problems[0])
        self.write('judgment_core/b.mojo', '')
        self.assertEqual(check(self.root), [])


    def test_importing_own_entry_point_can_form_a_cycle(self):
        self.write('judgment_core/kernel.mojo', 'from judgment_core import Kernel\n')
        self.assertTrue(any('cycle:' in p for p in check(self.root)))

    def test_reexport_wins_over_same_named_child_module(self):
        self.write('judgment_core/__init__.mojo', 'from .kernel import Kernel as leaf\n')
        self.write('judgment_core/leaf.mojo', '')
        self.write('judgment_core/kernel.mojo', 'from judgment_core import leaf\n')
        self.assertTrue(any('cycle:' in p for p in check(self.root)))
        self.write('judgment_core/__init__.mojo', 'from .kernel import Kernel\n')
        self.assertEqual(check(self.root), [])
        self.write('judgment_core/__init__.mojo', 'def helper():\n    from .kernel import Kernel as leaf\n')
        self.assertEqual(check(self.root), [])
        self.write('judgment_core/__init__.mojo', 'from .kernel import Kernel as Other; comptime leaf = Other\n')
        self.assertTrue(any('cycle:' in p for p in check(self.root)))

    def test_semicolon_import_does_not_hide_private_members(self):
        self.write('judgment/__init__.mojo', '')
        for statement in ('import std; var s = k._state',
                          'from .helpers import h; var s = k._state',
                          'if True: import std; var s = k._state'):
            with self.subTest(statement=statement):
                self.write('judgment/client.mojo', statement + '\n')
                self.assertEqual(len(check(self.root)), 1)

    def test_self_exemption_requires_an_unshadowed_instance_receiver(self):
        self.write('judgment/__init__.mojo', '')
        for source in ('def f(self: Kernel):\n    self._state.clear()\n',
                       'def f(k: Kernel):\n    var self = k\n    self._state.clear()\n',
                       'struct S:\n    @staticmethod\n    def f(self: Kernel):\n        self._state.clear()\n',
                       'struct S:\n    def f(self, k: Kernel):\n        if True:\n            var self = k\n            self._state.clear()\n',
                       'struct S:\n    def f(self, ks):\n        for self in ks:\n            self._state.clear()\n',
                       'struct S:\n    def f(self):\n        if True:\n            comptime self = Other\n            self._state.clear()\n',
                       'struct S:\n    def f(self):\n        if True:\n            from .other import Other as self\n            self._state.clear()\n',
                       'def f(k: Kernel):\n    k^._state.clear()\n'):
            with self.subTest(source=source):
                self.write('judgment/client.mojo', source)
                self.assertTrue(any('private member' in p for p in check(self.root)))

    def test_module_import_can_shadow_a_captured_self(self):
        self.write('judgment/__init__.mojo', '')
        for imported in ('self', 'self.kernel'):
            self.write('judgment/client.mojo', 'struct S:\n    def f(self):\n'
                       '        def inner():\n            import ' + imported + '\n            return self._state\n')
            self.assertTrue(any('private member _state' in p for p in check(self.root)))

    def test_self_of_instance_and_capturing_function_are_allowed(self):
        self.write('judgment/__init__.mojo', '')
        self.write('judgment/client.mojo', 'struct S:\n    def f(self):\n'
                   '        def inner():\n            return self._x\n'
                   '        def unrelated(var self: Int):\n            return self\n'
                   '        if True:\n            return self._x\n')
        self.assertEqual(check(self.root), [])

    def test_destructor_receiver_can_read_its_private_fields(self):
        self.write('judgment/__init__.mojo', '')
        self.write('judgment/client.mojo', 'struct S:\n    def __deinit__(deinit self):\n        self._x.clear()\n')
        self.assertEqual(check(self.root), [])

    def test_new_packages_enter_shared_inventory(self):
        self.assertEqual(present(self.root), ['judgment_core', 'judgment_shell'])
        self.write('scalar/__init__.mojo', 'from .profile import Scalar\n')
        self.assertEqual(present(self.root), ['judgment_core', 'judgment_shell', 'scalar'])
        self.assertEqual(exports('scalar', self.root), {'Scalar': 'src/scalar/profile.mojo'})

    def test_private_members_outside_their_owners(self):
        self.write('judgment/__init__.mojo', '')
        for statement, count in (('    var s = k._state', 1), ('    k._state._judgments.append(j)', 2),
                                 ('    var b = f()._bank', 1), ('    var x = xs[0]._index', 1), ('    var y = a.b._c', 1)):
            with self.subTest(statement=statement):
                self.write('judgment/client.mojo', 'def f(k: Kernel):\n' + statement + '\n')
                self.assertEqual(len(check(self.root)), count)

    def test_own_members_dunders_imports_and_text_are_allowed(self):
        self.write('judgment/__init__.mojo', '')
        self.write('judgment/client.mojo', 'from ._helpers import h\nimport std._private\n'
                   'struct S:\n    var _x: Int\n    def f(self) -> Int:\n'
                   '        """Uses k._state in a docstring."""\n        return self._x + len(self.__class__)  # k._state\n'
                   '    def g(self, xs: List[Int]) -> Int:\n        return xs.__len__() + Float64(1.5)._unused_dunder__\n')
        problems = check(self.root)
        self.assertEqual(len(problems), 1)
        self.assertIn('_unused_dunder__', problems[0])

    def test_owners_may_use_private_members(self):
        self.write('judgment_core/client.mojo', 'def f(k: KernelState):\n    var b = k._bank\n')
        self.assertEqual(check(self.root), [])

    def test_build_order_precedes_dependents(self):
        for package, dependencies in GRAPH.items():
            for dependency in dependencies & GRAPH.keys():
                self.assertLess(PACKAGES.index(dependency), PACKAGES.index(package))

    def test_lower_layers_cannot_import_or_reexport_the_facade(self):
        self.write('judgment/__init__.mojo', 'from judgment_shell import Proof\n')
        self.write('judgment_shell/__init__.mojo', 'from .authoring import Proof\n')
        for package in ('judgment_core', 'judgment_shell', 'scalar', 'judgment_store'):
            with self.subTest(package=package):
                self.write(f'{package}/__init__.mojo', 'from judgment import Proof\n')
                self.assertTrue(any(f'{package} may not import judgment' in p for p in check(self.root)))
                self.write(f'{package}/__init__.mojo', '')

    def test_implementation_packages_can_use_their_own_private_state(self):
        for package in ('judgment_shell', 'judgment_store'):
            self.write(f'{package}/__init__.mojo', '')
            self.write(f'{package}/client.mojo', 'struct State:\n    var _state: Int\n'
                       'def read(value: State) -> Int:\n    return value._state\n')
        self.assertEqual(check(self.root), [])


if __name__ == '__main__':
    unittest.main()
