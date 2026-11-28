"""Lexical inventory shared by dependency, boundary, and documentation consumers."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from mojo_source import scan, import_source
from mojo_api import parse


class SourceTests(unittest.TestCase):
    def test_imports_ignore_strings_and_preserve_aliases_locations(self):
        source = scan('"""import hidden\nfrom hidden import x"""\nfrom support . helper import (\n x as y, # comment\n z,\n); import std . time as t\n')
        self.assertEqual([(i.module, i.names, i.alias, i.line) for i in source.imports], [
            ('support.helper', (('x', 'y'), ('z', '')), '', 3), ('std.time', (), 't', 6)])
        self.assertEqual(source.bindings, {'y', 'z', 't'})
        self.assertEqual(len(scan(source.text).tokens), len(source.tokens))

    def test_scope_bindings_exclude_function_and_struct_bodies(self):
        source = scan('comptime if True:\n    from .a import A as x\nstruct S:\n    var hidden: Int\n    def f(self):\n        import inner\ndef g():\n    var also_hidden = 1\n')
        self.assertEqual(source.bindings, {'x', 'S', 'g'})
        self.assertEqual([s.kind for s in source.scopes], ['module', 'block', 'struct', 'def', 'def'])

    def test_inline_function_and_conditional_scopes_match_multiline(self):
        for body in ('def helper(): import q; import r\n', 'def helper():\n    import q; import r\n'):
            source = scan(body + 'comptime if False: comptime child = 1\n')
            self.assertEqual(source.bindings, {'helper', 'child'})
            self.assertEqual(source.unconditional_bindings, {'helper'})
            self.assertEqual([source.scopes[i.scope].kind for i in source.imports], ['def', 'def'])

    def test_typed_constant_colon_does_not_start_an_inline_scope(self):
        source = scan('struct S:\n    comptime VALUE: Int = 1\n    """A typed constant."""\n')
        self.assertEqual([s.kind for s in source.scopes], ['module', 'struct'])
        self.assertEqual(source.statements[1].words, ('comptime', 'VALUE', ':', 'Int', '=', '1'))

    def test_documentation_uses_logical_declarations_and_actual_lines(self):
        text = '# leading comment\n"""Module docs."""\n@value\nstruct S:\n    """A structure."""\n    var x: Int\n    """A field."""\n    def f(\n        self, text: String = "]):", # misleading brackets\n    ) -> Int:\n        """A method."""\n        return 1\ndef g():\n    """A function."""\n    var private_local = 0\n'
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'source.mojo'
            path.write_text(text)
            doc, items = parse(path)
        self.assertEqual(doc, 'Module docs.')
        self.assertEqual([(i.name, i.line) for i in items], [('S', 4), ('g', 13)])
        self.assertEqual([(i.name, i.line, i.doc) for i in items[0].members], [('x', 6, 'A field.'), ('f', 8, 'A method.')])
        self.assertNotIn('misleading brackets', items[0].members[1].signature)
        self.assertTrue(items[0].signature.startswith('@value\n'))

    def test_trait_associated_types_and_static_methods_are_documented(self):
        text = ('trait Reader:\n    """A scoped reader."""\n'
                '    comptime Output: Movable\n    """An owned result."""\n'
                '    @staticmethod\n    def read(data: Span[UInt8, _]) -> Self.Output:\n'
                '        """Read bytes."""\n        ...\n'
                '    def _private(): ...\n')
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'source.mojo'
            path.write_text(text)
            _, items = parse(path)
        self.assertEqual([(i.kind, i.name, i.doc) for i in items],
                         [('trait', 'Reader', 'A scoped reader.')])
        self.assertEqual([(m.kind, m.name, m.doc) for m in items[0].members],
                         [('comptime', 'Output', 'An owned result.'), ('def', 'read', 'Read bytes.')])
        self.assertEqual(items[0].signature, 'trait Reader')
        self.assertTrue(items[0].members[1].signature.startswith('@staticmethod\ndef read('))

    def test_semicolons_and_explicit_continuations_share_inventory(self):
        self.assertEqual(import_source('from \\\n pkg import x; import a . b as c\n'), 'from pkg import x\nimport a.b as c\n')


if __name__ == '__main__':
    unittest.main()
