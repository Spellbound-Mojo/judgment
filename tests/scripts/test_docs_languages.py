"""Language tabs preserve real source examples and public Python call contracts."""
from dataclasses import replace
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from docs_contract import CONTENT, _language, api_markdown, data, example_markdown, render_markdown
from docs_python_api import PythonAPI, argument_types, python_api
from mojo_api import find
from packages import ROOT


class PythonSignatureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.api = python_api()

    def declaration(self, owner):
        path, name = next(k for k, v in self.api.sources.items() if v == owner)
        return path, find(ROOT / path, name)

    def calls(self, owner, method):
        path, item = self.declaration(owner)
        return [self.api.call(path, owner, m) for m in item.members if m.name == method]

    def test_public_session_overloads_keep_keyword_only_arguments(self):
        self.assertEqual(self.calls('Session', 'symbol'), [
            ('def symbol(self, name, kind, *, overloaded=False)', []),
            ('def symbol(self, name)', [])])
        self.assertEqual(self.calls('Session', 'set_memory_limit'), [('def set_memory_limit(self, bytes)', [])])

    def test_nested_types_and_module_local_type_aliases(self):
        self.assertEqual(argument_types('def transport(self, locals: List[Tuple[Frame, Expr]], n: Int = 0)'),
                         ('List[Tuple[Frame,Expr]]', 'Int'))
        self.assertEqual(self.calls('Session', 'transport')[0][0],
                         'def transport(self, step, target, locals, hypotheses)')
        self.assertEqual(self.calls('ArithmeticLaws', '__init__')[0][0], 'def __init__(self, entries)')
        path, item = self.declaration('build_model')
        self.assertEqual(self.api.call(path, None, item)[0], 'def build_model(base, natives, roots, budget)')

    def test_empty_and_computed_defaults_are_public_values(self):
        self.assertEqual(self.calls('Proof', 'use'), [
            ('def use(self, theorem, type_args=[], terms=[], using=[])', [])] * 2)
        self.assertEqual(self.api.constructor('PolyValue'), 'def __init__(self, terms=[])')
        self.assertEqual(self.api.constructor('ScalarAtom'),
                         'def __init__(self, kind, operands, relation=ScalarRelation.EQ, function=None)')
        self.assertIn('scales=[Fraction(1), Fraction(4), Fraction(16)]', self.api.constructor('FilterConfig'))
        for call in self.calls('Proof', 'use'):
            self.assertNotIn('_EMPTY', call[0])

    def test_dispatch_maps_by_c_symbol_not_overload_order(self):
        api = PythonAPI()
        api.functions = dict(reversed(list(api.functions.items())))
        path, item = self.declaration('Arithmetic')
        numbers = [api.call(path, 'Arithmetic', m) for m in item.members if m.name == 'number']
        self.assertIn('outside the signed 64-bit', numbers[0][1][0])
        self.assertEqual(numbers[1], ('def number(self, text)', []))
        self.assertIn('`-2**63` through `2**63 - 1`', numbers[2][1][0])
        self.assertIn('arbitrary-precision', self.calls('Arithmetic', 'rational')[1][1][0])
        variadic = api.functions['Expr.__call__(Expr, Expr, Expr, Expr, Expr, *Expr)']
        self.assertEqual(api._signature(api.routes[variadic['c_name']], variadic),
                         'def __call__(self, a0, a1, a2, a3, a4, *rest)')

    def test_core_types_constants_fields_and_printing(self):
        self.assertEqual(self.api.constructor('Budget'), 'def __init__(self, remaining)')
        self.assertEqual(self.api.fields('Budget'), {'remaining'})
        self.assertEqual(self.api.fields('PolyTerm'), {'monomial', 'coefficient'})
        self.assertEqual(self.calls('ErrorKind', 'LIMIT'), [('ErrorKind.LIMIT', [])])
        self.assertEqual(self.calls('Budget', 'write_to')[0][0], 'str(value)')
        self.assertEqual(self.calls('Fact', 'write_to')[0][0], 'def __str__(self)')

    def test_store_and_internal_constructor_availability(self):
        self.assertIn('Store support', self.calls('Session', 'import_theorems')[0][1][0])
        self.assertIn('`Article` or `Library`', self.calls('Session', 'import_theorems')[0][1][1])
        self.assertEqual(self.calls('Library', 'create')[0][0], '@staticmethod\ndef create(path, profile)')
        self.assertEqual(self.calls('LibraryChange', 'add')[0][0], 'def add(self, export)')
        self.assertIn('verify=True', self.calls('Article', 'write')[0][0])
        self.assertEqual(self.calls('Article', '__init__'), [None])
        self.assertIn(None, self.calls('Session', '__init__'))
        # A Mojo copy constructor must never be described as Identity(bytes).
        self.assertEqual(self.calls('Identity', '__init__')[0][0], '')
        self.assertIn('does not mirror', self.calls('Identity', '__init__')[0][1][0])
        self.assertEqual(self.api.constructor('Identity'), 'def __init__(self, bytes)')
        self.assertEqual(self.calls('Identity', 'from_hex')[0][0], '@staticmethod\ndef from_hex(text)')

    def test_unknown_known_bound_overload_fails_instead_of_claiming_unavailable(self):
        path, item = self.declaration('Session')
        symbol = next(m for m in item.members if m.name == 'symbol')
        bad = replace(symbol, signature=symbol.signature.replace('name: String', 'name: UnknownType'))
        with self.assertRaisesRegex(AssertionError, 'Cannot match documented overload'):
            self.api.call(path, 'Session', bad)

    def test_missing_python_route_fails_the_inventory(self):
        with patch.object(PythonAPI, '_implementation'):
            with self.assertRaisesRegex(AssertionError, 'missing from the generated client'):
                PythonAPI()

    def test_low_level_types_do_not_acquire_unrelated_python_bindings(self):
        item = find(ROOT / 'src/judgment_core/checker_base.mojo', 'Fact')
        self.assertIsNone(self.api.name('src/judgment_core/checker_base.mojo', item))
        path, authoring = self.declaration('Fact')
        self.assertEqual(path, 'src/judgment_shell/_ws_handles.mojo')
        self.assertEqual(self.api.name(path, authoring), 'Fact')


class LanguageRenderingTests(unittest.TestCase):
    def test_each_example_port_keeps_source_output_download_and_command(self):
        examples = data('examples.json')['examples']
        python = [key for key in examples if key.endswith('.py')]
        self.assertGreater(len(python), 0)
        for key in python:
            mojo = key.replace('docs/examples/python/', 'docs/examples/').removesuffix('.py') + '.mojo'
            text = example_markdown(mojo, 'guides/start.md')
            with self.subTest(key=key):
                self.assertEqual(text.count('class="language-tabs"'), 1)
                for path in (mojo, key):
                    self.assertIn((ROOT / path).read_text().rstrip(), text)
                    self.assertIn('../downloads/' + path, text)
                    self.assertIn(examples[path]['stdout'].rstrip(), text)
                self.assertIn(_language(mojo)[1], text)
                self.assertIn(f'pixi run python {key}', text)
                self.assertIn('data-default-language="python"', example_markdown(key, 'start.md'))
        self.assertEqual(_language('docs/examples/library/quick_start_goal.mojo')[1],
                         'pixi run core-run docs/examples/library/quick_start_goal.mojo')
        self.assertEqual(_language('docs/examples/library/memory_and_spill.mojo')[1],
                         'pixi run core-run docs/examples/library/memory_and_spill.mojo')
        self.assertEqual(_language('docs/examples/nat/primrec.mojo')[1],
                         'pixi run mojo run -I src docs/examples/nat/primrec.mojo')

    def test_repeated_directives_have_distinct_ids_and_no_js_labels(self):
        directive = '<!-- example: docs/examples/library/quick_start_goal.mojo -->'
        text = render_markdown(directive + '\n' + directive, 'start.md')
        ids = re.findall(r'\bid="([^"]+)"', text)
        self.assertEqual(len(ids), len(set(ids)))
        self.assertEqual(text.count('class="language-label">Mojo'), 2)
        self.assertEqual(text.count('class="language-label">Python'), 2)
        self.assertNotRegex(text, r'class="language-panel"[^>]*\bhidden\b')
        self.assertEqual(text.count('aria-label="Code language" hidden'), 2)

    def test_directives_inside_fences_are_unchanged(self):
        text = '```text\n<!-- example: docs/examples/library/quick_start_goal.mojo -->\n```'
        self.assertEqual(render_markdown(text, 'start.md'), text)

    def test_shared_reference_heading_remains_outside_panels(self):
        text = api_markdown('src/judgment_shell/ws_session.mojo Session', 'reference/session.md')
        self.assertIn('#### `Session.symbol`\n\n<div class="language-tabs"', text)
        self.assertIn('def symbol(self, name, kind, *, overloaded=False)', text)
        self.assertIn('This overload is available only in Mojo', text)

    def test_every_page_resolves_all_known_bound_signatures_without_native_import(self):
        for page in CONTENT.rglob('*.md'):
            with self.subTest(page=page):
                render_markdown(page.read_text(), page.relative_to(CONTENT).as_posix())
        self.assertNotIn('judgment._api', sys.modules)


if __name__ == '__main__':
    unittest.main()
