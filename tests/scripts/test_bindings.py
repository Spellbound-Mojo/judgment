"""The prebuilt core's generator: defaults, value types, dispatch kinds and package exports (no core needed)."""
from pathlib import Path
import os
import runpy
import sys
import tempfile
import unittest
import types
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'bindings' / 'generator'))
import emit_python  # noqa: E402
import generate  # noqa: E402
import values  # noqa: E402


class FakeTypes:
    """The part of `generate.Types` the value codecs read."""

    def __init__(self):
        self.info = {
            'Expr': {'ownership': 'copyable'},
            'ProfileLevel': {'ownership': 'record'},
            'FilterConfig': {'ownership': 'record'},
            'LiteralValue': {'ownership': 'record', 'custom': True},
            'Identity': {'ownership': 'record', 'variant': 'store'},
            'Library': {'ownership': 'object', 'variant': 'store'},
            'Dependency': {'ownership': 'data'},
            'ScalarProfile': {'ownership': 'object', 'shared': True},
        }
        self.aliases = {'DagProfileLevel': 'ProfileLevel'}
        self.records = {
            'ProfileLevel': {'fields': [('code', 'UInt8')], 'init': None},
            'FilterConfig': {'fields': [('seed', 'UInt64'), ('scales', 'List[Rational]')], 'init': [
                {'name': 'seed', 'type': 'UInt64', 'default': 'UInt64(6070695)'},
                {'name': 'scales', 'type': 'List[Rational]',
                 'default': 'List(Rational(1), Rational(4), __list_literal__=NoneType(None))'}]},
            'Identity': {'fields': [('bytes', 'Array[UInt8, 32]')], 'init': None},
        }

    def own(self, t):
        i = self.info.get(t)
        return i['ownership'] if i else None

    def table(self, t):
        return f't_{values.snake(t)}'


class Defaults(unittest.TestCase):
    def setUp(self):
        self.t = FakeTypes()

    def test_mojo_doc_defaults_become_source_expressions(self):
        d = values.translate_default
        self.assertEqual(d('UInt64(100000000)', 'UInt64', self.t), ('UInt64(100000000)', '100000000'))
        self.assertEqual(d('0.10000000000000001', 'Float64', self.t), ('0.1', '0.1'))
        self.assertEqual(d('List(__list_literal__=NoneType(None))', 'List[Expr]', self.t), ('List[Expr]()', '[]'))
        self.assertEqual(d('List(Rational(1), Rational(4), __list_literal__=NoneType(None))', 'List[Rational]', self.t),
                         ('[Rational(1), Rational(4)]', '[Fraction(1), Fraction(4)]'))
        self.assertEqual(d('DagProfileLevel.ALL', 'ProfileLevel', self.t), ('ProfileLevel.ALL', 'ProfileLevel.ALL'))
        self.assertIsNone(d(None, 'Int', self.t))

    def test_a_record_default_must_be_its_constructors(self):
        d = values.translate_default
        same = 'FilterConfig(UInt64(6070695), List(Rational(1), Rational(4), __list_literal__=NoneType(None)))'
        self.assertEqual(d(same, 'FilterConfig', self.t), ('FilterConfig()', 'FilterConfig()'))
        with self.assertRaises(ValueError):
            d('FilterConfig(UInt64(7), List(__list_literal__=NoneType(None)))', 'FilterConfig', self.t)
        with self.assertRaises(ValueError):
            d('mystery(1)', 'Int', self.t)


class StoreSpecializations(unittest.TestCase):
    def manifest(self):
        return {'types': {'Session': {'ownership': 'session'}, 'Fact': {'ownership': 'copyable'},
                          'Library': {'ownership': 'object', 'package': 'judgment_store', 'variant': 'store'},
                          'Article': {'ownership': 'object', 'package': 'judgment_store', 'variant': 'store'}},
                'source': {'packages': {'judgment_store': {'names': ['write_article'], 'variant': 'store'}}},
                'monomorphize': {'Session.import_theorem(S, String)': [{'S': 'Library'}, {'S': 'Article'}]}}

    def test_additional_source_preserves_existing_abi_symbol_and_key(self):
        overload = {'args': [{'name': 'self', 'type': 'Self', 'convention': 'imm', 'passingKind': 'pos'},
                             {'name': 'source', 'type': 'S', 'convention': 'imm', 'passingKind': 'pos'},
                             {'name': 'name', 'type': 'String', 'convention': 'imm', 'passingKind': 'pos'}],
                    'returns': {'type': 'Fact'}, 'raises': True}
        decls = {'Session': {'kind': 'struct', 'functions': [
            {'name': 'import_theorem', 'overloads': [overload]}]}}
        with patch.object(generate, 'collect', return_value=(['Session'], decls, {}, {})):
            _, _, _, bound, _, problems = generate.plan(self.manifest())
        self.assertEqual(problems, [])
        self.assertEqual([(key, b.cname, b.args[0].t, b.variant) for kind, _, key, b in bound], [
            ('Session.import_theorem(S, String)', 'jd_session_import_theorem', 'Library', 'store'),
            ('Session.import_theorem(Article, String)', 'jd_session_import_theorem_article', 'Article', 'store')])

    def test_free_function_uses_its_package_and_variant_without_store_typed_arguments(self):
        t = generate.Types(self.manifest(), {})
        b = generate.Binding(t, None, 'write_article', {'args': [], 'raises': False},
                             'function', 'jd_write_article')
        self.assertEqual(b.variant, 'store')
        bound = [('bind', None, 'write_article()', b)]
        default = '\n'.join(generate.core_header(t, ['Session', 'write_article'], bound, 'default'))
        store = '\n'.join(generate.core_header(t, ['Session', 'write_article'], bound, 'store'))
        self.assertNotIn('write_article', default)
        self.assertNotIn('judgment_store', default)
        self.assertIn('from judgment_store import Article, Library, write_article, StoreError', store)
        self.assertIn('from judgment import Session\n', store)


class ValueTypes(unittest.TestCase):
    def setUp(self):
        self.v = values.Values(FakeTypes(), FakeTypes().records)

    def test_which_types_cross_as_values(self):
        for t in ('Integer', 'Rational', 'List[Rational]', 'Dict[String, String]', 'Optional[Identity]',
                  'List[Tuple[ProfileLevel, Expr]]', 'Array[UInt8, 32]', 'LiteralValue'):
            self.assertTrue(self.v.encodable(t), t)
        for t in ('Library', 'Dict[Int, String]', 'Array[Int, 4]', 'Unknown'):
            self.assertFalse(self.v.encodable(t), t)

    def test_handles_exactness_and_variant(self):
        self.assertEqual(self.v.handles('List[Tuple[ProfileLevel, Expr]]'), ['Expr'])
        self.assertTrue(self.v.encodable('List[Dependency]'))
        self.assertEqual(self.v.handles('List[Dependency]'), [])
        self.assertEqual(self.v.data_handles('List[Dependency]'), ['Dependency'])

    def test_shared_object_uses_shared_claim_for_read_borrows_only(self):
        manifest = {'types': {
            'Session': {'ownership': 'session'},
            'ScalarProfile': {'ownership': 'object', 'shared': True},
            'NativeNames': {'ownership': 'object'},
        }}
        t = generate.Types(manifest, {})
        t.values = values.Values(t, {})
        read_ov = {'args': [{'name': 'self', 'type': 'Self', 'convention': 'read', 'passingKind': 'pos'}],
                   'returns': {'type': 'Int'}, 'raises': False, 'signature': 'def count(self) -> Int'}
        mut_ov = {'args': [{'name': 'self', 'type': 'Self', 'convention': 'mut', 'passingKind': 'pos'}],
                  'returns': {'type': 'Int'}, 'raises': False, 'signature': 'def reset(mut self) -> Int'}
        b_shared = generate.Binding(t, 'ScalarProfile', 'count', read_ov, 'method', 'jd_sp_count')
        b_mut = generate.Binding(t, 'ScalarProfile', 'reset', mut_ov, 'method', 'jd_sp_reset')
        b_excl = generate.Binding(t, 'NativeNames', 'count', read_ov, 'method', 'jd_nn_count')
        self.assertIn('obj_claim_shared_scalar_profile(self_h)', b_shared.core_code())
        self.assertIn('obj_release_shared_scalar_profile(self_h)', b_shared.core_code())
        self.assertIn('obj_claim_scalar_profile(self_h)', b_mut.core_code())
        self.assertIn('obj_claim_native_names(self_h)', b_excl.core_code())
        self.assertEqual(self.v.handles('FilterConfig'), [])
        self.assertTrue(self.v.exact('FilterConfig'))
        self.assertTrue(self.v.exact('LiteralValue'))
        self.assertFalse(self.v.exact('ProfileLevel'))
        self.assertTrue(self.v.store('Optional[Identity]'))

    def test_closure_puts_parts_before_wholes(self):
        order = self.v.closure([('dec', 'Optional[FilterConfig]')])
        self.assertEqual(order[-1], ('dec', 'Optional[FilterConfig]'))
        self.assertLess(order.index(('dec', 'Rational')), order.index(('dec', 'List[Rational]')))
        self.assertLess(order.index(('dec', 'List[Rational]')), order.index(('dec', 'FilterConfig')))

    def test_codecs_name_each_type_once(self):
        self.assertEqual(values.mangle('List[Tuple[LiteralOp, Expr]]'), 'List_Tuple_LiteralOp_Expr')
        core = self.v.core_codec('dec', 'Dict[String, String]')
        self.assertIn('a dictionary with a repeated key', core)
        self.assertIn('fill=0', self.v.core_codec('dec', 'Array[UInt8, 32]'))
        py = self.v.py_codec('enc', 'FilterConfig')
        self.assertIn('_need_record(v, FilterConfig, name)', py)


class ClosedCodeRecords(unittest.TestCase):
    def model(self, codes=('FIRST', 'SECOND')):
        manifest = {'types': {'Closed': {'ownership': 'record', 'code_constants': list(codes)}}}
        t = generate.Types(manifest, {})
        decl = {'fields': [{'name': '_form', 'type': 'Choice[_ClosedForm]'}],
                'aliases': [{'name': n, 'value': 'native closed constructor'} for n in codes],
                'parentTraits': [{'name': n} for n in ('Equatable', 'ImplicitlyCopyable', 'Writable')]}
        return t, {'Closed': decl}

    def test_native_storage_does_not_change_the_wire_record(self):
        t, decls = self.model()
        records = generate.records_of(t, decls, {})
        self.assertEqual(records['Closed']['fields'], [('code', 'UInt8')])
        self.assertIsNone(records['Closed']['init'])
        self.assertEqual(records['Closed']['constants'], [('FIRST', 'Closed(0)'), ('SECOND', 'Closed(1)')])
        v = values.Values(t, records)
        self.assertEqual(v.closure([('dec', 'Closed')]), [('dec', 'UInt8'), ('dec', 'Closed')])
        # Foreign records keep their public byte field; only the core projects
        # and validates the native representation.
        self.assertIn('v.code()', v.core_codec('enc', 'Closed'))
        self.assertIn('v.code)', v.client_codec('enc', 'Closed'))
        self.assertIn('v.code,', v.py_codec('enc', 'Closed'))
        decoder = v.core_codec('dec', 'Closed')
        self.assertLess(decoder.index('r.u8()'), decoder.index('try:'))
        self.assertIn('return Closed(code)', decoder)
        self.assertIn('raise Fail(e)', decoder)

    def test_new_native_alternative_requires_a_wire_decision(self):
        t, decls = self.model()
        decls['Closed']['aliases'].append({'name': 'THIRD', 'value': 'native constructor'})
        with self.assertRaisesRegex(SystemExit, 'native constants differ'):
            generate.records_of(t, decls, {})

    def test_code_order_and_byte_capacity_are_checked(self):
        for codes in ((), ('SAME', 'SAME'), tuple(f'C{i}' for i in range(257))):
            t, decls = self.model(codes)
            with self.assertRaisesRegex(SystemExit, 'distinct byte-code names'):
                generate.records_of(t, decls, {})
        t, decls = self.model()
        decls['Closed']['aliases'].reverse()
        with self.assertRaisesRegex(SystemExit, 'native constants differ'):
            generate.records_of(t, decls, {})


class Dispatch(unittest.TestCase):
    def test_kinds_of_the_new_marshals(self):
        k = emit_python.kind_of
        self.assertEqual(k('value:Integer'), 'int')
        self.assertEqual(k('value:Rational'), 'rational')
        self.assertEqual(k('value:Optional[Identity]'), 'optional:Identity')
        self.assertEqual(k('value:List[Rational]'), 'list')
        self.assertEqual(k('object:Library'), 'Library')
        self.assertEqual(k('optional:consume:PolyTheory'), 'optional:PolyTheory')
        self.assertEqual(k('budget'), 'Budget')
        self.assertEqual(k('scope:session'), 'Session')

    def test_an_int_is_also_a_rational(self):
        self.assertTrue(emit_python.overlap('int', 'rational'))
        self.assertFalse(emit_python.overlap('str', 'rational'))
        f = {'key': 'f', 'params': [{'role': 'argument', 'name': 'x', 'marshal': 'value:Integer'}]}
        g = {'key': 'g', 'params': [{'role': 'argument', 'name': 'x', 'marshal': 'value:Rational'}]}
        h = {'key': 'h', 'params': [{'role': 'argument', 'name': 'x', 'marshal': 'string'}]}
        self.assertFalse(emit_python.disjoint(f, g))
        self.assertTrue(emit_python.disjoint(f, h))

    def test_a_computed_default_is_evaluated_per_call(self):
        p = {'name': 'config', 'default': 'FilterConfig(...)', 'default_py': {'expr': 'FilterConfig()'}}
        self.assertEqual(emit_python.py_default(p), ('_DEFAULT', True))


class ErrorKinds(unittest.TestCase):
    """The clients' hand-written error kinds are the ones `bindings/abi.json` records from the sources."""

    def setUp(self):
        import json
        self.abi = json.loads((ROOT / 'bindings' / 'abi.json').read_text())

    def python_enum(self, name):
        import re
        text = (ROOT / 'bindings' / 'python' / 'judgment' / '_core.py').read_text()
        body = re.search(rf'class {name}\(IntEnum\):(.*?)\n\n\n', text, re.S).group(1)
        return {m.group(1): int(m.group(2)) for m in re.finditer(r'^    (\w+) = (\d+)$', body, re.M)}

    def mojo_kinds(self, name):
        import re
        text = (ROOT / 'bindings' / 'mojo_client' / 'judgment' / 'errors.mojo').read_text()
        return {m.group(1): int(m.group(2)) for m in re.finditer(rf'comptime (\w+) = {name}\((\d+)\)', text)}

    def test_store_error_kinds(self):
        want = self.abi['store_error_kinds']
        self.assertTrue(want)
        self.assertEqual(self.python_enum('StoreErrorKind'), want)
        self.assertEqual(self.mojo_kinds('StoreErrorKind'), want)

    def test_lib_error_kinds(self):
        want = self.abi['lib_error_kinds']
        self.assertEqual(self.python_enum('LibErrorKind'), want)
        self.assertEqual(self.mojo_kinds('LibErrorKind'), want)


class Declarations(unittest.TestCase):
    """A facade name's declaration comes from the module its package imports it from, never by module order."""

    def docs(self):
        def struct(name):
            return {'name': name, 'kind': 'struct', 'functions': []}
        return {
            ('p', 'a'): {'structs': [struct('Session'), struct('Expr')], 'functions': [], 'aliases': []},
            ('p', 'b'): {'structs': [struct('Session'), struct('_Ws')], 'functions': [],
                         'aliases': [{'name': 'Fact', 'value': '_Ws'}]},
        }

    def test_the_exporting_module_decides(self):
        docs = self.docs()
        decl, target = generate.find_declaration('p', 'Session', {'Session': 'b'}, docs)
        self.assertIs(decl, docs[('p', 'b')]['structs'][0])
        self.assertIsNone(target)

    def test_a_name_declared_twice_is_refused_without_an_export(self):
        with self.assertRaises(SystemExit) as caught:
            generate.find_declaration('p', 'Session', {}, self.docs())
        self.assertIn('declared in several modules', str(caught.exception))
        decl, _ = generate.find_declaration('p', 'Expr', {}, self.docs())   # declared once: found
        self.assertEqual(decl['name'], 'Expr')

    def test_an_alias_is_followed_to_its_struct(self):
        decl, target = generate.find_declaration('p', 'Fact', {'Fact': 'b'}, self.docs())
        self.assertEqual((decl['name'], target), ('_Ws', '_Ws'))
        self.assertEqual(generate.find_declaration('p', 'Nothing', {}, self.docs()), (None, None))

    def test_an_export_from_an_unlisted_module_is_refused(self):
        with self.assertRaises(SystemExit) as caught:
            generate.find_declaration('p', 'Session', {'Session': 'gone'}, self.docs())
        self.assertIn('do not list', str(caught.exception))


class AbiDiff(unittest.TestCase):
    """`generate.py --abi-diff`: a refactor may change signatures and the generator hash, not the ABI."""

    def abi(self):
        return {'abi_version': 3, 'generator_hash': 'a', 'types': {'Expr': {'ownership': 'copyable', 'kind': 1}},
                'functions': [{'c_name': 'jd_f', 'key': 'f(Int)', 'signature': 'def f(x: Int) -> DagExpr',
                               'params': [{'name': 'x', 'marshal': 'int'}]}]}

    def test_signatures_and_the_hash_are_not_compared(self):
        new = self.abi()
        new['generator_hash'] = 'b'
        new['functions'][0]['signature'] = 'def f(x: Int) -> Expr'
        self.assertEqual(generate.abi_diff(self.abi(), new), [])

    def test_each_difference_is_listed(self):
        new = self.abi()
        new['functions'][0]['params'][0]['name'] = 'y'
        new['functions'].append({'c_name': 'jd_g', 'key': 'g()'})
        new['types']['Fact'] = {'ownership': 'copyable', 'kind': 2}
        new['abi_version'] = 4
        diffs = generate.abi_diff(self.abi(), new)
        self.assertEqual(len(diffs), 4, diffs)
        self.assertTrue(any(d.startswith('changed function jd_f: params') for d in diffs))
        self.assertIn('added function jd_g (g())', diffs)
        self.assertIn('added type Fact', diffs)
        self.assertIn('changed abi_version', diffs)
        self.assertEqual(generate.abi_diff(new, self.abi())[0], 'removed function jd_g (g())')

    def test_the_checked_in_abi_against_itself(self):
        import json
        abi = json.loads((ROOT / 'bindings' / 'abi.json').read_text())
        self.assertEqual(generate.abi_diff(abi, abi), [])


class Inputs(unittest.TestCase):
    def test_facade_names_include_scalar(self):
        names = generate.facade_names()
        for n in ('Session', 'Expr', 'build_scalar', 'evaluate', 'ScalarProfile', 'ExactValue'):
            self.assertIn(n, names)

    def test_package_exports_name_the_defining_module(self):
        scalar = generate.package_exports('scalar')
        self.assertEqual(scalar['ExactPoint'], '_dag_numeric_api')  # not `_numeric_types`'s handle-keyed one
        self.assertEqual(scalar['FilterVerdict'], '_dag_numeric_api')
        self.assertEqual(generate.package_exports('judgment_store')['Library'], 'theorem_library')

    def test_array_parameters_are_written_as_numbers(self):
        t = generate.Types({'types': {}}, {})
        self.assertEqual(t.resolve('Array[UInt8, Int(32)]', None), 'Array[UInt8, 32]')


class Metadata(unittest.TestCase):
    def test_builder_uses_manifest_abi_and_package_graph(self):
        builder = runpy.run_path(str(ROOT / 'bindings' / 'build_core.py'))
        from packages import build_packages
        self.assertEqual(builder['ABI_VERSION'], generate.ABI_VERSION)
        self.assertEqual(builder['PACKAGES'], tuple(build_packages(ROOT)))
        self.assertEqual(builder['STORE_PACKAGES'], tuple(build_packages(ROOT, with_store=True)))

    def test_runtime_constants_are_generated_for_the_requested_version(self):
        outputs = generate.emit_abi_constants(37)
        python = outputs[generate.PY_API_OUT.with_name('_abi.py')]
        namespace = {}
        exec(python, namespace)
        self.assertEqual(namespace['ABI_VERSION'], 37)
        mojo = outputs[generate.CLIENT_OUT.with_name('_abi.mojo')]
        self.assertIn('comptime CLIENT_ABI_VERSION: UInt32 = 37', mojo)


class RuntimeAbi(unittest.TestCase):
    """A mismatched core must be refused before looking up changed C signatures."""

    def test_python_refuses_other_abis_before_loading_functions(self):
        runtime = ROOT / 'bindings' / 'python' / 'judgment' / '_core.py'
        package = types.ModuleType('judgment')
        package.__path__ = [str(runtime.parent)]
        for version in (generate.ABI_VERSION - 1, generate.ABI_VERSION + 1):
            lookups = []

            class Core:
                _name = 'mismatched core'

                def __getattr__(self, name):
                    lookups.append(name)
                    if name != 'jd_abi_version':
                        raise AssertionError(f'looked up {name} before refusing an incompatible ABI')
                    return Mock(return_value=version)

            with self.subTest(version=version), patch.dict('os.environ', JUDGMENT_CORE=str(runtime)), \
                    patch('ctypes.CDLL', return_value=Core()), patch.dict(sys.modules, judgment=package):
                with self.assertRaisesRegex(ImportError, f'speaks ABI {version}.*speaks ABI {generate.ABI_VERSION}'):
                    runpy.run_path(str(runtime), run_name='judgment._core')
            self.assertEqual(lookups, ['jd_abi_version'])

    def test_python_finds_installed_prefix_library_outside_repo(self):
        runtime = ROOT / 'bindings' / 'python' / 'judgment' / '_core.py'
        ext = '.dylib' if sys.platform == 'darwin' else '.so'
        with tempfile.TemporaryDirectory() as tmp:
            prefix = Path(tmp).resolve()
            lib_dir = prefix / 'lib'
            site_pkg = lib_dir / 'python3.14' / 'site-packages' / 'judgment'
            site_pkg.mkdir(parents=True)
            copied = site_pkg / '_core.py'
            copied.write_text(runtime.read_text())
            (site_pkg / '_abi.py').write_text(f'ABI_VERSION = {generate.ABI_VERSION}\n')
            store_lib = lib_dir / f'libjudgment_store{ext}'
            store_lib.write_bytes(b'')
            loaded = []
            package = types.ModuleType('judgment')
            package.__path__ = [str(site_pkg)]

            class Core:
                _name = str(store_lib)

                def __getattr__(self, name):
                    if name == 'jd_abi_version':
                        return Mock(return_value=generate.ABI_VERSION + 99)
                    raise AssertionError(f'unexpected lookup {name}')

            def fake_cdll(path):
                loaded.append(Path(path).resolve())
                return Core()

            env = {k: v for k, v in os.environ.items() if k not in ('JUDGMENT_CORE', 'CONDA_PREFIX')}
            with patch.dict('os.environ', env, clear=True), patch.object(sys, 'prefix', str(prefix)), \
                    patch('ctypes.CDLL', side_effect=fake_cdll), patch.dict(sys.modules, judgment=package):
                with self.assertRaisesRegex(ImportError, 'speaks ABI'):
                    runpy.run_path(str(copied), run_name='judgment._core')
            self.assertEqual(loaded, [store_lib])


class AdversarialRegressions(unittest.TestCase):
    """Regression checks for adversarial audit findings on generated shims and Python client."""

    def test_python_data_handle_decoder_uses_wrap_data(self):
        py_api = (ROOT / 'bindings' / 'python' / 'judgment' / '_api.py').read_text()
        self.assertIn('def _dec_Dependency(r, s):\n    return _wrap_data(Dependency, r.u64())', py_api)
        self.assertNotIn('_wrap(Dependency, None', py_api)

    def test_sealing_builders_use_exclusive_object_claims(self):
        build_shims = (ROOT / 'bindings' / 'core' / 'jd_shims_scalar_build.mojo').read_text()
        model_shims = (ROOT / 'bindings' / 'core' / 'jd_shims_scalar_model.mojo').read_text()
        for src, fn, claim in (
            (build_shims, 'def jd_build_scalar_poly(', 'obj_claim_scalar_profile('),
            (build_shims, 'def jd_build_library(', 'obj_claim_scalar_profile('),
            (model_shims, 'def jd_build_bridges(', 'obj_claim_model_theory('),
            (model_shims, 'def jd_build_classes(', 'obj_claim_model_theory('),
            (model_shims, 'def jd_build_analysis(', 'obj_claim_model_theory('),
        ):
            idx = src.index(fn)
            nxt = src.find('\n@export\n', idx)
            body = src[idx:nxt if nxt != -1 else len(src)]
            self.assertIn(claim, body, fn)
            self.assertNotIn('obj_claim_shared_', body, fn)
        # Read-only scalar session builder stays shared-read.
        idx = build_shims.index('def jd_scalar_session(')
        nxt = build_shims.find('\n@export\n', idx)
        self.assertIn('obj_claim_shared_scalar_profile(', build_shims[idx:nxt if nxt != -1 else len(build_shims)])
        # Distinct object types must not emit a false-positive alias check.
        idx = build_shims.index('def jd_build_library(')
        nxt = build_shims.find('\n@export\n', idx)
        self.assertNotIn('a_profile == a_poly', build_shims[idx:nxt if nxt != -1 else len(build_shims)])

    def test_movable_receiver_session_argument_is_verified(self):
        claims = (ROOT / 'bindings' / 'core' / 'jd_shims_claims.mojo').read_text()
        for fn in ('def jd_claim_table_register(', 'def jd_claim_table_inspect(', 'def jd_claim_table_restore('):
            idx = claims.index(fn)
            nxt = claims.find('\n@export\n', idx)
            body = claims[idx:nxt if nxt != -1 else len(claims)]
            self.assertIn('a_session: UInt64', body, fn)
            self.assertIn('if a_session != s:', body, fn)
            self.assertIn('LIB_WRONG_KERNEL', body, fn)
            # Receiver handle must be validated before the session match check (BAD_HANDLE precedes WRONG_KERNEL).
            self.assertLess(body.index('p[].t_claim_table.ptr(self_h)'), body.index('if a_session != s:'), fn)

    def test_value_and_list_handle_encoding_rolls_back_on_error(self):
        inspect_shims = (ROOT / 'bindings' / 'core' / 'jd_shims_inspect.mojo').read_text()
        idx = inspect_shims.index('def jd_inspect_dag(')
        nxt = inspect_shims.find('\n@export\n', idx)
        body = inspect_shims[idx:nxt if nxt != -1 else len(inspect_shims)]
        self.assertIn('rollback_writer(w0, pa)', body)

        step_shims = next(
            p.read_text() for p in sorted((ROOT / 'bindings' / 'core').glob('jd_shims_*.mojo'))
            if 'def jd_step_dependencies(' in p.read_text()
        )
        idx = step_shims.index('def jd_step_dependencies(')
        nxt = step_shims.find('\n@export\n', idx)
        body = step_shims[idx:nxt if nxt != -1 else len(step_shims)]
        self.assertIn('arena_release_handle(h)', body)
        self.assertIn('a_res_dependency -= 1', body)

        core_types = (ROOT / 'bindings' / 'core' / 'jd_core_types.mojo').read_text()
        self.assertIn('put_arena(v^, serial, from_reserve)', core_types)

        idx = inspect_shims.index('def jd_open_binder(')
        nxt = inspect_shims.find('\n@export\n', idx)
        body = inspect_shims[idx:nxt if nxt != -1 else len(inspect_shims)]
        self.assertIn('var _th = List[UInt64]()', body)
        self.assertIn('p[].release(h)', body)


if __name__ == '__main__':
    unittest.main()
