"""Read Python call signatures without loading the native core.

Join public wrapper ASTs through their implementation/C symbol to the checked
ABI inventory. Overloaded wrappers use the generated dispatch table's parameter
metadata, never overload order or guesses based on arity.
"""
import ast
from dataclasses import dataclass
from functools import lru_cache
import re
import tomllib

from packages import ROOT, exports
from mojo_source import resolve, scan


@dataclass
class Call:
    owner: str | None
    wrapper: ast.FunctionDef
    parameters: list | None = None


@lru_cache(maxsize=None)
def argument_types(signature, aliases=(), owner=''):
    """The ABI overload key's parameter types, read as tokens (defaults are irrelevant)."""
    declaration = next(s for s in scan(signature + ':\n    pass\n').statements if s.words[:1] == ('def',))
    tokens = [t.string for t in declaration.tokens]
    depth, start = 0, None
    for i, word in enumerate(tokens[2:], 2):
        if word == '(' and depth == 0:
            start = i + 1
            break
        if word in ('[', '('): depth += 1
        elif word in (']', ')'): depth -= 1
    assert start is not None, f'No function parameters: {signature}'
    groups, group, depth = [], [], 0
    for word in tokens[start:]:
        if depth == 0 and word in (',', ')'):
            groups.append(group)
            group = []
            if word == ')': break
        else:
            group.append(word)
            if word in ('[', '(', '{'): depth += 1
            elif word in (']', ')', '}'): depth -= 1
    rename = dict(aliases)
    rename['Self'] = owner
    result = []
    for words in groups:
        if ':' not in words: continue  # self, *, /
        colon = words.index(':')
        end = words.index('=') if '=' in words else len(words)
        kind = ''.join(rename.get(w, w) for w in words[colon + 1:end])
        result.append(('*' if '*' in words[:colon] else '') + kind)
    return tuple(result)


class PythonAPI:
    def __init__(self):
        import json
        self.abi = json.loads((ROOT / 'bindings/abi.json').read_text())
        self.functions = {f['key']: f for f in self.abi['functions']}
        self.normalized = {re.sub(r'\s+', '', key): f for key, f in self.functions.items()}
        assert len(self.normalized) == len(self.functions), 'Ambiguous normalized ABI keys'
        self.skipped = {re.sub(r'\s+', '', f['key']) for f in self.abi['skipped']}
        self.by_c = {f['c_name']: f for f in self.functions.values()}
        self.routes = {}
        self.classes = {}
        self.constants = set()
        self.defaults = {}
        self._aliases = {}
        trees = {name: ast.parse((ROOT / f'bindings/python/judgment/{name}.py').read_text())
                 for name in ('_api', '_core', '__init__')}
        public = {a.asname or a.name for n in trees['__init__'].body if isinstance(n, ast.ImportFrom)
                  for a in n.names if not a.name.startswith('_')}
        for module in ('_api', '_core'):
            tree = trees[module]
            functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
            assignments = {t.id: n.value for n in tree.body if isinstance(n, ast.Assign)
                           for t in n.targets if isinstance(t, ast.Name)}
            for node in tree.body:
                if isinstance(node, ast.ClassDef) and node.name in public:
                    self.classes[node.name] = node
                    for method in node.body:
                        if isinstance(method, ast.FunctionDef):
                            self._register(node.name, method, functions, assignments)
                        elif isinstance(method, ast.Assign):
                            for target in method.targets:
                                if isinstance(target, ast.Name) and not target.id.startswith('_'):
                                    self.constants.add((node.name, target.id))
                elif isinstance(node, ast.FunctionDef) and node.name in public:
                    self._register(None, node, functions, assignments)
                elif isinstance(node, ast.Assign):
                    for target in node.targets:
                        if isinstance(target, ast.Attribute) and isinstance(target.value, ast.Name):
                            self.constants.add((target.value.id, target.attr))
                elif (isinstance(node, ast.Expr) and isinstance(node.value, ast.Call)
                      and isinstance(node.value.func, ast.Name) and node.value.func.id == '_set_kernel_kinds'):
                    self.constants.update(('ErrorKind', name) for name in ast.literal_eval(node.value.args[0]))
        missing = [f['key'] for f in self.functions.values()
                   if not f.get('python_shadowed_by') and f['c_name'] not in self.routes]
        assert not missing, f'Python callables missing from the generated client: {missing}'
        self.sources = {}
        manifest = tomllib.loads((ROOT / 'bindings/generator/manifest.toml').read_text())
        # Resolve types from their binding package, never from a matching short
        # name in another package (e.g. checker Fact versus authoring Fact).
        packages = {name: info.get('package', manifest['source']['package'])
                    for name, info in manifest['types'].items()}
        packages.update(Budget='termbank', ErrorKind='judgment_core', LibError='judgment_shell',
                        LibErrorKind='judgment_shell', StoreError='judgment_store', StoreErrorKind='judgment_store')
        facade = scan((ROOT / manifest['source']['facade']).read_text())
        for imp in facade.imports:
            for name, alias in imp.names:
                packages.setdefault(alias or name, imp.module)
        for package in sorted(set(packages.values())):
            if not (ROOT / 'src' / package / '__init__.mojo').is_file(): continue
            entry = scan((ROOT / 'src' / package / '__init__.mojo').read_text())
            aliases = {alias: name for imp in entry.imports for name, alias in imp.names if alias}
            for name, path in exports(package).items():
                python_name = 'JudgmentError' if name == 'LibError' else name
                if packages.get(name) == package and python_name in public:
                    self.sources[(path, aliases.get(name, name))] = python_name

    def aliases(self, path):
        """Resolve imported aliases, including module-local aliases of public types."""
        if path in self._aliases: return self._aliases[path]
        source = scan((ROOT / path).read_text())
        aliases = {}
        for imp in source.imports:
            module = resolve(imp.module, ROOT / path, ROOT / 'src')
            imported = ROOT / 'src' / (module.replace('.', '/') + '.mojo') if module else None
            local = {}
            if imported and imported.is_file():
                for stmt in scan(imported.read_text()).statements:
                    words = stmt.words
                    if stmt.scope == 0 and len(words) == 4 and words[0] == 'comptime' and words[2] == '=':
                        local[words[1]] = words[3]
            for name, alias in imp.names:
                aliases[alias or name] = local.get(name, name)
        self._aliases[path] = tuple(aliases.items())
        return self._aliases[path]

    def _register(self, owner, wrapper, functions, assignments):
        self.defaults[(owner, wrapper.name)] = wrapper
        self._implementation(wrapper, Call(owner, wrapper))
        for call in ast.walk(wrapper):
            if not isinstance(call, ast.Call) or not isinstance(call.func, ast.Name): continue
            if call.func.id == '_bind':
                table = assignments[call.args[0].id]
                for row in table.elts:
                    impl = functions[row.elts[0].id]
                    params = ast.literal_eval(row.elts[1])
                    self._implementation(impl, Call(owner, wrapper, params))
            elif call.func.id in functions:
                self._implementation(functions[call.func.id], Call(owner, wrapper))

    def _implementation(self, impl, route):
        for node in ast.walk(impl):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id.startswith('_F_'):
                name = node.func.id[3:]
                if name in self.by_c:
                    assert name not in self.routes or self.routes[name] == route, f'Two public Python routes for {name}'
                    self.routes[name] = route

    def name(self, path, item):
        return self.sources.get((path, item.name))

    def _default(self, expression, name, metadata):
        if expression == '_EMPTY': return '[]'
        if expression == '_DEFAULT':
            assert metadata.get(name), f'Missing computed default for {name}'
            return metadata[name]
        return expression

    def _signature(self, route, function=None):
        wrapper = route.wrapper
        params = []
        info = {p['name']: p.get('default_py') for p in (function or {}).get('params', [])}
        info.update({p['name']: p.get('default_py')
                     for p in (self.abi['types'].get(route.owner, {}).get('init') or [])})
        for node in ast.walk(wrapper):
            if isinstance(node, ast.IfExp) and isinstance(node.test, ast.Compare):
                test = node.test
                if (isinstance(test.left, ast.Name) and len(test.ops) == 1 and isinstance(test.ops[0], ast.Is)
                        and isinstance(test.comparators[0], ast.Name) and test.comparators[0].id == '_DEFAULT'):
                    info[test.left.id] = ast.unparse(node.body)
        if route.parameters is not None:
            if wrapper.args.args and wrapper.args.args[0].arg == 'self': params.append('self')
            kw = False
            for name, kind, has, default, keyword_only, variadic in route.parameters:
                if variadic:
                    params.append('*' + name)
                    kw = True
                    continue
                if keyword_only and not kw:
                    params.append('*')
                    kw = True
                params.append(name + ('=' + self._default(default, name, info) if has else ''))
        else:
            args = wrapper.args
            positional = args.posonlyargs + args.args
            defaults = [None] * (len(positional) - len(args.defaults)) + list(args.defaults)
            for i, (arg, default) in enumerate(zip(positional, defaults)):
                params.append(arg.arg + ('=' + self._default(ast.unparse(default), arg.arg, info)
                                         if default is not None else ''))
                if args.posonlyargs and i + 1 == len(args.posonlyargs): params.append('/')
            if args.vararg: params.append('*' + args.vararg.arg)
            elif args.kwonlyargs: params.append('*')
            for arg, default in zip(args.kwonlyargs, args.kw_defaults):
                params.append(arg.arg + ('=' + self._default(ast.unparse(default), arg.arg, info)
                                         if default is not None else ''))
            if args.kwarg: params.append('**' + args.kwarg.arg)
        static = any(isinstance(d, ast.Name) and d.id == 'staticmethod' for d in wrapper.decorator_list)
        return ('@staticmethod\n' if static else '') + f'def {wrapper.name}({", ".join(params)})'

    def call(self, path, owner, item):
        """Return a real Python signature and availability notes, or None for an unbound overload."""
        if item.kind == 'comptime':
            return (f'{owner}.{item.name}', []) if (owner, item.name) in self.constants else None
        if item.kind != 'def': return None
        types = argument_types(item.signature, self.aliases(path), owner or '')
        key = f'{owner + "." if owner else ""}{item.name}({", ".join(types)})'
        normalized = re.sub(r'\s+', '', key)
        function = self.normalized.get(normalized)
        if function is None and item.name == 'write_to':
            function = self.functions.get(f'{owner}.write_to')
        notes = []
        if function:
            if function.get('python_shadowed_by'):
                function = self.functions[function['python_shadowed_by']]
                notes.append('Python routes this call through its arbitrary-precision integer overload.')
            route = self.routes[function['c_name']]
            if route.wrapper.name == '__str__':
                notes.append('Use `str(value)` or `print(value)` in Python.')
            if function.get('python_range') == 'int64':
                notes.append('Selected for Python integers from `-2**63` through `2**63 - 1`.')
            elif function.get('python_range') == 'beyond_int64':
                notes.append('Selected for Python integers outside the signed 64-bit range.')
            if function.get('variant') == 'store':
                notes.append('Requires the Python core built with Store support.')
            specializations = [f for f in self.functions.values()
                               if f.get('source_key', f['key']) == function['key']]
            if len(specializations) > 1:
                sources = sorted({p['type'] for f in specializations for p in f['params']
                                  if p.get('marshal', '').startswith('object:')})
                notes.append('The source can be ' + ' or '.join(f'`{s}`' for s in sources) + '.')
            return self._signature(route, function), notes
        # Records and the hand-written runtime (Budget, errors) do not use ABI function entries.
        info = self.abi['types'].get(owner, {})
        runtime = owner in self.classes and owner not in self.abi['types']
        if item.name == 'write_to' and owner in self.classes:
            wrapper = self.defaults.get((owner, '__str__'))
            if wrapper is None:
                for node in self.classes[owner].body:
                    if (isinstance(node, ast.Assign) and isinstance(node.value, ast.Name)
                            and any(isinstance(t, ast.Name) and t.id == '__str__' for t in node.targets)):
                        wrapper = self.defaults.get((owner, node.value.id))
            if wrapper:
                return 'str(value)', ['Use `str(value)` or `print(value)` in Python.']
        wrapper = self.defaults.get((owner, item.name))
        if wrapper and (runtime or info.get('ownership') == 'record'):
            if item.name == '__init__':
                return '', ['Use the Python constructor shown above. Python does not mirror Mojo constructor overloads.']
            return self._signature(Call(owner, wrapper)), notes
        # A changed signature must not silently turn a known binding into "Mojo only".
        if normalized not in self.skipped:
            assert not any(f.split('(')[0] == key.split('(')[0] for f in self.functions), \
                f'Cannot match documented overload to Python ABI: {path}: {key}'
        return None

    def constructor(self, owner):
        """Record/runtime construction is independent of Mojo's explicit or fieldwise overloads."""
        if self.abi['types'].get(owner, {}).get('ownership') == 'record' or owner not in self.abi['types']:
            wrapper = self.defaults.get((owner, '__init__'))
            if wrapper:
                return self._signature(Call(owner, wrapper))
        return None

    def fields(self, owner):
        """Public instance fields declared by the real Python class, including record slots."""
        node = self.classes.get(owner)
        fields = set()
        if not node: return fields
        assignments = {target.id: child.value for child in node.body if isinstance(child, ast.Assign)
                       for target in child.targets if isinstance(target, ast.Name)}
        for child in ast.walk(node):
            if isinstance(child, ast.Assign):
                for target in child.targets:
                    if isinstance(target, ast.Name) and target.id in ('__slots__', '_FIELDS'):
                        value = child.value
                        if isinstance(value, ast.Name): value = assignments[value.id]
                        fields.update(n for n in ast.literal_eval(value) if not n.startswith('_'))
                    elif isinstance(target, ast.Attribute) and isinstance(target.value, ast.Name) and target.value.id == 'self':
                        if not target.attr.startswith('_'): fields.add(target.attr)
        return fields


@lru_cache(maxsize=1)
def python_api():
    return PythonAPI()
