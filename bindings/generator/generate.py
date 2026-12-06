"""Generate the prebuilt core's shims, the Mojo client and the ABI description from `mojo doc` JSON.

Inputs:
- `mojo doc` JSON of the facade modules listed in `manifest.toml` (generated
  into `.cache/prebuilt-core/doc/`, keyed by each module's content);
- `manifest.toml`: ownership per type, C names, and skipped overloads.

Outputs (checked in; regeneration is deterministic):
- `bindings/core/libjudgment.mojo` and `libjudgment_store.mojo`: the base
  modules of the two core variants; `jd_shims_*.mojo` and
  `jd_store_shims_*.mojo`: the shims, in parts; `jd_core_types.mojo` and
  `jd_store_types.mojo`: the session box, the tables and the value codecs;
- `bindings/mojo_client/judgment/api.mojo` and `exact.mojo`: the Mojo
  client's types (`exact` holds what involves apn numbers);
- `bindings/abi.json`: the machine-readable ABI for other clients;
- `bindings/python/judgment/_api.py`: the Python client's layer.

    python bindings/generator/generate.py          # regenerate
    python bindings/generator/generate.py --check  # the coverage gate: fail on an unbound symbol or stale output
    python bindings/generator/generate.py --abi-diff [REV]  # the ABI against REV's (default origin/main)

The generated code only converts arguments and results and calls the facade's
public methods; it adds no trusted code.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(Path(__file__).resolve().parent))
import emit_python  # noqa: E402
import values  # noqa: E402
from values import mangle  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
MANIFEST = HERE / 'manifest.toml'
CORE_DIR = ROOT / 'bindings' / 'core'
CORE_OUT = CORE_DIR / 'libjudgment.mojo'
STORE_OUT = CORE_DIR / 'libjudgment_store.mojo'
TQ = '"' * 3
CHUNK = 40
"""Shims per compiled object: the whole core in one compiler exceeded 15 GB; the parts link into one library."""
CLIENT_OUT = ROOT / 'bindings' / 'mojo_client' / 'judgment' / 'api.mojo'
EXACT_OUT = ROOT / 'bindings' / 'mojo_client' / 'judgment' / 'exact.mojo'
INIT_OUT = ROOT / 'bindings' / 'mojo_client' / 'judgment' / '__init__.mojo'
ABI_OUT = ROOT / 'bindings' / 'abi.json'
PY_API_OUT = ROOT / 'bindings' / 'python' / 'judgment' / '_api.py'
PY_INIT_OUT = ROOT / 'bindings' / 'python' / 'judgment' / '__init__.py'
DOC_CACHE = ROOT / '.cache' / 'prebuilt-core' / 'doc'
ABI_VERSION = tomllib.loads(MANIFEST.read_text())['abi']['version']
VARIADIC_MAX = 16
"""Variadic arguments the core forwards; the shim calls the facade's variadic with a fixed count."""

OPERATORS = {'__and__': 'and', '__or__': 'or', '__invert__': 'not', '__eq__': 'eq', '__ne__': 'ne',
             '__call__': 'call', '__getitem__': 'getitem', '__init__': 'new', '__lt__': 'lt', '__le__': 'le',
             '__gt__': 'gt', '__ge__': 'ge', '__add__': 'add', '__sub__': 'sub', '__mul__': 'mul', '__neg__': 'neg',
             '__contains__': 'contains', '__len__': 'len'}
SCALARS = {'Int': 'Int', 'UInt64': 'UInt64', 'UInt32': 'UInt32', 'Bool': 'UInt8'}
GENERATOR_FILES = [Path(__file__), Path(__file__).parent / 'emit_python.py', Path(__file__).parent / 'values.py',
                   MANIFEST, ROOT / 'bindings' / 'core' / 'jd_runtime.mojo', ROOT / 'bindings' / 'core' / 'jd_values.mojo']
HANDLES = ('copyable', 'movable', 'data', 'object')
"""Ownerships whose values cross as handles (and take a handle kind)."""


class Unbindable(Exception):
    """An overload the generator cannot marshal; the reason goes to the coverage report."""


def snake(name):
    s = re.sub(r'(?<=[a-z0-9])([A-Z])', r'_\1', name).lower()
    return s.strip('_')


# ---------------------------------------------------------------------------
# Inputs


def _imports(text, package):
    m = re.search(rf'from {package} import \((.*?)\)', text, re.S)
    return sorted({n.strip() for n in m.group(1).replace('\n', ' ').split(',') if n.strip()}) if m else []


def facade_names():
    """The facade's names: those `src/judgment/__init__.mojo` imports from `judgment_shell`, then from `scalar`."""
    text = (ROOT / 'src' / 'judgment' / '__init__.mojo').read_text()
    return _imports(text, 'judgment_shell') + _imports(text, 'scalar')


def package_exports(package):
    """Name to module for the names a package's `__init__.mojo` imports from its modules."""
    text = (ROOT / 'src' / package / '__init__.mojo').read_text()
    out = {}
    found = re.findall(r'^from \.(\w+) import \((.*?)\)', text, re.S | re.M)
    found += re.findall(r'^from \.(\w+) import ([^(\n]+)$', text, re.M)
    for module, names in found:
        for n in names.replace('\n', ' ').split(','):
            n = n.strip()
            if n and ' as ' not in n:
                out.setdefault(n, module)
    return out


def doc_json(module, package='judgment_shell'):
    """`mojo doc` of one module file, cached by the module's content and the toolchain."""
    path = ROOT / 'src' / package / f'{module}.mojo'
    version = subprocess.run(['mojo', '--version'], capture_output=True, text=True, check=True).stdout
    key = hashlib.sha256(path.read_bytes() + version.encode()
                         + (ROOT / 'dependencies.toml').read_bytes()).hexdigest()[:20]
    stem = module if package == 'judgment_shell' else f'{package}.{module}'
    out = DOC_CACHE / f'{stem}.{key}.json'
    if not out.is_file():
        DOC_CACHE.mkdir(parents=True, exist_ok=True)
        for old in DOC_CACHE.glob(f'{stem}.*.json'):
            if old.name.count('.') == stem.count('.') + 2:
                old.unlink()
        r = subprocess.run(['mojo', 'doc', '-I', str(ROOT / 'src'), str(path), '-o', str(out)],
                           capture_output=True, text=True)
        if r.returncode != 0:
            raise SystemExit(f'mojo doc failed for {module}:\n{r.stdout}{r.stderr}')
    return json.loads(out.read_text())['decl']


# ---------------------------------------------------------------------------
# Types


def split_generic(t):
    """`List[Expr]` -> ('List', ['Expr']); `Tuple[A, B]` -> ('Tuple', ['A', 'B'])."""
    m = re.fullmatch(r'(\w+)\[(.*)\]', t)
    if not m:
        return t, []
    args, depth, cur = [], 0, ''
    for ch in m.group(2):
        if ch == ',' and depth == 0:
            args.append(cur.strip())
            cur = ''
            continue
        depth += ch == '['
        depth -= ch == ']'
        cur += ch
    args.append(cur.strip())
    return m.group(1), args


class Types:
    def __init__(self, manifest, aliases):
        self.info = manifest['types']
        self.exclusive = set(manifest.get('exclusive', {}).get('functions', []))
        self.packages = {n: (pk, info.get('variant', 'default'))
                         for pk, info in manifest.get('source', {}).get('packages', {}).items()
                         for n in info.get('names', [])}
        self.aliases = aliases
        self.kinds = {}
        k = 1
        for name, info in self.info.items():
            if info['ownership'] in HANDLES:
                self.kinds[name] = k
                k += 1
        if k > 63:
            raise SystemExit('more than 63 handle kinds')
        self.values = None   # values.Values, once the records are known

    def names_in(self, t):
        return set(re.findall(r'\b\w+\b', t))

    def store(self, t):
        """Whether a type expression needs the Store variant."""
        return any(self.info.get(n, {}).get('variant') == 'store' for n in self.names_in(t))

    def exact(self, t):
        """Whether a type expression involves an apn number (the Mojo client's `judgment.exact`)."""
        return any(n in values.APN or (self.own(n) == 'record' and self.values.exact(n)) for n in self.names_in(t))

    def resolve(self, t, owner):
        t = re.sub(r'\bInt\((\d+)\)', r'\1', t.strip())  # `Array[UInt8, Int(32)]` as written: `Array[UInt8, 32]`
        t = re.sub(r'\bSelf\b', owner or 'Self', t)
        return re.sub(r'\b(\w+)\b', lambda m: self.aliases.get(m.group(1), m.group(1)), t)

    def own(self, name):
        info = self.info.get(name)
        return info['ownership'] if info else None

    def table(self, name):
        return f't_{snake(name)}'


# ---------------------------------------------------------------------------
# Marshalling. Each argument and result becomes C parameters, core statements and client statements.


class Arg:
    def __init__(self, name, mtype, conv, default, kw, types, owner):
        self.name, self.mtype, self.conv, self.default, self.kw = name, mtype, conv, default, kw
        self.t = types.resolve(mtype, owner)
        self.types = types
        self.c = []          # (C parameter name, Mojo type)
        self.core = []       # statements that make `v_<name>`
        self.take = []       # statements that consume movable values, run last
        self.use = ''        # the expression passed to the facade
        self.cpre = []       # client statements before the call
        self.cargs = []      # client expressions for the C parameters
        self.cpost = []      # client statements after the call
        self.variadic = False
        self.session_ref = None   # client expression of the owning session (ArcPointer), for session scope
        self.session_match = False
        self.scoped = False
        self.marshal = ''
        self.obj_claim = False   # an object argument the call claims
        self.obj_shared = False  # whether an immutable object argument uses a shared read claim
        self.pre = []            # core statements before the `try` (declarations the `after` statements use)
        self.after = []          # core statements after the `try`, whatever the call's outcome
        self.build()

    def build(self):
        n, t, T = self.name, self.t, self.types
        if n.startswith('*'):
            self.name = n = n[1:]
            self.variadic = True
            if T.own(t) not in ('copyable', 'data'):
                raise Unbindable(f'variadic {t}')
            p, v = f'a_{n}', f'v_{n}'
            self.c = [(f'{p}_p', 'Int'), (f'{p}_n', 'Int')]
            get = (f'arena_get_{snake(t)}(h)' if T.own(t) == 'data' else f'p[].{T.table(t)}.ptr(h)[].copy()')
            self.scoped = T.own(t) == 'copyable'
            self.core = [f'var {v} = List[{t}]()', f'for h in words({p}_p, {p}_n):', f'    {v}.append({get})']
            self.cpre = [f'var w_{n} = List[UInt64](capacity=len({n}))', f'for x in {n}:', f'    w_{n}.append(x._h[].h)']
            self.cargs = [f'Int(w_{n}.unsafe_ptr())', f'len(w_{n})']
            self.cpost = [f'_ = w_{n}^']
            self.marshal = f'variadic:handle:{t}'
            self.use = v
            return
        p = f'a_{n}'
        v = f'v_{n}'
        own = T.own(t)
        base, gen = split_generic(t)
        if t == 'String':
            self.c = [(f'{p}_p', 'Int'), (f'{p}_n', 'Int')]
            self.core = [f'var {v} = text({p}_p, {p}_n)']
            self.cargs = [f'Int({n}.unsafe_ptr())', f'{n}.byte_length()']
            self.marshal = 'string'
        elif t in SCALARS:
            ct = SCALARS[t]
            self.c = [(p, ct)]
            if t == 'Bool':
                self.core = [f'var {v} = {p} != 0']
                self.cargs = [f'UInt8(1) if {n} else UInt8(0)']
            else:
                self.core = [f'var {v} = {p}']
                self.cargs = [n]
            self.marshal = t.lower()
        elif own in ('copyable', 'movable', 'data'):
            self.c = [(p, 'UInt64')]
            self.marshal = f'handle:{t}'
            if own == 'data':
                if not T.info[t].get('copy', True):
                    raise Unbindable(f'{t} is only movable and cannot be passed back')
                self.core = [f'var {v} = arena_get_{snake(t)}({p})']
                self.cargs = [f'{n}._h[].h']
            elif own == 'copyable':
                self.scoped = True
                self.core = [f'var {v} = p[].{T.table(t)}.ptr({p})[].copy()']
                self.cargs = [f'{n}._h[].h']
                self.session_ref = f'{n}._h[].session'
            else:
                self.scoped = True
                self.session_ref = f'{n}._h.session'
                self.cargs = [f'{n}._h.h']
                if self.conv == 'var':
                    self.core = [f'_ = p[].{T.table(t)}.index({p})']
                    self.take = [f'var {v} = p[].{T.table(t)}.take({p})']
                    self.cpost = [f'{n}._h.h = UInt64(0)']
                    self.use_suffix = '^'
                    self.marshal = f'consume:{t}'
                else:
                    self.core = [f'var {v} = p[].{T.table(t)}.ptr({p})']
                    self.use = f'{v}[]'
        elif base == 'Optional' and len(gen) == 1 and gen[0] == 'String':
            self.c = [(f'{p}_p', 'Int'), (f'{p}_n', 'Int')]
            self.core = [f'var {v} = opt_text({p}_p, {p}_n)']
            self.cpre = [f'var s_{n} = {n}.value() if {n} else String()']
            self.cargs = [f'Int(s_{n}.unsafe_ptr())', f's_{n}.byte_length() if {n} else -1']
            self.cpost = [f'_ = s_{n}^']
            self.marshal = 'optional:string'
        elif base == 'Optional' and len(gen) == 1 and T.own(gen[0]) in ('copyable', 'data'):
            e = gen[0]
            self.c = [(p, 'UInt64')]
            get = (f'arena_get_{snake(e)}({p})' if T.own(e) == 'data'
                   else f'p[].{T.table(e)}.ptr({p})[].copy()')
            self.scoped = T.own(e) == 'copyable'
            self.core = [f'var {v} = Optional[{e}](None)', f'if {p} != 0:', f'    {v} = Optional({get})']
            self.cargs = [f'{n}.value()._h[].h if {n} else UInt64(0)']
            self.marshal = f'optional:handle:{e}'
        elif base == 'List' and len(gen) == 1 and gen[0] == 'String':
            self.c = [(f'{p}_p', 'Int'), (f'{p}_n', 'Int')]
            self.core = [f'var {v} = strings({p}_p, {p}_n)']
            self.cpre = [f'var b_{n} = _encode_strings({n})']
            self.cargs = [f'Int(b_{n}.unsafe_ptr())', f'len(b_{n})']
            self.cpost = [f'_ = b_{n}^']
            self.marshal = 'list:string'
        elif base == 'List' and len(gen) == 1 and gen[0] == 'Int':
            self.c = [(f'{p}_p', 'Int'), (f'{p}_n', 'Int')]
            self.core = [f'var {v} = ints({p}_p, {p}_n)']
            self.cpre = [f'var w_{n} = List[UInt64](capacity=len({n}))', f'for x in {n}:', f'    w_{n}.append(UInt64(x))']
            self.cargs = [f'Int(w_{n}.unsafe_ptr())', f'len(w_{n})']
            self.cpost = [f'_ = w_{n}^']
            self.marshal = 'list:int'
        elif base in ('List', 'Optional') and len(gen) == 1 and (
                T.own(gen[0]) in ('copyable', 'data') or (base == 'Optional' and split_generic(gen[0])[0] == 'List'
                                                          and T.own(split_generic(gen[0])[1][0] or '') in ('copyable', 'data'))):
            optional = base == 'Optional'
            e = split_generic(gen[0])[1][0] if optional else gen[0]
            self.c = [(f'{p}_p', 'Int'), (f'{p}_n', 'Int')]
            get = (f'arena_get_{snake(e)}(h)' if T.own(e) == 'data' else f'p[].{T.table(e)}.ptr(h)[].copy()')
            self.scoped = T.own(e) == 'copyable'
            body = [f'var l_{n} = List[{e}]()', f'for h in words({p}_p, max({p}_n, 0)):', f'    l_{n}.append({get})']
            if optional:
                self.core = [f'var {v} = Optional[List[{e}]](None)', f'if {p}_n != -1:'] + ['    ' + b for b in body] + [f'    {v} = Optional(l_{n}^)']
                self.cpre = [f'var w_{n} = List[UInt64]()', f'if {n}:', f'    for x in {n}.value():', f'        w_{n}.append(x._h[].h)']
                self.cargs = [f'Int(w_{n}.unsafe_ptr())', f'len(w_{n}) if {n} else -1']
                self.marshal = f'optional:list:handle:{e}'
            else:
                self.core = body + [f'var {v} = l_{n}^']
                self.cpre = [f'var w_{n} = List[UInt64](capacity=len({n}))', f'for x in {n}:', f'    w_{n}.append(x._h[].h)']
                self.cargs = [f'Int(w_{n}.unsafe_ptr())', f'len(w_{n})']
                self.marshal = f'list:handle:{e}'
            self.cpost = [f'_ = w_{n}^']
        elif own == 'session' and self.conv != 'var':
            self.c = [(p, 'UInt64')]
            self.session_claim = True
            self.core = []
            self.use = f'{v}[].session'
            self.cargs = [f'{n}._s[].id']
            self.marshal = 'session'
        elif base == 'List' and len(gen) == 1 and split_generic(gen[0])[0] == 'List' and (
                split_generic(gen[0])[1] == ['Int'] or T.own(split_generic(gen[0])[1][0]) == 'copyable'):
            e = split_generic(gen[0])[1][0]
            self.c = [(f'{p}_p', 'Int'), (f'{p}_n', 'Int')]
            get = 'Int(h)' if e == 'Int' else f'p[].{T.table(e)}.ptr(h)[].copy()'
            self.scoped = e != 'Int'
            self.core = [f'var {v} = List[List[{e}]]()', f'for row in nested_words({p}_p, {p}_n):',
                         f'    var l = List[{e}]()', '    for h in row:', f'        l.append({get})', f'    {v}.append(l^)']
            item = 'UInt64(x)' if e == 'Int' else 'x._h[].h'
            self.cpre = [f'var w_{n} = List[UInt64]()', f'for row in {n}:', f'    w_{n}.append(UInt64(len(row)))',
                         '    for x in row:', f'        w_{n}.append({item})']
            self.cargs = [f'Int(w_{n}.unsafe_ptr())', f'len(w_{n})']
            self.cpost = [f'_ = w_{n}^']
            self.marshal = f'list:list:{"int" if e == "Int" else "handle:" + e}'
        elif base == 'List' and len(gen) == 1 and split_generic(gen[0])[0] == 'Tuple' and all(
                x == 'String' or T.own(x) == 'copyable' for x in split_generic(gen[0])[1]):
            comps = split_generic(gen[0])[1]
            self.core, self.cpre, self.cargs, self.cpost = [], [], [], []
            names = []
            for j, x in enumerate(comps):
                q = f'{p}_{j}'
                self.c += [(f'{q}_p', 'Int'), (f'{q}_n', 'Int')]
                if x == 'String':
                    self.core.append(f'var c{j}_{n} = strings({q}_p, {q}_n)')
                    self.cpre += [f'var l{j}_{n} = List[String]()', f'for x in {n}:', f'    l{j}_{n}.append(x[{j}])',
                                  f'var b{j}_{n} = _encode_strings(l{j}_{n})']
                    self.cargs += [f'Int(b{j}_{n}.unsafe_ptr())', f'len(b{j}_{n})']
                    self.cpost.append(f'_ = b{j}_{n}^')
                else:
                    self.scoped = True
                    self.core += [f'var c{j}_{n} = List[{x}]()', f'for h in words({q}_p, {q}_n):',
                                  f'    c{j}_{n}.append(p[].{T.table(x)}.ptr(h)[].copy())']
                    self.cpre += [f'var b{j}_{n} = List[UInt64]()', f'for x in {n}:', f'    b{j}_{n}.append(x[{j}]._h[].h)']
                    self.cargs += [f'Int(b{j}_{n}.unsafe_ptr())', f'len(b{j}_{n})']
                    self.cpost.append(f'_ = b{j}_{n}^')
                names.append(f'c{j}_{n}[i].copy()')
            first = [j for j, x in enumerate(comps) if x != 'String'][0]
            self.list_session = (n, f'{n}[0][{first}]._h[].session')
            self.core += [f'if {" or ".join(f"len(c{j}_{n}) != len(c0_{n})" for j in range(1, len(comps)))}:',
                          '    raise Fail.lib(LIB_SHAPE, "list components of different lengths")',
                          f'var {v} = List[{gen[0]}]()', f'for i in range(len(c0_{n})):',
                          f'    {v}.append(({", ".join(names)}))']
            self.marshal = 'list:tuple:' + ','.join('string' if x == 'String' else 'handle:' + x for x in comps)
        elif t == 'Budget' and self.conv == 'mut':
            self.c = [(p, 'Int')]
            self.pre = [f'var {v} = Budget(UInt64(0))', f'var g_{n} = False']
            self.core = [f'{v} = Budget(budget_in({p}))', f'g_{n} = True']
            self.after = [f'if g_{n}:', f'    budget_out({p}, {v}.remaining)']
            self.cargs = [f'Int(Pointer(to={n}.remaining))']
            self.marshal = 'budget'
            self.use = v
            return
        elif own == 'object':
            self.c = [(p, 'UInt64')]
            self.cargs = [f'{n}._h']
            if self.conv == 'var':
                self.take = [f'var {v} = obj_take_{snake(t)}({p})']
                self.marshal = f'consume:{t}'
                self.use = f'{v}^'
            else:
                self.obj_claim = True
                self.obj_shared = bool(T.info[t].get('shared')) and self.conv != 'mut'
                self.use = f'o_{n}[]'
                self.marshal = f'object:{t}'
            return
        elif base == 'Optional' and len(gen) == 1 and T.own(gen[0]) == 'object':
            e = gen[0]
            self.c = [(p, 'UInt64')]
            self.cargs = [f'{n}.value()._h if {n} else UInt64(0)']
            if self.conv == 'var':
                self.core = [f'var {v} = Optional[{e}](None)']
                self.take = [f'if {p} != 0:', f'    {v} = Optional(obj_take_{snake(e)}({p}))']
                self.marshal = f'optional:consume:{e}'
                self.use = f'{v}^'
                return
            # A borrowed `Optional[T]`: the facade needs the value inside an Optional, so the claimed object is
            # moved out of its allocation for the call and moved back after it, whatever the outcome.
            self.pre = [f'var {v} = Optional[{e}](None)', f'var o_{n} = 0']
            self.core = [f'if {p} != 0:', f'    o_{n} = Int(obj_claim_{snake(e)}({p}))',
                         f'    {v} = Optional(Pointer[{e}, MutAnyOrigin](unsafe_from_address=o_{n}).unsafe_take_pointee())']
            self.after = [f'if o_{n} != 0:',
                          f'    Pointer[{e}, MutAnyOrigin](unsafe_from_address=o_{n}).unsafe_write({v}.take())',
                          f'    obj_release_{snake(e)}({p})']
            self.marshal = f'optional:object:{e}'
            self.use = v
            return
        elif T.values.encodable(t):
            self.c = [(f'{p}_p', 'Int'), (f'{p}_n', 'Int')]
            self.core = [f'var r_{n} = Reader({p}_p, {p}_n)', f'var {v} = dec_{mangle(t)}(r_{n}, pa)', f'r_{n}.done()']
            self.scoped = bool(T.values.handles(t))
            self.cpre = [f'var w_{n} = _Writer()', f'_enc_{mangle(t)}(w_{n}, {n})']
            self.cargs = [f'w_{n}.address()', f'len(w_{n}.buf)']
            self.cpost = [f'_ = w_{n}^']
            self.marshal = f'value:{t}'
            self.value = t
        else:
            raise Unbindable(f'argument type {t}')
        if not self.use:
            self.use = v + getattr(self, 'use_suffix', '')
        if self.conv == 'var' and not self.use.endswith('^') and not self.use.endswith('[]'):
            self.use += '^'


class Result:
    def __init__(self, t, types, owner, index=0):
        self.t = types.resolve(t, owner)
        self.types = types
        self.c, self.core, self.cdecl, self.cvalue, self.marshal = [], [], [], '', ''
        self.reserve = []    # (table expression, count, arena?)
        self.index = index
        self.build()

    def build(self):
        t, T, i = self.t, self.types, self.index
        o = f'out_r{i}'
        r = f'r{i}'
        own = T.own(t)
        base, gen = split_generic(t)
        if t == 'String':
            self.c = [(f'{o}_p', 'Int'), (f'{o}_n', 'Int')]
            self.core = [f'give_bytes({{v}}, {o}_p, {o}_n)']
            self.cdecl = [f'var {r}_p = 0', f'var {r}_n = 0']
            self.couts = [f'Int(Pointer(to={r}_p))', f'Int(Pointer(to={r}_n))']
            self.cvalue = f'_take_string({r}_p, {r}_n)'
            self.marshal = 'string'
        elif base == 'Optional' and gen == ['String']:
            self.c = [(f'{o}_p', 'Int'), (f'{o}_n', 'Int')]
            self.core = [f'give_opt_bytes({{v}}, {o}_p, {o}_n)']
            self.cdecl = [f'var {r}_p = 0', f'var {r}_n = 0']
            self.couts = [f'Int(Pointer(to={r}_p))', f'Int(Pointer(to={r}_n))']
            self.cvalue = f'Optional[String](None) if {r}_n == -1 else Optional(_take_string({r}_p, {r}_n))'
            self.marshal = 'optional:string'
        elif t in SCALARS:
            ct = SCALARS[t]
            self.c = [(o, 'Int')]
            self.core = [f'store({o}, UInt8(1) if {{v}} else UInt8(0))'] if t == 'Bool' else [f'store({o}, {{v}})']
            self.cdecl = [f'var {r}: {ct} = 0']
            self.couts = [f'Int(Pointer(to={r}))']
            self.cvalue = f'{r} != 0' if t == 'Bool' else r
            self.marshal = t.lower()
        elif own == 'session':
            self.c = [(o, 'Int')]
            self.core = [f'store({o}, new_session({{v}}^))']
            self.cdecl = [f'var {r}: UInt64 = 0']
            self.couts = [f'Int(Pointer(to={r}))']
            self.cvalue = f'Session(_id={r})'
            self.marshal = 'session'
        elif own in ('copyable', 'movable', 'data'):
            self.c = [(o, 'Int')]
            if own == 'data':
                s = snake(t)
                self.core = [f'var h{i} = arena_put_{s}({{v}}^, True)', f'a_res_{s} -= 1', f'store({o}, h{i})']
            else:
                self.core = [f'store({o}, p[].put_{snake(t)}({{v}}^))']
            self.reserve = [(t, 1)]
            self.cdecl = [f'var {r}: UInt64 = 0']
            self.couts = [f'Int(Pointer(to={r}))']
            self.cvalue = (f'{t}(_handle={r})' if own == 'data' else f'{t}(_session={{session}}, _handle={r})')
            self.marshal = f'handle:{t}'
        elif base == 'Optional' and len(gen) == 1 and T.own(gen[0]) in ('copyable', 'data', 'movable'):
            e = gen[0]
            self.c = [(o, 'Int')]
            if T.own(e) == 'data':
                s = snake(e)
                self.core = [f'if {{v}}:', f'    var h{i} = arena_put_{s}({{v}}.take(), True)', f'    a_res_{s} -= 1',
                             f'    store({o}, h{i})', 'else:', f'    store({o}, UInt64(0))']
            else:
                self.core = [f'if {{v}}:', f'    store({o}, p[].put_{snake(e)}({{v}}.take()))', 'else:',
                             f'    store({o}, UInt64(0))']
            self.reserve = [(e, 1)]
            self.cdecl = [f'var {r}: UInt64 = 0']
            self.couts = [f'Int(Pointer(to={r}))']
            make = f'{e}(_handle={r})' if T.own(e) == 'data' else f'{e}(_session={{session}}, _handle={r})'
            self.cvalue = f'Optional[{e}](None) if {r} == 0 else Optional({make})'
            self.marshal = f'optional:handle:{e}'
        elif base == 'List' and gen == ['String']:
            self.c = [(f'{o}_p', 'Int'), (f'{o}_n', 'Int')]
            self.core = [f'give_strings({{v}}, {o}_p, {o}_n)']
            self.cdecl = [f'var {r}_p = 0', f'var {r}_n = 0']
            self.couts = [f'Int(Pointer(to={r}_p))', f'Int(Pointer(to={r}_n))']
            self.cvalue = f'_decode_strings({r}_p, {r}_n)'
            self.marshal = 'list:string'
        elif base == 'List' and gen == ['List[String]']:
            self.c = [(f'{o}_p', 'Int'), (f'{o}_n', 'Int')]
            self.core = [f'give_string_lists({{v}}, {o}_p, {o}_n)']
            self.cdecl = [f'var {r}_p = 0', f'var {r}_n = 0']
            self.couts = [f'Int(Pointer(to={r}_p))', f'Int(Pointer(to={r}_n))']
            self.cvalue = f'_decode_string_lists({r}_p, {r}_n)'
            self.marshal = 'list:list:string'
        elif base == 'List' and gen in (['Int'], ['UInt64'], ['UInt32']):
            self.c = [(f'{o}_p', 'Int'), (f'{o}_n', 'Int')]
            self.core = [f'var w{i} = List[UInt64]()', f'for x in {{v}}:', f'    w{i}.append(UInt64(x))',
                         f'give_words(w{i}, {o}_p, {o}_n)']
            self.cdecl = [f'var {r}_p = 0', f'var {r}_n = 0']
            self.couts = [f'Int(Pointer(to={r}_p))', f'Int(Pointer(to={r}_n))']
            self.cvalue = f'_decode_words_{gen[0].lower()}({r}_p, {r}_n)'
            self.marshal = f'list:{gen[0].lower()}'
        elif base == 'List' and len(gen) == 1 and T.own(gen[0]) in ('copyable', 'movable', 'data'):
            e = gen[0]
            self.c = [(f'{o}_p', 'Int'), (f'{o}_n', 'Int')]
            s = snake(e)
            if T.own(e) == 'data':
                self.core = [f'var w{i} = List[UInt64]()', 'try:', f'    for x in {{v}}:',
                             f'        var fr = a_res_{s} > 0', f'        var h = arena_put_{s}(x.copy(), fr)',
                             f'        if fr:', f'            a_res_{s} -= 1', f'        w{i}.append(h)',
                             'except f:', f'    for h in w{i}:', '        arena_release_handle(h)', '    raise f^',
                             f'give_words(w{i}, {o}_p, {o}_n)']
            elif T.own(e) == 'movable':
                self.core = [f'var w{i} = List[UInt64]()', f'{{v}}.reverse()', 'try:', f'    while len({{v}}):',
                             f'        w{i}.append(p[].put_{s}({{v}}.pop()))',
                             'except f:', f'    for h in w{i}:', '        try:', '            p[].release(h)',
                             '        except:', '            pass', '    raise f^',
                             f'give_words(w{i}, {o}_p, {o}_n)']
            else:
                self.core = [f'var w{i} = List[UInt64]()', 'try:', f'    for x in {{v}}:',
                             f'        w{i}.append(p[].put_{s}(x.copy()))',
                             'except f:', f'    for h in w{i}:', '        try:', '            p[].release(h)',
                             '        except:', '            pass', '    raise f^',
                             f'give_words(w{i}, {o}_p, {o}_n)']
            self.reserve = [(e, 'LIST_RESERVE')]
            self.cdecl = [f'var {r}_p = 0', f'var {r}_n = 0']
            self.couts = [f'Int(Pointer(to={r}_p))', f'Int(Pointer(to={r}_n))']
            if T.own(e) == 'data':
                self.cvalue = f'_decode_data_list[{e}]({r}_p, {r}_n)'
            else:
                self.cvalue = f'_decode_list[{e}]({{session}}, {r}_p, {r}_n)'
            self.marshal = f'list:handle:{e}'
        elif own == 'object':
            self.c = [(o, 'Int')]
            self.core = [f'store({o}, obj_put_{snake(t)}({{v}}^, True))']
            self.reserve = [(t, 1)]
            self.cdecl = [f'var {r}: UInt64 = 0']
            self.couts = [f'Int(Pointer(to={r}))']
            self.cvalue = f'{t}(_handle={r})'
            self.marshal = f'object:{t}'
        elif T.values.encodable(t):
            self.c = [(f'{o}_p', 'Int'), (f'{o}_n', 'Int')]
            self.handles = T.values.handles(t)
            data_handles = T.values.data_handles(t)
            if self.handles or data_handles:
                seed = [f'w{i}.set_data_reserve(K_{snake(h).upper()}, a_res_{snake(h)})' for h in data_handles]
                sync = [f'a_res_{snake(h)} = w{i}.remaining_data_reserve(K_{snake(h).upper()})' for h in data_handles]
                self.core = ([f'var w{i} = Writer()'] + seed + ['try:', f'    enc_{mangle(t)}(w{i}, {{v}}, pa)',
                             'except f:'] + ['    ' + l for l in sync] + [f'    rollback_writer(w{i}, pa)', '    raise f^']
                             + sync + [f'w{i}.give({o}_p, {o}_n)'])
            else:
                self.core = [f'var w{i} = Writer()', f'enc_{mangle(t)}(w{i}, {{v}}, pa)', f'w{i}.give({o}_p, {o}_n)']
            self.reserve = [(h, 'LIST_RESERVE') for h in self.handles + data_handles]
            self.cdecl = [f'var {r}_p = 0', f'var {r}_n = 0']
            self.couts = [f'Int(Pointer(to={r}_p))', f'Int(Pointer(to={r}_n))']
            self.cvalue = f'_take_{mangle(t)}({r}_p, {r}_n, {{optsession}})'
            self.marshal = f'value:{t}'
            self.value = t
        else:
            raise Unbindable(f'result type {t}')


# ---------------------------------------------------------------------------
# One bound overload


class Binding:
    def __init__(self, types, owner, fname, o, kind, cname, subst=None):
        self.types, self.owner, self.fname, self.o, self.kind, self.cname = types, owner, fname, o, kind, cname
        self.subst = subst or {}
        if self.subst:  # a generic method bound for one type: its parameters' types, then `method[Type](...)`
            o = dict(o, args=[dict(a, type=re.sub(r'\b(\w+)\b', lambda m: self.subst.get(m.group(1), m.group(1)),
                                                   a['type'])) for a in o['args']])
            self.o = o
        args = [a for a in o['args'] if a['convention'] != 'out']
        self.recv = None
        if args and args[0]['name'] == 'self':
            self.recv = args[0]
            args = args[1:]
        self.args = [Arg(a['name'], a['type'], a['convention'], a.get('default'), a['passingKind'] == 'kw', types, owner)
                     for a in args]
        self.raises = o['raises']
        ret = (o.get('returns') or {}).get('type')
        if fname == '__init__':
            ret = owner
        self.results = []
        if ret and ret != 'None':
            base, gen = split_generic(types.resolve(ret, owner))
            if base == 'Tuple':
                self.results = [Result(g, types, owner, i) for i, g in enumerate(gen)]
                self.tuple = True
            else:
                self.results = [Result(ret, types, owner)]
                self.tuple = False
        own = types.own(owner) if owner else None
        if own == 'record' and self.recv:
            raise Unbindable('record instance methods run in the client; only static methods cross the boundary')
        self.recv_own = own if self.recv else None
        self.error_type = 'StoreError' if (o.get('raisesDoc') or '').startswith('StoreError') else 'LibError'
        self.two_sessions = False
        self.optional_session = None
        sessions = [a for a in self.args if getattr(a, 'session_claim', False)]
        if len(sessions) == 2 and [a.name for a in sessions] == ['source', 'target'] and self.recv_own != 'session':
            # Two-session interpretation call: `source` and `target` are explicit Session arguments (may be the same).
            self.two_sessions = True
            for a in sessions:
                a.session_claim = False
                a.use = f'p_{a.name}[].session'
                a.session_ref = f'{a.name}._s'
            for a in self.args:
                if a.marshal.startswith('handle:') and types.own(a.t) == 'copyable':
                    box = 'p_target' if a.name.startswith('target_') else 'p_source'
                    sid = 'a_target' if a.name.startswith('target_') else 'a_source'
                    a.core = [f'err_s = {sid}', f'var v_{a.name} = {box}[].{types.table(a.t)}.ptr(a_{a.name})[].copy()']
                elif a.marshal.startswith('list:tuple:'):
                    comps = split_generic(split_generic(a.t)[1][0])[1]
                    if len(comps) == 2 and all(types.own(x) == 'copyable' for x in comps):
                        new_core = []
                        for line in a.core:
                            if f'c0_{a.name}.append(p[].' in line:
                                new_core.append('    err_s = a_source')
                                new_core.append(line.replace('p[].', 'p_source[].'))
                            elif f'c1_{a.name}.append(p[].' in line:
                                new_core.append('    err_s = a_target')
                                new_core.append(line.replace('p[].', 'p_target[].'))
                            else:
                                new_core.append(line)
                        a.core = new_core
                        a.list_session = None
                elif a.marshal.startswith('value:') and types.values.uses_two_session_codec(a.t):
                    a.core = [f'var r_{a.name} = Reader(a_{a.name}_p, a_{a.name}_n)',
                              f'var v_{a.name} = dec2_{mangle(a.t)}(r_{a.name}, b_source, b_target, a_source, a_target, err_s)',
                              f'r_{a.name}.done()']
                    a.two_session_value = True
            for r in self.results:
                r.core = [line.replace('p[].', 'p_target[].') for line in r.core]
        elif sessions and self.recv_own != 'session':
            # A session argument of a function or of another type's method is the call's session.
            # When the receiver is already session-owned (`copyable`/`movable`), keep the session
            # argument in the C signature and verify it matches the receiver's session (G6).
            if len(sessions) > 1:
                raise Unbindable('two session arguments outside a session method')
            a = sessions[0]
            a.session_claim = False
            a.use = 'p[].session'
            a.scoped = True
            if self.recv_own in ('copyable', 'movable'):
                a.session_match = True
            else:
                a.session_main = True
                a.c, a.cargs = [], []
                a.session_ref = f'{a.name}._s'
                a.marshal = 'scope:session'
        self.scoped = (not self.two_sessions) and (
            self.recv_own in ('session', 'copyable', 'movable') or any(a.scoped for a in self.args))
        if any(r.marshal.startswith('value:') and getattr(r, 'handles', None) for r in self.results) and not (
                self.scoped or self.two_sessions):
            raise Unbindable('a result holding session-owned values without a session')
        self.session_arg = None
        if self.two_sessions:
            self.session_arg = sessions[1]
        elif self.recv_own in ('session', 'copyable', 'movable'):
            self.session_arg = 'self'
        else:
            for a in self.args:
                if a.session_ref:
                    self.session_arg = a
                    break
            if self.scoped and not self.session_arg:
                lists = [a for a in self.args if getattr(a, 'list_session', None)]
                if lists:
                    self.session_arg = lists[0]
                    lists[0].session_ref = lists[0].list_session[1]
                    lists[0].cpre = [f'if len({lists[0].name}) == 0:',
                                     f'    raise LibError(LibErrorKind.SHAPE, "an empty {lists[0].name} names no session")'] + lists[0].cpre
                else:
                    found_opt = None
                    for a in self.args:
                        if a.marshal.startswith('value:') and types.own(a.t) == 'record':
                            for fn, ft in types.records[a.t]['fields']:
                                fb, fg = split_generic(ft)
                                if fb == 'List' and len(fg) == 1 and types.own(fg[0]) == 'copyable':
                                    found_opt = (a, fn)
                                    break
                        if found_opt:
                            break
                    if not found_opt:
                        raise Unbindable('its session comes only from a list or optional argument')
                    self.optional_session = found_opt
        for r in self.results:
            if not (self.scoped or self.two_sessions) and types.own(
                    split_generic(r.t)[1][0] if split_generic(r.t)[1] else r.t) in ('copyable', 'movable'):
                raise Unbindable('a session-owned result without a session-owned input')
        self.exclusive_call = (f'{owner}.{fname}' if owner else fname) in types.exclusive or fname in types.exclusive
        if self.exclusive_call:
            for a in self.args:
                if a.obj_claim:
                    a.obj_shared = False
        movables = [a for a in self.args if types.own(a.t) == 'movable']
        self.alias_checks = []
        if self.recv_own == 'movable':
            self.alias_checks += [a for a in movables if a.t == owner]

        def _obj_base(t):
            b, g = split_generic(t)
            return g[0] if b == 'Optional' and len(g) == 1 else t

        objs = [a for a in self.args if a.obj_claim or (
                a.marshal.startswith(('consume:', 'optional:consume:', 'optional:object:'))
                and types.own(_obj_base(a.t)) == 'object')]
        self.object_pairs = [
            (x, y) for i, x in enumerate(objs) for y in objs[i + 1:]
            if _obj_base(x.t) == _obj_base(y.t)
            and not (getattr(x, 'obj_shared', False) and getattr(y, 'obj_shared', False))
        ]
        if self.recv_own == 'object':
            recv_is_shared = (bool(types.info[owner].get('shared')) and self.recv.get('convention') != 'mut'
                              and not self.exclusive_call)
            self.object_pairs += [
                ('self', a) for a in objs
                if _obj_base(a.t) == owner and not (recv_is_shared and getattr(a, 'obj_shared', False))
            ]
        named = [owner] if owner else []
        named += [a.t for a in self.args] + [r.t for r in self.results]
        self.variant = ('store' if any(types.store(x) for x in named)
                        else types.packages.get(owner or fname, ('judgment', 'default'))[1])
        self.exact = any(types.exact(x) for x in named if x)

    # -- the core shim

    def c_params(self):
        ps = []
        if self.scoped:
            ps.append(('s', 'UInt64'))
        if self.recv and self.recv_own != 'session':
            ps.append(('self_h', 'UInt64'))
        for a in self.args:
            ps += a.c
        for r in self.results:
            ps += r.c
        ps.append(('err', 'Int'))
        return ps

    def call_expr(self):
        args = []
        for a in self.args:
            args.append(f'{a.name}={a.use}' if a.kw else a.use)
        name = self.fname
        if self.kind == 'function':
            return f'{name}({", ".join(args)})'
        if self.fname == '__init__':
            return f'{self.owner}({", ".join(args)})'
        if self.recv is None:
            return f'{self.owner}.{name}({", ".join(args)})'
        if self.recv_own == 'session':
            target = 'p[].session'
        elif self.recv_own == 'data':
            target = 'recv'
        else:
            target = 'recv[]'
        if self.subst:
            name += '[' + ', '.join(self.subst.values()) + ']'
        if name in ('__and__', '__or__', '__eq__', '__ne__', '__lt__', '__le__', '__gt__', '__ge__', '__add__',
                    '__sub__', '__mul__'):
            return f'{target}.{name}({", ".join(args)})'
        return f'{target}.{name}({", ".join(args)})'

    def core_code(self):
        T = self.types
        lines = ['@export', f'def {self.cname}({", ".join(f"{n}: {t}" for n, t in self.c_params())}) abi("C") -> Int32:',
                 f'    """`{self.signature()}`."""']
        body = []
        recv_shared = (self.recv_own == 'object' and bool(T.info[self.owner].get('shared'))
                       and self.recv.get('convention') != 'mut' and not self.exclusive_call)
        if self.recv and self.recv_own in ('copyable', 'movable'):
            body.append(f'var recv = p[].{T.table(self.owner)}.ptr(self_h)')
            for a in self.args:
                if getattr(a, 'session_match', False):
                    body += [f'if a_{a.name} != s:',
                             f'    var chk_{a.name} = open_session(a_{a.name})',
                             f'    if chk_{a.name} <= 0:',
                             f'        raise Fail(Int32(-chk_{a.name}), "the argument session")',
                             f'    leave(a_{a.name})',
                             '    raise Fail.lib(LIB_WRONG_KERNEL, "another session\'s handle")']
        for a in self.args:
            body += a.core
        if self.recv and self.recv_own == 'data':
            body.append(f'var recv = arena_get_{snake(self.owner)}(self_h)')
        elif self.recv and self.recv_own == 'object':
            claim_fn = f'obj_claim_shared_{snake(self.owner)}' if recv_shared else f'obj_claim_{snake(self.owner)}'
            body = [f'var recv = {claim_fn}(self_h)', 'c_self = True'] + body
        for a in self.args:
            if a.obj_claim:
                claim_fn = f'obj_claim_shared_{snake(a.t)}' if a.obj_shared else f'obj_claim_{snake(a.t)}'
                body = [f'var o_{a.name} = {claim_fn}(a_{a.name})', f'c_{a.name} = True'] + body
        for x, y in self.object_pairs:
            hx = 'self_h' if x == 'self' else f'a_{x.name}'
            body = [f'if {hx} != 0 and {hx} == a_{y.name}:',
                    '    raise Fail.lib(LIB_SHAPE, "the same object twice in one call")'] + body
        for a in self.alias_checks:
            body.append(f'if a_{a.name} == self_h:')
            body.append('    raise Fail.lib(LIB_SHAPE, "the same object is both the receiver and an argument")')
        reserves = []
        for r in self.results:
            for t, n in r.reserve:
                reserves.append((t, n))
        for t, n in reserves:
            if T.own(t) == 'data':
                body.append(f'arena_reserve_{snake(t)}({n})')
                body.append(f'a_res_{snake(t)} += {n}')
            elif T.own(t) == 'object':
                body.append(f'obj_reserve_{snake(t)}({n})')
                body.append(f'o_res_{snake(t)} += {n}')
            else:
                box = 'p_target' if self.two_sessions else 'p'
                body.append(f'{box}[].{T.table(t)}.reserve({n})')
        for a in self.args:
            body += a.take
        call = self.call_expr()
        var_args = [a for a in self.args if a.variadic]
        if var_args:
            va = var_args[0]
            fixed = [a for a in self.args if not a.variadic]
            rt = self.results[0].t if self.results else None
            body.append(f'var r: {rt}' if rt else 'pass')
            for k in range(VARIADIC_MAX + 1):
                items = [a.use for a in fixed] + [f'v_{va.name}[{i}]' for i in range(k)]
                target = call.split('(')[0]
                body.append(f'{"if" if k == 0 else "elif"} len(v_{va.name}) == {k}:')
                body.append(f'    {"r = " if rt else ""}{target}({", ".join(items)})')
            body.append('else:')
            body.append(f'    raise Fail.lib(LIB_SHAPE, "more than {VARIADIC_MAX} variadic arguments through the core")')
            body += [l.replace('{v}', 'r') for l in self.results[0].core] if self.results else []
        elif self.error_type == 'StoreError':
            # The Store raises `StoreError`: the shim keeps its kind, message and offset (`store_fail`).
            rt = self.results[0].t if self.results else None
            if rt:
                body.append(f'var r: {rt}')
            body += ['try:', f'    {"r = " if rt else ""}{call}', 'except e:', '    raise store_fail(e)']
            if rt:
                body += [l.replace('{v}', 'r') for l in self.results[0].core]
        elif not self.results:
            body.append(f'{call}')
        elif self.tuple:
            body.append(f'var r = {call}')
            if all(r.marshal.startswith('handle:') and T.own(r.t) in ('copyable', 'movable') for r in self.results):
                box = 'p_target' if self.two_sessions else 'p'
                body.append('var _th = List[UInt64]()')
                body.append('try:')
                for i, r in enumerate(self.results):
                    body.append(f'    var r_{i} = r[{i}].copy()')
                    body.append(f'    _th.append({box}[].put_{snake(r.t)}(r_{i}^))')
                body.append('except f:')
                body.append('    for h in _th:')
                body.append('        try:')
                body.append(f'            {box}[].release(h)')
                body.append('        except:')
                body.append('            pass')
                body.append('    raise f^')
                for i in range(len(self.results)):
                    body.append(f'store(out_r{i}, _th[{i}])')
            else:
                for i, r in enumerate(self.results):
                    body.append(f'var r_{i} = r[{i}].copy()')
                    body += [l.replace('{v}', f'r_{i}') for l in r.core]
        else:
            body.append(f'var r = {call}')
            body += [l.replace('{v}', 'r') for l in self.results[0].core]
        arena_res = sorted({t for t, _ in reserves if T.own(t) == 'data'})
        obj_res = sorted({t for t, _ in reserves if T.own(t) == 'object'})
        tables = sorted({t for t, _ in reserves if T.own(t) not in ('data', 'object')})
        out = []
        uses_values = any(a.marshal.startswith('value:') for a in self.args) or any(
            r.marshal.startswith('value:') for r in self.results)
        if self.two_sessions:
            out += ['    var b_source = open_session(a_source)', '    if b_source <= 0:',
                    '        return Int32(-b_source)',
                    '    var same_session = a_target == a_source',
                    '    var b_target = b_source',
                    '    if not same_session:',
                    '        b_target = open_session(a_target)',
                    '        if b_target <= 0:',
                    '            leave(a_source)',
                    '            return Int32(-b_target)',
                    '    var p_source = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_source)',
                    '    var p_target = Pointer[Box, MutAnyOrigin](unsafe_from_address=b_target)',
                    '    var err_s = a_source']
        elif self.optional_session:
            out += ['    var pa = 0',
                    '    if s != 0:',
                    '        var b = open_session(s)',
                    '        if b <= 0:',
                    '            return Int32(-b)',
                    '        pa = b']
        elif self.scoped:
            out += ['    var b = open_session(s)', '    if b <= 0:', '        return Int32(-b)',
                    '    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)']
            if uses_values:
                out.append('    var pa = b')
        elif uses_values:
            out.append('    var pa = 0  # no session: the values hold no handles')
        for t in obj_res:
            out.append(f'    var o_res_{snake(t)} = 0')
        if self.recv_own == 'object':
            out.append('    var c_self = False')
        for a in self.args:
            if a.obj_claim:
                out.append(f'    var c_{a.name} = False')
            out += ['    ' + x for x in a.pre]
        for t in tables:
            box = 'p_target' if self.two_sessions else 'p'
            out.append(f'    var res_{snake(t)} = {box}[].{T.table(t)}.reserved')
        for t in arena_res:
            out.append(f'    var a_res_{snake(t)} = 0')
        claims = [a for a in self.args if getattr(a, 'session_claim', False)]
        for a in claims:
            out.append(f'    var c_{a.name} = 0')
        out.append('    var status = OK')
        out.append('    try:')
        for a in claims:
            out += [f'        if a_{a.name} == s:',
                    '            raise Fail.lib(LIB_SHAPE, "the same session is both the receiver and an argument")',
                    f'        c_{a.name} = open_session(a_{a.name})',
                    f'        if c_{a.name} <= 0:',
                    f'            raise Fail(Int32(-c_{a.name}), "the argument session")',
                    f'        var v_{a.name} = Pointer[Box, MutAnyOrigin](unsafe_from_address=c_{a.name})']
        out.append('        fail_context()')
        out += ['        ' + l for l in body]
        out.append('    except f:')
        if self.two_sessions:
            out.append('        status = report(f, err, err_s)')
        elif self.scoped:
            out.append('        status = report(f, err, s)')
        else:
            out.append('        status = report(f, err)')
        for a in claims:
            out += [f'    if c_{a.name} > 0:', f'        leave(a_{a.name})']
        for a in self.args:
            out += ['    ' + x for x in a.after]
            if a.obj_claim:
                rel_fn = f'obj_release_shared_{snake(a.t)}' if a.obj_shared else f'obj_release_{snake(a.t)}'
                out += [f'    if c_{a.name}:', f'        {rel_fn}(a_{a.name})']
        if self.recv_own == 'object':
            rel_fn = f'obj_release_shared_{snake(self.owner)}' if recv_shared else f'obj_release_{snake(self.owner)}'
            out += ['    if c_self:', f'        {rel_fn}(self_h)']
        for t in obj_res:
            out.append(f'    obj_unreserve_{snake(t)}(o_res_{snake(t)})')
        for t in tables:
            box = 'p_target' if self.two_sessions else 'p'
            out.append(f'    {box}[].{T.table(t)}.reserved = res_{snake(t)}')
        for t in arena_res:
            out.append(f'    arena_unreserve_{snake(t)}(a_res_{snake(t)})')
        if self.two_sessions:
            out += ['    if not same_session:', '        leave(a_target)', '    leave(a_source)']
        elif self.optional_session:
            out += ['    if s != 0:', '        leave(s)']
        elif self.scoped:
            out.append('    leave(s)')
        out.append('    return status')
        return '\n'.join(lines + out) + '\n'

    # -- the client method

    def signature(self):
        return self.o['signature'].replace('`', "'")

    def client_params(self):
        ps = []
        kw_started = False
        for a in self.args:
            if a.kw and not kw_started:
                ps.append('*')
                kw_started = True
            conv = 'var ' if a.conv == 'var' else ('mut ' if a.conv == 'mut' else '')
            default = a.default
            m = re.fullmatch(r'(\w+)\(\)', default or '')
            if m and a.t.startswith(m.group(1) + '['):
                default = f'{a.t}()'
            elif default is not None and (self.types.values.encodable(a.t) or self.types.own(a.t) == 'object'
                                          or a.t.startswith('Optional[')):
                default = values.translate_default(default, a.t, self.types)[0]
            d = f' = {default}' if default is not None else ''
            star = '*' if a.variadic else ''
            ps.append(f'{conv}{star}{a.name}: {a.mtype_client()}{d}')
        return ps

    def session_expr(self):
        """The client expression of the call's session (an ArcPointer[_SessionRef])."""
        own = self.recv_own
        if self.session_arg == 'self':
            return {'session': 'self._s', 'copyable': 'self._h[].session', 'movable': 'self._h.session'}[own]
        return self.session_arg.session_ref

    def client_code(self, indent):
        T = self.types
        pre, cargs, post = [], [], []
        if self.optional_session:
            oa, ofield = self.optional_session
            pre.append(f'var opt_s = {oa.name}.{ofield}[0]._h[].session[].id if len({oa.name}.{ofield}) else UInt64(0)')
            cargs.append('opt_s')
        elif self.scoped:
            cargs.append(f'{self.session_expr()}[].id')
        if self.recv and self.recv_own != 'session':
            cargs.append({'copyable': 'self._h[].h', 'movable': 'self._h.h', 'data': 'self._h[].h',
                          'object': 'self._h'}[self.recv_own])
        for a in self.args:
            pre += a.cpre
            cargs += a.cargs
            post += a.cpost
        decls, outs = [], []
        for r in self.results:
            decls += r.cdecl
            outs += r.couts
        cargs += outs
        cargs.append('Int(Pointer(to=err))')
        check = ('_check_store' if self.error_type == 'StoreError' else '_check') if self.raises else '_check_or_abort'
        has_sess = (self.scoped and not self.optional_session) or self.two_sessions
        sess = self.session_expr() if has_sess else ''
        opt = f'Optional[ArcPointer[_SessionRef]]({sess})' if has_sess else 'Optional[ArcPointer[_SessionRef]](None)'
        values = [r.cvalue.replace('{session}', sess).replace('{optsession}', opt) for r in self.results]
        L = ['var err = 0'] + pre + decls
        if not self.recv and not any(a.marshal.startswith(('handle', 'consume', 'session', 'list:handle', 'optional:handle',
                                                            'list:tuple', 'list:list:handle', 'scope:', 'object:',
                                                            'optional:consume:', 'optional:object:')) for a in self.args):
            L.insert(0, '_ensure_core()' if self.raises and self.error_type == 'LibError' else
                     'try:\n' + ' ' * indent + '    _ensure_core()\n' + ' ' * indent + 'except e:\n' + ' ' * indent
                     + '    abort(String(e))')
        if self.raises:
            sym = '_sym_store' if self.error_type == 'StoreError' else '_sym'
            L.append(f'var status = {sym}["{self.cname}", Int32]()({", ".join(cargs)})')
        else:
            # The facade declares it non-raising: a busy session is waited for (BUSY changes nothing).
            L.append(f'var status = _sym_or_abort["{self.cname}", Int32]()({", ".join(cargs)})')
            L.append('while status == BUSY_STATUS:')
            L.append('    _ = external_call["sched_yield", Int32]()')
            L.append(f'    status = _sym_or_abort["{self.cname}", Int32]()({", ".join(cargs)})')
        L += post
        L.append(f'{check}(status, err)')
        if self.fname == '__init__':
            own = T.own(self.owner)
            r = self.results[0]
            hv = r.cvalue.replace('{session}', sess)
            if own == 'session':
                L.append('self._s = ArcPointer(_SessionRef(r0))')
            elif own == 'data':
                L.append('self._h = ArcPointer(_DataHandle(r0))')
            elif own == 'object':
                L.append('self._h = r0')
            elif own == 'copyable':
                L.append(f'self._h = ArcPointer(_Handle({sess}, r0))')
            else:
                L.append(f'self._h = _Handle({sess}, r0)')
        elif len(values) == 1:
            L.append(f'return {values[0]}')
        elif len(values) > 1:
            L.append(f'return ({", ".join(values)})')
        pad = ' ' * indent
        return '\n'.join(pad + l for l in L)


def _client_type(arg_mtype_resolved):
    return arg_mtype_resolved


Arg.mtype_client = lambda self: self.t


# ---------------------------------------------------------------------------
# Collection


def _declared(doc, name):
    return [s for s in doc.get('structs', []) + doc.get('functions', []) if s['name'] == name]


def _alias_target(doc, name):
    for a in doc.get('aliases', []):
        if a['name'] == name and re.fullmatch(r'\w+', a.get('value') or ''):
            return a['value']
    return None


def find_declaration(package, name, exports, docs):
    """A name's declaration in a package: (declaration, the struct a `comptime name = Target` alias names, or None).

    The module is the one the package's `__init__.mojo` imports the name from. A name the package does not import
    by name must be declared in exactly one listed module: one declared twice is refused, never resolved by module
    order. A facade name exported as an alias of a struct is followed to that struct, so a module may export
    either way.
    """
    modules = [m for pk, m in docs if pk == package]
    module = exports.get(name)
    if module is not None:
        if (package, module) not in docs:
            raise SystemExit(f'{package}.{name}: its package imports it from {module}, which the manifest\'s '
                             'modules do not list')
        candidates = [module]
    else:
        candidates = [m for m in modules if _declared(docs[(package, m)], name)
                      or _alias_target(docs[(package, m)], name)]
        if len(candidates) > 1:
            raise SystemExit(f'{package}.{name}: declared in several modules ({", ".join(candidates)}); import it '
                             f'by name in {package}/__init__.mojo')
    for m in candidates:
        doc = docs[(package, m)]
        found = _declared(doc, name)
        if found:
            return found[0], None
        target = _alias_target(doc, name)
        if target:
            hits = [s for mm in modules for s in _declared(docs[(package, mm)], target)]
            if len(hits) != 1:
                raise SystemExit(f'{package}.{name}: an alias of {target}, which {len(hits)} listed modules declare')
            return hits[0], target
    return None, None


def collect(manifest):
    """The names in scope, their declarations (from `mojo doc`), the module aliases, and every parsed module."""
    text = (ROOT / 'src' / 'judgment' / '__init__.mojo').read_text()
    shell_names = _imports(text, 'judgment_shell')
    names = facade_names()
    packages = manifest['source'].get('packages', {})
    jobs = [('judgment_shell', m) for m in manifest['source']['modules']]
    jobs += [(pk, m) for pk, info in packages.items() for m in info['modules']]
    docs = {}
    with ThreadPoolExecutor(2) as pool:
        for job, d in zip(jobs, pool.map(lambda j: doc_json(j[1], j[0]), jobs)):
            docs[job] = d
    aliases, decls = {}, {}
    for d in docs.values():
        for a in d.get('aliases', []):
            if a.get('value') and re.fullmatch(r'\w+', a['value']):
                aliases[a['name']] = a['value']
    followed = {}

    def look_up(package, name, exports):
        decl, target = find_declaration(package, name, exports, docs)
        if decl is not None:
            decls[name] = decl
            if target:
                followed[name] = target

    shell_exports = package_exports('judgment_shell')
    for n in shell_names + sorted(manifest.get('methods', {})):
        look_up('judgment_shell', n, shell_exports)
    types = manifest['types']
    for pk, info in packages.items():
        names += [n for n in info.get('names', []) if n not in names]
        exports = package_exports(pk)
        want = {n for n in names if n not in decls} | set(info.get('names', []))
        want |= {n for n, i in types.items() if i.get('package') == pk and not i.get('custom')}
        for n in sorted(want):
            if n in exports:
                look_up(pk, n, exports)
    # A facade name that aliases a struct keeps its name: types spelled with the struct's name resolve to it.
    for name, target in followed.items():
        aliases.pop(name, None)
        aliases[target] = name
    missing = set(names) - set(decls)
    missing |= {n for n, i in types.items() if i['ownership'] in ('record', 'object') and not i.get('custom')
                and n not in decls}
    if missing:
        raise SystemExit(f'names not found in the manifest modules: {sorted(missing)}')
    return names, decls, aliases, docs


def records_of(types, decls, docs):
    """Each record's fields, constructor parameters, constants and traits, from its declaration."""
    out = {}
    for name, info in types.info.items():
        if info['ownership'] != 'record':
            continue
        if info.get('custom'):
            out[name] = {'fields': CUSTOM_FIELDS[name], 'init': None, 'constants': [], 'traits': CUSTOM_TRAITS[name]}
            continue
        d = decls[name]
        if 'code_constants' in info:
            codes = info['code_constants']
            if not 1 <= len(codes) <= 256 or len(set(codes)) != len(codes):
                raise SystemExit(f'{name}: code_constants must be distinct byte-code names')
            if codes != [a['name'] for a in d.get('aliases', [])]:
                raise SystemExit(f'{name}: native constants differ from the stable code record')
            out[name] = {'fields': [('code', 'UInt8')], 'init': None,
                         'constants': [(n, f'{name}({i})') for i, n in enumerate(codes)],
                         'traits': [x['name'] for x in d['parentTraits']]}
            continue
        fields = [(f['name'], types.resolve(f['type'], name)) for f in d.get('fields', []) if not f['name'].startswith('_')]
        if len(fields) != len(d.get('fields', [])):
            raise SystemExit(f'{name}: a record with private fields')
        init = None
        for f in d['functions']:
            if f['name'] == '__init__':
                for o in f['overloads']:
                    args = [a for a in o['args'] if a['convention'] != 'out' and a['name'] != 'self']
                    if internal('__init__', o) or any(a['passingKind'] == 'kw' and a['name'] == 'copy' for a in args):
                        continue
                    init = [{'name': a['name'], 'type': types.resolve(a['type'], name), 'default': a.get('default'),
                             'conv': a['convention']} for a in args]
        if init is not None and [(a['name'], a['type']) for a in init] != fields:
            raise SystemExit(f'{name}: its constructor parameters are not its fields in order')
        constants = []
        for a in d.get('aliases', []):
            v = a.get('value') or ''
            m = re.fullmatch(rf'{name}\.(\w+)', v)
            if m:  # a constant defined as another module's: take that module's value
                for dd in docs.values():
                    for s in dd.get('structs', []):
                        if s['name'] == name and s is not d:
                            for b in s.get('aliases', []):
                                if b['name'] == m.group(1) and not re.fullmatch(rf'{name}\.\w+', b.get('value') or ''):
                                    v = b['value']
            constants.append((a['name'], v))
        out[name] = {'fields': fields, 'init': init, 'constants': constants,
                     'traits': [x['name'] for x in d['parentTraits']]}
    return out


CUSTOM_FIELDS = {
    'ComplexBall': [('real_mid', 'Rational'), ('real_rad', 'Rational'), ('imag_mid', 'Rational'), ('imag_rad', 'Rational')],
    'LiteralValue': [],
    'PolyTerm': [('monomial', 'List[Tuple[Int64, UInt32]]'), ('coefficient', 'Rational')],
    'PolyValue': [('terms', 'List[PolyTerm]')],
}
"""The clients' view of the custom records (their codecs are `jd_values.mojo`'s)."""
CUSTOM_TRAITS = {'ComplexBall': ['Copyable'], 'LiteralValue': ['Copyable', 'Writable'],
                 'PolyTerm': ['Copyable', 'Equatable', 'Writable'], 'PolyValue': ['Copyable', 'Equatable', 'Writable']}


INTERNAL_ARG = re.compile(r'(^_|\b_\w|ArcPointer|^Dag(?!Expr|Step|Fact|Type))')


def internal(fname, o):
    """An internal constructor: one taking private state, or documented as internal."""
    args = [a for a in o['args'] if a['convention'] != 'out' and a['name'] != 'self']
    return fname == '__init__' and (any(INTERNAL_ARG.search(a['type']) for a in args)
                                    or o.get('summary', '').startswith('Internal')
                                    or 'Internal' in (o.get('description') or '')[:60])


def overload_key(owner, fname, o, types):
    args = [a for a in o['args'] if a['convention'] != 'out' and a['name'] != 'self']
    return f'{owner + "." if owner else ""}{fname}({", ".join(("*" if a["name"].startswith("*") else "") + types.resolve(a["type"], owner) for a in args)})'


def plan(manifest):
    names, decls, aliases, docs = collect(manifest)
    types = Types(manifest, aliases)
    records = records_of(types, decls, docs)
    types.values = values.Values(types, records)
    types.records = records
    skip = manifest.get('skip', {})
    cnames = manifest.get('names', {})
    mono = manifest.get('monomorphize', {})
    bound, skipped, problems = [], [], []
    seen_keys = set()
    extra = manifest.get('methods', {})
    for name in list(names) + sorted(extra):
        d = decls[name]
        if d['kind'] == 'struct':
            if types.own(name) is None:
                problems.append(f'{name}: in scope but has no ownership in [types]')
                continue
            groups = [(name, f) for f in d['functions']]
        else:
            groups = [(None, d)]
        for owner, f in groups:
            fname = f['name']
            if name in extra and name not in names and fname not in extra[name]:
                continue
            public = not fname.startswith('_') or (fname.startswith('__') and fname.endswith('__'))
            if not public or fname in ('__copyinit__', '__moveinit__', '__del__', '__deinit__'):
                continue
            overloads = f['overloads']
            for o in overloads:
                key = overload_key(owner, fname, o, types)
                seen_keys.add(key)
                args = [a for a in o['args'] if a['convention'] != 'out' and a['name'] != 'self']
                if owner and types.own(owner) == 'record' and fname not in extra.get(owner, []):
                    # A record is a value the clients hold: its constructor and comparison run in the client,
                    # and its text comes from the core (one shim decodes it and writes it).
                    if 'code_constants' in types.info[owner] and internal(fname, o):
                        skipped.append((key, 'internal constructor (rule)'))
                    elif 'code_constants' in types.info[owner] and fname == '__init__':
                        skipped.append((key, 'native checked constructor; foreign code records are validated on core decode'))
                    elif fname == 'write_to':
                        bound.append(('record_write', owner, key, o))
                    elif fname in ('__init__', '__eq__', '__ne__') and not any(
                            a['passingKind'] == 'kw' and a['name'] == 'copy' for a in args):
                        bound.append(('record', owner, key, o))
                    elif 'code_constants' in types.info[owner]:
                        skipped.append((key, 'native closed-code API; foreign records use checked core decoding'))
                    else:
                        skipped.append((key, 'a record copy; the clients copy records by value'))
                    continue
                if fname == 'write_to':
                    bound.append(('write', owner, key, o))
                    continue
                if internal(fname, o):
                    skipped.append((key, 'internal constructor (rule)'))
                    continue
                if key in skip:
                    skipped.append((key, skip[key]))
                    continue
                base = f'jd_{snake(owner) + "_" if owner else ""}{OPERATORS.get(fname, fname.strip("_"))}'
                if sum(1 for x in overloads if not internal(fname, x)) > 1:
                    suffix = '_'.join(snake(re.sub(r'\W+', '_', types.resolve(a['type'], owner))).replace('__', '_')
                                      for a in args) or 'none'
                    base = f'{base}_{suffix}'.replace('__', '_').rstrip('_')
                cname = cnames.get(key, base)
                substitutions = mono.get(key)
                if not isinstance(substitutions, list):
                    substitutions = [substitutions]
                for index, subst in enumerate(substitutions):
                    # Preserve existing ABI keys and symbols for the first specialization.
                    # Further ones have concrete keys; source_key links them to the generic declaration.
                    concrete = re.sub(r'\b(\w+)\b', lambda m: (subst or {}).get(m.group(1), m.group(1)), key)
                    bound_key = concrete if index else key
                    symbol = cname + ('_' + '_'.join(snake(t) for t in subst.values()) if index else '')
                    try:
                        b = Binding(types, owner, fname, o, 'method' if owner else 'function', symbol, subst)
                        b.source_key = key
                        bound.append(('bind', owner, bound_key, b))
                    except Unbindable as e:
                        problems.append(f'{bound_key}: no binding ({e}); bind it or add it to [skip] with a reason')
    for key in list(skip) + list(cnames) + list(mono):
        if key not in seen_keys:
            problems.append(f'{key}: named in the manifest but not a public overload in scope')
    # Records that facade signatures use but that are not themselves in scope: their constructors are the clients'.
    for name, info in types.info.items():
        if info['ownership'] == 'record' and name not in names and not info.get('custom'):
            for f in decls[name]['functions']:
                for o in f['overloads']:
                    args = [a for a in o['args'] if a['convention'] != 'out' and a['name'] != 'self']
                    if f['name'] == 'write_to':
                        bound.append(('record_write', name, overload_key(name, 'write_to', o, types), o))
                    elif f['name'] in ('__init__', '__eq__', '__ne__') and not internal(f['name'], o) and not any(
                            a['passingKind'] == 'kw' and a['name'] == 'copy' for a in args):
                        bound.append(('record', name, overload_key(name, f['name'], o, types), o))
        elif info['ownership'] == 'record' and info.get('custom') and 'Writable' in records[name]['traits']:
            bound.append(('record_write', name, f'{name}.write_to', None))
    cn = {}
    for kind, owner, key, b in bound:
        if kind == 'bind':
            if b.cname in cn:
                problems.append(f'{key}: C name {b.cname} also used by {cn[b.cname]}; set one in [names]')
            cn[b.cname] = key
    return types, names, decls, bound, skipped, problems


# ---------------------------------------------------------------------------
# Emission


def item_variant(types, kind, owner, b):
    """The core variant an emitted item belongs to."""
    if kind == 'bind':
        return b.variant
    return 'store' if owner and types.store(owner) else 'default'


def core_header(types, names, bound, variant):
    """The imports of a generated core module of `variant`."""
    T = types
    fn_names = {b.fname for k, o, key, b in bound if k == 'bind' and b.kind == 'function'
                and (variant == 'store' or b.variant != 'store')}
    package_functions = {n: T.packages[n][0] for n in fn_names if n in T.packages}
    fn_names -= package_functions.keys()
    facade = sorted({n for n in T.info if n in names and T.info[n].get('variant') != 'store'} | set(fn_names))
    opaque = sorted(n for n, i in T.info.items() if i.get('opaque'))
    by_package = {}
    for n, pk in package_functions.items():
        by_package.setdefault(pk, []).append(n)
    for n, i in T.info.items():
        pk = i.get('package')
        if pk and n not in facade and (variant == 'store' or i.get('variant') != 'store'):
            by_package.setdefault(pk, []).append(n)
    lines = ['from std.atomic import Atomic', 'from std.ffi import _Global', 'from std.memory import alloc',
             'from std.os import abort', 'from std.sys import get_defined_string', '',
             'from apn_mojo import Integer, Rational',
             f'from judgment import {", ".join(facade)}',
             f'from judgment_shell import {", ".join(opaque)}']
    for pk in sorted(by_package):
        extra = ['StoreError'] if pk == 'judgment_store' else []
        lines.append(f'from {pk} import {", ".join(sorted(by_package[pk]) + extra)}')
    lines += ['from termbank import Budget', 'from jd_runtime import *', 'from jd_values import *']
    return lines


def object_table(T, n):
    s = snake(n)
    return ['', '', f'def _obj_init_{s}() -> Objects[{n}]:', f'    return Objects[{n}](K_{s.upper()})', '', '',
            f'comptime _OBJ_{s.upper()} = _Global["judgment_prebuilt_core_obj_{s}_v1", _obj_init_{s}]', '', '',
            f'def obj_{s}() -> Pointer[Objects[{n}], MutAnyOrigin]:',
            '    try:',
            f'        return Pointer[Objects[{n}], MutAnyOrigin](unsafe_from_address=Int(_OBJ_{s.upper()}.get_or_create_ptr()))',
            '    except:',
            f'        abort("libjudgment: cannot create the {n} table")',
            f'    return Pointer[Objects[{n}], MutAnyOrigin](unsafe_from_address=0)', '', '',
            f'def obj_put_{s}(var v: {n}, reserved: Bool = False) raises Fail -> UInt64:', f'    return obj_{s}()[].put(v^, reserved)', '', '',
            f'def obj_claim_{s}(h: UInt64) raises Fail -> Pointer[{n}, MutAnyOrigin]:', f'    return obj_{s}()[].claim(h)',
            '', '', f'def obj_claim_shared_{s}(h: UInt64) raises Fail -> Pointer[{n}, MutAnyOrigin]:',
            f'    return obj_{s}()[].claim_shared(h)',
            '', '', f'def obj_release_{s}(h: UInt64):', f'    obj_{s}()[].release(h)',
            '', '', f'def obj_release_shared_{s}(h: UInt64):', f'    obj_{s}()[].release_shared(h)', '', '',
            f'def obj_take_{s}(h: UInt64) raises Fail -> {n}:', f'    return obj_{s}()[].take(h)', '', '',
            f'def obj_reserve_{s}(n: Int) raises Fail:', f'    obj_{s}()[].reserve(n)', '', '',
            f'def obj_unreserve_{s}(n: Int):', f'    obj_{s}()[].unreserve(n)']


def wanted_codecs(types, items):
    """The (direction, type) codecs the items' shims call."""
    want = []
    for kind, owner, key, b in items:
        if kind == 'bind':
            want += [('dec2' if getattr(a, 'two_session_value', False) else 'dec', a.value)
                     for a in b.args if a.marshal.startswith('value:')]
            want += [('enc', r.value) for r in b.results if r.marshal.startswith('value:')]
        elif kind == 'record_write':
            want.append(('dec', owner))
    return types.values.closure(want)


def emit_record_write(owner):
    return '\n'.join([
        '@export', f'def {write_cname(owner)}(v_p: Int, v_n: Int, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:',
        f'    """`String({owner})` of a value in the value encoding: its `write_to` text."""',
        '    try:', '        fail_context()', '        var r = Reader(v_p, v_n)', f'        var v = dec_{mangle(owner)}(r, 0)',
        '        r.done()', '        give_bytes(String(v), out_p, out_n)', '        return OK', '    except f:',
        '        return report(f, err)', '', ''])


def emit_core(types, names, bound, build_hash, parts_rule):
    T = types
    session_types = [n for n, i in T.info.items() if i['ownership'] in ('copyable', 'movable')]
    data_types = [n for n, i in T.info.items() if i['ownership'] == 'data']
    object_types = [n for n, i in T.info.items() if i['ownership'] == 'object']
    items = {'default': [], 'store': []}
    for x in bound:
        if x[0] != 'record':
            items[item_variant(T, x[0], x[1], x[3])].append(x)
    header = core_header(T, names, items['default'], 'default')
    store_header = core_header(T, names, items['default'] + items['store'], 'store')
    doc = [TQ + 'The prebuilt core' + "'" + 's generated session box, data arena, object tables, kinds and codecs.', '',
           'Generated by `bindings/generator/generate.py`; do not edit.', TQ, '']
    out = list(header) + ['', f'comptime ABI_VERSION: UInt32 = {ABI_VERSION}', '']
    for n in session_types + data_types + object_types:
        out.append(f'comptime K_{snake(n).upper()}: UInt64 = {T.kinds[n]}')
    out += ['', '', 'struct Box(Movable):', '    """A session and the slot tables of every handle it owns."""', '',
            '    var session: Session', '    var serials: SerialSource']
    for n in session_types:
        out.append(f'    var {T.table(n)}: Slots[{n}]')
    out += ['', '    def __init__(out self, var session: Session):', '        self.session = session^',
            '        self.serials = SerialSource()']
    for n in session_types:
        out.append(f'        self.{T.table(n)} = Slots[{n}](K_{snake(n).upper()})')
    out += ['', '    def release(mut self, h: UInt64) raises Fail:', '        var k = handle_kind(h)']
    for i, n in enumerate(session_types):
        out.append(f'        {"if" if i == 0 else "elif"} k == K_{snake(n).upper()}:')
        out.append(f'            self.{T.table(n)}.release(h)')
    out += ['        else:', '            raise Fail(BAD_HANDLE, "a handle of no session kind")', '',
            '    def live(self) -> Int:', '        var n = 0']
    puts = []
    for n in session_types:
        puts += ['', f'    def put_{snake(n)}(mut self, var v: {n}) raises Fail -> UInt64:',
                 '        var serial = self.serials.take()', f'        return self.{T.table(n)}.put(v^, serial)']
    for n in session_types:
        out.append(f'        n += self.{T.table(n)}.live()')
    out += ['        return n'] + puts + ['', '',
            'def new_session(var session: Session) raises Fail -> UInt64:',
            '    var box = alloc[Box](1)',
            '    box.unsafe_write(Box(session^))',
            '    try:',
            '        var id = register_session(Int(box))',
            '        box[].serials.owner = id',
            '        return id',
            '    except f:',
            '        _ = box.unsafe_take_pointee()',
            '        box.free()',
            '        raise f^',
            '',
            '',
            'def open_session(s: UInt64) -> Int:',
            '    """Claim the session and release the frees queued while it was busy."""',
            '    var b = enter(s)',
            '    if b <= 0:',
            '        return b',
            '    var hs = take_deferred(s)',
            '    if len(hs):',
            '        var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)',
            '        for h in hs:',
            '            try:',
            '                p[].release(h)',
            '            except:',
            '                pass',
            '    return b',
            '', '',
            'struct Arena(Movable):', '    """The process-wide data arena: values that belong to no session."""', '',
            '    var lock: Atomic[Int32]', '    var serials: SerialSource']
    for n in data_types:
        out.append(f'    var {T.table(n)}: Slots[{n}]')
    out += ['', '    def __init__(out self):', '        self.lock = Atomic[Int32](0)', '        self.serials = SerialSource()']
    for n in data_types:
        out.append(f'        self.{T.table(n)} = Slots[{n}](K_{snake(n).upper()})')
    out += ['', '', 'def _arena_init() -> Arena:', '    return Arena()', '', '',
            'comptime _ARENA = _Global["judgment_prebuilt_core_arena_v1", _arena_init]', '', '',
            'def arena() -> Pointer[Arena, MutAnyOrigin]:',
            '    try:',
            '        return Pointer[Arena, MutAnyOrigin](unsafe_from_address=Int(_ARENA.get_or_create_ptr()))',
            '    except:',
            '        abort("libjudgment: cannot create the data arena")',
            '    return Pointer[Arena, MutAnyOrigin](unsafe_from_address=0)',
            '', '',
            'def _arena_lock(a: Pointer[Arena, MutAnyOrigin]):',
            '    spin_lock(Pointer[Atomic[Int32], MutAnyOrigin](unsafe_from_address=Int(Pointer(to=a[].lock))))',
            '']
    for n in data_types:
        t = T.table(n)
        if T.info[n].get('copy', True):
            out += ['', f'def arena_get_{snake(n)}(h: UInt64) raises Fail -> {n}:',
                    '    var a = arena()', '    _arena_lock(a)', '    try:', f'        var v = a[].{t}.ptr(h)[].copy()',
                    '        a[].lock.store(0)', '        return v^', '    except f:', '        a[].lock.store(0)', '        raise f^', '']
        out += ['',
                f'def arena_put_{snake(n)}(var v: {n}, from_reserve: Bool = False) raises Fail -> UInt64:',
                '    var a = arena()', '    _arena_lock(a)', '    try:', '        var serial = a[].serials.take()',
                f'        var h = a[].{t}.put_arena(v^, serial, from_reserve)',
                '        a[].lock.store(0)', '        return h', '    except f:', '        a[].lock.store(0)', '        raise f^',
                '', '',
                f'def arena_reserve_{snake(n)}(n: Int) raises Fail:',
                '    var a = arena()', '    _arena_lock(a)', '    try:', f'        a[].{t}.reserve(n)',
                '        a[].lock.store(0)', '    except f:', '        a[].lock.store(0)', '        raise f^',
                '', '',
                f'def arena_unreserve_{snake(n)}(n: Int):',
                '    var a = arena()', '    _arena_lock(a)', f'    a[].{t}.unreserve(n)', '    a[].lock.store(0)', '']
    out += ['',
            'def arena_release_handle(h: UInt64):',
            '    """Release a data handle during encoding rollback; ignores already-gone handles."""',
            '    var a = arena()',
            '    _arena_lock(a)',
            '    var k = handle_kind(h)',
            '    try:']
    for i, n in enumerate(data_types):
        out.append(f'        {"if" if i == 0 else "elif"} k == K_{snake(n).upper()}:')
        out.append(f'            a[].{T.table(n)}.release(h)')
    out += ['    except:', '        pass', '    a[].lock.store(0)', '', '',
            'def rollback_writer(w: Writer, pa: Int):',
            '    """Release every handle minted during a failed value encoding."""',
            '    if pa != 0:',
            '        var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=pa)',
            '        for h in w.session_handles:',
            '            try:',
            '                p[].release(h)',
            '            except:',
            '                pass',
            '    for h in w.data_handles:',
            '        arena_release_handle(h)', '']
    default_objects = [n for n in object_types if T.info[n].get('variant') != 'store']
    store_objects = [n for n in object_types if T.info[n].get('variant') == 'store']
    for n in default_objects:
        out += object_table(T, n)
    default_codecs = wanted_codecs(T, items['default'])
    out += ['', '', '# ' + '-' * 75, '# Value codecs (bindings/generator/values.py)', '']
    for d, t in default_codecs:
        out += ['', T.values.core_codec2(t) if d == 'dec2' else T.values.core_codec(d, t)]
    files = {CORE_DIR / 'jd_core_types.mojo': '\n'.join(doc + out).rstrip() + '\n'}
    # The Store variant's types: its object tables, its codecs and the StoreError conversion.
    sout = [TQ + 'The prebuilt core' + "'" + 's Store variant: its object tables and codecs.', '',
            'Generated by `bindings/generator/generate.py`; do not edit.', TQ, ''] + store_header + [
        'from jd_core_types import *', '', '',
        'def store_fail(e: StoreError) -> Fail:',
        '    """A `StoreError` as a refusal: its kind, message and byte offset."""',
        '    return Fail.store(Int32(e.kind.code), e.message, e.offset.value() if e.offset else -1)']
    for n in store_objects:
        sout += object_table(T, n)
    have = set(default_codecs)
    for d, t in wanted_codecs(T, items['store']):
        if (d, t) not in have:
            sout += ['', '', T.values.core_codec2(t) if d == 'dec2' else T.values.core_codec(d, t)]
    files[CORE_DIR / 'jd_store_types.mojo'] = '\n'.join(sout).rstrip() + '\n'
    files[CORE_OUT] = base_module(T, header, session_types, data_types, default_objects, 'default')
    files[STORE_OUT] = base_module(T, store_header, session_types, data_types, default_objects + store_objects, 'store')
    # Parts break at owner boundaries and are named after their first owner, so a change to one type's methods
    # recompiles only that type's part. An owner with more than CHUNK shims is split into equal slices of at most
    # CHUNK; the shims [parts] names compile into their own parts.
    named = {f: label for label, fs in parts_rule.items() for f in fs}
    for variant, prefix, head in (('default', 'jd_shims_', header), ('store', 'jd_store_shims_', store_header)):
        groups = {}
        for kind, owner, key, b in items[variant]:
            if kind == 'write':
                code = emit_core_write(T, owner)
            elif kind == 'record_write':
                code = emit_record_write(owner)
            else:
                code = b.core_code() + '\n'
            label = named.get(f'{owner}.{b.fname}' if owner and kind == 'bind' else (b.fname if kind == 'bind' else ''))
            groups.setdefault(('part', label) if label else (owner or 'functions'), []).append(code)
        chunks, cur, name = [], [], None
        for owner, shims in groups.items():
            if isinstance(owner, tuple):
                if cur:
                    chunks.append((name, cur))
                    cur, name = [], None
                chunks.append((owner[1], shims))
                continue
            count = -(-len(shims) // CHUNK)
            size = -(-len(shims) // count)
            slices = [shims[i:i + size] for i in range(0, len(shims), size)]
            for j, piece in enumerate(slices):
                label = snake(owner) + (f'_{j}' if len(slices) > 1 else '')
                if len(slices) > 1:
                    if cur:
                        chunks.append((name, cur))
                    chunks.append((label, piece))
                    cur, name = [], None
                    continue
                if cur and len(cur) + len(piece) > CHUNK:
                    chunks.append((name, cur))
                    cur, name = [], None
                name = name or label
                cur += piece
        if cur:
            chunks.append((name, cur))
        base = 'libjudgment_store.mojo' if variant == 'store' else 'libjudgment.mojo'
        for i, (label, chunk) in enumerate(chunks):
            pdoc = [f'{TQ}Generated shims from `{label}` on; part {i + 1} of {len(chunks)} of the {variant} variant; '
                    f'see `{base}`. Do not edit.{TQ}', '']
            imports = ['from jd_core_types import *'] + (['from jd_store_types import *'] if variant == 'store' else [])
            text = pdoc + head + imports + ['', ''] + chunk
            files[CORE_DIR / f'{prefix}{label}.mojo'] = '\n'.join(text).rstrip() + '\n'
    return files


def base_module(T, header, session_types, data_types, objects, variant):
    """The base module of a variant: the exports every core has (version, errors, frees, debugging)."""
    name = 'libjudgment_store' if variant == 'store' else 'libjudgment'
    what = ('the `judgment` facade and the Store' if variant == 'store' else 'the `judgment` facade')
    out = [f'"""The prebuilt core `{name}`: generated `abi("C")` shims over {what}.',
           '',
           'Generated by `bindings/generator/generate.py` from `mojo doc` JSON and',
           '`bindings/generator/manifest.toml`; do not edit. Each shim validates its',
           'session, objects and handles, reserves room for its results, converts its',
           'arguments, calls one public facade method, and stores its results. The',
           'runtime is `jd_runtime.mojo`; the design is `docs/content/spec/prebuilt-core.md`.',
           '"""', ''] + header + ['from jd_core_types import *'] + (
        ['from jd_store_types import *'] if variant == 'store' else []) + ['', '']
    out += ['', '# ' + '-' * 75, '# Version, errors, memory and lifetimes', '', '',
            '@export', 'def jd_abi_version() abi("C") -> UInt32:',
            '    """The ABI version; a client refuses a core whose version differs from its own."""',
            '    return ABI_VERSION', '', '',
            '@export', 'def jd_build_info(out_p: Int, out_n: Int) abi("C") -> Int32:',
            '    """The toolchain, package version, ABI version, generator hash and shim hash, as one line of text."""',
            '    give_bytes(String(get_defined_string["JD_BUILD_INFO", "unknown"]()), out_p, out_n)',
            '    return OK', '', '',
            '@export', 'def jd_bytes_free(p: Int) abi("C"):',
            '    """Release a string or array the core returned."""',
            '    if p != 0:',
            '        Pointer[UInt8, MutAnyOrigin](unsafe_from_address=p).free()', '', '',
            '@export', 'def jd_error_domain(e: Int) abi("C") -> Int32:',
            '    """0 for a `LibError` (or a null error), 1 for a `StoreError`."""',
            '    return error_ptr(e)[].domain if e != 0 else 0', '', '',
            '@export', 'def jd_error_kind(e: Int) abi("C") -> Int32:',
            '    """The error\'s kind code in its domain (`LibErrorKind` or `StoreErrorKind`); 0 for a null error."""',
            '    return error_ptr(e)[].kind if e != 0 else 0', '', '',
            '@export', 'def jd_error_offset(e: Int, out_n: Int) abi("C") -> Int32:',
            '    """A `StoreError`\'s byte offset, -1 for none; `BAD_HANDLE` for a null error."""',
            '    if e == 0:', '        return BAD_HANDLE',
            '    store(out_n, error_ptr(e)[].offset)', '    return OK', '', '',
            '@export', 'def jd_error_kernel_kind(e: Int) abi("C") -> Int32:',
            '    """The error\'s kernel `ErrorKind` code, or 0 when there is none or the error is null."""',
            '    return error_ptr(e)[].kernel_kind if e != 0 else 0', '', '',
            '@export', 'def jd_error_kernel_name(e: Int, out_p: Int, out_n: Int) abi("C") -> Int32:',
            '    """The kernel kind\'s name, empty when there is none; `BAD_HANDLE` for a null error."""',
            '    if e == 0:', '        return BAD_HANDLE',
            '    give_bytes(error_ptr(e)[].kernel_name, out_p, out_n)', '    return OK', '', '',
            '@export', 'def jd_error_message(e: Int, out_p: Int, out_n: Int) abi("C") -> Int32:',
            '    """The error\'s message; `BAD_HANDLE` for a null error."""',
            '    if e == 0:', '        return BAD_HANDLE',
            '    give_bytes(error_ptr(e)[].message, out_p, out_n)', '    return OK', '', '',
            '@export', 'def jd_error_free(e: Int) abi("C"):', '    """Release an error handle; null is ignored."""',
            '    if e != 0:', '        var p = error_ptr(e)', '        _ = p.unsafe_take_pointee()', '        p.free()', '', '',
            '@export', 'def jd_session_free(s: UInt64) abi("C") -> Int32:',
            '    """Destroy a session that is not busy, and every value its handles still name."""',
            '    var b = unregister(s)', '    if b <= 0:', '        return Int32(-b)',
            '    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)',
            '    _ = p.unsafe_take_pointee()', '    p.free()', '    return OK', '', '',
            '@export', 'def jd_handle_free(s: UInt64, h: UInt64) abi("C") -> Int32:',
            '    """Release one handle of a session. On a busy session the free is queued and released on its next call."""',
            '    var b = enter_or_defer(s, h)', '    if b == 0:', '        return OK', '    if b < 0:', '        return Int32(-b)',
            '    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)',
            '    var status = OK', '    try:', '        p[].release(h)', '    except f:', '        status = f.status',
            '    leave(s)', '    return status', '', '',
            '@export', 'def jd_handle_free_deferred(s: UInt64, h: UInt64) abi("C") -> Int32:',
            '    """Queue the release of one handle for the session\'s next call, without claiming the session.',
            '',
            '    For frees from a garbage collector or finalizer on another thread: they never make an ordinary call',
            '    on the session see `BUSY`. A session that is never called again releases them when it is freed.',
            '    """',
            '    return defer_free(s, h)', '', '',
            '@export', 'def jd_data_free(h: UInt64) abi("C") -> Int32:',
            '    """Release a data handle."""',
            '    var a = arena()', '    spin_lock(Pointer[Atomic[Int32], MutAnyOrigin](unsafe_from_address=Int(Pointer(to=a[].lock))))', '    var status = OK', '    var k = handle_kind(h)', '    try:']
    for i, n in enumerate(data_types):
        out.append(f'        {"if" if i == 0 else "elif"} k == K_{snake(n).upper()}:')
        out.append(f'            a[].{T.table(n)}.release(h)')
    out += ['        else:', '            status = BAD_HANDLE', '    except f:', '        status = f.status',
            '    a[].lock.store(0)', '    return status', '']
    for n in objects:
        s = snake(n)
        out += ['', '@export', f'def jd_{s}_free(h: UInt64) abi("C") -> Int32:',
                f'    """Release a `{n}`; one that a call holds is released when the call ends."""',
                f'    return obj_{s}()[].release_handle(h)', '']
        if T.info[n].get('copy'):
            out += ['', '@export', f'def jd_{s}_copy(h: UInt64, out_r0: Int, err: Int) abi("C") -> Int32:',
                    f'    """A copy of a `{n}`, as a new object (the facade type is Copyable)."""',
                    '    var c = False', '    var status = OK', '    try:', f'        var o = obj_claim_{s}(h)',
                    '        c = True', f'        var v = o[].copy()', f'        store(out_r0, obj_put_{s}(v^))',
                    '    except f:', '        status = report(f, err)', '    if c:', f'        obj_release_{s}(h)',
                    '    return status', '']
    out += ['',
            '@export', 'def jd_debug_live_objects(out_n: Int) abi("C") -> Int32:',
            '    """For tests: the number of live objects (profiles, libraries, ...) in the process."""',
            '    var n = 0']
    for n in objects:
        out.append(f'    n += obj_{snake(n)}()[].live()')
    out += ['    store(out_n, n)', '    return OK', '', '',
            '@export', 'def jd_debug_live_handles(s: UInt64, out_n: Int) abi("C") -> Int32:',
            '    """For tests: the number of live handles of a session (after its queued frees)."""',
            '    var b = open_session(s)', '    if b <= 0:', '        return Int32(-b)',
            '    store(out_n, Pointer[Box, MutAnyOrigin](unsafe_from_address=b)[].live())', '    leave(s)', '    return OK',
            '', '',
            '@export', 'def jd_debug_live_sessions(out_n: Int) abi("C") -> Int32:',
            '    """For tests: the number of live sessions in the process."""',
            '    store(out_n, live_sessions())', '    return OK', '', '',
            '@export', 'def jd_debug_reserve(s: UInt64, kind: UInt64, n: Int) abi("C") -> Int32:',
            '    """For tests: reserve `n` slots of a session table, as a nearly full table would be."""',
            '    var b = open_session(s)', '    if b <= 0:', '        return Int32(-b)',
            '    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)']
    for i, n in enumerate(session_types):
        out.append(f'    {"if" if i == 0 else "elif"} kind == K_{snake(n).upper()}:')
        out.append(f'        p[].{T.table(n)}.reserved += n')
    out += ['    leave(s)', '    return OK', '']
    return '\n'.join(out).rstrip() + '\n'


def write_cname(owner):
    return f'jd_{snake(owner)}_write'


def emit_core_write(types, owner):
    own = types.own(owner)
    if own == 'data':
        return '\n'.join([
            '@export', f'def {write_cname(owner)}(self_h: UInt64, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:',
            f'    """`String({owner})`, its `write_to` text."""',
            '    try:', f'        give_bytes(String(arena_get_{snake(owner)}(self_h)), out_p, out_n)', '        return OK',
            '    except f:', '        return report(f, err)', '', ''])
    return '\n'.join([
        '@export', f'def {write_cname(owner)}(s: UInt64, self_h: UInt64, out_p: Int, out_n: Int, err: Int) abi("C") -> Int32:',
        f'    """`String({owner})`, its `write_to` text."""',
        '    var b = open_session(s)', '    if b <= 0:', '        return Int32(-b)',
        '    var p = Pointer[Box, MutAnyOrigin](unsafe_from_address=b)', '    var status = OK', '    try:',
        f'        give_bytes(String(p[].{types.table(owner)}.ptr(self_h)[]), out_p, out_n)',
        '    except f:', '        status = report(f, err, s)', '    leave(s)', '    return status', '', ''])


def client_wanted(T, items):
    """The client codecs the items need: encoders for value arguments, decoders for value results."""
    want = []
    for kind, owner, key, b in items:
        if kind == 'bind':
            want += [('enc', a.value) for a in b.args if a.marshal.startswith('value:')]
            want += [('dec', r.value) for r in b.results if r.marshal.startswith('value:')]
        elif kind in ('record_write', 'record'):
            want.append(('enc', owner))
    return want


def emit_client_record(T, name, decl, methods):
    """A record mirrored in the client: its fields, constructors, constants, comparison and text."""
    rec = T.records[name]
    kinds = {k for k, _ in methods}
    eq = any(k == 'record' and o['name'] == '__eq__' for k, o in methods if k == 'record')
    traits = ['Copyable']
    if 'ImplicitlyCopyable' in rec['traits'] and all(ft in values.SCALAR_CODEC for _, ft in rec['fields']):
        traits = ['ImplicitlyCopyable']
    if eq:
        traits.append('Equatable')
    if 'record_write' in kinds:
        traits.append('Writable')
    summary = (decl.get('summary') if decl else '') or f'The facade\'s `{name}`.'
    out = ['', f'struct {name}({", ".join(traits)}):', f'    """{summary.replace(TQ, "")}"""', '']
    for n, ft in rec['fields']:
        out.append(f'    var {n}: {ft}')
    for n, v in rec['constants']:
        out.append(f'    comptime {n} = {v}')
    out.append('')
    copy = lambda n, ft: n if ft in ('Int', 'Int64', 'UInt8', 'UInt32', 'UInt64', 'Bool', 'Float64') else f'{n}.copy()'
    if rec['init'] is not None:
        ps = []
        for a in rec['init']:
            d = values.translate_default(a['default'], a['type'], T)
            conv = 'var ' if a['conv'] == 'var' else ''
            ps.append(f'{conv}{a["name"]}: {a["type"]}' + (f' = {d[0]}' if d else ''))
        out += [f'    def __init__(out self, {", ".join(ps)}):', '        """As the facade\'s constructor."""']
        out += [f'        self.{a["name"]} = {a["name"] + "^" if a["conv"] == "var" and a["type"] not in values.SCALAR_CODEC else copy(a["name"], a["type"])}'
                for a in rec['init']]
        out.append('')
    else:
        ps = [f'{n}: {ft}' for n, ft in rec['fields']]
        out += [f'    def __init__(out self, {", ".join(ps)}):', '        """The fieldwise constructor, as the facade\'s."""']
        out += [f'        self.{n} = {copy(n, ft)}' for n, ft in rec['fields']] or ['        pass']
        out.append('')
    ps = ''.join(f', var {n}: {ft}' for n, ft in rec['fields'])
    out += [f'    def __init__(out self, *, _fields: Bool{ps}):', '        """Internal: the decoder\'s constructor."""']
    out += [f'        self.{n} = {n}' + ('' if ft in values.SCALAR_CODEC else '^') for n, ft in rec['fields']] or ['        pass']
    if eq:
        out += ['', '    def __eq__(self, other: Self) -> Bool:', '        """Equal field by field (their encodings are equal)."""',
                '        var a = _Writer()', f'        _enc_{mangle(name)}(a, self)', '        var b = _Writer()',
                f'        _enc_{mangle(name)}(b, other)', '        return a.buf == b.buf', '',
                '    def __ne__(self, other: Self) -> Bool:', '        """Not `==`."""', '        return not self == other']
    if 'record_write' in kinds and 'code_constants' in T.info[name]:
        # These client values are mutable transport records. Preserve their
        # historical UNKNOWN display for invalid bytes, instead of displaying
        # the core's new checked refusal through _write_status.
        out += ['', '    def write_to(self, mut writer: Some[Writer]):',
                '        """Write a transport code name; UNKNOWN does not validate a native value."""']
        for i, code_name in enumerate(T.info[name]['code_constants']):
            out += [f'        if self.code == {i}:', f'            writer.write("{code_name}")', '            return']
        out += ['        writer.write("UNKNOWN")']
    elif 'record_write' in kinds:
        out += ['', '    def write_to(self, mut writer: Some[Writer]):',
                '        """Write the value as the facade does (the core writes it).\n\n        Args:\n            writer: The destination.\n        """',
                '        var w = _Writer()', f'        _enc_{mangle(name)}(w, self)',
                '        var err = 0', '        var p = 0', '        var n = 0',
                f'        var status = _sym_or_abort["{write_cname(name)}", Int32]()(w.address(), len(w.buf), Int(Pointer(to=p)), Int(Pointer(to=n)), Int(Pointer(to=err)))',
                '        _ = w^', '        _write_status(writer, status, err, p, n)']
    return out


def emit_client_object(T, name, decl):
    info = T.info[name]
    s = snake(name)
    traits = ['Copyable'] if info.get('copy') else ['Movable']
    if decl and 'Sized' in [x['name'] for x in decl['parentTraits']]:
        traits.append('Sized')
    summary = (decl.get('summary') if decl else '') or f'The facade\'s `{name}`.'
    out = ['', f'struct {name}({", ".join(traits)}):', f'    """{summary.replace(TQ, "")}"""', '',
           '    var _h: UInt64', '',
           '    def __init__(out self, *, _handle: UInt64):',
           '        """Internal; wraps a core object handle.\n\n        Args:\n            _handle: The core handle.\n        """',
           '        self._h = _handle', '',
           '    def __deinit__(deinit self):', '        """Release the object (a consumed one is already gone)."""',
           '        if self._h != 0:', f'            _ = _sym_or_abort["jd_{s}_free", Int32]()(self._h)']
    if info.get('copy'):
        out += ['', '    def __init__(out self, *, copy: Self):', '        """A copy: a new object with the same value."""',
                '        var err = 0', '        var r0: UInt64 = 0',
                f'        var status = _sym_or_abort["jd_{s}_copy", Int32]()(copy._h, Int(Pointer(to=r0)), Int(Pointer(to=err)))',
                '        while status == BUSY_STATUS:', '            _ = external_call["sched_yield", Int32]()',
                f'            status = _sym_or_abort["jd_{s}_copy", Int32]()(copy._h, Int(Pointer(to=r0)), Int(Pointer(to=err)))',
                '        _check_or_abort(status, err)', '        self._h = r0']
    return out


def emit_client(types, decls, bound, build_hash):
    """The Mojo client: `api.mojo` (everything without apn numbers) and `exact.mojo`."""
    T = types
    by_owner = {}
    functions = []
    exact_items, api_items = [], []
    for kind, owner, key, b in bound:
        if kind == 'bind' and b.exact or kind in ('record', 'record_write') and T.values.exact(owner):
            exact_items.append((kind, owner, key, b))
        else:
            api_items.append((kind, owner, key, b))
    for kind, owner, key, b in api_items:
        if owner is None:
            functions.append(b)
        else:
            by_owner.setdefault(owner, []).append((kind, b))
    want_api = T.values.closure(client_wanted(T, api_items))
    want_exact = T.values.closure(client_wanted(T, exact_items))
    api_codecs = [x for x in want_api + want_exact if not T.values.exact(x[1])]
    api_codecs = list(dict.fromkeys(api_codecs))
    exact_codecs = list(dict.fromkeys(x for x in want_exact if T.values.exact(x[1])))
    out = ['"""The `judgment` facade over the prebuilt core: generated client types.',
           '',
           'Generated by `bindings/generator/generate.py`; do not edit. Each method makes',
           'one call into `libjudgment` and raises `LibError` (the Store\'s methods:',
           '`StoreError`) with the kind the core reports. A method the facade declares',
           'non-raising aborts when the core refuses it, which only a freed, foreign or',
           'busy session or object can cause. What involves apn numbers is in `exact`.',
           '"""',
           '',
           'from std.ffi import external_call',
           'from std.memory import ArcPointer',
           'from std.os import abort',
           '',
           'from ._runtime import (',
           '    BUSY as BUSY_STATUS, Budget, _DataHandle, _FromDataHandle, _FromHandle, _Handle, _Reader, _SessionRef, _Writer,',
           '    _check, _check_or_abort, _check_store, _decode_data_list, _decode_list, _decode_string_lists, _decode_strings,',
           '    _decode_words_int, _decode_words_uint32, _decode_words_uint64, _encode_strings, _ensure_core, _sym,',
           '    _sym_or_abort, _sym_store, _take_string, _write_status,',
           ')',
           f'from .errors import LibError, LibErrorKind, StoreError',
           '',
           f'comptime ABI_VERSION: UInt32 = {ABI_VERSION}',
           '"""The core ABI this client was generated for."""',
           '']
    rec_methods = {}
    for kind, owner, key, b in bound:
        if kind in ('record', 'record_write'):
            rec_methods.setdefault(owner, []).append((kind, b if kind == 'record' else {'name': 'write_to'}))
    exact_out = []
    for name, info in T.info.items():
        own = info['ownership']
        d = decls.get(name)
        if own == 'record':
            if info.get('custom'):
                continue
            target = exact_out if T.values.exact(name) else out
            target += emit_client_record(T, name, d, rec_methods.get(name, []))
            for kind, b in by_owner.get(name, []):
                if kind == 'bind':
                    target += [''] + emit_client_method(b)
            continue
        if own == 'object':
            out += emit_client_object(T, name, d)
            for kind, b in by_owner.get(name, []):
                out.append('')
                out += emit_client_method(b)
            continue
        traits = [t['name'] for t in d['parentTraits']] if d else []
        tr = []
        if own == 'session' or own == 'movable':
            tr.append('Movable')
        else:
            tr.append('ImplicitlyCopyable')
        if 'Writable' in traits:
            tr.append('Writable')
        if own in ('copyable', 'movable'):
            tr.append('_FromHandle')
        elif own == 'data':
            tr.append('_FromDataHandle')
        summary = (d['summary'] if d else f'An opaque `{name}` handle; its methods are not bound in version 1.')
        out += ['', f'struct {name}({", ".join(tr)}):', f'    """{summary.replace(chr(34) * 3, "")}"""', '']
        for cn, cv in struct_constants(d):
            out.append(f'    comptime {cn} = {cv}')
        if own == 'session':
            out += ['    var _s: ArcPointer[_SessionRef]', '',
                    '    def __init__(out self, *, _id: UInt64):',
                    '        """Internal; wraps a core session id.\n\n        Args:\n            _id: The core session id.\n        """',
                    '        self._s = ArcPointer(_SessionRef(_id))']
        elif own == 'data':
            out += ['    var _h: ArcPointer[_DataHandle]', '',
                    '    def __init__(out self, *, _handle: UInt64):',
                    '        """Internal; wraps a core data handle.\n\n        Args:\n            _handle: The core handle.\n        """',
                    '        self._h = ArcPointer(_DataHandle(_handle))']
        elif own == 'copyable':
            out += ['    var _h: ArcPointer[_Handle]', '',
                    '    def __init__(out self, *, _session: ArcPointer[_SessionRef], _handle: UInt64):',
                    '        """Internal; wraps a core handle.\n\n        Args:\n            _session: The owning session.\n            _handle: The core handle.\n        """',
                    '        self._h = ArcPointer(_Handle(_session, _handle))']
        else:
            out += ['    var _h: _Handle', '',
                    '    def __init__(out self, *, _session: ArcPointer[_SessionRef], _handle: UInt64):',
                    '        """Internal; wraps a core handle.\n\n        Args:\n            _session: The owning session.\n            _handle: The core handle.\n        """',
                    '        self._h = _Handle(_session, _handle)']
        for kind, b in by_owner.get(name, []):
            out.append('')
            if kind == 'write':
                out += emit_client_write(T, name)
                continue
            out += emit_client_method(b)
    for b in functions:
        out += ['', '']
        out += emit_client_method(b, top=True)
    out += ['', '', '# ' + '-' * 75, '# Value codecs (bindings/generator/values.py)', '']
    for d, t in api_codecs:
        out += ['', T.values.client_codec(d, t)]
    for t in sorted({r.value for k, o, key, b in api_items if k == 'bind' for r in b.results
                     if r.marshal.startswith('value:')}):
        out += ['', client_take(t)]
    api_text = '\n'.join(out).rstrip() + '\n'
    # judgment.exact: the records with apn numbers, and the methods and functions that use them.
    imports = sorted({f'_enc_{mangle(t)}' if d == 'enc' else f'_dec_{mangle(t)}' for d, t in api_codecs})
    eo = ['"""The facade\'s exact numbers over the prebuilt core: what involves apn `Integer` and `Rational`.',
          '',
          'Generated by `bindings/generator/generate.py`; do not edit. A program that',
          'imports this module compiles apn_mojo (a few seconds); one that does not, does',
          'not. The facade\'s methods that take apn numbers are functions here, taking',
          'the receiver first: `number(arithmetic, value)` for `arithmetic.number(value)`.',
          '"""',
          '',
          'from std.ffi import external_call',
          'from std.memory import ArcPointer',
          'from std.os import abort',
          '',
          'from apn_mojo import Integer, Rational',
          '',
          'from ._exact import (',
          '    ComplexBall, LiteralValue, PolyTerm, PolyValue, _dec_complex_ball, _dec_integer, _dec_literal_value,',
          '    _dec_poly_term, _dec_poly_value, _dec_rational, _enc_integer, _enc_literal_value, _enc_poly_term,',
          '    _enc_poly_value, _enc_rational,',
          ')',
          'from ._runtime import (',
          '    BUSY as BUSY_STATUS, Budget, _Reader, _SessionRef, _Writer, _check, _check_or_abort, _decode_list,',
          '    _ensure_core, _sym, _sym_or_abort, _write_status,',
          ')',
          'from .api import *',
          ] + ([f'from .api import {", ".join(imports)}'] if imports else []) + [
          'from .errors import LibError, LibErrorKind', '']
    eo += exact_out
    for kind, owner, key, b in exact_items:
        if kind != 'bind':
            continue
        eo += ['', '']
        eo += emit_client_method(b, top=True, receiver=owner)
    eo += ['', '', '# ' + '-' * 75, '# Value codecs (bindings/generator/values.py)', '']
    for d, t in exact_codecs:
        eo += ['', T.values.client_codec(d, t)]
    for t in sorted({r.value for k, o, key, b in exact_items if k == 'bind' for r in b.results
                     if r.marshal.startswith('value:')}):
        eo += ['', client_take(t)]
    return api_text, '\n'.join(eo).rstrip() + '\n'


def client_take(t):
    return '\n'.join([
        f'def _take_{mangle(t)}(p: Int, n: Int, s: Optional[ArcPointer[_SessionRef]]) -> {t}:',
        '    """Decode and release a value the core returned (the core wrote it: a failure is a core defect)."""',
        '    try:',
        '        var r = _Reader(p, n)',
        f'        var v = _dec_{mangle(t)}(r, s)',
        '        r.finish()',
        '        return v^',
        '    except e:',
        '        abort(String("libjudgment returned a malformed value: ", e))', ''])


def emit_client_write(T, owner):
    own = T.own(owner)
    if own == 'data':
        args = 'self._h[].h'
    elif own == 'copyable':
        args = 'self._h[].session[].id, self._h[].h'
    else:
        args = 'self._h.session[].id, self._h.h'
    return ['    def write_to(self, mut writer: Some[Writer]):',
            '        """Write the value as the facade does.\n\n        Args:\n            writer: The destination.\n        """',
            '        var err = 0', '        var p = 0', '        var n = 0',
            f'        var status = _sym_or_abort["{write_cname(owner)}", Int32]()({args}, Int(Pointer(to=p)), Int(Pointer(to=n)), Int(Pointer(to=err)))',
            '        _write_status(writer, status, err, p, n)']


def emit_client_method(b, top=False, receiver=None):
    """A client method, or a top-level function; `receiver`: a method emitted as a function taking it first."""
    pad = '' if top else '    '
    o = b.o
    params = b.client_params()
    ret = ''
    if b.results and b.fname != '__init__':
        ret_t = b.types.resolve((o.get('returns') or {}).get('type'), b.owner)
        ret = f' -> {ret_t}'
    raises = f' raises {b.error_type}' if b.raises else ''
    lines = []
    rname = snake(receiver) if receiver else None
    if receiver and b.recv is not None:
        head = f'def {b.fname}({rname}: {receiver}{", " if params else ""}{", ".join(params)}){raises}{ret}:'
    elif b.fname == '__init__':
        head = f'def __init__(out self{", " if params else ""}{", ".join(params)}){raises}:'
    elif b.recv is None and not top:
        lines.append(pad + '@staticmethod')
        head = f'def {b.fname}({", ".join(params)}){raises}{ret}:'
    elif top:
        head = f'def {b.fname}({", ".join(params)}){raises}{ret}:'
    else:
        conv = {'mut': 'mut ', 'var': 'var ', 'imm': '', 'read': ''}.get(b.recv['convention'], '')
        head = f'def {b.fname}({conv}self{", " if params else ""}{", ".join(params)}){raises}{ret}:'
    lines.append(pad + head)
    summary = (o.get('summary') or '').replace('"""', "'")
    lines.append(pad + f'    """{summary or "As the facade."}\n\n{pad}    Mirrors `{b.signature()}`; one call of `{b.cname}`.\n{pad}    """')
    code = b.client_code(len(pad) + 4)
    if rname:
        code = re.sub(r'\bself\.', f'{rname}.', code)
    lines.append(code)
    return lines


def kernel_error_kinds():
    """The kernel's `ErrorKind` constants (`src/judgment_core/errors.mojo`): name to code."""
    text = (ROOT / 'src' / 'judgment_core' / 'errors.mojo').read_text()
    return {m.group(1): int(m.group(2)) for m in re.finditer(r'comptime (\w+) = ErrorKind\((\d+)\)', text)}


def struct_constants(decl):
    """Public integer-valued `comptime` constants declared on a non-record struct."""
    if not decl:
        return []
    out = []
    for a in decl.get('aliases', []):
        v = a.get('value') or ''
        if not a['name'].startswith('_') and re.fullmatch(r'(?:UInt8|UInt32|UInt64|Int64|Int)\(-?\d+\)|-?\d+', v):
            out.append((a['name'], v))
    return out


def session_from(b):
    """Where a client finds the call's session: its receiver, an argument, or a list argument's first element."""
    if not b.scoped:
        return None
    if b.optional_session:
        a, field = b.optional_session
        return {'from': 'value_list_first', 'param': a.name, 'field': field, 'type': a.t, 'optional': True}
    if b.session_arg == 'self':
        return {'from': 'self'}
    a = b.session_arg
    if getattr(a, 'list_session', None) and a.session_ref == a.list_session[1]:
        comps = split_generic(split_generic(a.t)[1][0])[1]
        first = [j for j, x in enumerate(comps) if x != 'String'][0]
        return {'from': 'list_first', 'param': a.name, 'component': first}
    return {'from': 'param', 'param': a.name}


def py_default_of(default, t, types):
    """The Python client's default for a parameter: a literal, or `{'expr': ...}` evaluated per call."""
    if default is None:
        return None
    try:
        mojo, py = values.translate_default(default, t, types)
    except ValueError:
        return None
    if py in ('[]',):
        return None  # the emitter's own `_EMPTY` rule handles empty lists
    if re.fullmatch(r'True|False|None|-?\d+|"[^"\\]*"', py):
        return None  # a literal; the emitter translates `default` itself
    return {'expr': py}


def py_constant(v):
    return re.sub(r'(?:UInt8|UInt32|UInt64|Int64|Int)\((-?\d+)\)', r'\1', v)


def emit_abi(types, decls, bound, skipped, build_hash, shadowed=None, ranged=None):
    funcs = []
    records = {}
    for kind, owner, key, b in bound:
        if kind == 'write':
            funcs.append({'c_name': write_cname(owner), 'key': f'{owner}.write_to', 'owner': owner, 'method': 'write_to',
                          'session': types.own(owner) != 'data', 'variant': 'store' if types.store(owner) else 'default',
                          'params': ([{'name': 's', 'c_type': 'UInt64', 'role': 'session'}] if types.own(owner) != 'data' else [])
                          + [{'name': 'self_h', 'c_type': 'UInt64', 'role': 'self'}],
                          'results': [{'marshal': 'string', 'c': [['out_p', 'Int'], ['out_n', 'Int']]}], 'raises': False})
            continue
        if kind == 'record_write':
            records.setdefault(owner, {})['write'] = write_cname(owner)
            continue
        if kind == 'record':
            records.setdefault(owner, {}).setdefault('methods', []).append(b['name'])
            continue
        params = []
        if b.scoped:
            params.append({'name': 's', 'c_type': 'UInt64', 'role': 'session'})
        if b.recv and b.recv_own != 'session':
            params.append({'name': 'self_h', 'c_type': 'UInt64', 'role': 'self'})
        for a in b.args:
            q = {'name': a.name, 'role': 'argument', 'type': a.t, 'marshal': a.marshal, 'convention': a.conv,
                 'default': a.default, 'keyword_only': a.kw, 'c': [list(x) for x in a.c]}
            d = py_default_of(a.default, a.t, types)
            if d:
                q['default_py'] = d
            params.append(q)
        f = {'c_name': b.cname, 'key': key, 'owner': owner, 'method': b.fname,
             'static': b.recv is None and owner is not None, 'session': b.scoped,
             'receiver': b.recv['convention'] if b.recv else None,
             'params': params,
             'results': [{'type': r.t, 'marshal': r.marshal, 'c': [list(x) for x in r.c]} for r in b.results],
             'tuple': getattr(b, 'tuple', False), 'raises': b.raises, 'signature': b.signature(),
             'session_from': session_from(b), 'variant': b.variant}
        if b.two_sessions:
            f['result_session'] = 'target'
        if b.error_type != 'LibError':
            f['error'] = b.error_type
        if b.source_key != key:
            f['source_key'] = b.source_key
        if shadowed and key in shadowed:
            f['python_shadowed_by'] = shadowed[key]
        for small, big in (ranged or {}).items():
            if key == small:
                f['python_range'] = 'int64'
            elif key == big:
                f['python_range'] = 'beyond_int64'
        funcs.append(f)
    tinfo = {}
    for n, i in types.info.items():
        e = {'ownership': i['ownership'], 'kind': types.kinds.get(n), 'opaque': bool(i.get('opaque'))}
        if i.get('variant'):
            e['variant'] = i['variant']
        if i['ownership'] == 'object':
            e['free'] = f'jd_{snake(n)}_free'
            if i.get('copy'):
                e['copy'] = f'jd_{snake(n)}_copy'
        if i['ownership'] == 'record':
            rec = types.records[n]
            e['custom'] = bool(i.get('custom'))
            e['fields'] = [[fn, ft] for fn, ft in rec['fields']]
            if rec['init'] is not None:
                e['init'] = []
                for a in rec['init']:
                    q = {'name': a['name'], 'type': a['type']}
                    if a['default'] is not None:
                        q['default_py'] = values.translate_default(a['default'], a['type'], types)[1]
                    e['init'].append(q)
            e['constants'] = [[cn, py_constant(cv)] for cn, cv in rec['constants']]
            e['traits'] = [x for x in rec['traits'] if x in ('Equatable', 'Hashable', 'Writable')]
            e.update(records.get(n, {}))
        else:
            consts = struct_constants(decls.get(n))
            if consts:
                e['constants'] = [[cn, py_constant(cv)] for cn, cv in consts]
        tinfo[n] = e
    return json.dumps({
        'abi_version': ABI_VERSION, 'generator_hash': build_hash,
        'statuses': {'OK': 0, 'ERROR': 1, 'BAD_HANDLE': 2, 'BUSY': 3},
        'error_domains': {'LIB': 0, 'STORE': 1},
        'lib_error_kinds': lib_error_kinds(),
        'store_error_kinds': store_error_kinds(),
        'kernel_error_kinds': kernel_error_kinds(),
        'variants': {'default': 'libjudgment', 'store': 'libjudgment_store (the default functions and the Store)'},
        'conventions': {
            'pointers': 'addresses as Int; every C parameter is Int, UInt64, UInt32 or UInt8',
            'string': '(pointer, byte length) UTF-8; an optional string has length -1 for None',
            'list:string': 'bytes: u32 count, then per string u32 length and bytes (little-endian)',
            'list:handle': '(pointer to u64 handles, count); an optional list has count -1 for None',
            'handle': 'u64; 0 is None for an optional handle',
            'object': 'u64 handle of a process-wide object; a call claims it (BUSY while another call holds it); '
                      'release with its type\'s `free` function',
            'budget': 'pointer to the u64 remaining work; the core writes it back after the call, also on failure',
            'value': 'one byte buffer (pointer, length) in the value encoding of bindings/generator/values.py: '
                     'integers little-endian (Int, Int64, UInt64: 8 bytes; UInt32: 4; UInt8, Bool: 1); Float64 its '
                     'IEEE bytes; String u32 length and UTF-8; Integer a sign byte, u32 magnitude length and the '
                     'little-endian magnitude without trailing zero; Rational numerator and denominator Integers; '
                     'Optional a byte 0, or 1 and the value; List u32 count and items; Dict u32 count and (key, value) '
                     'pairs; Tuple its items; Array[UInt8, N] N bytes; a record its fields in order; a session-owned '
                     'value its u64 handle; ComplexBall, LiteralValue, PolyTerm, PolyValue as bindings/core/jd_values.mojo',
            'results': 'core-allocated strings, arrays and value buffers are released with jd_bytes_free',
            'errors': 'the last parameter `err` receives a jd_error address on ERROR; jd_error_domain tells a LibError '
                      '(0) from a StoreError (1); release with jd_error_free',
            'lifetimes': 'session handles: jd_session_free; session-owned handles: jd_handle_free(s, h); data handles: '
                         'jd_data_free(h); objects: their type\'s free function',
        },
        'types': tinfo,
        'functions': funcs,
        'skipped': [{'key': k, 'reason': r} for k, r in skipped],
    }, indent=1, sort_keys=False) + '\n'


def lib_error_kinds():
    """The facade's `LibErrorKind` constants (`src/judgment_shell/errors.mojo`): name to code."""
    text = (ROOT / 'src' / 'judgment_shell' / 'errors.mojo').read_text()
    return {m.group(1): int(m.group(2)) for m in re.finditer(r'comptime (\w+) = LibErrorKind\((\d+)\)', text)}


def store_error_kinds():
    """The Store's `StoreErrorKind` constants (`src/judgment_store/errors.mojo`): name to code."""
    text = (ROOT / 'src' / 'judgment_store' / 'errors.mojo').read_text()
    return {m.group(1): int(m.group(2)) for m in re.finditer(r'comptime (\w+) = StoreErrorKind\((\d+)\)', text)}


def emit_init(names, types, bound):
    exact_fns = {b.fname for k, o, key, b in bound if k == 'bind' and o is None and b.exact}
    api = {n for n in names if n not in exact_fns and not (n in types.info and types.values.exact(n))}
    api |= {n for n, i in types.info.items() if i.get('opaque') or i['ownership'] in ('object', 'record')
            and not types.values.exact(n)}
    return ('"""The `judgment` facade over the prebuilt core (`libjudgment`).\n\n'
            'Generated by `bindings/generator/generate.py`; do not edit. The names, defaults,\n'
            'operators and copy semantics mirror the facade\'s; what involves apn numbers is in\n'
            '`judgment.exact`. Build a program with `pixi run core-run PROGRAM.mojo`, or link it\n'
            'with the flags that `python bindings/build_core.py` prints.\n"""\n\n'
            f'from .api import (\n    {", ".join(sorted(api))},\n)\n'
            'from ._runtime import Budget\n'
            'from .errors import ErrorKind, LibError, LibErrorKind, StoreError, StoreErrorKind\n'
            'from .mathlib import fetch_mathlib\n')


def generator_hash(api):
    """The identity of the generated bindings: the generator's own files and the API they bind.

    `api` is the ABI description without the hash, so the identity changes
    with a bound signature, a skip or the generator, and not with an edit to
    the facade's sources that leaves the bound API as it is.
    """
    h = hashlib.sha256()
    for p in GENERATOR_FILES:
        h.update(p.read_bytes())
    h.update(api.encode())
    return h.hexdigest()[:16]


def abi_diff(old, new):
    """The differences between two ABI descriptions, ignoring what a refactor may change without changing the
    ABI: each function's `signature` (the facade's documentation text) and the `generator_hash`.

    Returns one line per difference: a function (by C name) added, removed or changed in a field, a type added,
    removed or changed, or another top-level entry changed. Empty means the two describe the same ABI.
    """
    def strip(abi):
        abi = json.loads(json.dumps(abi))
        abi.pop('generator_hash', None)
        for f in abi.get('functions', []):
            f.pop('signature', None)
        return abi

    a, b = strip(old), strip(new)
    out = []
    fa = {f['c_name']: f for f in a.pop('functions', [])}
    fb = {f['c_name']: f for f in b.pop('functions', [])}
    for name in sorted(fa.keys() - fb.keys()):
        out.append(f'removed function {name} ({fa[name].get("key")})')
    for name in sorted(fb.keys() - fa.keys()):
        out.append(f'added function {name} ({fb[name].get("key")})')
    for name in sorted(fa.keys() & fb.keys()):
        for field in sorted(fa[name].keys() | fb[name].keys()):
            if fa[name].get(field) != fb[name].get(field):
                out.append(f'changed function {name}: {field}: {fa[name].get(field)!r} -> {fb[name].get(field)!r}')
    ta, tb = a.pop('types', {}), b.pop('types', {})
    for name in sorted(ta.keys() | tb.keys()):
        if name not in tb:
            out.append(f'removed type {name}')
        elif name not in ta:
            out.append(f'added type {name}')
        elif ta[name] != tb[name]:
            out.append(f'changed type {name}: {ta[name]!r} -> {tb[name]!r}')
    for key in sorted(a.keys() | b.keys()):
        if a.get(key) != b.get(key):
            out.append(f'changed {key}')
    return out


def abi_diff_main(rev):
    """Compare `bindings/abi.json` with its version at git revision `rev`; exit 1 when the ABIs differ."""
    r = subprocess.run(['git', 'show', f'{rev}:bindings/abi.json'], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f'git show {rev}:bindings/abi.json failed: {r.stderr.strip()}')
    diffs = abi_diff(json.loads(r.stdout), json.loads(ABI_OUT.read_text()))
    for d in diffs:
        print(d)
    print(f'abi diff against {rev}: {"none" if not diffs else f"{len(diffs)} differences"} '
          '(signatures and the generator hash are not compared)')
    sys.exit(1 if diffs else 0)


def emit_abi_constants(version):
    """Small generated modules used by handwritten runtimes without importing their API layers."""
    doc = '"""Generated from bindings/generator/manifest.toml; do not edit."""\n'
    return {
        PY_API_OUT.with_name('_abi.py'): doc + f'ABI_VERSION = {version}\n',
        CLIENT_OUT.with_name('_abi.mojo'): doc + f'comptime CLIENT_ABI_VERSION: UInt32 = {version}\n',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='the coverage gate: fail on gaps or stale outputs')
    parser.add_argument('--report', action='store_true', help='list the skipped overloads')
    parser.add_argument('--abi-diff', metavar='REV', nargs='?', const='origin/main',
                        help='compare bindings/abi.json with REV\'s (default origin/main), ignoring signatures and the '
                             'generator hash; exit 1 on any difference')
    args = parser.parse_args()
    if args.abi_diff:
        abi_diff_main(args.abi_diff)
    manifest = tomllib.loads(MANIFEST.read_text())
    types, names, decls, bound, skipped, problems = plan(manifest)
    nbound = sum(1 for k, *_ in bound)
    print(f'in scope: {len(names)} names; {nbound} overloads bound, {len(skipped)} skipped, {len(problems)} problems')
    if args.report:
        for k, r in skipped:
            print(f'  skipped {k}: {r}')
    if problems:
        for p in problems:
            print('  ' + p)
        sys.exit(1)
    shadowed = manifest.get('python_shadowed', {})
    ranged = manifest.get('python_ranged', {})
    h = generator_hash(emit_abi(types, decls, bound, skipped, '', shadowed, ranged))
    abi_text = emit_abi(types, decls, bound, skipped, h, shadowed, ranged)
    api_text, exact_text = emit_client(types, decls, bound, h)
    outputs = {**emit_abi_constants(ABI_VERSION), **emit_core(types, names, bound, h, manifest.get('parts', {})), CLIENT_OUT: api_text,
               EXACT_OUT: exact_text, ABI_OUT: abi_text, INIT_OUT: emit_init(names, types, bound)}
    py_api, py_named, py_problems, py_init = emit_python.emit(json.loads(abi_text), manifest.get('python_names', {}), types.values)
    keys = {f['key'] for f in json.loads(abi_text)['functions']}
    for key in manifest.get('python_names', {}):
        if key not in keys:
            py_problems.append(f'{key}: in [python_names] but not a bound overload')
    for section in ('python_shadowed', 'python_ranged'):
        for key, by in manifest.get(section, {}).items():
            if key not in keys or by not in keys:
                py_problems.append(f'{key}: in [{section}] but it or {by} is not a bound overload')
    if py_problems:
        print('Python client:')
        for p in py_problems:
            print('  ' + p)
        sys.exit(1)
    shadow = [f['key'] for f in json.loads(abi_text)['functions'] if f.get('python_shadowed_by')]
    print(f'Python client: {len(py_named)} overloads with explicit names, {len(shadow)} shadowed')
    if args.report:
        for key, name in py_named:
            print(f'  {key} -> {name}')
    outputs[PY_API_OUT] = py_api
    outputs[PY_INIT_OUT] = py_init
    stale = [p for p, text in outputs.items() if not p.is_file() or p.read_text() != text]
    extra = [p for p in list(CORE_DIR.glob('jd_shims_*.mojo')) + list(CORE_DIR.glob('jd_store_shims_*.mojo'))
             if p not in outputs]
    if args.check:
        stale += extra
        if stale:
            print('stale generated files (run bindings/generator/generate.py):', *[str(p.relative_to(ROOT)) for p in stale])
            sys.exit(1)
        print('coverage gate: ok')
        return
    for p in stale:
        p.write_text(outputs[p])
        print('wrote', p.relative_to(ROOT))
    for p in list(CORE_DIR.glob('jd_shims_*.mojo')) + list(CORE_DIR.glob('jd_store_shims_*.mojo')):
        if p not in outputs:
            p.unlink()
            print('removed', p.relative_to(ROOT))


if __name__ == '__main__':
    main()
