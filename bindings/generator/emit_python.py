"""Emit the Python client's generated layer from the ABI description (`bindings/abi.json`).

The output is `bindings/python/judgment/_api.py`: one `ctypes` prototype per
core function and one Python class per bound type, whose methods marshal
their arguments, make one core call, and wrap the results. Overloads share
their Mojo name and are chosen at run time by the types of the arguments.
Two overloads that one call could match are an ambiguity: the generator
refuses it unless `[python_names]` in the manifest gives one of them its own
name.
"""
import keyword
import re

from values import mangle, split_generic

TQ = '"' * 3

SCALAR_CTYPES = {'Int': 'c_int64', 'UInt64': 'c_uint64', 'UInt32': 'c_uint32', 'UInt8': 'c_uint8'}
OUT_CTYPES = {'int': 'c_int64', 'uint64': 'c_uint64', 'uint32': 'c_uint32', 'bool': 'c_uint8'}
OPERATORS = {'__and__', '__or__', '__invert__', '__eq__', '__ne__', '__add__', '__radd__', '__sub__', '__rsub__',
             '__mul__', '__rmul__', '__pow__', '__neg__', '__lt__', '__le__', '__gt__', '__ge__'}


class Ambiguity(Exception):
    pass


def py_default(param):
    """The Python default for a Mojo default expression; `_EMPTY` stands for an empty list, `_DEFAULT` for an
    expression evaluated per call (`default_py`)."""
    d = param.get('default')
    if d is None:
        return None, False
    if param.get('default_py'):
        return '_DEFAULT', True
    t = param.get('type', '')
    if (d in ('List()', f'{t}()') or re.fullmatch(r'List\[.*\]\(\)', d)) and t.startswith('List['):
        return '_EMPTY', True
    if d in ('True', 'False', 'None'):
        return d, True
    if re.fullmatch(r'"[^"\\]*"', d):
        return d, True
    m = re.fullmatch(r'(?:Int|UInt64|UInt32)\((-?\d+)\)', d)
    if m:
        return m.group(1), True
    if re.fullmatch(r'-?\d+', d):
        return d, True
    raise Ambiguity(f'a default the Python client cannot translate: {param["name"]} = {d}')


VALUE_KINDS = {'Int': 'int', 'Int64': 'int', 'UInt64': 'int', 'UInt32': 'int', 'UInt8': 'int', 'Integer': 'int',
               'Rational': 'rational', 'Float64': 'float', 'String': 'str', 'Bool': 'bool'}


def value_kind(t):
    base, gen = split_generic(t)
    if t in VALUE_KINDS:
        return VALUE_KINDS[t]
    if base == 'Optional':
        return 'optional:' + value_kind(gen[0])
    if base == 'List':
        return 'list'
    if base == 'Dict':
        return 'dict'
    if base == 'Tuple':
        return 'tuple'
    if base == 'Array':
        return 'bytes'
    return t


def kind_of(marshal):
    """The run-time class a value of this marshal kind must have, for dispatch."""
    if marshal == 'scope:session':
        return 'Session'
    if marshal == 'budget':
        return 'Budget'
    if marshal.startswith('value:'):
        return value_kind(marshal[len('value:'):])
    if marshal.startswith('object:'):
        return marshal.split(':', 1)[1]
    if marshal.startswith(('optional:consume:', 'optional:object:')):
        return 'optional:' + marshal.split(':', 2)[2]
    if marshal == 'string':
        return 'str'
    if marshal in ('int', 'uint64', 'uint32'):
        return 'int'
    if marshal == 'bool':
        return 'bool'
    if marshal == 'session':
        return 'Session'
    if marshal.startswith(('handle:', 'consume:')):
        return marshal.split(':', 1)[1]
    if marshal.startswith('variadic:'):
        return kind_of(marshal[len('variadic:'):])
    if marshal.startswith('list:'):
        return 'list'
    if marshal.startswith('optional:'):
        return 'optional:' + kind_of(marshal[len('optional:'):])
    raise Ambiguity(f'unknown marshal kind {marshal}')


def overlap(a, b):
    """Whether one value can have both run-time kinds."""
    oa, ob = a.startswith('optional:'), b.startswith('optional:')
    if oa and ob:
        return True  # None
    a, b = (a[len('optional:'):] if oa else a), (b[len('optional:'):] if ob else b)
    ints = {'int', 'int64', 'beyond_int64', 'rational'}  # an int is also a rational
    if a in ints and b in ints:
        return {a, b} != {'int64', 'beyond_int64'}
    return a == b


def args_of(f):
    """An overload's arguments; in a `[python_ranged]` overload, its integer arguments match by range."""
    out = [p for p in f['params'] if p.get('role') == 'argument']
    r = f.get('python_range')
    if r:
        out = [dict(p, kind=r) if kind_of(p['marshal']) == 'int' else p for p in out]
    return out


def kind_of_param(p):
    return p.get('kind') or kind_of(p['marshal'])


def _excludes(x, y):
    """Whether every call that binds overload `x` fails to bind `y`, through one required parameter of `x`.

    For a required parameter of `x` at position j named n: a call gives it a value positionally or as `n=`.
    Positionally, `y` receives the same value at position j, so `y` fails when it has no parameter there (and no
    variadic one) or one of a kind no value shares. By keyword, `y` fails when it has no parameter named n, or
    has it at position j with such a kind.
    """
    var_at = next((i for i, q in enumerate(y) if q['marshal'].startswith('variadic:')), None)
    positional_y = [q for q in y if not q.get('keyword_only') and not q['marshal'].startswith('variadic:')]
    if var_at is not None:
        positional_y = positional_y[:var_at]
    for j, p in enumerate(x):
        if p.get('default') is not None or p['marshal'].startswith('variadic:') or p.get('keyword_only'):
            continue
        k = kind_of_param(p)
        if j < len(positional_y):
            positional = not overlap(k, kind_of_param(positional_y[j]))
        elif var_at is not None:
            positional = not overlap(k, kind_of_param(y[var_at]))  # the variadic takes it
        else:
            positional = True
        named = [q for q in y if q['name'] == p['name'] and not q['marshal'].startswith('variadic:')]
        by_name = not named or (j < len(positional_y) and named[0] is positional_y[j]
                                and not overlap(k, kind_of_param(named[0])))
        if positional and by_name:
            return True
    return False


def disjoint(f, g):
    """Whether no call can bind to both overloads (a conservative test; see `_excludes`)."""
    pa, pb = args_of(f), args_of(g)
    return _excludes(pa, pb) or _excludes(pb, pa)


class Emitter:
    def __init__(self, abi, explicit, values=None):
        self.abi = abi
        self.values = values
        self.types = abi['types']
        self.explicit = explicit
        self.lines = []
        self.problems = []
        self.named = []

    # -- marshalling of one argument: (statements, call expressions, argtypes)

    def arg(self, p, scope):
        n, m = p['name'], p['marshal']
        v = f'a_{n}'
        if m == 'scope:session':
            return [f'_session_id({n})'], [], []   # the call's session: passed as the first C argument
        if m == 'budget':
            # Taken just before the call and given back after it: one call uses a Budget at a time.
            self.budgets.append((n, v))
            return [f'_need_budget({n}, {n!r})'], [f'byref({v})'], ['c_void_p']
        if m.startswith('object:'):
            t = m.split(':', 1)[1]
            return [], [f'_h({n}, {t})'], ['c_uint64']
        if m.startswith(('optional:consume:', 'optional:object:')):
            t = m.split(':', 2)[2]
            return [], [f'0 if {n} is None else _h({n}, {t})'], ['c_uint64']
        if m.startswith('value:'):
            t = m.split(':', 1)[1]
            return ([f'{v} = _encode(_enc_{mangle(t)}, {n}, {n!r})'], [v, f'len({v})'], ['c_char_p', 'c_int64'])
        if m == 'string':
            return [f'{v} = _text({n})'], [v, f'len({v})'], ['c_char_p', 'c_int64']
        if m == 'optional:string':
            return ([f'{v} = None if {n} is None else _text({n})'], [v, f'-1 if {v} is None else len({v})'],
                    ['c_char_p', 'c_int64'])
        if m in ('int', 'uint64', 'uint32'):
            ct = {'int': 'c_int64', 'uint64': 'c_uint64', 'uint32': 'c_uint32'}[m]
            return [f'{n} = _need_int({n}, {n!r}, {m!r})'], [n], [ct]
        if m == 'bool':
            return [f'_need_bool({n}, {n!r})'], [f'1 if {n} else 0'], ['c_uint8']
        if m == 'session':
            return [], [f'_session_id({n})'], ['c_uint64']
        if m.startswith('handle:'):
            t = m.split(':', 1)[1]
            return [], [f'_h({n}, {t})'], ['c_uint64']
        if m.startswith('consume:'):
            t = m.split(':', 1)[1]
            return [], [f'_h({n}, {t})'], ['c_uint64']
        if m.startswith('optional:handle:'):
            t = m.split(':', 2)[2]
            return [], [f'0 if {n} is None else _h({n}, {t})'], ['c_uint64']
        if m in ('list:string',):
            return [f'{v} = _encode_strings(_list({n}, {n!r}))'], [v, f'len({v})'], ['c_char_p', 'c_int64']
        if m == 'list:int':
            return [f'{v} = _words([_int_item(x) for x in _list({n}, {n!r})])'], [v, f'len({v})'], ['c_void_p', 'c_int64']
        if m.startswith(('list:handle:', 'variadic:handle:')):
            t = m.split(':', 2)[2]
            return [f'{v} = _words([_h(x, {t}) for x in _list({n}, {n!r})])'], [v, f'len({v})'], ['c_void_p', 'c_int64']
        if m.startswith('optional:list:handle:'):
            t = m.split(':', 3)[3]
            return ([f'{v} = None if {n} is None else _words([_h(x, {t}) for x in _list({n}, {n!r})])'],
                    [v, f'-1 if {v} is None else len({v})'], ['c_void_p', 'c_int64'])
        if m == 'list:list:int' or m.startswith('list:list:handle:'):
            item = '_int_item' if m == 'list:list:int' else f'lambda x: _h(x, {m.split(":", 3)[3]})'
            return [f'{v} = _nested({n}, {n!r}, {item})'], [v, f'len({v})'], ['c_void_p', 'c_int64']
        if m.startswith('list:tuple:'):
            comps = m[len('list:tuple:'):].split(',')
            st, ex, ty = [f'{v} = _list({n}, {n!r})'], [], []
            for j, c in enumerate(comps):
                if c == 'string':
                    st.append(f'{v}_{j} = _encode_strings([x[{j}] for x in {v}])')
                    ex += [f'{v}_{j}', f'len({v}_{j})']
                    ty += ['c_char_p', 'c_int64']
                else:
                    t = c.split(':', 1)[1]
                    st.append(f'{v}_{j} = _words([_h(x[{j}], {t}) for x in {v}])')
                    ex += [f'{v}_{j}', f'len({v}_{j})']
                    ty += ['c_void_p', 'c_int64']
            return st, ex, ty
        raise Ambiguity(f'no Python marshalling for {m}')

    # -- one result: (declarations, out expressions, argtypes, value expression)

    def result(self, r, i, scope):
        m = r['marshal']
        o = f'r{i}'
        if m in ('string', 'optional:string', 'list:string', 'list:list:string') or \
                m.startswith(('list:handle:', 'list:int', 'list:uint')):
            decl = [f'{o}_p = c_int64(0)', f'{o}_n = c_int64(0)']
            outs = [f'byref({o}_p)', f'byref({o}_n)']
            types = ['c_void_p', 'c_void_p']
            if m == 'string':
                val = f'_take_text({o}_p.value, {o}_n.value)'
            elif m == 'optional:string':
                val = f'None if {o}_n.value == -1 else _take_text({o}_p.value, {o}_n.value)'
            elif m == 'list:string':
                val = f'_take_strings({o}_p.value, {o}_n.value)'
            elif m == 'list:list:string':
                val = f'_take_string_lists({o}_p.value, {o}_n.value)'
            elif m.startswith('list:handle:'):
                t = m.split(':', 2)[2]
                val = (f'[_wrap_data({t}, h) for h in _take_words({o}_p.value, {o}_n.value)]'
                       if self.types[t]['ownership'] == 'data'
                       else f'[_wrap({t}, {scope}, h) for h in _take_words({o}_p.value, {o}_n.value)]')
            elif m == 'list:int':
                val = f'_take_ints({o}_p.value, {o}_n.value)'
            else:
                val = f'_take_words({o}_p.value, {o}_n.value)'
            return decl, outs, types, val
        if m in OUT_CTYPES:
            ct = OUT_CTYPES[m]
            val = f'{o}.value != 0' if m == 'bool' else f'{o}.value'
            return [f'{o} = {ct}(0)'], [f'byref({o})'], ['c_void_p'], val
        if m == 'session':
            return [f'{o} = c_uint64(0)'], [f'byref({o})'], ['c_void_p'], f'_wrap_session({o}.value)'
        if m.startswith('object:'):
            t = m.split(':', 1)[1]
            return [f'{o} = c_uint64(0)'], [f'byref({o})'], ['c_void_p'], f'_wrap_object({t}, {o}.value)'
        if m.startswith('value:'):
            t = m.split(':', 1)[1]
            return ([f'{o}_p = c_int64(0)', f'{o}_n = c_int64(0)'], [f'byref({o}_p)', f'byref({o}_n)'],
                    ['c_void_p', 'c_void_p'], f'_take_value({o}_p.value, {o}_n.value, {scope}, _dec_{mangle(t)})')
        if m.startswith(('handle:', 'optional:handle:')):
            t = m.rsplit(':', 1)[1]
            make = (f'_wrap_data({t}, {o}.value)' if self.types[t]['ownership'] == 'data'
                    else f'_wrap({t}, {scope}, {o}.value)')
            if m.startswith('optional:'):
                make = f'None if {o}.value == 0 else {make}'
            return [f'{o} = c_uint64(0)'], [f'byref({o})'], ['c_void_p'], make
        raise Ambiguity(f'no Python result for {m}')

    # -- one overload as a Python function taking bound values

    def body(self, f, fn_name, owner):
        params = []
        call, types, pre, post = [], [], [], []
        sf = f.get('session_from')
        own = self.types[owner]['ownership'] if owner else None
        scope = 'None'
        if sf:
            if sf['from'] == 'value_list_first':
                p_name, field, ty = sf['param'], sf['field'], sf['type']
                pre.append(f's_id_ = _scope({p_name}.{field}[0])._id if (isinstance({p_name}, {ty}) and isinstance({p_name}.{field}, (list, tuple)) and len({p_name}.{field})) else 0')
                call.append('s_id_')
                types.append('c_uint64')
            else:
                if sf['from'] == 'self':
                    scope = 'self' if own == 'session' else 'self._s'
                elif sf['from'] == 'param':
                    scope = f'_scope({sf["param"]})'
                else:
                    scope = f'_list_scope({sf["param"]}, {sf["component"]})'
                pre.append(f's_ = {scope}')
                scope = 's_'
                call.append('s_._id')
                types.append('c_uint64')
        elif f.get('result_session'):
            scope = f['result_session']
        recv = f.get('receiver') is not None
        if any(p.get('role') == 'self' for p in f['params']):
            call.append('self._h')
            types.append('c_uint64')
        self.after = []
        self.budgets = []
        for p in args_of(f):
            st, ex, ty = self.arg(p, scope)
            pre += st
            call += ex
            types += ty
            if p['marshal'].startswith('consume:'):
                post.append(f'_spend({p["name"]})')
            if p['marshal'].startswith('optional:consume:'):
                post.append(f'if {p["name"]} is not None: _spend({p["name"]})')
        decls, vals = [], []
        for i, r in enumerate(f['results']):
            d, outs, ty, val = self.result(r, i, scope)
            decls += d
            call += outs
            types += ty
            vals.append(val)
        call.append('byref(err)')
        types.append('c_void_p')
        variant = f', {f["variant"]!r}' if f.get('variant', 'default') != 'default' else ''
        self.lines.append(f'_F_{f["c_name"]} = _fn({f["c_name"]!r}, [{", ".join(types)}]{variant})')
        sig = (['self'] if recv or f['method'] == '__init__' else []) + [p['name'] for p in args_of(f)]
        lines = [f'def {fn_name}({", ".join(sig)}):']
        lines.append('    err = c_int64(0)')
        lines += ['    ' + x for x in pre + decls]
        invoke = f'_F_{f["c_name"]}({", ".join(call)})'
        calling = [f'st = {invoke}']
        if not f['raises']:
            calling += ['k_ = 0', 'while st == _BUSY:', '    k_ = _backoff(k_)', f'    st = {invoke}']
        if post:
            calling.append('if st not in (_BUSY, _BAD_HANDLE):  # the core took the value (G9 refusals come first)')
            calling += ['    ' + x for x in post]
        calling += self.after
        if self.budgets:
            lines += [f'    {v} = _budget_take({n}, {n!r})' for n, v in self.budgets]
            lines.append('    try:')
            lines += ['        ' + x for x in calling]
            lines.append('    finally:')
            lines += [f'        _budget_give({n}, {v})' for n, v in self.budgets]
        else:
            lines += ['    ' + x for x in calling]
        lines.append('    _check(st, err)')
        if f['method'] == '__init__':
            o = 'r0'
            if own == 'session':
                lines.append(f'    _init_session(self, {o}.value)')
            elif own == 'data':
                lines.append(f'    _init_data(self, {o}.value)')
            elif own == 'object':
                lines.append(f'    _init_object(self, {o}.value)')
            else:
                lines.append(f'    _init_handle(self, {scope}, {o}.value)')
        elif len(vals) == 1:
            lines.append(f'    return {vals[0]}')
        elif vals:
            lines.append(f'    return ({", ".join(vals)})')
        return lines

    # -- a parameter specification for the run-time binder

    def spec(self, f):
        out = []
        for p in args_of(f):
            default, has = py_default(p)
            if default == '_DEFAULT':
                raise Ambiguity(f'{f["key"]}: an overloaded method with a computed default ({p["name"]})')
            out.append((p['name'], kind_of_param(p), has, default, bool(p.get('keyword_only')),
                        p['marshal'].startswith('variadic:')))
        return out

    def py_params(self, f):
        """A direct Python signature for an overload that needs no dispatch."""
        ps, kw = [], False
        for p in args_of(f):
            default, has = py_default(p)
            if p['marshal'].startswith('variadic:'):
                ps.append(f'*{p["name"]}')
                kw = True
                continue
            if p.get('keyword_only') and not kw:
                ps.append('*')
                kw = True
            ps.append(f'{p["name"]}={default}' if has else p['name'])
        return ps

    def emit(self):
        L = []
        groups = {}
        for f in self.abi['functions']:
            if f.get('python_shadowed_by'):
                continue  # [python_shadowed]: another overload takes every value it takes
            groups.setdefault((f.get('owner'), f['method']), []).append(f)
        classes = {}
        functions = []
        for (owner, method), fs in groups.items():
            (classes.setdefault(owner, []) if owner else functions).append((method, fs))
        head = [f'{TQ}The Python client\'s generated layer: core prototypes and the bound types.', '',
              'Generated by `bindings/generator/generate.py` from `bindings/abi.json`; do not edit.', f'{TQ}', '',
              'from ctypes import byref, c_char_p, c_int64, c_uint8, c_uint32, c_uint64, c_void_p',
              'from fractions import Fraction', '',
              'from ._core import (',
              '    _BAD_HANDLE, _BUSY, _DEFAULT, _EMPTY, _Handle, _Object, _Record, _backoff, _bind, _budget_give, _budget_take,',
              '    _check, _need_budget,',
              '    _dec_complex_ball, _dec_integer, _dec_literal_value, _dec_poly_term, _dec_poly_value, _dec_rational, _dict,',
              '    _enc_integer, _enc_literal_value, _enc_poly_term, _enc_poly_value, _enc_rational, _encode, _encode_strings,',
              '    _fn, _h, _init_data, _init_handle, _init_object, _init_session, _int_item, _list, _list_scope, _make,',
              '    _need_bool, _need_int, _need_record, _nested, _no_truth, _record_text, _register, _register_api, _scope,',
              '    _session_id, _set_kernel_kinds, _spend, _take_ints, _take_string_lists, _take_strings, _take_text,',
              '    _take_value, _take_words, _text, _tuple, _verify_core, _words, _wrap, _wrap_data, _wrap_object,',
              '    _wrap_session, _yield, ComplexBall, LiteralValue, PolyTerm, PolyValue,',
              ')', '',
              f'ABI_VERSION = {self.abi["abi_version"]}',
              f'GENERATOR_HASH = {self.abi["generator_hash"]!r}', '',
              '_verify_core(ABI_VERSION, GENERATOR_HASH)',
              f'_set_kernel_kinds({self.abi.get("kernel_error_kinds", {})!r})', '']
        order = [n for n in self.types if not self.types[n].get('custom')]
        after = []
        for owner in order:
            info = self.types[owner]
            if info['ownership'] == 'record':
                L += self.record(owner, info)
                for method, fs in classes.get(owner, []):
                    L += self.method(owner, method, fs)
                after += [f'{owner}.{cn} = {cv}' for cn, cv in info.get('constants', [])]
                continue
            base = {'session': '_Handle', 'data': '_Handle', 'copyable': '_Handle', 'movable': '_Handle',
                    'object': '_Object'}[info['ownership']]
            L += ['', '', f'class {owner}({base}):',
                  f'    {TQ}`{owner}`: {"an opaque handle" if info["opaque"] else "the facade type"} '
                  f'({info["ownership"]}).{TQ}', '',
                  f'    _OWNERSHIP = {info["ownership"]!r}', '    __slots__ = ()']
            if info['ownership'] == 'object':
                variant = f', {info["variant"]!r}' if info.get('variant') else ''
                self.lines.append(f'_FREE_{owner} = _fn({info["free"]!r}, [c_uint64]{variant})')
                L += [f'    _FREE = staticmethod(lambda h: _FREE_{owner}(h))']
                if info.get('copy'):
                    self.lines.append(f'_COPY_{owner} = _fn({info["copy"]!r}, [c_uint64, c_void_p, c_void_p]{variant})')
                    L += ['', '    def copy(self):', f'        {TQ}A copy: a new object with the same value (the facade type is Copyable).{TQ}',
                          '        err = c_int64(0)', '        r0 = c_uint64(0)', f'        st = _COPY_{owner}(self._h, byref(r0), byref(err))',
                          '        k_ = 0', '        while st == _BUSY:', '            k_ = _backoff(k_)',
                          f'            st = _COPY_{owner}(self._h, byref(r0), byref(err))', '        _check(st, err)',
                          f'        return _wrap_object({owner}, r0.value)', '', '    __copy__ = copy',
                          '', '    def __deepcopy__(self, memo):', '        return self.copy()']
            has_eq = False
            for method, fs in classes.get(owner, []):
                if method == 'write_to':
                    L += ['', '    def __str__(self):']
                    L += self.write_method(fs[0], owner)
                    continue
                if method == '__eq__':
                    has_eq = True
                L += self.method(owner, method, fs)
            if has_eq:
                L += ['', '    __hash__ = None', '    __bool__ = _no_truth']
            after += [f'{owner}.{cn} = {cv}' for cn, cv in info.get('constants', [])]
        for method, fs in functions:
            L += ['', ''] + self.method(None, method, fs)
        L += ['', ''] + after
        L += ['', '', f'_register({", ".join(order)})', '_register_api(globals())']
        codecs = ['', '', '# Value codecs (bindings/generator/values.py)', '']
        want = []
        for f in self.abi['functions']:
            want += [('enc', p['marshal'][6:]) for p in args_of(f) if p['marshal'].startswith('value:')]
            want += [('dec', r['marshal'][6:]) for r in f['results'] if r['marshal'].startswith('value:')]
        want += [('enc', n) for n, i in self.types.items() if i['ownership'] == 'record' and i.get('write')]
        for d, ty in self.values.closure(want):
            codecs += ['', self.values.py_codec(d, ty)]
        return '\n'.join(head + ['', '# Prototypes and implementations', ''] + self.lines + ['', '', '# Types'] + L
                         + codecs).rstrip() + '\n'

    def record(self, name, info):
        """A record: a plain Python value with the facade's fields, constructor, comparison and text."""
        fields = [n for n, _ in info['fields']]
        init = info.get('init')
        out = ['', '', f'class {name}(_Record):', f'    {TQ}`{name}`: the facade\'s record, as a Python value.{TQ}', '',
               f'    __slots__ = {tuple(fields)!r}', f'    _FIELDS = {tuple(fields)!r}', '']
        if init is not None:
            ps, body = [], []
            for a in init:
                d = a.get('default_py')
                # Anything but a literal is evaluated per call: a fresh list or record, or a constant defined later.
                mutable = d is not None and not re.fullmatch(r'True|False|None|-?\d+(\.\d+)?|"[^"\\]*"', d)
                ps.append(f'{a["name"]}=_DEFAULT' if mutable else (f'{a["name"]}={d}' if d is not None else a['name']))
                body.append(f'        self.{a["name"]} = ({d}) if {a["name"]} is _DEFAULT else {a["name"]}' if mutable
                            else f'        self.{a["name"]} = {a["name"]}')
            out += [f'    def __init__(self, {", ".join(ps)}):', f'        {TQ}As the facade\'s constructor.{TQ}'] + body
        else:
            out += [f'    def __init__(self, {", ".join(fields)}):', f'        {TQ}The fieldwise constructor, as the facade\'s.{TQ}']
            out += [f'        self.{n} = {n}' for n in fields] or ['        pass']
        if '__eq__' in info.get('methods', []):
            out += ['', '    def __eq__(self, other):', '        if type(other) is not type(self):', '            return NotImplemented',
                    '        return all(getattr(self, n) == getattr(other, n) for n in self._FIELDS)']
            if 'Hashable' in info.get('traits', []):
                out += ['', '    def __hash__(self):', '        return hash(tuple(getattr(self, n) for n in self._FIELDS))']
            else:
                out += ['', '    __hash__ = None']
        if info.get('write'):
            variant = f', {info["variant"]!r}' if info.get('variant') else ''
            self.lines.append(f'_W_{name} = _fn({info["write"]!r}, [c_char_p, c_int64, c_void_p, c_void_p, c_void_p]{variant})')
            out += ['', '    def __str__(self):', f'        return _record_text(_W_{name}, _enc_{mangle(name)}, self)']
        return out

    def write_method(self, f, owner):
        own = self.types[owner]['ownership']
        call = ['self._h'] if own == 'data' else ['self._s._id', 'self._h']
        types = ['c_uint64'] * len(call) + ['c_void_p', 'c_void_p', 'c_void_p']
        self.lines.append(f'_F_{f["c_name"]} = _fn({f["c_name"]!r}, [{", ".join(types)}])')
        return ['        err = c_int64(0)', '        p = c_int64(0)', '        n = c_int64(0)',
                f'        st = _F_{f["c_name"]}({", ".join(call)}, byref(p), byref(n), byref(err))',
                '        k_ = 0', '        while st == _BUSY:', '            k_ = _backoff(k_)',
                f'            st = _F_{f["c_name"]}({", ".join(call)}, byref(p), byref(n), byref(err))',
                '        _check(st, err)', '        return _take_text(p.value, n.value)']

    def method(self, owner, method, fs):
        """One Python method (or function) for a Mojo name: direct for one overload, dispatched for several."""
        pad = '    ' if owner else ''
        explicit = {f['key']: self.explicit[f['key']] for f in fs if f['key'] in self.explicit}
        plain = [f for f in fs if f['key'] not in explicit]
        out = []
        for f in fs:
            if f['key'] in explicit:
                name = explicit[f['key']]
                self.named.append((f['key'], name))
                out += self.one(owner, name, f, pad)
        if not plain:
            return out
        for i in range(len(plain)):
            for j in range(i + 1, len(plain)):
                if not disjoint(plain[i], plain[j]):
                    self.problems.append(f'{plain[i]["key"]} and {plain[j]["key"]}: one Python call can match both; '
                                         f'give one an explicit name in [python_names]')
        name = method
        bad = [p['name'] for f in plain for p in args_of(f) if keyword.iskeyword(p['name'])]
        if bad:
            self.problems.append(f'{plain[0]["key"]}: parameter names {bad} are Python keywords')
        if keyword.iskeyword(name):
            self.problems.append(f'{plain[0]["key"]}: the name is a Python keyword; give it a name in [python_names]')
            return out
        if len(plain) == 1:
            return out + self.one(owner, name, plain[0], pad)
        # Dispatch by the arguments' run-time types; the specification order is the overloads' order.
        impls = []
        for k, f in enumerate(plain):
            impl = f'_{(owner or "fn")}_{method.strip("_")}_{k}'
            body = self.body(f, impl, owner)
            static = owner and f.get('receiver') is None and method != '__init__'
            self.lines += [''] + body
            impls.append((impl, self.spec(f), static))
        out += ['']
        recv = owner and any(f.get('receiver') is not None or method == '__init__' for f in plain)
        operator = method in OPERATORS and method not in ('__eq__', '__ne__')
        table = f'_D_{owner or "fn"}_{method.strip("_")}'
        self.lines.append(f'{table} = [{", ".join(f"({impl}, {spec!r})" for impl, spec, _ in impls)}]')
        if recv:
            out.append(f'{pad}def {name}(self, *args, **kwargs):')
            out.append(f'{pad}    {TQ}Overloaded: dispatched by argument types ({len(plain)} overloads).{TQ}')
            out.append(f'{pad}    return _bind({table}, self, args, kwargs, {operator!r}, {name!r})')
        else:
            if owner:
                out.append(f'{pad}@staticmethod')
            out.append(f'{pad}def {name}(*args, **kwargs):')
            out.append(f'{pad}    {TQ}Overloaded: dispatched by argument types ({len(plain)} overloads).{TQ}')
            out.append(f'{pad}    return _bind({table}, None, args, kwargs, False, {name!r})')
        return out

    def one(self, owner, name, f, pad):
        recv = f.get('receiver') is not None
        ps = self.py_params(f)
        impl = f'_{(owner or "fn")}_{name.strip("_")}_impl'
        body = self.body(f, impl, owner)
        self.lines += [''] + body
        args = [('*' + p['name']) if p['marshal'].startswith('variadic:') else
                ('[] if ' + p['name'] + ' is _EMPTY else ' + p['name']) if py_default(p)[0] == '_EMPTY' else
                (f'({p["default_py"]["expr"]}) if {p["name"]} is _DEFAULT else {p["name"]}')
                if py_default(p)[0] == '_DEFAULT' else p['name']
                for p in args_of(f)]
        args = [a if not a.startswith('*') else a[1:] for a in args]
        out = ['']
        doc = f'{TQ}Mirrors `{f.get("signature", f["key"])}`; one call of `{f["c_name"]}`.{TQ}'
        if f['method'] == '__init__':
            out += [f'{pad}def __init__(self{", " if ps else ""}{", ".join(ps)}):', f'{pad}    {doc}',
                    f'{pad}    {impl}(self{", " if args else ""}{", ".join(args)})']
        elif recv:
            out += [f'{pad}def {name}(self{", " if ps else ""}{", ".join(ps)}):', f'{pad}    {doc}',
                    f'{pad}    return {impl}(self{", " if args else ""}{", ".join(args)})']
        else:
            if owner:
                out.append(f'{pad}@staticmethod')
            out += [f'{pad}def {name}({", ".join(ps)}):', f'{pad}    {doc}',
                    f'{pad}    return {impl}({", ".join(args)})']
        return out


def emit(abi, explicit, values=None):
    """The generated `_api.py`, the explicitly named overloads, and the problems (ambiguities, untranslatable defaults)."""
    e = Emitter(abi, explicit, values)
    try:
        text = e.emit()
    except Ambiguity as x:
        return '', [], [str(x)], ''
    names = sorted(set(abi['types']) | {f['method'] for f in abi['functions'] if f.get('owner') is None})
    init = (f'{TQ}The `judgment` facade over the prebuilt core (`libjudgment`), for Python.\n\n'
            'Generated by `bindings/generator/generate.py`; do not edit. The names mirror the Mojo facade; every\n'
            'call goes to the core through `ctypes`, and the session is the only context: no call takes another.\n'
            f'{TQ}\n\n'
            'from ._core import Budget, ErrorKind, JudgmentError, LibErrorKind, StoreError, StoreErrorKind\n'
            'from ._mathlib import fetch_mathlib\n'
            f'from ._api import (\n    {", ".join(names)},\n)\n')
    return text, sorted(e.named), e.problems, init
