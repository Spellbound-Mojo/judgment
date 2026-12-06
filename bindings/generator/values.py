"""The value encoding: codecs for records, apn numbers and their containers, for the core and both clients.

A value crosses the C interface as one byte buffer. The encoding is the same
in the core (`jd_runtime.mojo`: `Reader`, `Writer`; `jd_values.mojo`), the
Mojo client and the Python client, and `abi.json` states it:

- `Int`, `Int64`, `UInt64`: 8 bytes; `UInt32`: 4; `UInt8`, `Bool`: 1;
  `Float64`: its 8 IEEE bytes; all little-endian;
- `String`: a u32 byte length and the UTF-8 bytes;
- `Integer`, `Rational`, `ComplexBall`, `LiteralValue`, `PolyValue`,
  `PolyTerm`: as `jd_values.mojo` states;
- `Optional[T]`: a byte, 0 for none or 1 followed by the value;
- `List[T]`: a u32 count and the items; `Dict[K, V]`: a u32 count and the
  (key, value) pairs in the dictionary's order; `Tuple[...]`: the items;
- `Array[UInt8, N]`: its N bytes;
- a record: its fields in declaration order;
- a session-owned value (`Expr`, `Fact`, ...): its u64 handle in the call's
  session (the core's codecs take the session box's address, 0 when the call
  has no session and its values hold no handles).

This module emits one decoder and one encoder per type that a bound
signature needs, for each target; it holds no facade knowledge.
"""
import re

SCALAR_CODEC = {'Int': 'int', 'Int64': 'int', 'UInt64': 'u64', 'UInt32': 'u32', 'UInt8': 'u8', 'Bool': 'bool',
                'Float64': 'f64'}
APN = {'Integer', 'Rational'}


def split_generic(t):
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


def mangle(t):
    return re.sub(r'_+', '_', re.sub(r'\W', '_', t)).strip('_')


class Values:
    """The value types of one generation: which types encode, and their codecs per target."""

    def __init__(self, types, records):
        self.types = types          # generate.Types
        self.records = records      # name -> {'fields': [(name, type)], ...}

    def own(self, t):
        return self.types.own(t)

    def encodable(self, t):
        """Whether `t` crosses in the value encoding."""
        base, gen = split_generic(t)
        if t in SCALAR_CODEC or t == 'String' or t in APN:
            return True
        if self.own(t) == 'record':
            return True
        if self.own(t) in ('copyable', 'data'):
            return True
        if base in ('Optional', 'List') and len(gen) == 1:
            return self.encodable(gen[0])
        if base == 'Tuple':
            return all(self.encodable(g) for g in gen)
        if base == 'Dict' and len(gen) == 2:
            return gen[0] == 'String' and self.encodable(gen[1])
        if base == 'Array' and len(gen) == 2 and gen[0] == 'UInt8' and gen[1].isdigit():
            return True
        return False

    def parts(self, t):
        """The types `t` is built from, `t` included (records through their fields)."""
        out = [t]
        base, gen = split_generic(t)
        if self.own(t) == 'record' and not self.types.info[t].get('custom'):
            for _, ft in self.records[t]['fields']:
                out += self.parts(ft)
        elif t in ('LiteralValue', 'PolyValue', 'PolyTerm'):
            out += ['Integer', 'Rational']
        elif t == 'ComplexBall':
            out += ['Rational']
        elif base in ('Optional', 'List', 'Tuple', 'Dict'):
            for g in gen:
                out += self.parts(g)
        return out

    def handles(self, t):
        """The session-owned types inside `t`: a decoder needs the call's session, an encoder reserves slots."""
        return sorted({x for x in self.parts(t) if self.own(x) == 'copyable'})

    def data_handles(self, t):
        """The data-arena handle types inside `t`: an encoder reserves arena slots."""
        return sorted({x for x in self.parts(t) if self.own(x) == 'data'})

    def exact(self, t):
        """Whether `t` involves an apn number: the Mojo client keeps such types in `judgment.exact`."""
        return any(x in APN or (self.own(x) == 'record' and x in ('ComplexBall',)) for x in self.parts(t))

    def store(self, t):
        return any(self.types.info.get(x, {}).get('variant') == 'store' for x in self.parts(t)
                   if x in self.types.info)

    def uses_two_session_codec(self, t):
        """Whether `t` contains a record whose fields belong to different sessions (`field_sessions`)."""
        return any(bool(self.types.info.get(x, {}).get('field_sessions')) for x in self.parts(t))

    # -- the closure of codecs a target needs

    def closure(self, wanted):
        """`wanted`: (direction, type) pairs; returns every (direction, type) whose codec those call, in order."""
        seen, order = set(), []

        def visit(d, t):
            if (d, t) in seen:
                return
            seen.add((d, t))
            base, gen = split_generic(t)
            if self.own(t) == 'record' and not self.types.info[t].get('custom'):
                for _, ft in self.records[t]['fields']:
                    sub_d = 'dec2' if d == 'dec2' and self.uses_two_session_codec(ft) else ('dec' if d == 'dec2' else d)
                    visit(sub_d, ft)
            elif base in ('Optional', 'List', 'Tuple', 'Dict'):
                for g in gen:
                    sub_d = 'dec2' if d == 'dec2' and self.uses_two_session_codec(g) else ('dec' if d == 'dec2' else d)
                    visit(sub_d, g)
            order.append((d, t))

        for d, t in wanted:
            visit(d, t)
        return order

    # -- the core (Mojo)

    def core_codec2(self, t):
        """Two-session core decoder for a record with `field_sessions` (and containers of it)."""
        m = mangle(t)
        base, gen = split_generic(t)
        T = self.types
        head = f'def dec2_{m}(mut r: Reader, ps: Int, pt: Int, sa: UInt64, ta: UInt64, mut es: UInt64) raises Fail -> {t}:'
        if base == 'List':
            body = [f'var out = List[{gen[0]}]()', 'for _ in range(r.count()):',
                    f'    out.append(dec2_{mangle(gen[0])}(r, ps, pt, sa, ta, es))', 'return out^']
        elif base == 'Optional':
            body = ['if r.bool():', f'    return Optional[{gen[0]}](dec2_{mangle(gen[0])}(r, ps, pt, sa, ta, es))',
                    f'return Optional[{gen[0]}](None)']
        elif self.own(t) == 'record':
            fs = self.records[t]['fields']
            roles = T.info[t].get('field_sessions', {})
            body = []
            for n, ft in fs:
                role = roles.get(n, 'source')
                ptr = 'pt' if role == 'target' else 'ps'
                sid = 'ta' if role == 'target' else 'sa'
                if self.uses_two_session_codec(ft):
                    body.append(f'var f_{n} = dec2_{mangle(ft)}(r, ps, pt, sa, ta, es)')
                else:
                    if self.handles(ft):
                        body.append(f'es = {sid}')
                    body.append(f'var f_{n} = dec_{mangle(ft)}(r, {ptr})')
            body.append(f'return {t}({", ".join(f"f_{n}" + ("" if ft in SCALAR_CODEC else "^") for n, ft in fs)})')
        else:
            raise ValueError(f'no two-session decoder for {t}')
        return '\n'.join([head] + ['    ' + b for b in body]) + '\n'

    def core_codec(self, d, t):
        m = mangle(t)
        base, gen = split_generic(t)
        T = self.types
        if d == 'dec':
            head = f'def dec_{m}(mut r: Reader, p: Int) raises Fail -> {t}:'
            if t in SCALAR_CODEC:
                body = [f'return {"Int64(r.int())" if t == "Int64" else "r." + SCALAR_CODEC[t] + "()"}']
            elif t == 'String':
                body = ['return r.string()']
            elif 'code_constants' in T.info.get(t, {}):
                # Reader failures retain their existing domain; only the native
                # constructor's LibError is translated to the C error carrier.
                body = ['var code = r.u8()', 'try:', f'    return {t}(code)',
                        'except e:', '    raise Fail(e)']
            elif T.info.get(t, {}).get('custom') or t in APN:
                if t == 'ComplexBall':
                    raise ValueError('a ComplexBall argument (it is only ever a result)')
                body = [f'return dec_{snake(t)}(r)']
            elif self.own(t) == 'copyable':
                body = ['if p == 0:', '    raise Fail(BAD_HANDLE, "a handle without a session")',
                        f'return Pointer[Box, MutAnyOrigin](unsafe_from_address=p)[].{T.table(t)}.ptr(r.u64())[].copy()']
            elif self.own(t) == 'data':
                body = [f'return arena_get_{snake(t)}(r.u64())']
            elif base == 'Optional':
                body = ['if r.bool():', f'    return Optional[{gen[0]}](dec_{mangle(gen[0])}(r, p))',
                        f'return Optional[{gen[0]}](None)']
            elif base == 'List':
                body = [f'var out = List[{gen[0]}]()', 'for _ in range(r.count()):',
                        f'    out.append(dec_{mangle(gen[0])}(r, p))', 'return out^']
            elif base == 'Tuple':
                body = [f'var x{i} = dec_{mangle(g)}(r, p)' for i, g in enumerate(gen)]
                body.append(f'return ({", ".join(f"x{i}" + ("" if g in SCALAR_CODEC else "^") for i, g in enumerate(gen))})')
            elif base == 'Dict':
                body = [f'var out = Dict[{gen[0]}, {gen[1]}]()', 'for _ in range(r.count()):',
                        f'    var k = dec_{mangle(gen[0])}(r, p)', f'    var v = dec_{mangle(gen[1])}(r, p)',
                        '    if k in out:', '        raise Fail.lib(LIB_SHAPE, "a dictionary with a repeated key")',
                        '    out[k^] = v^', 'return out^']
            elif base == 'Array':
                body = [f'var out = {t}(fill=0)', f'for i in range({gen[1]}):', '    out[i] = r.u8()', 'return out^']
            elif self.own(t) == 'record':
                fs = self.records[t]['fields']
                body = [f'var f_{n} = dec_{mangle(ft)}(r, p)' for n, ft in fs]
                body.append(f'return {t}({", ".join(f"f_{n}" + ("" if ft in SCALAR_CODEC else "^") for n, ft in fs)})')
            else:
                raise ValueError(f'no decoder for {t}')
        else:
            head = f'def enc_{m}(mut w: Writer, v: {t}, p: Int) raises Fail:'
            if t in SCALAR_CODEC:
                body = [f'w.int(Int(v))' if t == 'Int64' else f'w.{SCALAR_CODEC[t]}(v)']
            elif t == 'String':
                body = ['w.string(v)']
            elif 'code_constants' in T.info.get(t, {}):
                body = ['w.u8(v.code())']
            elif T.info.get(t, {}).get('custom') or t in APN:
                body = [f'enc_{snake(t)}(w, v)']
            elif self.own(t) == 'copyable':
                body = [f'w.note_session(Pointer[Box, MutAnyOrigin](unsafe_from_address=p)[].put_{snake(t)}(v.copy()))']
            elif self.own(t) == 'data':
                s = snake(t)
                k = f'K_{s.upper()}'
                body = [f'var _fr = w.has_data_reserve({k})', f'var _h = arena_put_{s}(v.copy(), _fr)',
                        f'if _fr:', f'    w.consume_data_reserve({k})', 'w.note_data(_h)']
            elif base == 'Optional':
                body = ['if v:', '    w.bool(True)', f'    enc_{mangle(gen[0])}(w, v.value(), p)', 'else:',
                        '    w.bool(False)']
            elif base == 'List':
                body = ['w.count(len(v))', 'for x in v:', f'    enc_{mangle(gen[0])}(w, x, p)']
            elif base == 'Tuple':
                body = [f'enc_{mangle(g)}(w, v[{i}], p)' for i, g in enumerate(gen)]
            elif base == 'Dict':
                body = ['w.count(len(v))', 'for e in v.items():', f'    enc_{mangle(gen[0])}(w, e.key, p)',
                        f'    enc_{mangle(gen[1])}(w, e.value, p)']
            elif base == 'Array':
                body = [f'for i in range({gen[1]}):', '    w.u8(v[i])']
            elif self.own(t) == 'record':
                body = [f'enc_{mangle(ft)}(w, v.{n}, p)' for n, ft in self.records[t]['fields']] or ['pass']
            else:
                raise ValueError(f'no encoder for {t}')
        return '\n'.join([head] + ['    ' + b for b in body]) + '\n'

    # -- the Mojo client

    def client_codec(self, d, t):
        m = mangle(t)
        base, gen = split_generic(t)
        T = self.types
        if d == 'dec':
            head = f'def _dec_{m}(mut r: _Reader, s: Optional[ArcPointer[_SessionRef]]) raises LibError -> {t}:'
            if t in SCALAR_CODEC:
                body = [f'return {"Int64(r.int())" if t == "Int64" else "r." + SCALAR_CODEC[t] + "()"}']
            elif t == 'String':
                body = ['return r.string()']
            elif T.info.get(t, {}).get('custom') or t in APN:
                body = [f'return _dec_{snake(t)}(r)']
            elif self.own(t) == 'copyable':
                body = [f'return {t}(_session=s.value(), _handle=r.u64())']
            elif self.own(t) == 'data':
                body = [f'return {t}(_handle=r.u64())']
            elif base == 'Optional':
                body = ['if r.bool():', f'    return Optional[{gen[0]}](_dec_{mangle(gen[0])}(r, s))',
                        f'return Optional[{gen[0]}](None)']
            elif base == 'List':
                body = [f'var out = List[{gen[0]}]()', 'for _ in range(r.count()):',
                        f'    out.append(_dec_{mangle(gen[0])}(r, s))', 'return out^']
            elif base == 'Tuple':
                body = [f'var x{i} = _dec_{mangle(g)}(r, s)' for i, g in enumerate(gen)]
                body.append(f'return ({", ".join(f"x{i}" + ("" if g in SCALAR_CODEC else "^") for i, g in enumerate(gen))})')
            elif base == 'Dict':
                body = [f'var out = Dict[{gen[0]}, {gen[1]}]()', 'for _ in range(r.count()):',
                        f'    var k = _dec_{mangle(gen[0])}(r, s)', f'    out[k^] = _dec_{mangle(gen[1])}(r, s)',
                        'return out^']
            elif base == 'Array':
                body = [f'var out = {t}(fill=0)', f'for i in range({gen[1]}):', '    out[i] = r.u8()', 'return out^']
            elif self.own(t) == 'record':
                fs = self.records[t]['fields']
                body = [f'var f_{n} = _dec_{mangle(ft)}(r, s)' for n, ft in fs]
                body.append(f'return {t}(_fields=True{"".join(f", {n}=f_{n}" + ("" if ft in SCALAR_CODEC else "^") for n, ft in fs)})')
            else:
                raise ValueError(f'no client decoder for {t}')
        else:
            head = f'def _enc_{m}(mut w: _Writer, v: {t}):'
            if t in SCALAR_CODEC:
                body = [f'w.int(Int(v))' if t == 'Int64' else f'w.{SCALAR_CODEC[t]}(v)']
            elif t == 'String':
                body = ['w.string(v)']
            elif T.info.get(t, {}).get('custom') or t in APN:
                body = [f'_enc_{snake(t)}(w, v)']
            elif self.own(t) in ('copyable', 'data'):
                body = ['w.u64(v._h[].h)']
            elif base == 'Optional':
                body = ['if v:', '    w.bool(True)', f'    _enc_{mangle(gen[0])}(w, v.value())', 'else:',
                        '    w.bool(False)']
            elif base == 'List':
                body = ['w.count(len(v))', 'for x in v:', f'    _enc_{mangle(gen[0])}(w, x)']
            elif base == 'Tuple':
                body = [f'_enc_{mangle(g)}(w, v[{i}])' for i, g in enumerate(gen)]
            elif base == 'Dict':
                body = ['w.count(len(v))', 'for e in v.items():', f'    _enc_{mangle(gen[0])}(w, e.key)',
                        f'    _enc_{mangle(gen[1])}(w, e.value)']
            elif base == 'Array':
                body = [f'for i in range({gen[1]}):', '    w.u8(v[i])']
            elif self.own(t) == 'record':
                body = [f'_enc_{mangle(ft)}(w, v.{n})' for n, ft in self.records[t]['fields']] or ['pass']
            else:
                raise ValueError(f'no client encoder for {t}')
        return '\n'.join([head] + ['    ' + b for b in body]) + '\n'

    # -- the Python client

    def py_codec(self, d, t):
        m = mangle(t)
        base, gen = split_generic(t)
        T = self.types
        if d == 'dec':
            head = f'def _dec_{m}(r, s):'
            if t in SCALAR_CODEC:
                body = [f'return r.{SCALAR_CODEC[t]}()']
            elif t == 'String':
                body = ['return r.string()']
            elif T.info.get(t, {}).get('custom') or t in APN:
                body = [f'return _dec_{snake(t)}(r)']
            elif self.own(t) == 'copyable':
                body = [f'return _wrap({t}, s, r.u64())']
            elif self.own(t) == 'data':
                body = [f'return _wrap_data({t}, r.u64())']
            elif base == 'Optional':
                body = [f'return _dec_{mangle(gen[0])}(r, s) if r.bool() else None']
            elif base == 'List':
                body = [f'return [_dec_{mangle(gen[0])}(r, s) for _ in range(r.count())]']
            elif base == 'Tuple':
                body = [f'return ({"".join(f"_dec_{mangle(g)}(r, s), " for g in gen)})']
            elif base == 'Dict':
                body = ['out = {}', 'for _ in range(r.count()):', f'    k = _dec_{mangle(gen[0])}(r, s)',
                        f'    out[k] = _dec_{mangle(gen[1])}(r, s)', 'return out']
            elif base == 'Array':
                body = [f'return r.raw({gen[1]})']
            elif self.own(t) == 'record':
                fs = self.records[t]['fields']
                body = [f'f_{n} = _dec_{mangle(ft)}(r, s)' for n, ft in fs]
                body.append(f'return _make({t}, ({"".join(f"f_{n}, " for n, _ in fs)}))')
            else:
                raise ValueError(f'no Python decoder for {t}')
        else:
            head = f'def _enc_{m}(w, v, name):'
            if t in SCALAR_CODEC:
                body = [f'w.{SCALAR_CODEC[t]}(v, name)']
            elif t == 'String':
                body = ['w.string(v, name)']
            elif T.info.get(t, {}).get('custom') or t in APN:
                body = [f'_enc_{snake(t)}(w, v, name)']
            elif self.own(t) in ('copyable', 'data'):
                body = [f'w.handle(v, {t}, name)']
            elif base == 'Optional':
                body = ['if v is None:', '    w.u8(0, name)', 'else:', '    w.u8(1, name)',
                        f'    _enc_{mangle(gen[0])}(w, v, name)']
            elif base == 'List':
                body = ['v = _list(v, name)', 'w.count(len(v))', 'for x in v:', f'    _enc_{mangle(gen[0])}(w, x, name)']
            elif base == 'Tuple':
                body = [f'v = _tuple(v, {len(gen)}, name)'] + [f'_enc_{mangle(g)}(w, v[{i}], name)'
                                                              for i, g in enumerate(gen)]
            elif base == 'Dict':
                body = ['v = _dict(v, name)', 'w.count(len(v))', 'for k, x in v.items():',
                        f'    _enc_{mangle(gen[0])}(w, k, name)', f'    _enc_{mangle(gen[1])}(w, x, name)']
            elif base == 'Array':
                body = [f'w.raw(v, {gen[1]}, name)']
            elif self.own(t) == 'record':
                body = [f'v = _need_record(v, {t}, name)'] + [
                    f'_enc_{mangle(ft)}(w, v.{n}, name + ".{n}")' for n, ft in self.records[t]['fields']]
            else:
                raise ValueError(f'no Python encoder for {t}')
        return '\n'.join([head] + ['    ' + b for b in body]) + '\n'


def snake(name):
    s = re.sub(r'(?<=[a-z0-9])([A-Z])', r'_\1', name).lower()
    return s.strip('_')


def translate_default(d, t, types):
    """A Mojo default expression from `mojo doc` as (Mojo client expression, Python expression).

    `mojo doc` prints defaults normalized (`List(Rational(1), __list_literal__=...)`, `SIMD(0.1)`, an alias's
    target); the clients need source expressions. A record default `T(...)` must equal `T()`'s defaults.
    """
    if d is None:
        return None
    d = re.sub(r',?\s*__list_literal__=NoneType\(None\)', '', d)
    d = re.sub(r'SIMD\(([^()]*)\)', r'\1', d)
    base, gen = split_generic(t)
    if d in ('True', 'False', 'None') or re.fullmatch(r'"[^"\\]*"', d) or re.fullmatch(r'-?\d+', d):
        return d, d
    if re.fullmatch(r'-?\d+\.\d+', d):
        return repr(float(d)), repr(float(d))
    m = re.fullmatch(r'(?:Int|Int64|UInt64|UInt32|UInt8)\((-?\d+)\)', d)
    if m:
        return d, m.group(1)
    if base == 'List' and (d == 'List()' or d == f'{t}()' or re.fullmatch(r'List\[.*\]\(\)', d)):
        return f'{t}()', '[]'
    m = re.fullmatch(r'List\((.*)\)', d)
    if base == 'List' and m:
        items = [x.strip() for x in m.group(1).split(',') if x.strip()]
        py = [re.sub(r'^Rational\((-?\d+)\)$', r'Fraction(\1)', x) for x in items]
        if any(not re.fullmatch(r'Rational\(-?\d+\)|-?\d+', x) for x in items):
            raise ValueError(f'a list default the clients cannot translate: {d}')
        return f'[{", ".join(items)}]', f'[{", ".join(py)}]'
    m = re.fullmatch(r'(\w+)\.(\w+)', d)
    if m:
        owner = types.aliases.get(m.group(1), m.group(1))
        return f'{owner}.{m.group(2)}', f'{owner}.{m.group(2)}'
    m = re.fullmatch(r'(\w+)\((.*)\)', d)
    if m and types.own(m.group(1)) == 'record':
        rec = types.records[m.group(1)]
        defaults = [translate_default(a['default'], a['type'], types) for a in rec['init'] or []]
        given = [translate_default(x.strip(), a['type'], types)
                 for x, a in zip(_split_args(m.group(2)), rec['init'] or [])] if m.group(2) else defaults
        if given != defaults:
            raise ValueError(f'a record default other than its constructor\'s defaults: {d}')
        return f'{m.group(1)}()', f'{m.group(1)}()'
    raise ValueError(f'a default the clients cannot translate: {d}')


def _split_args(s):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch == ',' and depth == 0:
            out.append(cur)
            cur = ''
            continue
        depth += ch in '(['
        depth -= ch in ')]'
        cur += ch
    out.append(cur)
    return [x.strip() for x in out]
