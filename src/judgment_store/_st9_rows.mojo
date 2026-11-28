"""Plain rows of an ST9 proof-DAG partition and their field grammar.

`_St9Rows` is the codec's row interface: one tag per row and a run of
`UInt64` operands, in exactly the order ST9.3 writes the row's fields.
References are absolute row numbers in library order, counts are explicit
operands, and an absent optional reference is `_NONE`. `POOL` rows keep
their bytes in a byte column. The table grows by doubling, so appending a
row allocates nothing in steady state, and no row owns heap memory.

`_walk_row` is the one grammar of every tag. The writer and the reader of
`_st9_codec` are its two visitors, so the encoder and the decoder cannot
disagree about a field's order, stream or kind.
"""
from termbank.dag import RULE_THM, proof_layout
from .errors import StoreError, StoreErrorKind


comptime _NONE: UInt64 = UInt64.MAX
"""An absent optional reference: a `CONTEXT` with the empty parent, a `thm` row's implicit premise."""

# Row tags (ST9.2).
comptime _T_BVAR: UInt8 = 0x00
comptime _T_LOCAL_NODE: UInt8 = 0x01
comptime _T_LAMBDA: UInt8 = 0x02
comptime _T_LET: UInt8 = 0x03
comptime _T_APP: UInt8 = 0x04
comptime _T_TVAR: UInt8 = 0x05
comptime _T_SPINE: UInt8 = 0x06
comptime _T_TYPE: UInt8 = 0x07
comptime _T_LITERAL: UInt8 = 0x08
comptime _T_CLASS: UInt8 = 0x09
comptime _T_POOL: UInt8 = 0x10
comptime _T_LOCAL: UInt8 = 0x11
comptime _T_CONTEXT: UInt8 = 0x12
comptime _T_HSET: UInt8 = 0x13
comptime _T_DSET: UInt8 = 0x14
comptime _T_THEORY: UInt8 = 0x15
comptime _T_DECL: UInt8 = 0x16
comptime _T_REF: UInt8 = 0x17
comptime _T_PART: UInt8 = 0x18
"""A part p ≥ 1 of an own declaration, as a node's head names it: its `DECL` row and p."""
comptime _T_PROOF: UInt8 = 0x80

# The kinds a reference field may require (TD1.7).
comptime _K_NODE = 0
comptime _K_CLASS = 1
comptime _K_POOL = 2
comptime _K_LOCAL = 3
comptime _K_CONTEXT = 4
comptime _K_HSET = 5
comptime _K_DSET = 6
comptime _K_THEORY = 7
comptime _K_DECL = 8
"""A `DECL` or a `REF` row."""
comptime _K_PROOF = 9
comptime _K_HEAD = 10
"""A node's head: a `DECL`, `REF` or `PART` row."""
comptime _K_OWN = 11
"""An own declaration: a `DECL` row."""

# Streams (ST9.4), numbered from 0.
comptime _S_TAG = 0
comptime _S_COUNT = 1
comptime _S_CHILD = 2
comptime _S_ATOM = 3
comptime _S_DECLREF = 4
comptime _S_BYTES = 5
comptime _S_SETITEM = 6
comptime _S_AUX = 7
comptime _S_PREMISE = 8
comptime _S_ARG = 9
comptime _S_CONC = 10
comptime _S_HYPS = 11
comptime _S_DEPS = 12
comptime _S_CTX = 13
comptime _S_SIG = 14
comptime _S_HOME = 15
comptime _STREAMS = 16

# Position-delta slots (ST9.3).
comptime _P_DECL = 0
comptime _P_REF = 1

comptime _U32: UInt64 = 0xFFFF_FFFF

# Layout letters (TD1.8).
comptime _L_J: UInt8 = 74
comptime _L_R: UInt8 = 82
comptime _L_T: UInt8 = 84
comptime _L_D: UInt8 = 68
comptime _L_L: UInt8 = 76
comptime _L_C: UInt8 = 67
comptime _L_H: UInt8 = 72
comptime _L_N: UInt8 = 78
comptime _L_STAR: UInt8 = 42
comptime _L_FLAG: UInt8 = 63
comptime _L_SEMI: UInt8 = 59


struct _St9Rows(Movable):
    """Rows numbered from `base` in library order, each a tag and its operands.

    A table for a whole partition has `base` 0. A loader that decodes blocks
    in parallel gives each block its own table, whose `base` is the block's
    first row number.
    """

    var base: Int
    """The row number of the first row."""
    var tags: List[UInt8]
    """One ST9.2 tag per row."""
    var starts: List[Int]
    """Row `i`'s operands are `ops[starts[i]:starts[i + 1]]`; one more entry than rows."""
    var ops: List[UInt64]
    """Every row's operands, concatenated."""
    var byte_starts: List[Int]
    """Row `i`'s bytes are `bytes[byte_starts[i]:byte_starts[i + 1]]`; only `POOL` rows have any."""
    var bytes: List[UInt8]
    """Every `POOL` row's bytes, concatenated."""

    def __init__(out self, base: Int = 0):
        self.base = base
        self.tags = List[UInt8]()
        self.starts = List[Int]()
        self.starts.append(0)
        self.ops = List[UInt64]()
        self.byte_starts = List[Int]()
        self.byte_starts.append(0)
        self.bytes = List[UInt8]()

    @always_inline
    def count(self) -> Int:
        """The number of rows."""
        return len(self.tags)

    @always_inline
    def end(self) -> Int:
        """One more than the last row's number."""
        return self.base + len(self.tags)

    @always_inline
    def tag(self, row: Int) -> UInt8:
        """The tag of row `row`, which the table holds."""
        return self.tags[row - self.base]

    @always_inline
    def op_start(self, row: Int) -> Int:
        return self.starts[row - self.base]

    @always_inline
    def op_count(self, row: Int) -> Int:
        var i = row - self.base
        return self.starts[i + 1] - self.starts[i]

    @always_inline
    def op(self, row: Int, i: Int) -> UInt64:
        """Operand `i` of row `row`."""
        return self.ops[self.starts[row - self.base] + i]

    @always_inline
    def byte_start(self, row: Int) -> Int:
        return self.byte_starts[row - self.base]

    @always_inline
    def byte_count(self, row: Int) -> Int:
        var i = row - self.base
        return self.byte_starts[i + 1] - self.byte_starts[i]

    def add(mut self, tag: UInt8, operands: Span[UInt64, _]):
        """Append a row other than `POOL`; its number is `end()` before the call."""
        self.tags.append(tag)
        self.ops.extend(operands)
        self.starts.append(len(self.ops))
        self.byte_starts.append(len(self.bytes))

    def add_pool(mut self, data: Span[UInt8, _]):
        """Append a `POOL` row of `data`; its one operand is the length."""
        self.tags.append(_T_POOL)
        self.ops.append(UInt64(len(data)))
        self.starts.append(len(self.ops))
        self.bytes.extend(data)
        self.byte_starts.append(len(self.bytes))

    # Writers used by the decoder: open a row, push operands, then close it.
    @always_inline
    def push(mut self, value: UInt64):
        self.ops.append(value)

    @always_inline
    def push_byte(mut self, value: UInt8):
        self.bytes.append(value)

    @always_inline
    def close(mut self, tag: UInt8):
        self.tags.append(tag)
        self.starts.append(len(self.ops))
        self.byte_starts.append(len(self.bytes))

    def truncate(mut self, rows: Int):
        """Keep the first `rows` rows: drops an open row's operands too."""
        self.tags.resize(rows, 0)
        self.starts.resize(rows + 1, 0)
        self.ops.resize(self.starts[rows], 0)
        self.byte_starts.resize(rows + 1, 0)
        self.bytes.resize(self.byte_starts[rows], 0)


@always_inline
def _tag_is(tag: UInt8, kind: Int) -> Bool:
    """Whether a row of tag `tag` may stand where a field requires `kind`."""
    if kind == _K_NODE:
        return tag <= _T_CLASS
    if kind == _K_CLASS:
        return tag == _T_CLASS
    if kind == _K_POOL:
        return tag == _T_POOL
    if kind == _K_LOCAL:
        return tag == _T_LOCAL
    if kind == _K_CONTEXT:
        return tag == _T_CONTEXT
    if kind == _K_HSET:
        return tag == _T_HSET
    if kind == _K_DSET:
        return tag == _T_DSET
    if kind == _K_THEORY:
        return tag == _T_THEORY
    if kind == _K_DECL:
        return tag == _T_DECL or tag == _T_REF
    if kind == _K_HEAD:
        return tag == _T_DECL or tag == _T_REF or tag == _T_PART
    if kind == _K_OWN:
        return tag == _T_DECL
    return tag >= _T_PROOF


def _proof_layout(code: Int) -> Optional[StaticString]:
    """The layout of proof kind `code`, or None for an unassigned or invalid code.

    TD1.8's table in `termbank.dag` is the one authority: sequent,
    declaration and authoring kinds, with `certificate` and `sealed`
    refused like unassigned codes.
    """
    if code < 0 or code > 0x7F:
        return None
    var layout = proof_layout(UInt8(code))
    if layout.byte_length() == 0:
        return None
    return layout


@always_inline
def _known_tag(tag: UInt8) -> Bool:
    if tag <= _T_CLASS or (tag >= _T_POOL and tag <= _T_PART):
        return True
    if tag >= _T_PROOF:
        return Bool(_proof_layout(Int(tag - _T_PROOF)))
    return False


trait _St9Visitor:
    """One side of the field grammar: the writer emits operands, the reader recovers them."""

    def back(mut self, stream: Int, kind: Int) raises StoreError:
        """A back-distance to a row of `kind`."""
        ...

    def opt_back(mut self, stream: Int, kind: Int) raises StoreError:
        """An optional back-distance: 0 for none."""
        ...

    def delta(mut self, stream: Int, kind: Int) raises StoreError:
        """A zigzag delta of the reference against the stream's previous one."""
        ...

    def value(mut self, stream: Int, low: UInt64, limit: UInt64) raises StoreError -> Int:
        """An immediate value from `low` to `limit`."""
        ...

    def adjacent(mut self, stream: Int, kind: Int) raises StoreError:
        """A back-distance that must be 0: the row just before, of `kind`."""
        ...

    def count(mut self, target: Int, minimum: Int) raises StoreError -> Int:
        """A count in COUNT of at least `minimum` items, each at least one byte of `target`."""
        ...

    def set(mut self, n: Int, kind: Int) raises StoreError:
        """A sorted set of `n` rows of `kind` in SETITEM."""
        ...

    def position(mut self, which: Int) raises StoreError:
        """A section-1 (`_P_REF`) or section-2 (`_P_DECL`) position delta in AUX."""
        ...

    def raw_bytes(mut self, n: Int) raises StoreError:
        """`n` bytes of BYTES."""
        ...


@always_inline
def _letter_stream(letter: UInt8) -> Int:
    if letter == _L_J:
        return _S_PREMISE
    if letter == _L_D:
        return _S_DECLREF
    if letter == _L_N:
        return _S_COUNT
    return _S_ARG


def _letter[V: _St9Visitor](mut v: V, letter: UInt8) raises StoreError:
    if letter == _L_J:
        v.back(_S_PREMISE, _K_PROOF)
    elif letter == _L_R or letter == _L_T:
        v.back(_S_ARG, _K_NODE)
    elif letter == _L_L:
        v.back(_S_ARG, _K_LOCAL)
    elif letter == _L_C or letter == _L_H:
        v.back(_S_ARG, _K_CONTEXT)
    elif letter == _L_D:
        v.delta(_S_DECLREF, _K_DECL)
    else:  # N
        _ = v.value(_S_COUNT, 0, _U32)


def _walk_proof[V: _St9Visitor](mut v: V, layout: StaticString, implicit_premise: Bool = False) raises StoreError:
    """The operands of a proof row in its kind's layout, then its six shared fields.

    With `implicit_premise` (a `thm` row), the leading `J` is an optional
    back-distance: none when the row's `D` names a `REF` row, whose
    declaration's proof the loader supplies (ST9.3).
    """
    var b = layout.as_bytes()
    var i = 0
    if implicit_premise:
        v.opt_back(_S_PREMISE, _K_PROOF)
        i = 1
    while i < len(b):
        if b[i] == _L_STAR or b[i] == _L_FLAG:
            var end = i + 1
            while b[end] != _L_SEMI:
                end += 1
            # `*` is a count and `?` a flag, 0 or 1, both in COUNT (TD1.8, ST9.3).
            var n = v.count(_letter_stream(b[i + 1]), 0) if b[i] == _L_STAR else v.value(_S_COUNT, 0, 1)
            for _ in range(n):
                for j in range(i + 1, end):
                    _letter(v, b[j])
            i = end + 1
        else:
            _letter(v, b[i])
            i += 1
    v.back(_S_CONC, _K_NODE)
    v.delta(_S_HYPS, _K_HSET)
    v.delta(_S_DEPS, _K_DSET)
    v.delta(_S_CTX, _K_CONTEXT)
    v.delta(_S_SIG, _K_THEORY)
    v.delta(_S_HOME, _K_THEORY)


def _walk_row[V: _St9Visitor](mut v: V, tag: UInt8) raises StoreError:
    """Visit the fields of a row of a known tag in ST9.3's order."""
    if tag == _T_BVAR:
        _ = v.value(_S_ATOM, 0, _U32)
    elif tag == _T_LOCAL_NODE:
        v.back(_S_ATOM, _K_LOCAL)
    elif tag == _T_LAMBDA:
        v.back(_S_CHILD, _K_NODE)
        v.back(_S_CHILD, _K_NODE)
    elif tag == _T_LET:
        v.back(_S_CHILD, _K_NODE)
        v.back(_S_CHILD, _K_NODE)
        v.back(_S_CHILD, _K_NODE)
    elif tag == _T_APP:
        var n = v.count(_S_CHILD, 2)
        for _ in range(n):
            v.back(_S_CHILD, _K_NODE)
    elif tag == _T_TVAR:
        v.back(_S_ATOM, _K_POOL)
        var k = v.count(_S_CHILD, 0)
        for _ in range(k):
            v.back(_S_CHILD, _K_CLASS)
    elif tag == _T_SPINE or tag == _T_TYPE:
        v.delta(_S_DECLREF, _K_HEAD)
        var n = v.count(_S_CHILD, 0)
        for _ in range(n):
            v.back(_S_CHILD, _K_NODE)
    elif tag == _T_LITERAL:
        v.delta(_S_DECLREF, _K_HEAD)
        v.back(_S_ATOM, _K_POOL)
    elif tag == _T_CLASS:
        v.delta(_S_DECLREF, _K_HEAD)
    elif tag == _T_POOL:
        v.raw_bytes(v.count(_S_BYTES, 0))
    elif tag == _T_LOCAL:
        # Its type and its name, both required; its parent is its fix frame's, the next row's (ST9.3).
        v.back(_S_AUX, _K_NODE)
        v.back(_S_AUX, _K_POOL)
    elif tag == _T_CONTEXT:
        v.opt_back(_S_AUX, _K_CONTEXT)
        var entry = v.value(_S_AUX, 0, 2)
        v.back(_S_AUX, _K_THEORY)
        if entry == 1:
            # A fix frame follows its LOCAL row (ST9.2).
            v.adjacent(_S_AUX, _K_LOCAL)
        elif entry == 2:
            v.back(_S_AUX, _K_NODE)
    elif tag == _T_HSET:
        v.set(v.count(_S_SETITEM, 0), _K_NODE)
    elif tag == _T_DSET:
        var d = v.count(_S_SETITEM, 0)
        var s = v.count(_S_SETITEM, 0)
        var l = v.count(_S_SETITEM, 0)
        var h = v.count(_S_SETITEM, 0)
        v.set(d, _K_DECL)
        v.set(s, _K_NODE)
        v.set(l, _K_LOCAL)
        v.set(h, _K_CONTEXT)
    elif tag == _T_THEORY:
        var n = v.count(_S_SETITEM, 0)
        v.set(n, _K_DECL)
        if n >= 2:
            # An extension (0), a merge (1) or a join (2), and a join's ambient theory (TD1.7).
            if v.value(_S_AUX, 0, 2) == 2:
                v.back(_S_AUX, _K_THEORY)
    elif tag == _T_DECL:
        v.position(_P_DECL)
    elif tag == _T_REF:
        v.position(_P_REF)
        _ = v.value(_S_AUX, 0, _U32)
    elif tag == _T_PART:
        v.back(_S_AUX, _K_OWN)
        _ = v.value(_S_AUX, 1, _U32)
    else:
        _walk_proof(v, _proof_layout(Int(tag - _T_PROOF)).value(), implicit_premise=(tag - _T_PROOF == RULE_THM))
