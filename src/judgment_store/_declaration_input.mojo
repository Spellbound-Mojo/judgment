"""Bounded, borrowed ST1.4 syntax shared by declaration inspection and reconstruction.

The cursor owns no payloads. Structural parsing follows the node tags and `decl_layout`;
resolving references, checking backward node edges and interning remain the consumer's work.
"""
from std.collections import Array
from termbank import BankError, BankErrorKind
from termbank.dag import DECL_TYPE_CONSTRUCTOR, decl_layout
from ._identity_types import Identity

comptime _E_TVAR: UInt8 = 1
comptime _E_TCON: UInt8 = 2
comptime _E_ARROW: UInt8 = 3
comptime _E_BVAR: UInt8 = 16
comptime _E_CONST: UInt8 = 18
comptime _E_APP: UInt8 = 19
comptime _E_LAM: UInt8 = 20
comptime _E_LET: UInt8 = 21
comptime _E_LIT: UInt8 = 22

comptime _S: UInt8 = 83
comptime _N: UInt8 = 78
comptime _T: UInt8 = 84
comptime _R: UInt8 = 82
comptime _D: UInt8 = 68
comptime _J: UInt8 = 74
comptime _STAR: UInt8 = 42
comptime _FLAG: UInt8 = 63
comptime _SEMI: UInt8 = 59


def _malformed(message: String) -> BankError:
    # Existing declaration boundary maps ARITY to Store FORMAT.
    return BankError(BankErrorKind.ARITY, message)


@fieldwise_init
struct _Indices[o: Origin[mut=False]](ImplicitlyCopyable, Sized):
    # Aligned or unaligned little-endian u32 operands, without an allocated list or pointer cast.
    var data: Span[UInt8, Self.o]

    def __len__(self) -> Int:
        return len(self.data) // 4

    def __getitem__(self, at: Int) -> Int:
        var value = 0
        for i in range(4):
            value |= Int(self.data[at * 4 + i]) << (8 * i)
        return value


@fieldwise_init
struct _NodeInput[o: Origin[mut=False]](ImplicitlyCopyable):
    var tag: UInt8
    var value: Int
    var first: _Indices[Self.o]
    var second: _Indices[Self.o]
    var bytes: Span[UInt8, Self.o]


@fieldwise_init
struct _FieldInput[o: Origin[mut=False]](ImplicitlyCopyable):
    var letter: UInt8
    var value: Int
    var bytes: Span[UInt8, Self.o]


struct _DeclarationReader[o: Origin[mut=False]](Movable):
    var data: Span[UInt8, Self.o]
    var at: Int

    def __init__(out self, data: Span[UInt8, Self.o]):
        self.data = data
        self.at = 0

    def take(mut self, n: Int) raises BankError -> Span[UInt8, Self.o]:
        if n < 0 or n > len(self.data) - self.at:
            raise _malformed(String("truncated at byte ", self.at))
        self.at += n
        return self.data[self.at - n:self.at]

    def byte(mut self) raises BankError -> UInt8:
        return self.take(1)[0]

    def u32(mut self) raises BankError -> Int:
        return _Indices(self.take(4))[0]

    def count(mut self, width: Int) raises BankError -> Int:
        var n = self.u32()
        self.require_count(n, width)
        return n

    def require_count(self, n: Int, width: Int) raises BankError:
        if width <= 0 or n < 0 or n > (len(self.data) - self.at) // width:
            raise _malformed(String("a count beyond the bytes that remain at byte ", self.at))

    def blob(mut self) raises BankError -> Span[UInt8, Self.o]:
        return self.take(self.count(1))

    def indices(mut self) raises BankError -> Span[UInt8, Self.o]:
        return self.take(self.count(4) * 4)

    def kind(mut self) raises BankError -> UInt8:
        var tag = self.byte()
        if tag < 32 or tag > 46 or tag == 41:
            raise _malformed("not a declaration form")
        return tag - 32

    def reference(mut self) raises BankError -> Tuple[Identity, UInt16]:
        var id = Identity(Array[UInt8, 32](fill=0))
        var bytes = self.take(32)
        for i in range(32):
            id.bytes[i] = bytes[i]
        var part = self.u32()
        if part > 0xFFFF:
            raise _malformed("a part number beyond 16 bits")
        return (id, UInt16(part))

    def node(mut self) raises BankError -> _NodeInput[Self.o]:
        var tag = self.byte()
        var value = 0
        var first = self.data[0:0]
        var second = first
        var bytes = first
        if tag == _E_TVAR:
            bytes = self.blob()
            first = self.indices()
        elif tag == _E_TCON or tag == _E_APP:
            value = self.u32()
            first = self.indices()
        elif tag == _E_ARROW or tag == _E_LAM or tag == _E_LET:
            first = self.take(12 if tag == _E_LET else 8)
        elif tag == _E_BVAR:
            value = self.u32()
        elif tag == _E_CONST:
            value = self.u32()
            first = self.indices()
            second = self.indices()
        elif tag == _E_LIT:
            value = self.u32()
            bytes = self.blob()
        else:
            raise _malformed(String("unknown node tag ", tag))
        return _NodeInput(tag, value, _Indices(first), _Indices(second), bytes)

    def field(mut self, kind: UInt8, letter: UInt8) raises BankError -> _FieldInput[Self.o]:
        var value = 0
        var bytes = self.data[0:0]
        if letter == _S:
            bytes = self.blob()
        elif letter == _N:
            value = self.u32() if kind == DECL_TYPE_CONSTRUCTOR else Int(self.byte())
        elif letter == _T or letter == _R or letter == _D:
            value = self.u32()
        elif letter != _J:
            raise _malformed("unknown declaration field")
        return _FieldInput(letter, value, bytes)

    def finish(self) raises BankError:
        if self.at != len(self.data):
            raise _malformed("bytes after a declaration's fields")


struct _FieldWalker(Movable):
    # Stream the layout, emitting a list count/optional flag before its fields; no token list or AST.
    var kind: UInt8
    var layout: StaticString
    var at: Int
    var first: Int
    var end: Int
    var field: Int
    var remaining: Int

    def __init__(out self, kind: UInt8):
        self.kind = kind
        self.layout = decl_layout(kind)
        self.at = 0
        self.first = -1
        self.end = 0
        self.field = 0
        self.remaining = 0

    def next[o: Origin[mut=False]](mut self, mut r: _DeclarationReader[o]) raises BankError -> Optional[_FieldInput[o]]:
        var layout = self.layout.as_bytes()
        while True:
            if self.first >= 0:
                if self.remaining == 0:
                    self.at = self.end + 1
                    self.first = -1
                    continue
                var letter = layout[self.field]
                self.field += 1
                if self.field == self.end:
                    self.field = self.first
                    self.remaining -= 1
                return r.field(self.kind, letter)
            if self.at == len(layout):
                return None
            var letter = layout[self.at]
            self.at += 1
            if letter != _STAR and letter != _FLAG:
                return r.field(self.kind, letter)
            var count = r.u32() if letter == _STAR else Int(r.byte())
            if letter == _FLAG and count > 1:
                raise _malformed(String("an optional declaration field must have flag 0 or 1 at byte ", r.at - 1))
            self.first = self.at
            self.field = self.at
            self.end = self.at
            var width = 0
            while layout[self.end] != _SEMI:
                var c = layout[self.end]
                width += 0 if c == _J else (1 if c == _N and self.kind != DECL_TYPE_CONSTRUCTOR else 4)
                self.end += 1
            r.require_count(count, width)
            self.remaining = count
            return _FieldInput(letter, count, r.data[0:0])
