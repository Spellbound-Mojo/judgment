"""Operation identity shared by Scalar consumers: each recognized operation's code, name and accepted argument counts.

Kernel-free: the proof-DAG session's recognizer (`_dag_catalog`) reads it.
"""
from std.collections import Array as InlineArray


@fieldwise_init
struct _OpCode(Equatable, ImplicitlyCopyable):
    """A recognized operation's identity: its row in `_OPERATIONS`."""

    var value: Int
    """Row index in `_OPERATIONS`."""

    comptime UNKNOWN = _OpCode(0)
    comptime LITERAL = _OpCode(1)
    comptime ZERO = _OpCode(2)
    comptime ONE = _OpCode(3)
    comptime PLUS = _OpCode(4)
    comptime TIMES = _OpCode(5)
    comptime NEG = _OpCode(6)
    comptime INV = _OpCode(7)
    comptime POW = _OpCode(8)
    comptime FINITE = _OpCode(9)
    comptime REAL = _OpCode(10)
    comptime LT = _OpCode(11)
    comptime LE = _OpCode(12)
    comptime INDET = _OpCode(13)
    comptime CINF = _OpCode(14)
    comptime DINF = _OpCode(15)
    comptime IMAG = _OpCode(16)
    comptime EXP = _OpCode(17)
    comptime LOG = _OpCode(18)
    comptime PI = _OpCode(19)
    comptime RE = _OpCode(20)
    comptime IM = _OpCode(21)
    comptime CONJ = _OpCode(22)
    comptime ABS2 = _OpCode(23)
    comptime ABS = _OpCode(24)
    comptime INTEGER = _OpCode(25)
    comptime NAT0 = _OpCode(26)
    comptime NATURAL = _OpCode(27)
    comptime SQRT = _OpCode(28)
    comptime SURD = _OpCode(29)
    comptime E = _OpCode(30)
    comptime ITE = _OpCode(31)
    comptime EXT = _OpCode(32)
    comptime POSITIVE = _OpCode(33)
    comptime NONNEGATIVE = _OpCode(34)
    comptime NEGATIVE = _OpCode(35)
    comptime NONPOSITIVE = _OpCode(36)
    comptime RATIONAL = _OpCode(37)
    comptime TRUE = _OpCode(38)
    comptime FALSE = _OpCode(39)
    comptime NOT = _OpCode(40)
    comptime AND = _OpCode(41)
    comptime OR = _OpCode(42)
    comptime IMP = _OpCode(43)
    comptime EQ = _OpCode(44)
    comptime SIN = _OpCode(45)
    comptime COS = _OpCode(46)
    comptime TAN = _OpCode(49)
    comptime COT = _OpCode(50)
    comptime SEC = _OpCode(51)
    comptime CSC = _OpCode(52)
    comptime ARCTAN = _OpCode(59)
    comptime ARCCOT = _OpCode(60)
    comptime ARCSEC = _OpCode(61)
    comptime ARCCSC = _OpCode(62)
    comptime ARCSINH = _OpCode(63)
    comptime ARCCOSH = _OpCode(64)
    comptime ARCCOTH = _OpCode(66)
    comptime ARCSECH = _OpCode(67)
    comptime ARCCSCH = _OpCode(68)
    comptime ELEMENTARY = _OpCode(45)
    """The first elementary function, in `_elementary_names` order."""
    comptime ARC = _OpCode(57)
    """The first inverse elementary function; the arc functions end the elementary block."""
    comptime OFFCUT = _OpCode(69)
    """The first `offcut_` predicate, in `_cut_names` order."""
    comptime COUNT = 83

    def __eq__(self, other: Self) -> Bool:
        """Compare row indices."""
        return self.value == other.value

    def __ne__(self, other: Self) -> Bool:
        """Compare row indices."""
        return self.value != other.value

    def is_arc(self) -> Bool:
        """An inverse elementary function: a name starting with `arc`."""
        return self.value >= _OpCode.ARC.value and self.value < _OpCode.OFFCUT.value

    def is_vertical_cut(self) -> Bool:
        """A function whose F-1 branch cut runs along the imaginary axis."""
        return self == _OpCode.ARCTAN or self == _OpCode.ARCCOT or self == _OpCode.ARCSINH or self == _OpCode.ARCCSCH

    def cut_function(self) -> _OpCode:
        """The function an `offcut_` predicate refers to, in `_cut_names` order."""
        var index = self.value - _OpCode.OFFCUT.value
        if index == 0:
            return _OpCode.LOG
        if index == 1:
            return _OpCode.SQRT
        return _OpCode(_OpCode.ARC.value + index - 2)


@fieldwise_init
struct _OperationRow(ImplicitlyCopyable):
    """A catalog row: an operation name and its accepted argument counts."""

    var name: StaticString
    var minimum: Int
    var maximum: Int


@fieldwise_init
struct _Operation(ImplicitlyCopyable):
    var code: _OpCode
    var minimum: Int
    var maximum: Int

    def accepts(self, count: Int) -> Bool:
        return self.minimum <= count and count <= self.maximum


comptime _OPERATIONS: InlineArray[_OperationRow, _OpCode.COUNT] = [
    _OperationRow("unknown", 1, 1), _OperationRow("literal", 0, 0),
    _OperationRow("zero", 0, 0), _OperationRow("one", 0, 0), _OperationRow("plus", 2, Int.MAX), _OperationRow("times", 2, Int.MAX),
    _OperationRow("neg", 1, 1), _OperationRow("inv", 1, 1), _OperationRow("pow", 2, 2), _OperationRow("finite", 1, 1),
    _OperationRow("real", 1, 1), _OperationRow("lt", 2, 2), _OperationRow("le", 2, 2), _OperationRow("indet", 0, 0),
    _OperationRow("cinf", 0, 0), _OperationRow("dinf", 1, 1), _OperationRow("imag", 0, 0), _OperationRow("exp", 1, 1),
    _OperationRow("log", 1, 1),
    _OperationRow("pi", 0, 0), _OperationRow("re", 1, 1), _OperationRow("im", 1, 1), _OperationRow("conj", 1, 1),
    _OperationRow("abs2", 1, 1), _OperationRow("abs", 1, 1), _OperationRow("integer", 1, 1), _OperationRow("nat0", 1, 1),
    _OperationRow("natural", 1, 1), _OperationRow("sqrt", 1, 1), _OperationRow("surd", 2, 2), _OperationRow("E", 0, 0),
    _OperationRow("ite", 3, 3), _OperationRow("ext", 1, 1), _OperationRow("positive", 1, 1), _OperationRow("nonnegative", 1, 1),
    _OperationRow("negative", 1, 1), _OperationRow("nonpositive", 1, 1), _OperationRow("rational", 1, 1),
    _OperationRow("true", 0, 0), _OperationRow("false", 0, 0), _OperationRow("not", 1, 1), _OperationRow("and", 2, 2),
    _OperationRow("or", 2, 2), _OperationRow("imp", 2, 2), _OperationRow("eq", 2, 2),
    _OperationRow("sin", 1, 1), _OperationRow("cos", 1, 1), _OperationRow("sinh", 1, 1), _OperationRow("cosh", 1, 1),
    _OperationRow("tan", 1, 1), _OperationRow("cot", 1, 1), _OperationRow("sec", 1, 1), _OperationRow("csc", 1, 1),
    _OperationRow("tanh", 1, 1), _OperationRow("coth", 1, 1), _OperationRow("sech", 1, 1), _OperationRow("csch", 1, 1),
    _OperationRow("arcsin", 1, 1), _OperationRow("arccos", 1, 1), _OperationRow("arctan", 1, 1), _OperationRow("arccot", 1, 1),
    _OperationRow("arcsec", 1, 1), _OperationRow("arccsc", 1, 1), _OperationRow("arcsinh", 1, 1), _OperationRow("arccosh", 1, 1),
    _OperationRow("arctanh", 1, 1), _OperationRow("arccoth", 1, 1), _OperationRow("arcsech", 1, 1), _OperationRow("arccsch", 1, 1),
    _OperationRow("offcut_log", 1, 1), _OperationRow("offcut_sqrt", 1, 1), _OperationRow("offcut_arcsin", 1, 1), _OperationRow("offcut_arccos", 1, 1),
    _OperationRow("offcut_arctan", 1, 1), _OperationRow("offcut_arccot", 1, 1), _OperationRow("offcut_arcsec", 1, 1), _OperationRow("offcut_arccsc", 1, 1),
    _OperationRow("offcut_arcsinh", 1, 1), _OperationRow("offcut_arccosh", 1, 1), _OperationRow("offcut_arctanh", 1, 1), _OperationRow("offcut_arccoth", 1, 1),
    _OperationRow("offcut_arcsech", 1, 1), _OperationRow("offcut_arccsch", 1, 1),
]
"""Every recognized operation, by `_OpCode`; unlisted names take row 0, arity 1."""


def _operation(name: String) -> _Operation:
    var rows = materialize[_OPERATIONS]()
    for i in range(1, _OpCode.COUNT):
        if rows[i].name == name:
            return _Operation(_OpCode(i), rows[i].minimum, rows[i].maximum)
    return _Operation(_OpCode.UNKNOWN, rows[0].minimum, rows[0].maximum)
