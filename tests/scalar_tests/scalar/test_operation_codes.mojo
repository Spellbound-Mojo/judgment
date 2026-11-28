"""Operation codes name the catalog rows and keep the former arity rules (G12).

Expected arities are written out from the previous name-based catalog:
nullary constants, variadic plus/times, ternary ite, the binary operations,
and arity one for every other name. Cut functions follow `_cut_names`.
"""
from scalar._op_codes import _OpCode, _operation
from std.testing import assert_equal, assert_true, assert_false


def _arity(name: String, minimum: Int, maximum: Int) raises:
    var operation = _operation(name)
    assert_true(operation.code != _OpCode.UNKNOWN)
    assert_equal(operation.minimum, minimum)
    assert_equal(operation.maximum, maximum)


def main() raises:
    for name in ["zero", "one", "imag", "pi", "E", "cinf", "indet", "true", "false", "literal"]:
        _arity(name, 0, 0)
    for name in ["plus", "times"]:
        _arity(name, 2, Int.MAX)
    _arity("ite", 3, 3)
    for name in ["pow", "surd", "lt", "le", "eq", "and", "or", "imp"]:
        _arity(name, 2, 2)
    for name in ["neg", "inv", "finite", "real", "dinf", "exp", "log", "re", "im", "conj", "abs2", "abs", "integer", "nat0", "natural", "sqrt", "ext", "positive", "nonnegative", "negative", "nonpositive", "rational", "not", "sin", "arccsch", "offcut_log", "offcut_arccsch"]:
        _arity(name, 1, 1)
    var missing = _operation("no_such_operation")
    assert_true(missing.code == _OpCode.UNKNOWN)
    assert_equal(missing.minimum, 1)
    assert_equal(missing.maximum, 1)
    var codes: List[_OpCode] = [_OpCode.LITERAL, _OpCode.ZERO, _OpCode.PLUS, _OpCode.TIMES, _OpCode.NEG, _OpCode.INV, _OpCode.POW, _OpCode.LOG, _OpCode.PI, _OpCode.RE, _OpCode.IM, _OpCode.SQRT, _OpCode.E, _OpCode.ITE, _OpCode.TRUE, _OpCode.NOT, _OpCode.EQ, _OpCode.SIN, _OpCode.CSC, _OpCode.ARCTAN, _OpCode.ARCSEC, _OpCode.ARCCOTH, _OpCode.ARCCSCH]
    var names: List[String] = ["literal", "zero", "plus", "times", "neg", "inv", "pow", "log", "pi", "re", "im", "sqrt", "E", "ite", "true", "not", "eq", "sin", "csc", "arctan", "arcsec", "arccoth", "arccsch"]
    for i in range(len(codes)):
        assert_true(_operation(names[i]).code == codes[i])
    var elementary: List[String] = ["sin", "cos", "sinh", "cosh", "tan", "cot", "sec", "csc", "tanh", "coth", "sech", "csch", "arcsin", "arccos", "arctan", "arccot", "arcsec", "arccsc", "arcsinh", "arccosh", "arctanh", "arccoth", "arcsech", "arccsch"]
    for i in range(len(elementary)):
        var code = _operation(elementary[i]).code
        assert_equal(code.value - _OpCode.ELEMENTARY.value, i)
        assert_equal(code.is_arc(), elementary[i].startswith("arc"))
        var vertical = elementary[i] == "arctan" or elementary[i] == "arccot" or elementary[i] == "arcsinh" or elementary[i] == "arccsch"
        assert_equal(code.is_vertical_cut(), vertical)
    for name in ["log", "sqrt", "offcut_log", "pow"]:
        assert_false(_operation(name).code.is_arc())
    var cuts: List[String] = ["log", "sqrt", "arcsin", "arccos", "arctan", "arccot", "arcsec", "arccsc", "arcsinh", "arccosh", "arctanh", "arccoth", "arcsech", "arccsch"]
    for cut in cuts:
        var offcut = _operation(String("offcut_", cut)).code
        assert_true(offcut.value >= _OpCode.OFFCUT.value)
        assert_true(offcut.cut_function() == _operation(cut).code)
