"""Operation recognition over a proof-DAG `Session` (G12, P5.3)."""
from std.collections import Dict
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DeclId as DagDecl
from judgment_shell import Expr, Session, arrow, lambda_
from judgment_shell._ws_state import _pool_string
from scalar._op_codes import _OpCode, _Operation
from scalar._dag_catalog import _dag_operation_heads, _dag_recognize


def _decl_name(d: Session, decl: UInt32) raises -> String:
    var view = d._state[].ws[][].view()
    return _pool_string(view, view.decl(DagDecl(decl)).name)


def _shape(d: Session, e: Expr, heads: Dict[UInt32, _Operation], mut budget: Budget) raises -> String:
    var r = _dag_recognize(d, e, heads, None, budget)
    var text = String(r.code.value, ":")
    if r.declaration:
        text += _decl_name(d, r.declaration.value())
    text += "("
    for a in r.arguments:
        text += _shape(d, a, heads, budget) + " "
    return text + ")"


def test_recognition() raises:
    var d = Session(work=10_000_000)
    var dc = d.declare_type("C")
    var dcc = arrow(dc, dc)
    var dzero = d.symbol("zero", dc)
    var done = d.symbol("one", dc)
    var dplus = d.symbol("plus", arrow(dc, dcc))
    var dneg = d.symbol("neg", dcc)
    var dsqrt = d.symbol("sqrt", dcc)
    var dfoo = d.symbol("foo", dcc)
    var dlt = d.symbol("lt", arrow(dc, arrow(dc, d.prop_type())))
    var dx = d.bound_var("x", dc)
    var df = d.bound_var("f", dcc)
    var dless = dlt(dzero, done)
    var terms: List[Expr] = [
        dzero,
        dplus(dzero, done),
        dplus(dzero),
        dneg,
        dsqrt(dneg(done)),
        dfoo(done),
        df(done),
        dzero == dplus(done, done),
        dless & d.true_(),
        ~dless,
        d.true_(),
        lambda_(dx, dx),
    ]
    var budget = Budget(1_000_000)
    var operations = Dict[UInt32, String]()
    var named: List[Expr] = [dzero, done, dplus, dneg, dsqrt, dlt]
    var names: List[String] = ["zero", "one", "plus", "neg", "sqrt", "lt"]
    for i in range(len(named)):
        var r = _dag_recognize(d, named[i], Dict[UInt32, _Operation](), None, budget)
        operations[r.declaration.value()] = names[i]
    var dheads = _dag_operation_heads(d, operations, budget)

    var expected_codes: List[_OpCode] = [
        _OpCode.ZERO,
        _OpCode.PLUS,
        _OpCode.UNKNOWN,
        _OpCode.UNKNOWN,
        _OpCode.SQRT,
        _OpCode.UNKNOWN,
        _OpCode.UNKNOWN,
        _OpCode.EQ,
        _OpCode.AND,
        _OpCode.NOT,
        _OpCode.TRUE,
        _OpCode.UNKNOWN,
    ]
    var expected_arities: List[Int] = [0, 2, 0, 0, 1, 0, 0, 2, 2, 1, 0, 0]
    for i in range(len(terms)):
        var r = _dag_recognize(d, terms[i], dheads, None, budget)
        assert_equal(r.code.value, expected_codes[i].value, String("term ", i, " opcode"))
        assert_equal(len(r.arguments), expected_arities[i], String("term ", i, " arity"))
        assert_true(_shape(d, terms[i], dheads, budget).byte_length() > 0)

    # Nested recognition preserves declarations and children.
    var nested = _dag_recognize(d, terms[4], dheads, None, budget)
    assert_equal(_decl_name(d, nested.declaration.value()), "sqrt")
    var inner = _dag_recognize(d, nested.arguments[0], dheads, None, budget)
    assert_equal(inner.code.value, _OpCode.NEG.value)
    assert_equal(_decl_name(d, inner.declaration.value()), "neg")
    var leaf = _dag_recognize(d, inner.arguments[0], dheads, None, budget)
    assert_equal(leaf.code.value, _OpCode.ONE.value)
    assert_equal(_decl_name(d, leaf.declaration.value()), "one")


def main() raises:
    test_recognition()
    print("dag catalog: ok")
