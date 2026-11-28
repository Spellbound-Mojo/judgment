"""The finite field derivations, carrier examples, and ACU laws over a proof-DAG `Session`."""
from std.testing import assert_equal, assert_true

from judgment_shell import Expr, Fact, Frame, Session, Step, forall
from scalar._dag_acu import _dag_acu_proof
from scalar._dag_carrier import _dag_carrier_proof
from scalar._dag_classical import _dag_build_classical
from scalar._dag_field import (
    _factor_nonzero as df_factor_nonzero, _left_unit as df_left_unit, _neg_add as df_neg_add,
    _neg_neg as df_neg_neg, _neg_product as df_neg_product, _nonzero_product as df_nonzero_product,
    _product_one_inverse as df_product_one_inverse, _zero_product as df_zero_product,
)
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1 import _DagSyntax
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._primitive_tags import _FINITE, _INV, _NEG, _ONE, _PLUS, _TIMES, _ZERO


def _context(d: Session, mut p: _DagProofs) raises -> Tuple[Frame, Expr, Expr, Step, Step]:
    var scalar = p.s.scalar
    var nx = p.fix(d, d.base(), scalar, "x")
    var ny = p.fix(d, nx[0], scalar, "y")
    var nhx = p.assume(d, ny[0], p.s.op(_FINITE, [nx[1]]))
    var nhy = p.assume(d, nhx, p.s.op(_FINITE, [ny[1]]))
    return (nhy, nx[1], ny[1], p.hypothesis(d, nhx, nhy), p.hypothesis(d, nhy, nhy))


def _dag_acu_goal(s: _DagSyntax, kind: Int, v: List[Expr]) raises -> Expr:
    var op = _PLUS if kind < 3 else _TIMES
    var law = kind % 3
    if law == 2:
        return s.eq(s.op(op, [s.op(_ZERO if op == _PLUS else _ONE, []), v[0]]), v[0])
    if law == 1:
        return s.eq(s.op(op, [v[0], v[1]]), s.op(op, [v[1], v[0]]))
    return s.eq(s.op(op, [s.op(op, [v[0], v[1]]), v[2]]), s.op(op, [v[0], s.op(op, [v[1], v[2]])]))


def _admit_acu(d: Session, mut p: _DagProofs) raises:
    var dlaws = List[Fact]()
    var names: List[String] = ["plus_assoc", "plus_comm", "plus_unit", "times_assoc", "times_comm", "times_unit"]
    var scalar = p.s.scalar
    for kind in range(6):
        var count = 3 - kind % 3
        var dvars = List[Expr]()
        for i in range(count):
            dvars.append(d.bound_var(String("acu.", kind, ".", i), scalar))
        var dgoal = _dag_acu_goal(p.s, kind, dvars)
        for i in range(count):
            dgoal = forall(dvars[count - 1 - i], dgoal)
        dlaws.append(d.axiom(String("scalar.", names[kind]), dgoal))
    for i in range(2):
        var dop = p.s.op(_PLUS if i == 0 else _TIMES, [])
        _ = d.acu_operator(dop, p.s.op(_ZERO if i == 0 else _ONE, []), dlaws[3 * i], dlaws[3 * i + 1], dlaws[3 * i + 2])


def test_field() raises:
    var d = Session(work=100_000_000)
    var profile = _dag_build_x1(d, _dag_build_classical(d))
    var p = _DagProofs(d, profile, "test.field")

    # Pre-ACU: unit laws and x * 0 = 0.
    var n = _context(d, p)
    var x = n[1]
    var y = n[2]
    var zero = p.s.op(_ZERO, [])
    var one = p.s.op(_ONE, [])
    assert_equal(df_left_unit(d, p, n[0], _PLUS, x, n[3]).statement().node(), p.s.eq(p.s.op(_PLUS, [zero, x]), x).node())
    assert_equal(df_left_unit(d, p, n[0], _TIMES, x, n[3]).statement().node(), p.s.eq(p.s.op(_TIMES, [one, x]), x).node())
    assert_equal(df_zero_product(d, p, n[0], x, n[3]).statement().node(), p.s.eq(p.s.op(_TIMES, [x, zero]), zero).node())

    # x * y ≠ 0 under x ≠ 0 and y ≠ 0.
    var bx = p.assume(d, n[0], p.s.not_(p.s.eq(x, zero)))
    var by = p.assume(d, bx, p.s.not_(p.s.eq(y, zero)))
    var nz = df_nonzero_product(d, p, by, x, y, n[3], p.hypothesis(d, bx, by), n[4], p.hypothesis(d, by, by))
    assert_equal(nz.statement().node(), p.s.not_(p.s.eq(p.s.op(_TIMES, [x, y]), zero)).node())

    # Six closed carrier examples (V12).
    for kind in range(6):
        var step = _dag_carrier_proof(d, p, kind)
        assert_equal(len(step.hypotheses()), 0, String("carrier ", kind))

    # Six ACU laws (Theorem A-4) before global ACU.
    for kind in range(6):
        var step = _dag_acu_proof(d, p, kind)
        assert_equal(len(step.hypotheses()), 0, String("acu law ", kind))
    print("dag field: pre-ACU phase ok (left_unit, zero_product, nonzero_product, carrier 0-5, ACU laws 0-5)")

    # Post-ACU: cancellation and negation lemmas.
    _admit_acu(d, p)
    n = _context(d, p)
    x = n[1]
    y = n[2]
    zero = p.s.op(_ZERO, [])
    one = p.s.op(_ONE, [])
    assert_equal(df_zero_product(d, p, n[0], x, n[3]).statement().node(), p.s.eq(p.s.op(_TIMES, [x, zero]), zero).node())
    assert_equal(df_neg_neg(d, p, n[0], x, n[3]).statement().node(), p.s.eq(p.s.op(_NEG, [p.s.op(_NEG, [x])]), x).node())
    assert_equal(
        df_neg_add(d, p, n[0], x, y, n[3], n[4]).statement().node(),
        p.s.eq(p.s.op(_NEG, [p.s.op(_PLUS, [x, y])]), p.s.op(_PLUS, [p.s.op(_NEG, [x]), p.s.op(_NEG, [y])])).node(),
    )
    assert_equal(
        df_neg_product(d, p, n[0], x, y, n[3], n[4]).statement().node(),
        p.s.eq(p.s.op(_TIMES, [x, p.s.op(_NEG, [y])]), p.s.op(_NEG, [p.s.op(_TIMES, [x, y])])).node(),
    )

    # Under x * y = 1: x ≠ 0 and inv(x) = y.
    var pn = p.assume(d, n[0], p.s.eq(p.s.op(_TIMES, [x, y]), one))
    var one_step = p.hypothesis(d, pn, pn)
    assert_equal(df_factor_nonzero(d, p, pn, x, y, n[4], one_step).statement().node(), p.s.not_(p.s.eq(x, zero)).node())
    assert_equal(df_product_one_inverse(d, p, pn, x, y, n[3], n[4], one_step).statement().node(), p.s.eq(p.s.op(_INV, [x]), y).node())


def main() raises:
    test_field()
    print("dag field: ok")
