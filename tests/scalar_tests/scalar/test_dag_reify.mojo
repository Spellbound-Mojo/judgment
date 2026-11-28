"""Polynomial reification and identity checking over a proof-DAG `Session` (X5)."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Session, implies
from scalar._dag_classical import _dag_build_classical
from scalar._dag_poly import _dag_build_poly
from scalar._dag_poly_reify import _dag_identity, _dag_reify
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._primitive_tags import _FINITE, _ONE, _PLUS, _TIMES


def test_reify() raises:
    var budget = Budget(100_000_000)
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_poly(d, _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d))))
    var p = _DagProofs(d, profile, "test.reify")
    var ds = p.s.copy()
    var dx = p.fix(d, d.base(), ds.scalar, "x")
    var dxt = dx[1]
    var done = ds.op(_ONE, [])
    var dlhs = ds.op(_TIMES, [dxt, ds.op(_PLUS, [dxt, done])])
    var drhs = ds.op(_PLUS, [ds.op(_TIMES, [dxt, dxt]), dxt])
    var dreified = _dag_reify(d, p, dx[0], dlhs, budget)
    assert_equal(len(dreified[2]), 1, "one opaque atom x")
    assert_equal(dreified[2][0].node(), dxt.node())
    var peval = d.import_symbol("scalar.poly.peval")
    var expected_reify = implies(ds.op(_FINITE, [dxt]), dlhs == peval(dreified[0], dreified[1]))
    assert_equal(dreified[3].statement().node(), expected_reify.node())
    assert_equal(len(dreified[3].hypotheses()), 0)

    var dsame = _dag_identity(d, p, dx[0], dlhs, drhs, budget)
    assert_true(Bool(dsame), "x * (x + 1) = x * x + x holds")
    var expected_id = implies(ds.op(_FINITE, [dxt]), dlhs == drhs)
    assert_equal(dsame.value().statement().node(), expected_id.node())
    assert_equal(len(dsame.value().hypotheses()), 0)

    var dsquare = ds.op(_TIMES, [dxt, dxt])
    assert_true(not _dag_identity(d, p, dx[0], dsquare, dxt, budget), "x * x = x does not hold")


def main() raises:
    test_reify()
    print("dag reify: ok")
