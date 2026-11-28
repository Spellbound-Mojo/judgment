"""The principal square root and the real surd over a proof-DAG session: conservative definitions (W-4/6).

Both are closed, so their binders are bound variables.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession, lambda_ as dag_lambda
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _INV, _POW, _REAL, _LT, _LE, _INDET
from ._dag_classical import _DagProfile
from ._dag_proofs import _DagProofs


def _positive_root(d: _DagSession, mut p: _DagProofs, x: DagExpr, n: DagExpr) raises LibError -> DagExpr:
    # ε y. real y ∧ 0 ≤ y ∧ y ^ n = x
    var s = p.s.copy()
    var y = p.fresh(d, "root", s.scalar)
    var predicate = s.conj([s.op(_REAL, [y]), s.op(_LE, [s.op(_ZERO, []), y]), s.eq(s.op(_POW, [y, n]), x)])
    var choice = d.import_symbol(p.profile.name("epsilon"), [s.scalar])
    return choice(dag_lambda(y, predicate))


def _root_definitions_into(d: _DagSession, mut p: _DagProofs, mut profile: _DagProfile) raises LibError:
    """Define `scalar.sqrt` and `scalar.surd`, transparent, each recorded as a role."""
    var s = p.s.copy()
    var x = p.fresh(d, "x", s.scalar)
    var n = p.fresh(d, "n", s.scalar)
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var two = s.op(_PLUS, [one, one])
    var half = s.op(_INV, [two])
    var sqrt = dag_lambda(x, s.op(_POW, [x, half]))
    var integer = d.import_symbol(p.profile.name("integer"))
    var valid = s.conj([s.op(_REAL, [x]), integer(n), s.op(_LT, [zero, n])])
    var j = p.fresh(d, "k", s.scalar)
    var odd = s.conj([integer(j), s.eq(n, s.op(_PLUS, [s.op(_TIMES, [two, j]), one]))])
    odd = s.quantify(False, [j], odd)
    var positive = _positive_root(d, p, x, n)
    var negative = s.op(_NEG, [_positive_root(d, p, s.op(_NEG, [x]), n)])
    var ite = d.import_symbol(p.profile.name("ite"), [s.scalar])
    var indet = s.op(_INDET, [])
    var negative_case = ite(odd, negative, indet)
    var selected = ite(s.op(_LE, [zero, x]), positive, negative_case)
    var surd = dag_lambda(x, dag_lambda(n, ite(valid, selected, indet)))
    var sqrt_def = d.define("scalar.sqrt", sqrt)
    profile.record("sqrt", "scalar.sqrt", sqrt_def.equation())
    var surd_def = d.define("scalar.surd", surd)
    profile.record("surd", "scalar.surd", surd_def.equation())
