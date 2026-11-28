"""The model's exact conservativity obligations over a proof-DAG session.

The 35 targets the model's native proofs must reach, built by the profile's own builders over the model's profile (its
roles name the model's operations): the axioms G1–G5, G6a, G7 and G6b, then the definition correspondences
`re_choice`, `im_choice` and `pi_choice` (the profile's choice-based bodies) and `<f>_choice` for the 24 elementary
functions (the conditional between the finite formula and the nonfinite table). The library proves each as its root
`scalar_x82_<target>`.
"""
from judgment_shell import LibError
from judgment_shell import Expr as DagExpr, Session as _DagSession, lambda_ as dag_lambda
from ._primitive_tags import _FINITE
from ._dag_classical import _DagProfile, _Fresh
from ._dag_elementary import _elementary_formula, _elementary_nonfinite, _ite
from ._dag_proofs import _DagProofs
from ._dag_x1 import _coordinate, _dag_syntax, _g1, _g2, _g3, _g4, _g5
from ._dag_x1_axioms import _dag_g6a_clauses, _g6b, _g7, _pi_body
from ._elementary_tables import _elementary_rows
from ._handles import _elementary_names


def _model_targets(d: _DagSession, profile: _DagProfile) raises LibError -> List[Tuple[String, DagExpr]]:
    """The 35 obligations, by name, in order."""
    var v = _Fresh("scalar.model.target")
    var s = _dag_syntax(d, profile)
    var ite = d.import_symbol(profile.name("ite"), [s.scalar])
    var integer = d.import_symbol(profile.name("integer"))
    var result: List[Tuple[String, DagExpr]] = [
        ("G1", _g1(d, s, v)), ("G2", _g2(d, s, v)), ("G3", _g3(d, s, v)), ("G4", _g4(d, s, v)), ("G5", _g5(d, s, v)),
        ("G6a", s.conj(_dag_g6a_clauses(d, s, ite, integer, v))), ("G7", _g7(d, s, profile, v)),
        ("G6b", _g6b(d, s, profile, v)),
    ]
    for imaginary in [False, True]:
        var role = String("im" if imaginary else "re")
        var target = s.eq(d.import_symbol(profile.name(role)), _coordinate(d, s, profile, imaginary, v))
        result.append((String(role, "_choice"), target))
    result.append(("pi_choice", s.eq(d.import_symbol(profile.name("pi")), _pi_body(d, s, profile, v))))
    var p = _DagProofs(d, profile, "scalar.model.target")
    var names = _elementary_names()
    var rows = _elementary_rows()
    for i in range(len(names)):
        var x = v(d, "x", s.scalar)
        var body = _ite(d, profile, s, s.op(_FINITE, [x]), _elementary_formula(d, profile, s, i, x),
                        _elementary_nonfinite(d, p, profile, x, rows[i]))
        var target = s.eq(d.import_symbol(profile.name(names[i])), dag_lambda(x, body))
        result.append((String(names[i], "_choice"), target))
    return result^
