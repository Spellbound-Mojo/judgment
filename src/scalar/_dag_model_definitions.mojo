"""The model's operations over a proof-DAG session, reusing the profile's definition builders over the
model's roles.

The model's profile records the carrier, `classical.epsilon` as `epsilon`, and every operation as it is defined, so the
profile's builders (`_dag_syntax`, `_derived_coordinate`, the domain, root and elementary formulas) read the model's
operations by role. The order: the model's own conditional `scalar.model.ite` (at a schematic `scalar.ite.a`), the
seventeen primitives, `nat0`, `integer`, the conditional `scalar.ite` (at `scalar.model.ite.a`, distinct from the
source profile's), `re`, `im`, `conj`, `abs2`, `pi`, the six domains, `sqrt` and `surd`, the 24 elementary functions
and the branch-cut predicates.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Session as _DagSession, arrow as dag_arrow, forall as dag_forall, lambda_ as dag_lambda,
)
from ._primitive_tags import _NEG, _ONE, _PLUS, _ZERO
from ._dag_classical import _DagProfile, _Fresh
from ._dag_domains import _domain_definitions_into
from ._dag_elementary import _elementary_formula, _elementary_value, _offcut_body
from ._dag_model_carrier import _DagModelCarrier
from ._dag_model_primitives import _model_primitives_into
from ._dag_model_terms import _DagModelTerms, _checked_choice, _model_choice, _model_ite
from ._dag_natives import _DagNatives
from ._dag_proofs import _DagProofs
from ._dag_roots import _root_definitions_into
from ._dag_x1 import _dag_syntax, _derived_coordinate
from ._elementary_tables import _elementary_rows
from ._handles import _cut_names, _elementary_names


def _model_nonfinite(d: _DagSession, m: _DagModelTerms, values: List[DagExpr], x: DagExpr) raises LibError -> DagExpr:
    """An elementary function's value off the finite class, by the table row's values."""
    var z = m.value(d, x)
    var zero = m.zero(d, m.real)
    var re_positive = m.lt(d, zero, m.re(d, z))
    var im_positive = m.lt(d, zero, m.im(d, z))
    var right = m.choose(im_positive, values[4], values[7])
    var left = m.choose(im_positive, values[5], values[6])
    var result = m.choose(re_positive, right, left)
    var one = m.one(d, m.complex)
    var imag = m.native(d, "Complex.imaginary_unit")
    var axes: List[DagExpr] = [one, m.neg(d, one), imag, m.neg(d, imag)]
    for i in range(3, -1, -1):
        result = m.choose(z == axes[i], values[i], result)
    result = m.choose(m.class_(d, x, 2), values[8], result)
    return m.choose(m.class_(d, x, 3), m.indet, result)


def _model_elementary_into(d: _DagSession, m: _DagModelTerms, mut profile: _DagProfile,
                           mut v: _Fresh) raises LibError:
    """The 24 elementary functions over the model's cases, then the branch-cut predicates, each recorded as its
    role as it is defined (later ones use earlier ones)."""
    var rows = _elementary_rows()
    var names = _elementary_names()
    for i in range(len(names)):
        var s = _dag_syntax(d, profile)
        var x = v(d, "x", s.scalar)
        var values = List[DagExpr]()
        for code in rows[i]:
            values.append(_elementary_value(d, profile, s, code))
        var body = m.choose(m.class_(d, x, 0), _elementary_formula(d, profile, s, i, x),
                            _model_nonfinite(d, m, values, x))
        var name = String("scalar.", names[i])
        profile.record(names[i], name, d.define(name, dag_lambda(x, body)).equation())
    for cut in _cut_names():
        var s = _dag_syntax(d, profile)
        var x = v(d, "x", s.scalar)
        var name = String("scalar.offcut_", cut)
        profile.record(String("offcut_", cut), name, d.define(name, dag_lambda(x, _offcut_body(d, profile, s, cut,
                                                                                                   x))).equation())


def _model_definitions_into(d: _DagSession, natives: _DagNatives, model: _DagModelCarrier,
                            mut profile: _DagProfile) raises LibError:
    """Define the model operations over the carrier in the order above, each recorded in `profile` as its role, in
    the caller's transaction."""
    _checked_choice(d, natives)
    var v = _Fresh("scalar.model")
    var model_ite = _model_ite(d, natives, "scalar.model.ite", "scalar.ite.a", v)
    var m = _DagModelTerms(d, model, natives, model_ite)
    var alpha = d.type_var("scalar.model.choice.a")
    profile.record("epsilon", natives.full("constant", "classical.epsilon"), _model_choice(d, natives, alpha))
    _model_primitives_into(d, m, profile, v)
    var s = _dag_syntax(d, profile)
    # Definition O-2: nat0 x := ∀P. P 0 → (∀y. P y → P (y + 1)) → P x; integer x := nat0 x ∨ nat0 (−x).
    var predicate = dag_arrow(s.scalar, d.prop_type())
    var x = v(d, "x", s.scalar)
    var p = v(d, "P", predicate)
    var y = v(d, "y", s.scalar)
    var step = dag_forall(y, s.imp(p(y), p(s.op(_PLUS, [y, s.op(_ONE, [])]))))
    var induction = s.imp(p(s.op(_ZERO, [])), s.imp(step, p(x)))
    var nat0 = d.define("scalar.nat0", dag_lambda(x, dag_forall(p, induction)))
    profile.record("nat0", "scalar.nat0", nat0.equation())
    var z = v(d, "x", s.scalar)
    var n = nat0.symbol()
    var integer = d.define("scalar.integer", dag_lambda(z, s.or_(n(z), n(s.op(_NEG, [z])))))
    profile.record("integer", "scalar.integer", integer.equation())
    # Keep the model's schematic parameter distinct from the source profile's.
    var ite = _model_ite(d, natives, "scalar.ite", "scalar.model.ite.a", v)
    profile.record("ite", "scalar.ite", ite.equation())
    for imaginary in [False, True]:
        var w = v(d, "x", s.scalar)
        var coordinate = m.im(d, m.value(d, w)) if imaginary else m.re(d, m.value(d, w))
        var embedded = m.native(d, "Real_Vector_Spaces.of_real", [m.complex], [coordinate])
        var body = dag_lambda(w, m.choose(m.class_(d, w, 0), m.finite(embedded), m.indet))
        var role = String("im" if imaginary else "re")
        profile.record(role, String("scalar.", role), d.define(String("scalar.", role), body).equation())
    for squared in [False, True]:
        var role = String("abs2" if squared else "conj")
        var derived = d.define(String("scalar.", role), _derived_coordinate(d, s, profile, squared, v))
        profile.record(role, String("scalar.", role), derived.equation())
    var pi = m.native(d, "Transcendental.pi")
    var pi_body = m.finite(m.native(d, "Real_Vector_Spaces.of_real", [m.complex], [pi]))
    profile.record("pi", "scalar.pi", d.define("scalar.pi", pi_body).equation())
    var proofs = _DagProofs(d, profile, "scalar.model")
    _domain_definitions_into(d, proofs, profile)
    _root_definitions_into(d, proofs, profile)
    _model_elementary_into(d, m, profile, v)
