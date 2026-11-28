"""Quadrant values from real-coordinate uniqueness and G1 direction equivalence, over a proof-DAG session.

The quadrant points are ground: the definition's direction predicate binds its variable; a scale chosen under an
assumption is fixed under it, on the chain (`_dag_choice`), and choice's instances are β-reduced by conversion.
Literals go through `_rational_literal`.
"""
from apn_mojo import Rational
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, implies as dag_implies, lambda_ as dag_lambda,
)
from judgment_shell import (
    conjunct as _conjunct, conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, iff_left as _iff_left, not_intro as _not_intro,
)
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _REAL, _FINITE, _LT, _IMAG, _DINF
from ._dag_carrier import _dag_table
from ._dag_choice import _choose, _epsilon
from ._dag_coordinate_uniqueness import _binary, _compare, _coordinate_unique, _known_coordinate, _real_leaf
from ._dag_elementary import _elementary_formula, _elementary_nonfinite, _ite, _named
from ._dag_elementary_algebra import _negative
from ._dag_elementary_axes import _axis_conditions, _imag_nonzero
from ._dag_field import _neg_neg
from ._dag_literal_facts import _literal_facts, _not_by_conversion
from ._dag_order import _g3, _g4, _prop_transport
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _congr, _equation, _refl, _sym, _trans, _zero_product
from ._dag_transfer_fraction import _leaf
from ._dag_x1 import _DagSyntax
from ._dag_x4_recipes import _conditional
from ._elementary_tables import _elementary_rows
from ._handles import _elementary_names


def _pair(s: _DagSyntax, a: DagExpr, b: DagExpr) raises LibError -> DagExpr:
    return s.op(_PLUS, [a, s.op(_TIMES, [s.op(_IMAG, []), b])])


def _scale_body(s: _DagSyntax, target: DagExpr, scale: DagExpr, direction: DagExpr) raises LibError -> DagExpr:
    # real c ∧ 0 < c ∧ target = c * direction
    var zero = s.op(_ZERO, [])
    return s.conj([s.op(_REAL, [scale]), s.op(_LT, [zero, scale]), s.eq(target, s.op(_TIMES, [scale, direction]))])


def _direction_body(s: _DagSyntax, x: DagExpr, t: DagExpr) raises LibError -> DagExpr:
    # finite t ∧ t ≠ 0 ∧ x = ∞·t
    var zero = s.op(_ZERO, [])
    return s.conj([s.op(_FINITE, [t]), s.not_(s.eq(t, zero)), s.eq(x, s.op(_DINF, [t]))])


def _scaled_pair(d: _DagSession, mut p: _DagProofs, c: DagFrame, a: DagExpr, b: DagExpr, scale: DagExpr, ra: DagStep,
                 rb: DagStep, rc: DagStep,
                 mut budget: Budget) raises LibError -> Tuple[DagExpr, DagExpr, DagStep, DagStep, DagStep]:
    var s = p.s.copy()
    var aa = _real_leaf(d, p, c, a, ra, budget)
    var bb = _real_leaf(d, p, c, b, rb, budget)
    var cc = _real_leaf(d, p, c, scale, rc, budget)
    var imag = s.op(_IMAG, [])
    var ii = _leaf(d, p, c, imag, _g3(d, p, c, 7, [], []), False, budget)
    var ab = _binary(d, p, c, aa, _binary(d, p, c, ii, bb, True, budget), False, budget)
    var ca = _binary(d, p, c, cc, aa, True, budget)
    var cb = _binary(d, p, c, cc, bb, True, budget)
    var left = _binary(d, p, c, cc, ab, True, budget)
    var right = _binary(d, p, c, ca, _binary(d, p, c, ii, cb, True, budget), False, budget)
    var rca = _g3(d, p, c, 4, [scale, a], [rc, ra])
    var rcb = _g3(d, p, c, 4, [scale, b], [rc, rb])
    return (ca.term, cb.term, rca, rcb, _compare(d, p, c, left, right, budget).proof)


def _quadrant_facts(d: _DagSession, mut p: _DagProofs, quadrant: Int, part: Int,
                    mut budget: Budget) raises LibError -> Tuple[DagExpr, List[DagStep]]:
    # A negative part requests all nine facts. An individual helper derives only its own branch.
    var s = p.s.copy()
    var c = d.base()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var minus = s.op(_NEG, [one])
    var imag = s.op(_IMAG, [])
    var positive_a = quadrant == 0 or quadrant == 3
    var positive_b = quadrant < 2
    var a = one if positive_a else minus
    var b = one if positive_b else minus
    var facts_a = _literal_facts(d, p, Rational(1 if positive_a else -1), budget)
    var facts_b = _literal_facts(d, p, Rational(1 if positive_b else -1), budget)
    var ra = facts_a[0]
    var rb = facts_b[0]
    var rz = _g3(d, p, c, 1, [], [])
    var direction_d = _pair(s, a, b)
    var ib = s.op(_TIMES, [imag, b])
    var fi = _g3(d, p, c, 7, [], [])
    var fib = p.g2(d, c, 4, [imag, b], [fi, facts_b[1]])
    var fd = p.g2(d, c, 3, [a, ib], [facts_a[1], fib])
    var h = p.assume(d, c, s.eq(direction_d, zero))
    var zpair = _zero_product(d, p, h, imag, fi, budget)
    var selected = _trans(d, _equation(d, direction_d, zero, d.hypothesis(h)), _sym(d, zpair))
    var unique = _coordinate_unique(d, p, h, direction_d, a, b, zero, zero, ra, rb, rz, rz,
                                    d.eq_refl(h, direction_d), selected.proof, budget)
    var nd = _not_intro(d, h, d.convert(unique[0], d.false_()))
    var classified = d.imp_elim(p.clause(d, c, "G1", 2, 5, [direction_d]), d.and_intro(fd, nd))
    var x = s.op(_DINF, [direction_d])
    var conditions: List[DagStep] = [d.and_left(classified), d.and_left(d.and_right(classified)),
                                     d.and_right(d.and_right(classified))]
    if part >= 0 and part < 3:
        return (x, [conditions[part]])
    # Rule out each axial branch by its missing real or imaginary coordinate.
    for axis in range(4):
        if part >= 0 and part != axis + 3:
            continue
        _charge(budget)
        var axis_data = _axis_conditions(d, p, axis, budget)
        var direction = one if axis < 2 else imag
        if axis % 2:
            direction = s.op(_NEG, [direction])
        var finite_axis = p.g2(d, c, 1, [], []) if axis < 2 else fi
        if axis % 2:
            finite_axis = p.g2(d, c, 5, [one if axis < 2 else imag], [finite_axis])
        # G1 classification already establishes the finite, nonzero axis; obtain nonzeroness by contradiction with
        # D(0)'s finite input case.
        var nonzero_axis = _not_by_conversion(d, p, c, s.eq(direction, zero)) if axis < 2 else _imag_nonzero(d, p, c)
        if axis == 3:
            var hz = p.assume(d, c, s.eq(direction, zero))
            var negated = _congr(d, s, hz, _NEG, [_equation(d, direction, zero, d.hypothesis(hz))])
            var restored = _equation(d, s.op(_NEG, [direction]), imag, _neg_neg(d, p, hz, imag, fi))
            var i0 = _trans(d, _sym(d, restored), negated)
            nonzero_axis = _not_intro(d, hz, _contradiction_convertible(d, nonzero_axis, i0.proof))
        var same = p.assume(d, c, s.eq(x, axis_data[0]))
        var equivalence = d.imp_elim(p.clause(d, same, "G1", 3, 5, [direction_d, direction]),
                                     _conjunction(d, same, [fd, nd, finite_axis, nonzero_axis]))
        var exists = d.imp_elim(_iff_left(d, equivalence), d.hypothesis(same))
        var scale = p.fix(d, same, s.scalar, "scale")
        var body = _scale_body(s, direction_d, scale[1], direction)
        var cc = _epsilon(d, p, scale[1], body)
        var chosen = _choose(d, p, scale[0], scale[1], body, exists, _scale_body(s, direction_d, cc, direction))
        var rc = d.and_left(chosen)
        var base_a = (one if axis == 0 else minus) if axis < 2 else zero
        var base_b = zero if axis < 2 else (one if axis == 2 else minus)
        # Literal domain recipes also cover a sign absent from this quadrant.
        var positive = _literal_facts(d, p, Rational(1), budget)[0]
        var negative = _literal_facts(d, p, Rational(-1), budget)[0]
        var rbase_a = rz if axis >= 2 else (positive if axis == 0 else negative)
        var rbase_b = rz if axis < 2 else (positive if axis == 2 else negative)
        var aa = _real_leaf(d, p, same, base_a, rbase_a, budget)
        var bb = _real_leaf(d, p, same, base_b, rbase_b, budget)
        var ii = _leaf(d, p, same, imag, fi, False, budget)
        var pair = _binary(d, p, same, aa, _binary(d, p, same, ii, bb, True, budget), False, budget)
        var axis_fraction = _leaf(d, p, same, direction, finite_axis, axis < 2, budget)
        if axis == 3:
            axis_fraction = _negative(d, p, same, ii, budget)
        var axis_eq = _compare(d, p, same, axis_fraction, pair, budget)
        var scaled = _scaled_pair(d, p, same, base_a, base_b, cc, rbase_a, rbase_b, rc, budget)
        var relation = _equation(d, direction_d, s.op(_TIMES, [cc, direction]), _conjunct(d, chosen, 2, 3))
        relation = _trans(d, relation, _congr(d, s, same, _TIMES, [_refl(d, same, cc), axis_eq]))
        relation = _trans(d, relation, _equation(d, relation.right, _pair(s, scaled[0], scaled[1]), scaled[4]))
        var unique_axis = _coordinate_unique(d, p, same, direction_d, a, b, scaled[0], scaled[1], ra, rb, scaled[2],
                                             scaled[3], d.eq_refl(same, direction_d), relation.proof, budget)
        var missing = scaled[1] if axis < 2 else scaled[0]
        var coord = b if axis < 2 else a
        var eq = _equation(d, missing, coord, unique_axis[1] if axis < 2 else unique_axis[0])
        var fc = _g3(d, p, same, 0, [cc], [rc])
        var zero_eq = _zero_product(d, p, same, cc, fc, budget)
        var impossible = _trans(d, _sym(d, zero_eq), eq)
        var falsehood = d.convert(impossible.proof, d.false_())
        conditions.append(_not_intro(d, same, falsehood))
        if part == axis + 3:
            return (x, [conditions[len(conditions) - 1]])
    # The definition's choice witness has the same quadrant as d.
    var dt = p.fresh(d, "direction", s.scalar)
    var predicate = dag_lambda(dt, _direction_body(s, x, dt))
    var witness = _epsilon(d, p, dt, _direction_body(s, x, dt))
    var law = d.use(c, d.fact(p.profile.name("choice")), [predicate, direction_d], [s.scalar])
    law = d.convert(law, dag_implies(_direction_body(s, x, direction_d), _direction_body(s, x, witness)))
    var chosen = d.imp_elim(law, _conjunction(d, c, [fd, nd, d.eq_refl(c, x)]))
    var equivalence = d.imp_elim(p.clause(d, c, "G1", 3, 5, [witness, direction_d]),
                                 _conjunction(d, c, [d.and_left(chosen), _conjunct(d, chosen, 1, 3), fd, nd]))
    var exists = d.imp_elim(_iff_left(d, equivalence), d.eq_sym(_conjunct(d, chosen, 2, 3)))
    var scale = p.fix(d, c, s.scalar, "scale")
    var body = _scale_body(s, witness, scale[1], direction_d)
    var cc = _epsilon(d, p, scale[1], body)
    var scaled_witness = _choose(d, p, scale[0], scale[1], body, exists, _scale_body(s, witness, cc, direction_d))
    var rc = d.and_left(scaled_witness)
    var pc = _conjunct(d, scaled_witness, 1, 3)
    var scaled = _scaled_pair(d, p, c, a, b, cc, ra, rb, rc, budget)
    var relation = _trans(d, _equation(d, witness, s.op(_TIMES, [cc, direction_d]), _conjunct(d, scaled_witness, 2, 3)),
                          _equation(d, s.op(_TIMES, [cc, direction_d]), _pair(s, scaled[0], scaled[1]), scaled[4]))
    var signs = List[DagStep]()
    for imaginary in [False, True]:
        if part >= 7 and imaginary != (part == 8):
            continue
        var positive = positive_b if imaginary else positive_a
        var coordinate = scaled[1] if imaginary else scaled[0]
        var equation = _known_coordinate(d, p, c, witness, scaled[0], scaled[1], scaled[2], scaled[3], relation.proof,
                                         imaginary, budget)
        var sign: DagStep
        if positive:
            sign = pc
        else:
            var negative = s.op(_NEG, [cc])
            var rnegative = _g3(d, p, c, 5, [cc], [rc])
            var translated = d.imp_elim(_g4(d, p, c, 3, [zero, cc, negative], [rz, rc, rnegative]), pc)
            var fc = _g3(d, p, c, 0, [cc], [rc])
            var cancel = _equation(d, s.op(_PLUS, [cc, negative]), zero, p.g2(d, c, 12, [cc], [fc]))
            var negative_lt = _prop_transport(d, p, c, _congr(d, s, c, _LT, [_refl(d, c, negative), cancel]).proof,
                                              translated)
            var reverse = p.assume(d, c, s.op(_LT, [zero, coordinate]))
            var neg_eq = _equation(d, negative, coordinate, _dag_table(d, p, c, "neg", [cc]))
            var lt = _prop_transport(d, p, c, _congr(d, s, c, _LT, [neg_eq, _refl(d, c, zero)]).proof, negative_lt)
            var trans = p.clause(d, reverse, "G5", 5, 6, [zero, coordinate, zero])
            var cycle = d.imp_elim(d.imp_elim(trans, d.hypothesis(reverse)), lt)
            var absurd = _contradiction_convertible(d, p.clause(d, reverse, "G5", 3, 6, [zero]), cycle)
            sign = _not_intro(d, reverse, absurd)
        var q = p.fresh(d, "coordinate", s.scalar)
        var motive_body = s.op(_LT, [zero, q])
        if not positive:
            motive_body = s.not_(motive_body)
        signs.append(d.eq_subst(dag_lambda(q, motive_body), d.eq_sym(equation), sign))
    if part >= 7:
        return (x, signs^)
    conditions.extend(signs^)
    return (x, conditions^)


def _quadrant_value(d: _DagSession, mut p: _DagProofs, quadrant: Int, function: Int,
                    mut budget: Budget) raises LibError -> DagStep:
    """`<function>(∞·(±1 ± i)) = <its F-2 value>`, at the base frame."""
    var s = p.s.copy()
    var profile = p.profile.copy()
    var c = d.base()
    var facts = _quadrant_facts(d, p, quadrant, -1, budget)
    var x = facts[0]
    var formula = _elementary_formula(d, profile, s, function, x)
    var nonfinite = _elementary_nonfinite(d, p, profile, x, _elementary_rows()[function])
    var result = _conditional(d, p, c, _ite(d, profile, s, s.op(_FINITE, [x]), formula, nonfinite), False, facts[1][0],
                              budget)
    for i in range(1, 7):
        _charge(budget)
        result = _trans(d, result, _conditional(d, p, c, result.right, False, facts[1][i], budget))
    result = _trans(d, result, _conditional(d, p, c, result.right, quadrant == 0 or quadrant == 3, facts[1][7], budget))
    result = _trans(d, result, _conditional(d, p, c, result.right, quadrant < 2, facts[1][8], budget))
    var name = _elementary_names()[function]
    var goal = s.eq(_named(d, profile, name, [x]), result.right)
    return d.convert(result.proof, goal, [d.import_symbol(profile.name(name))])


def _quadrant_names() -> List[String]:
    var result = List[String]()
    for suffix in ["first_quadrant_infinity", "second_quadrant_infinity", "third_quadrant_infinity",
                   "fourth_quadrant_infinity"]:
        for name in _elementary_names():
            result.append(String(name, "_at_", suffix))
    return result^


def _dag_axes_proof(d: _DagSession, mut p: _DagProofs, kind: Int, mut budget: Budget) raises LibError -> DagStep:
    """The AXES family's law `kind`: the axial values (0–95), the quadrant
    values (96–191), the endpoints at zero (192–195) and the log poles (196–199), at the base frame."""
    from ._dag_elementary_axes import _axis_value
    from ._dag_elementary_endpoints import _log_pole, _zero_endpoint
    if kind < 96:
        return _axis_value(d, p, kind // 24, kind % 24, budget)
    if kind < 192:
        return _quadrant_value(d, p, (kind - 96) // 24, kind % 24, budget)
    if kind < 196:
        return _zero_endpoint(d, p, kind - 192, budget)
    return _log_pole(d, p, kind >= 198, kind % 2 == 1, budget)
