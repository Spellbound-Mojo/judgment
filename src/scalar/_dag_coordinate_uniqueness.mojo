"""Uniqueness of real coordinates, checked with finite fraction certificates, over a proof-DAG session.

`re`/`im`'s choice predicate mentions the fixed point, so its binders are fixed on one chain: the outer variable under
the proof's frame and the inner (existential) one under it, as `_dag_coordinates`. Every step that mentions the
predicate (or ε of it) runs under the inner binder's frame and the result is lifted out over both
(`_dag_choice._lift`); choice's instances are β-reduced by conversion (`_dag_choice`).
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, implies as dag_implies, lambda_ as dag_lambda,
)
from judgment_shell import contradiction_convertible as _contradiction_convertible, exists_intro as _exists_intro
from judgment_shell import TermView as DagTermView, view as dag_view
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _INV, _FINITE, _REAL, _IMAG, _INDET
from ._dag_choice import _choose, _epsilon, _lift
from ._dag_elementary import _ite, _named
from ._dag_elementary_algebra import _negative
from ._dag_order import _g3
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _Equation, _congr, _equation, _refl, _sym, _trans, _zero_product
from ._dag_transfer_fraction import _Fraction, _fraction_binary, _fraction_compare, _leaf
from ._dag_x1 import _DagSyntax
from ._dag_x4_recipes import _conditional


def _binary(d: _DagSession, mut p: _DagProofs, c: DagFrame, a: _Fraction, b: _Fraction, multiply: Bool,
            mut budget: Budget) raises LibError -> _Fraction:
    return _fraction_binary(d, p, c, a, b, multiply, budget)


def _compare(d: _DagSession, p: _DagProofs, c: DagFrame, a: _Fraction, b: _Fraction,
             mut budget: Budget) raises LibError -> _Equation:
    var proof = _fraction_compare(d, p, c, a, b, budget)
    if not proof:
        raise LibError(LibErrorKind.SHAPE, "the fractions do not compare equal")
    return _equation(d, a.term, b.term, proof.value())


def _is_literal(d: _DagSession, p: _DagProofs, x: DagExpr, mut budget: Budget) raises LibError -> Bool:
    # `k.literal_of(theory, x)`: whether the term is a literal, the constants `zero` and `one` (the instances the
    # rational kind binds to 0 and 1) included, as `_ExpressionSelector._value` reads them. A leaf of either is a
    # numeric coefficient, so a product with `zero` vanishes in `_normal` and the cross products compare equal.
    var s = p.s.copy()
    if x.node() == s.op(_ZERO, []).node() or x.node() == s.op(_ONE, []).node():
        return True
    return dag_view(d, x, budget).kind() == DagTermView.LITERAL


def _real_leaf(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, real: DagStep,
               mut budget: Budget) raises LibError -> _Fraction:
    var finite = _g3(d, p, c, 0, [x], [real])
    return _leaf(d, p, c, x, finite, _is_literal(d, p, x, budget), budget)


def _coordinate_unique(d: _DagSession, mut p: _DagProofs, c: DagFrame, z: DagExpr, a: DagExpr, b: DagExpr, u: DagExpr,
                       v: DagExpr, ra: DagStep, rb: DagStep, ru: DagStep, rv: DagStep, known: DagStep,
                       selected: DagStep, mut budget: Budget) raises LibError -> Tuple[DagStep, DagStep]:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var imag = s.op(_IMAG, [])
    var fi = _g3(d, p, c, 7, [], [])
    var aa = _real_leaf(d, p, c, a, ra, budget)
    var bb = _real_leaf(d, p, c, b, rb, budget)
    var uu = _real_leaf(d, p, c, u, ru, budget)
    var vv = _real_leaf(d, p, c, v, rv, budget)
    var ii = _leaf(d, p, c, imag, fi, False, budget)
    var iv = _binary(d, p, c, ii, vv, True, budget)
    var na = _negative(d, p, c, aa, budget)
    var nv = _negative(d, p, c, vv, budget)
    var ab = _binary(d, p, c, aa, _binary(d, p, c, ii, bb, True, budget), False, budget)
    var uv = _binary(d, p, c, uu, iv, False, budget)
    var shift = _binary(d, p, c, na, _negative(d, p, c, iv, budget), False, budget)
    var shifted_left = _binary(d, p, c, ab, shift, False, budget)
    var shifted_right = _binary(d, p, c, uv, shift, False, budget)
    var difference = _binary(d, p, c, bb, nv, False, budget)
    var numerator = _binary(d, p, c, uu, na, False, budget)
    var product = _binary(d, p, c, ii, difference, True, budget)
    var coordinates = _trans(d, _sym(d, _equation(d, z, ab.term, known)), _equation(d, z, uv.term, selected))
    var shifted = _congr(d, s, c, _PLUS, [coordinates, _refl(d, c, shift.term)])
    var equation = _trans(d, _sym(d, _compare(d, p, c, shifted_left, product, budget)), shifted)
    equation = _trans(d, equation, _compare(d, p, c, shifted_right, numerator, budget))
    var rna = _g3(d, p, c, 5, [a], [ra])
    var rnv = _g3(d, p, c, 5, [v], [rv])
    var rd = _g3(d, p, c, 3, [b, nv.term], [rb, rnv])
    var rn = _g3(d, p, c, 3, [u, na.term], [ru, rna])
    var d0 = s.eq(difference.term, zero)
    var hz = p.assume(d, c, d0)
    var hn = p.assume(d, c, s.not_(d0))
    var inverse = p.g2(d, hn, 14, [difference.term], [difference.finite, d.hypothesis(hn)])
    var invd = s.op(_INV, [difference.term])
    var cancellation = _equation(d, s.op(_TIMES, [difference.term, invd]), s.op(_ONE, []), d.and_right(inverse))
    var cancel = _congr(d, s, hn, _TIMES, [_refl(d, hn, imag), cancellation])
    var divided = _congr(d, s, hn, _TIMES, [equation, _refl(d, hn, invd)])
    var imag_eq = _trans(d, _sym(d, cancel), divided)
    var ri = _g3(d, p, hn, 6, [difference.term], [rd, d.hypothesis(hn)])
    var quotient_real = _g3(d, p, hn, 4, [numerator.term, invd], [rn, ri])
    var imag_real = d.eq_subst(s.op(_REAL, []), _sym(d, imag_eq).proof, quotient_real)
    var absurd = _contradiction_convertible(d, _g3(d, p, hn, 8, [], []), imag_real)
    var em = d.use(c, d.fact(p.profile.name("excluded_middle")), [d0])
    var difference_zero = d.or_elim(em, d.imp_intro(hz, d.hypothesis(hz)), d.imp_intro(hn, d.false_elim(absurd, d0)))
    var false_ = d.false_()
    if difference_zero.statement().node() == false_.node():
        return (d.false_elim(difference_zero, s.eq(u, a)), d.false_elim(difference_zero, s.eq(v, b)))
    var qd = _equation(d, difference.term, zero, difference_zero)
    var product_zero = _trans(d, _congr(d, s, c, _TIMES, [_refl(d, c, imag), qd]),
                              _zero_product(d, p, c, imag, fi, budget))
    var numerator_zero = _trans(d, _sym(d, equation), product_zero)
    if numerator_zero.proof.statement().node() == false_.node():
        return (d.false_elim(numerator_zero.proof, s.eq(u, a)), d.false_elim(numerator_zero.proof, s.eq(v, b)))
    var ua = _binary(d, p, c, numerator, aa, False, budget)
    var bv = _binary(d, p, c, difference, vv, False, budget)
    var real_eq = _trans(d, _sym(d, _compare(d, p, c, ua, uu, budget)),
                         _congr(d, s, c, _PLUS, [numerator_zero, _refl(d, c, a)]))
    var imag_eq2 = _trans(d, _sym(d, _compare(d, p, c, bv, bb, budget)), _congr(d, s, c, _PLUS, [qd, _refl(d, c, v)]))
    return (real_eq.proof, _sym(d, imag_eq2).proof)


def _inner_body(s: _DagSyntax, z: DagExpr, at: DagExpr, bt: DagExpr, imaginary: Bool) raises LibError -> DagExpr:
    # real b ∧ z = (b if im else a) + i·(a if im else b): the coordinate predicate's inner body at the outer `at`.
    var imag = s.op(_IMAG, [])
    var pair = s.op(_PLUS, [bt if imaginary else at, s.op(_TIMES, [imag, at if imaginary else bt])])
    return s.conj([s.op(_REAL, [bt]), s.eq(z, pair)])


def _outer_body(s: _DagSyntax, z: DagExpr, at: DagExpr, bt: DagExpr, imaginary: Bool) raises LibError -> DagExpr:
    return s.conj([s.op(_REAL, [at]), s.quantify(False, [bt], _inner_body(s, z, at, bt, imaginary))])


def _known_coordinate(d: _DagSession, mut p: _DagProofs, c: DagFrame, z: DagExpr, a: DagExpr, b: DagExpr, ra: DagStep,
                      rb: DagStep, equation: DagStep, imaginary: Bool, mut budget: Budget) raises LibError -> DagStep:
    """`re z = a` (or `im z = b`) from `z = a + i·b` with `a`, `b` real, under `c`."""
    var s = p.s.copy()
    var profile = p.profile.copy()
    var va = p.fix(d, c, s.scalar, "coordinate")
    var vb = p.fix(d, va[0], s.scalar, "other_coordinate")
    var at = va[1]
    var bt = vb[1]
    var imag = s.op(_IMAG, [])
    var predicate = dag_lambda(at, _outer_body(s, z, at, bt, imaginary))
    var base = b if imaginary else a
    var other = a if imaginary else b
    var rbase = rb if imaginary else ra
    var rother = ra if imaginary else rb
    # Every step that mentions the predicate (or ε of it) is on its binders' chain: the proof runs under the deepest
    # binder's frame, `vb`'s (where `_exists_elim` fixes its own variable too), and is lifted out at the end (`_lift`).
    var w = vb[0]
    var exists_other = _exists_intro(d, w, bt, _inner_body(s, z, base, bt, imaginary), other,
                                     d.and_intro(rother, equation))
    var witness = d.and_intro(rbase, exists_other)
    var selected = d.import_symbol(profile.name("epsilon"), [s.scalar])(predicate)
    var law = d.use(w, d.fact(profile.name("choice")), [predicate, base], [s.scalar])
    # The chosen existential binds its own variable `ut`, fixed under `w`: ε's predicate already binds `bt`, and a
    # session's binders are distinct variables. `ut` is also `_choose`'s witness.
    var ut = p.fix(d, w, s.scalar, "inner_coordinate")
    var at_base = _outer_body(s, z, base, bt, imaginary)
    law = d.convert(law, dag_implies(at_base, _outer_body(s, z, selected, ut[1], imaginary)))
    var chosen = d.imp_elim(law, witness)
    # The inner choice fixes a variable `t` of its own: eliminating `∃ut` instantiates its unfolding at a conclusion
    # that mentions ε2, which must not mention `ut` (capture, D3), so ε2 binds `t`, as `_choose` takes it.
    var t = p.fix(d, w, s.scalar, "inner_choice")
    var inner = _inner_body(s, z, selected, t[1], imaginary)
    var inner_selected = _epsilon(d, p, t[1], inner)
    var inner_chosen = _choose(d, p, t[0], t[1], inner, d.and_right(chosen),
                               _inner_body(s, z, selected, inner_selected, imaginary))
    var u = inner_selected if imaginary else selected
    var v = selected if imaginary else inner_selected
    var ru = d.and_left(inner_chosen) if imaginary else d.and_left(chosen)
    var rv = d.and_left(chosen) if imaginary else d.and_left(inner_chosen)
    var uniqueness = _coordinate_unique(d, p, w, z, a, b, u, v, ra, rb, ru, rv, equation, d.and_right(inner_chosen),
                                        budget)
    var fa = _g3(d, p, c, 0, [a], [ra])
    var fb = _g3(d, p, c, 0, [b], [rb])
    var fi = _g3(d, p, c, 7, [], [])
    var ib = s.op(_TIMES, [imag, b])
    var fib = p.g2(d, c, 4, [imag, b], [fi, fb])
    var fp = p.g2(d, c, 3, [a, ib], [fa, fib])
    var fz = d.eq_subst(s.op(_FINITE, []), _sym(d, _equation(d, z, s.op(_PLUS, [a, ib]), equation)).proof, fp)
    var body = _ite(d, profile, s, s.op(_FINITE, [z]), selected, s.op(_INDET, []))
    var conditional = _conditional(d, p, w, body, True, fz, budget)
    var coordinate = uniqueness[1] if imaginary else uniqueness[0]
    var result = _trans(d, conditional, _equation(d, selected, base, coordinate)).proof
    var name = String("im" if imaginary else "re")
    result = d.convert(result, s.eq(_named(d, profile, name, [z]), base), [d.import_symbol(profile.name(name))])
    var zero = s.op(_ZERO, [])
    return _lift(d, _lift(d, result, vb[0], zero), va[0], zero)
