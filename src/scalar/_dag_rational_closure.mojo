"""Rational closure by integer witnesses and checked finite fraction certificates, over a proof-DAG session.

`rational x` unfolds to `∃a. ∃b. integer a ∧ integer b ∧ b ≠ 0 ∧ x = a · b⁻¹`, which mentions the fixed `x`, so its
binders are fixed variables (`b` under `a`). A session's binders are distinct variables, so each chosen instance binds
a variable of its own, and each choice witness is fixed directly under the proof's frame, where `_choose` lands its
result.
Re-introducing the existentials runs under their variables' frames and lifts the result out (`_dag_choice._lift`).
"""
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import (
    conjunct as _conjunct, conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, exists_intro as _exists_intro, move_to as _move_to, not_intro as _not_intro,
)
from termbank import Budget
from ._primitive_tags import _ZERO, _TIMES, _INV, _REAL
from ._dag_choice import _choose, _epsilon, _lift
from ._dag_elementary_algebra import _negative
from ._dag_naturals import _integer
from ._dag_order import _g3
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _congr, _equation, _nonzero_product, _refl
from ._dag_transfer_fraction import (
    _Fraction, _fraction_binary, _fraction_compare, _fraction_inverse, _fraction_rewrite, _leaf,
)


def _body(d: _DagSession, mut p: _DagProofs, x: DagExpr, a: DagExpr, b: DagExpr) raises LibError -> DagExpr:
    # integer a ∧ integer b ∧ b ≠ 0 ∧ x = a · b⁻¹
    var s = p.s.copy()
    return s.conj([_integer(d, p, a), _integer(d, p, b), s.not_(s.eq(b, s.op(_ZERO, []))),
                   s.eq(x, s.op(_TIMES, [a, s.op(_INV, [b])]))])


@fieldwise_init
struct _Witness(Movable):
    var a: DagExpr
    var b: DagExpr
    var ia: DagStep
    var ib: DagStep
    var nb: DagStep
    var fa: DagStep
    var fb: DagStep
    var real: DagStep
    var equation: DagStep
    var fraction: _Fraction


def _witness(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, rational: DagStep,
             mut budget: Budget) raises LibError -> _Witness:
    var s = p.s.copy()
    # ∃a. ∃b. body(x, a, b), unfolded from `rational x`.
    var a = p.fix(d, c, s.scalar, "numerator")
    var b = p.fix(d, a[0], s.scalar, "denominator")
    var outer_body = s.quantify(False, [b[1]], _body(d, p, x, a[1], b[1]))
    var exists = d.convert(rational, s.quantify(False, [a[1]], outer_body),
                           [d.import_symbol(p.profile.name("rational"))])
    # The first choice: a's witness ε1, its instance binding its own variable `v`.
    var u = p.fix(d, c, s.scalar, "numerator")
    var v = p.fix(d, c, s.scalar, "denominator")
    # The choice's own body binds a variable fixed under `u`, on `u`'s chain.
    var w = p.fix(d, u[0], s.scalar, "denominator")
    var first_body = s.quantify(False, [w[1]], _body(d, p, x, u[1], w[1]))
    # ε1 binds the choice's variable `u`, as `_choose` takes it, not the existential's `a`: eliminating `∃a`
    # instantiates its unfolding at a conclusion that mentions ε1, which must not mention `a` (capture, D3).
    var first_term = _epsilon(d, p, u[1], first_body)
    # The first choice's result binds a variable of its own: the second choice fixes `v` to eliminate it, and a
    # session's binders must be distinct from the variables substituted for them.
    var t = p.fix(d, c, s.scalar, "denominator")
    var first = _choose(d, p, u[0], u[1], first_body, exists,
                        s.quantify(False, [t[1]], _body(d, p, x, first_term, t[1])))
    # The second: b's witness ε2 at ε1.
    var inner_body = _body(d, p, x, first_term, v[1])
    var second_term = _epsilon(d, p, v[1], inner_body)
    var evidence = _choose(d, p, v[0], v[1], inner_body, first, _body(d, p, x, first_term, second_term))
    var ia = _conjunct(d, evidence, 0, 4)
    var ib = _conjunct(d, evidence, 1, 4)
    var nb = _conjunct(d, evidence, 2, 4)
    var equation = _conjunct(d, evidence, 3, 4)
    var real_integer = d.fact(p.profile.name("integer_real"))
    var ra = d.imp_elim(d.use(c, real_integer, [first_term]), ia)
    var rb = d.imp_elim(d.use(c, real_integer, [second_term]), ib)
    var fa = _g3(d, p, c, 0, [first_term], [ra])
    var fb = _g3(d, p, c, 0, [second_term], [rb])
    var inverse = s.op(_INV, [second_term])
    var ri = _g3(d, p, c, 6, [second_term], [rb, nb])
    var real_product = _g3(d, p, c, 4, [first_term, inverse], [ra, ri])
    var real_x = d.eq_subst(s.op(_REAL, []), d.eq_sym(equation), real_product)
    var fa_leaf = _leaf(d, p, c, first_term, fa, False, budget)
    var fb_leaf = _leaf(d, p, c, second_term, fb, False, budget)
    var quotient = _fraction_binary(d, p, c, fa_leaf, _fraction_inverse(d, p, c, fb_leaf, nb, budget), True, budget)
    var fraction = _fraction_rewrite(d, p, c, x, _equation(d, x, quotient.term, equation), quotient)
    return _Witness(first_term, second_term, ia, ib, nb, fa, fb, real_x, equation, fraction^)


def _rational_intro(d: _DagSession, mut p: _DagProofs, c: DagFrame, x: DagExpr, a: DagExpr, b: DagExpr, ia: DagStep,
                    ib: DagStep, nb: DagStep, equation: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var u = p.fix(d, c, s.scalar, "numerator")
    var v = p.fix(d, u[0], s.scalar, "denominator")
    var inner = _exists_intro(d, v[0], v[1], _body(d, p, x, a, v[1]), b, _conjunction(d, c, [ia, ib, nb, equation]))
    inner = _lift(d, _lift(d, inner, v[0], zero), u[0], zero)
    var result = _exists_intro(d, u[0], u[1], s.quantify(False, [v[1]], _body(d, p, x, u[1], v[1])), a, inner)
    result = _lift(d, result, u[0], zero)
    var predicate = d.import_symbol(p.profile.name("rational"))
    return d.convert(result, predicate(x), [predicate])


def _rational_closure(d: _DagSession, mut p: _DagProofs, kind: Int, mut budget: Budget) raises LibError -> DagStep:
    """Rational closure law `kind` (0: real; 1: negation; 2: addition; 3: multiplication; 4: inverse), closed at the
    base frame."""
    var s = p.s.copy()
    var root = d.base()
    var vx = p.fix(d, root, s.scalar, "x")
    var x = vx[1]
    var frames: List[DagFrame] = [vx[0]]
    var c = vx[0]
    var y = x
    if kind == 2 or kind == 3:
        var vy = p.fix(d, c, s.scalar, "y")
        c = vy[0]
        y = vy[1]
        frames.append(c)
    var rational = d.import_symbol(p.profile.name("rational"))
    var atoms: List[DagExpr] = [rational(x)]
    if kind == 2 or kind == 3:
        atoms.append(rational(y))
    elif kind == 4:
        atoms.append(s.not_(s.eq(x, s.op(_ZERO, []))))
    var h = p.assume(d, c, s.conj(atoms))
    c = h
    frames.append(h)
    var innermost_first = List[DagFrame]()
    for i in range(len(frames) - 1, -1, -1):
        innermost_first.append(frames[i])
    var evidence = d.hypothesis(c)
    var a = _witness(d, p, c, x, _conjunct(d, evidence, 0, len(atoms)), budget)
    if kind == 0:
        return d.discharge(_move_to(d, a.real, h), innermost_first)
    var ia: DagStep
    var ib = a.ib
    var nb = a.nb
    var numerator: _Fraction
    var denominator = _leaf(d, p, c, a.b, a.fb, False, budget)
    var left: _Fraction
    var fa = _leaf(d, p, c, a.a, a.fa, False, budget)
    if kind == 1:
        left = _negative(d, p, c, a.fraction, budget)
        numerator = _negative(d, p, c, fa, budget)
        ia = d.imp_elim(d.use(c, d.fact(p.profile.name("integer_neg")), [a.a]), a.ia)
    elif kind == 4:
        var nx = d.and_right(evidence)
        var zero = s.op(_ZERO, [])
        var hz = p.assume(d, c, s.eq(a.a, zero))
        var inverse_b = s.op(_INV, [a.b])
        var eq = _congr(d, s, hz, _TIMES, [_equation(d, a.a, zero, d.hypothesis(hz)), _refl(d, hz, inverse_b)])
        var fi = d.and_left(p.g2(d, hz, 14, [a.b], [a.fb, a.nb]))
        var vanishes = d.imp_elim(d.use(hz, d.fact(p.profile.name("annihilate_finite")), [inverse_b]), fi)
        var xzero = d.eq_trans(a.equation, d.eq_trans(eq.proof, vanishes))
        nb = _not_intro(d, hz, _contradiction_convertible(d, nx, xzero))
        numerator = denominator.copy()
        denominator = fa.copy()
        ia = a.ib
        ib = a.ia
        left = _fraction_inverse(d, p, c, a.fraction, nx, budget)
    else:
        var b = _witness(d, p, c, y, d.and_right(evidence), budget)
        var fc = _leaf(d, p, c, b.a, b.fa, False, budget)
        var fd = _leaf(d, p, c, b.b, b.fb, False, budget)
        var mul = d.fact(p.profile.name("integer_mul"))
        left = _fraction_binary(d, p, c, a.fraction, b.fraction, kind == 3, budget)
        if kind == 3:
            numerator = _fraction_binary(d, p, c, fa, fc, True, budget)
            ia = d.imp_elim(d.use(c, mul, [a.a, b.a]), d.and_intro(a.ia, b.ia))
        else:
            var ad = _fraction_binary(d, p, c, fa, fd, True, budget)
            var cb = _fraction_binary(d, p, c, fc, denominator, True, budget)
            var iad = d.imp_elim(d.use(c, mul, [a.a, b.b]), d.and_intro(a.ia, b.ib))
            var icb = d.imp_elim(d.use(c, mul, [b.a, a.b]), d.and_intro(b.ia, a.ib))
            numerator = _fraction_binary(d, p, c, ad, cb, False, budget)
            ia = d.imp_elim(d.use(c, d.fact(p.profile.name("integer_add")), [ad.term, cb.term]),
                            d.and_intro(iad, icb))
        denominator = _fraction_binary(d, p, c, denominator, fd, True, budget)
        ib = d.imp_elim(d.use(c, mul, [a.b, b.b]), d.and_intro(a.ib, b.ib))
        nb = _nonzero_product(d, p, c, a.b, b.b, a.fb, a.nb, b.fb, b.nb, budget)
    var right = _fraction_binary(d, p, c, numerator, _fraction_inverse(d, p, c, denominator, nb, budget), True,
                                 budget)
    var compared = _fraction_compare(d, p, c, left, right, budget)
    if not compared:
        raise LibError(LibErrorKind.SHAPE, "the closure's fractions do not compare equal")
    var proof = _rational_intro(d, p, c, left.term, numerator.term, denominator.term, ia, ib, nb, compared.value())
    return d.discharge(_move_to(d, proof, h), innermost_first)
