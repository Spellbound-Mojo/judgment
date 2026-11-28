"""Closed algebra, order, classification, and law-schema derivations over a proof-DAG session.

Generalizing is `discharge` over the proof's chain of frames.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import (
    conjunct as _conjunct, contradiction_convertible as _contradiction_convertible, iff_left as _iff_left, move_to as _move_to, not_intro as _not_intro,
)
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _INV, _FINITE, _REAL, _LT, _LE, _DINF
from ._dag_carrier import _dag_table
from ._dag_infinity_library import _infinity_law
from ._dag_order import _g3, _prop_transport
from ._dag_order_closure import _nonnegative_square, _positive_mul
from ._dag_order_monotonicity import _monotonicity
from ._dag_proofs import _DagProofs
from ._dag_rational_closure import _rational_closure
from ._dag_transfer_equalities import _congr, _equation, _refl
from ._dag_x1 import _ext_body


def _library_names(poly: Bool) -> List[String]:
    var names: List[String] = [
        "finite_R1", "finite_R2", "finite_R3", "finite_R4", "finite_R5", "finite_R6", "finite_R7",
        "add_neg_cancel_finite", "mul_inv_cancel_finite", "div_self_finite", "neg_neg", "inv_inv_nonzero_finite",
        "mul_div_assoc_finite", "lt_trans", "le_antisymm_ext", "lt_of_le_of_lt", "finite_or_infinite",
        "ext_infinite_cases", "real_add", "real_mul", "real_neg", "real_inv", "finite_add", "finite_mul", "finite_neg",
    ]
    if poly:
        names.append("eval_real_constant")
    names.extend(["rational_real", "rational_neg", "rational_add", "rational_mul", "rational_inv", "positive_mul",
                  "nonnegative_sq", "lt_add_real", "lt_mul_positive_real", "add_positive_infinity_finite",
                  "add_negative_infinity_finite", "mul_positive_infinity_real", "mul_negative_infinity_real",
                  "trichotomy_real"])
    return names^


def _library_kind(position: Int, poly: Bool) -> Int:
    return position if poly or position < 25 else position + 1


def _closed(d: _DagSession, proof: DagStep, frames: List[DagFrame]) raises LibError -> DagStep:
    # `export(proof, root)`: discharged over the frames on the proof's chain, innermost first.
    if len(frames) == 0:
        return proof
    var innermost_first = List[DagFrame]()
    for i in range(len(frames) - 1, -1, -1):
        innermost_first.append(frames[i])
    return d.discharge(_move_to(d, proof, innermost_first[0]), innermost_first)


def _finite_ring(d: _DagSession, mut p: _DagProofs, number: Int) raises LibError -> DagStep:
    var s = p.s.copy()
    var context = d.base()
    var frames = List[DagFrame]()
    var terms = List[DagExpr]()
    var arity = 0 if number < 3 else 2 if number < 5 else 3 if number == 7 else 1
    for _ in range(arity):
        var fixed = p.fix(d, context, s.scalar, "x")
        context = fixed[0]
        frames.append(context)
        terms.append(fixed[1])
    var facts = List[DagStep]()
    for term in terms:
        context = p.assume(d, context, s.op(_FINITE, [term]))
        frames.append(context)
        facts.append(d.hypothesis(context))
    var indices: List[Int] = [0, 1, 3, 4, 5, 12, 13]
    return _closed(d, p.g2(d, context, indices[number - 1], terms, facts), frames)


def _extended_le(d: _DagSession, p: _DagProofs, c: DagFrame, x: DagExpr, y: DagExpr,
                 proof: DagStep) raises LibError -> DagStep:
    return d.imp_elim(_iff_left(d, p.clause(d, c, "G5", 4, 6, [x, y])), proof)


def _dag_library_derivation(d: _DagSession, mut p: _DagProofs, kind: Int,
                            mut budget: Budget) raises LibError -> DagStep:
    """The library law `kind` (`_library_kind`'s numbering), closed at the base frame."""
    var s = p.s.copy()
    var root = d.base()
    if kind == 39:
        return p.clause(d, root, "G4", 2, 8, [])
    if kind >= 35 and kind <= 38:
        return _infinity_law(d, p, kind >= 37, kind % 2 == 0, budget)
    if kind == 33 or kind == 34:
        return _monotonicity(d, p, kind == 34, budget)
    if kind == 31:
        return _positive_mul(d, p)
    if kind == 32:
        return _nonnegative_square(d, p)
    if kind >= 26 and kind <= 30:
        return _rational_closure(d, p, kind - 26, budget)
    if kind < 7:
        return _finite_ring(d, p, kind + 1)
    if kind == 16:
        return p.clause(d, root, "G1", 0, 5, [])
    if kind == 7:
        return p.clause(d, root, "G2", 12, 15, [])
    var ext_symbol = d.import_symbol(p.profile.name("ext"))
    var context = root
    var frames = List[DagFrame]()
    var terms = List[DagExpr]()
    var arity = 1
    if kind == 12 or kind == 13 or kind == 15:
        arity = 3
    elif kind == 14 or kind == 18 or kind == 19 or kind == 22 or kind == 23 or kind == 25:
        arity = 2
    for i in range(arity):
        var kind_of = dag_arrow(s.scalar, s.scalar) if kind == 25 and i == 1 else s.scalar
        var fixed = p.fix(d, context, kind_of, "x")
        context = fixed[0]
        frames.append(context)
        terms.append(fixed[1])
    var x = terms[0]
    var y = terms[1] if arity > 1 else x
    var z = terms[2] if arity > 2 else x
    var zero = s.op(_ZERO, [])
    var atoms = List[DagExpr]()
    if kind == 8 or kind == 9 or kind == 11:
        atoms.append(s.op(_FINITE, [x]))
        if kind != 11:
            atoms.append(s.not_(s.eq(x, zero)))
    elif kind == 13:
        atoms = [s.op(_LT, [x, y]), s.op(_LT, [y, z])]
    elif kind == 14:
        atoms = [s.op(_LE, [x, y]), s.op(_LE, [y, x])]
    elif kind == 15:
        atoms = [s.op(_LE, [x, y]), s.op(_LT, [y, z])]
    elif kind == 17:
        atoms = [ext_symbol(x), s.not_(s.op(_REAL, [x]))]
    elif kind >= 18:
        for i in range(len(terms)):
            if kind == 25 and i == 1:
                continue
            atoms.append(s.op(_FINITE if kind >= 22 and kind <= 24 else _REAL, [terms[i]]))
        if kind == 21:
            atoms.append(s.not_(s.eq(x, zero)))
    var facts = List[DagStep]()
    if len(atoms):
        # The conjunction assumed and split.
        context = p.assume(d, context, s.conj(atoms))
        frames.append(context)
        var evidence = d.hypothesis(context)
        for i in range(len(atoms)):
            facts.append(_conjunct(d, evidence, i, len(atoms)))
    var proof: DagStep
    if kind == 8 or kind == 9:
        proof = d.and_right(p.g2(d, context, 14, [x], facts))
    elif kind == 10:
        var nx = s.op(_NEG, [x])
        var minus = s.op(_NEG, [s.op(_ONE, [])])
        var inner = _dag_table(d, p, context, "neg", [x])
        var equation = _equation(d, nx, s.op(_TIMES, [minus, x]), inner)
        proof = d.eq_trans(_dag_table(d, p, context, "neg", [nx]),
                           _congr(d, s, context, _TIMES, [_refl(d, context, minus), equation]).proof)
        proof = d.convert(proof, s.eq(s.op(_NEG, [nx]), x))
    elif kind == 11:
        # Zero is allowed: inv(inv(0)) = inv(ComplexInfinity) = 0.
        var equality = s.eq(x, zero)
        var hz = p.assume(d, context, equality)
        var hn = p.assume(d, context, s.not_(equality))
        var ix = s.op(_INV, [x])
        var first = p.congr(d, hz, _INV, [d.hypothesis(hz)])
        first = d.eq_trans(first, _dag_table(d, p, hz, "inv_zero", []))
        var zero_case = p.congr(d, hz, _INV, [first])
        zero_case = d.eq_trans(zero_case, _dag_table(d, p, hz, "inv_cinf", []))
        zero_case = d.eq_trans(zero_case, d.eq_sym(d.hypothesis(hz)))
        var inverse = p.g2(d, hn, 14, [x], [facts[0], d.hypothesis(hn)])
        var iz = p.assume(d, hn, s.eq(ix, zero))
        var vanishes = _congr(d, s, iz, _TIMES, [_refl(d, iz, x), _equation(d, ix, zero, d.hypothesis(iz))])
        var annihilates = d.imp_elim(d.use(iz, d.fact(p.profile.name("annihilate_finite")), [x]), facts[0])
        var product_zero = d.eq_trans(vanishes.proof, annihilates)
        var contradiction = d.convert(d.eq_trans(d.eq_sym(product_zero), d.and_right(inverse)), d.false_())
        var nix = _not_intro(d, iz, contradiction)
        var second = d.and_right(p.g2(d, hn, 14, [ix], [d.and_left(inverse), nix]))
        var iix = s.op(_INV, [ix])
        var one = s.op(_ONE, [])
        var a = _congr(d, s, hn, _TIMES, [_equation(d, s.op(_TIMES, [x, ix]), one, d.and_right(inverse)),
                                          _refl(d, hn, iix)])
        var b = _congr(d, s, hn, _TIMES, [_equation(d, s.op(_TIMES, [ix, iix]), one, second), _refl(d, hn, x)])
        var nonzero_case = d.eq_trans(d.eq_sym(a.proof), b.proof)
        var em = d.use(context, d.fact(p.profile.name("excluded_middle")), [equality])
        proof = d.or_elim(em, d.imp_intro(hz, zero_case), d.imp_intro(hn, nonzero_case))
    elif kind == 12:
        var left = s.op(_TIMES, [s.op(_TIMES, [x, y]), s.op(_INV, [z])])
        var right = s.op(_TIMES, [x, s.op(_TIMES, [y, s.op(_INV, [z])])])
        proof = d.convert(d.eq_refl(context, left), s.eq(left, right))
    elif kind == 13:
        proof = d.imp_elim(d.imp_elim(p.clause(d, context, "G5", 5, 6, [x, y, z]), facts[0]), facts[1])
    elif kind == 14 or kind == 15:
        var split = _extended_le(d, p, context, x, y, facts[0])
        var lt = p.assume(d, context, s.op(_LT, [x, y]))
        var eq = p.assume(d, context, s.conj([s.eq(x, y), ext_symbol(x)]))
        var xy = d.and_left(d.hypothesis(eq))
        var left: DagStep
        var right: DagStep
        if kind == 15:
            left = d.imp_elim(d.imp_elim(p.clause(d, lt, "G5", 5, 6, [x, y, z]), d.hypothesis(lt)), facts[1])
            right = _prop_transport(d, p, eq, p.congr(d, eq, _LT, [d.eq_sym(xy), d.eq_refl(eq, z)]), facts[1])
        else:
            var reverse = _extended_le(d, p, lt, y, x, facts[1])
            var reverse_target = s.or_(s.op(_LT, [y, x]), s.conj([s.eq(y, x), ext_symbol(y)]))
            reverse = d.convert(reverse, reverse_target, [ext_symbol])
            var rlt = p.assume(d, lt, s.op(_LT, [y, x]))
            var req = p.assume(d, lt, s.conj([s.eq(y, x), ext_symbol(y)]))
            var cycle = d.imp_elim(d.imp_elim(p.clause(d, rlt, "G5", 5, 6, [x, y, x]), d.hypothesis(lt)),
                                   d.hypothesis(rlt))
            var absurd = _contradiction_convertible(d, p.clause(d, rlt, "G5", 3, 6, [x]), cycle)
            var branch = d.false_elim(absurd, s.eq(x, y))
            var symmetric = d.eq_sym(d.and_left(d.hypothesis(req)))
            left = d.or_elim(reverse, d.imp_intro(rlt, branch), d.imp_intro(req, symmetric))
            right = xy
        # G5 writes ext inline; unfolding the conservative predicate is explicit.
        var target = s.or_(s.op(_LT, [x, y]), s.conj([s.eq(x, y), ext_symbol(x)]))
        split = d.convert(split, target, [ext_symbol])
        proof = d.or_elim(split, d.imp_intro(lt, _move_to(d, left, lt)), d.imp_intro(eq, _move_to(d, right, eq)))
    elif kind == 17:
        var ext = d.convert(facts[0], _ext_body(s, x), [ext_symbol])
        var one = s.op(_ONE, [])
        var alternatives = s.or_(s.eq(x, s.op(_DINF, [one])), s.eq(x, s.op(_DINF, [s.op(_NEG, [one])])))
        var hr = p.assume(d, context, s.op(_REAL, [x]))
        var hi = p.assume(d, context, alternatives)
        var real_branch = d.false_elim(_contradiction_convertible(d, facts[1], d.hypothesis(hr)), alternatives)
        proof = d.or_elim(ext, d.imp_intro(hr, real_branch), d.imp_intro(hi, d.hypothesis(hi)))
    elif kind == 25:
        var finite = _g3(d, p, context, 0, [x], facts)
        var law = d.use(context, d.fact(p.profile.name("poly.eval_pconst")), [x, y])
        proof = d.imp_elim(law, d.and_intro(finite, facts[0]))
    elif kind >= 22:
        proof = p.g2(d, context, 3 if kind == 22 else 4 if kind == 23 else 5, terms, facts)
    else:
        proof = _g3(d, p, context, 3 if kind == 18 else 4 if kind == 19 else 5 if kind == 20 else 6, terms, facts)
    return _closed(d, proof, frames)
