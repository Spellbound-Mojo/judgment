"""Bitwise proof recipes for exact literal domains (Proposition O-4) over a proof-DAG session.

The literal is made by `_rational_literal`; the rational-domain theorems are profile roles. The witness predicate of
`rational q` mentions no fixed local (the literal is ground), so its binders are bound variables.
"""
from apn_mojo import Integer, Rational
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import conjunction as _conjunction, exists_intro as _exists_intro, not_intro as _not_intro
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _PLUS, _NEG, _TIMES, _INV, _LT
from ._dag_integers import _integer_intro
from ._dag_literal_terms import _rational_literal
from ._dag_naturals import _integer, _nat_zero
from ._dag_order import _g3
from ._dag_proofs import _DagProofs
from ._dag_classical import _charge


def _law(d: _DagSession, p: _DagProofs, c: DagFrame, name: String, terms: List[DagExpr]) raises LibError -> DagStep:
    return d.use(c, d.fact(p.profile.name(name)), terms)


def _integer_literal(d: _DagSession, mut p: _DagProofs, c: DagFrame, n: Integer,
                     mut budget: Budget) raises LibError -> Tuple[DagExpr, DagStep]:
    _charge(budget, n.magnitude_bit_length() + 1)
    var s = p.s.copy()
    var bytes = n.to_bytes()
    var value = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var proof = _integer_intro(d, p, value, _nat_zero(d, p, c), True)
    for offset in range(n.magnitude_bit_length()):
        _charge(budget, 2)
        var bit = n.magnitude_bit_length() - 1 - offset
        proof = d.imp_elim(_law(d, p, c, "integer_add", [value, value]), d.and_intro(proof, proof))
        value = s.op(_PLUS, [value, value])
        if (bytes[bit // 8] >> UInt8(bit % 8)) & UInt8(1):
            proof = d.imp_elim(_law(d, p, c, "integer_succ", [value]), proof)
            value = s.op(_PLUS, [value, one])
    if n < 0:
        proof = d.imp_elim(_law(d, p, c, "integer_neg", [value]), proof)
        value = s.op(_NEG, [value])
    var target = _rational_literal(d, p, Rational(n))
    return (target, d.convert(proof, _integer(d, p, target)))


def _not_by_conversion(d: _DagSession, p: _DagProofs, c: DagFrame, proposition: DagExpr) raises LibError -> DagStep:
    var h = p.assume(d, c, proposition)
    return _not_intro(d, h, d.convert(d.hypothesis(h), d.false_()))


def _floor(q: Rational) raises LibError -> Integer:
    try:
        return q.floor()
    except error:
        raise LibError(LibErrorKind.FORMAT, String("rational floor: ", error))


def _literal_facts(d: _DagSession, mut p: _DagProofs, value: Rational,
                   mut budget: Budget) raises LibError -> List[DagStep]:
    """`_literal_facts`: `real q`, `finite q`, `rational q` and `integer q` (or its negation) for the literal `q`,
    at the base frame."""
    var s = p.s.copy()
    var c = d.base()
    var num = value.numerator()
    var den = value.denominator()
    _charge(budget, num.magnitude_bit_length() + den.magnitude_bit_length() + 1)
    var numerator = _integer_literal(d, p, c, num, budget)
    var denominator = _integer_literal(d, p, c, den, budget)
    var literal = _rational_literal(d, p, value)
    var real_num = d.imp_elim(_law(d, p, c, "integer_real", [numerator[0]]), numerator[1])
    var real_den = d.imp_elim(_law(d, p, c, "integer_real", [denominator[0]]), denominator[1])
    var zero = s.op(_ZERO, [])
    var nonzero = _not_by_conversion(d, p, c, s.eq(denominator[0], zero))
    var inverse = s.op(_INV, [denominator[0]])
    var real_inverse = _g3(d, p, c, 6, [denominator[0]], [real_den, nonzero])
    var real = _g3(d, p, c, 4, [numerator[0], inverse], [real_num, real_inverse])
    var finite = _g3(d, p, c, 0, [literal], [real])
    # Witnesses for rational(q): its normalized integer numerator and positive integer denominator; the equality is
    # kernel conversion.
    var a = p.fresh(d, "p", s.scalar)
    var b = p.fresh(d, "q", s.scalar)
    var body_at_numerator = s.conj([_integer(d, p, numerator[0]), _integer(d, p, b), s.not_(s.eq(b, zero)),
                                    s.eq(literal, s.op(_TIMES, [numerator[0], s.op(_INV, [b])]))])
    var body = s.conj([_integer(d, p, a), _integer(d, p, b), s.not_(s.eq(b, zero)),
                       s.eq(literal, s.op(_TIMES, [a, s.op(_INV, [b])]))])
    var evidence = _conjunction(d, c, [numerator[1], denominator[1], nonzero, d.eq_refl(c, literal)])
    var exists_den = _exists_intro(d, c, b, body_at_numerator, denominator[0], evidence)
    var rational = _exists_intro(d, c, a, s.quantify(False, [b], body), numerator[0], exists_den)
    var predicate = d.import_symbol(p.profile.name("rational"))
    rational = d.convert(rational, predicate(literal), [predicate])
    var integer = numerator[1]
    if den != 1:
        var floor_ = _integer_literal(d, p, c, _floor(value), budget)
        var h = p.assume(d, c, _integer(d, p, literal))
        var less = d.convert(d.truth(h), s.op(_LT, [floor_[0], literal]))
        var discrete = _law(d, p, h, "integer_discrete", [floor_[0], literal])
        discrete = d.imp_elim(d.imp_elim(discrete, d.and_intro(floor_[1], d.hypothesis(h))), less)
        integer = _not_intro(d, h, d.convert(discrete, d.false_()))
    return [real, finite, rational, integer]
