"""The algebraic square-root equation, with its finite-zero branch, over a proof-DAG session.

Literals go through `_rational_literal`; the power laws are profile roles; `re x = x` is `_dag_coordinates`'.
"""
from apn_mojo import Integer, Rational
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Step as DagStep, Session as _DagSession, lambda_ as dag_lambda
from judgment_shell import conjunction as _conjunction, move_to as _move_to
from termbank import Budget
from ._primitive_tags import _ZERO, _ONE, _POW, _FINITE, _LT, _INDET, _CINF
from ._dag_coordinates import _closed_real_part
from ._dag_literal_facts import _integer_literal, _literal_facts
from ._dag_literal_terms import _rational_literal
from ._dag_power_algebra import _g7
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _congr, _equation, _refl, _sym, _trans


def _sqrt_square(d: _DagSession, mut p: _DagProofs, mut budget: Budget) raises LibError -> DagStep:
    """`∀z. finite z → sqrt z ^ 2 = z`, closed at the base frame."""
    var s = p.s.copy()
    var profile = p.profile.copy()
    var root = d.base()
    var real_part = _closed_real_part(d, p)
    var two = _integer_literal(d, p, root, Integer(2), budget)
    var half_value: Rational
    try:
        half_value = Rational(1, 2)
    except error:
        raise LibError(LibErrorKind.FORMAT, String(error))
    var half_facts = _literal_facts(d, p, half_value, budget)
    var half = _rational_literal(d, p, half_value)
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var integer_one = _integer_literal(d, p, root, Integer(1), budget)[1]
    var re_half = d.import_symbol(profile.name("re"))(half)
    var re_eq = d.imp_elim(d.forall_elim(real_part, half), half_facts[0])
    var q = p.fresh(d, "coordinate", s.scalar)
    var positive_motive = dag_lambda(q, s.op(_LT, [zero, q]))
    var positive = d.eq_subst(positive_motive, d.eq_sym(re_eq), d.convert(d.truth(root), s.op(_LT, [zero, half])))
    var ite = d.import_symbol(profile.name("ite"), [s.scalar])
    var tail = ite(s.op(_LT, [re_half, zero]), s.op(_CINF, []), s.op(_INDET, []))
    var zero_half = d.imp_elim(p.clause(d, root, "G6b", 1, 13, [half]), d.and_intro(half_facts[1], half_facts[3]))
    var ite_true = d.fact(profile.name("ite_true"))
    var select = d.imp_elim(d.use(root, ite_true, [s.op(_LT, [zero, re_half]), zero, tail], [s.scalar]), positive)
    zero_half = d.eq_trans(zero_half, select)
    var z = p.fix(d, root, s.scalar, "z")
    var zt = z[1]
    var h = p.assume(d, z[0], s.op(_FINITE, [zt]))
    var fz = d.hypothesis(h)
    var equation = s.eq(zt, zero)
    var hz = p.assume(d, h, equation)
    var hn = p.assume(d, h, s.not_(equation))
    var nz = d.hypothesis(hn)
    var zhalf = _congr(d, s, hz, _POW, [_equation(d, zt, zero, d.hypothesis(hz)), _refl(d, hz, half)])
    zhalf = _trans(d, zhalf, _equation(d, s.op(_POW, [zero, half]), zero, zero_half))
    var zbranch = _congr(d, s, hz, _POW, [zhalf, _refl(d, hz, two[0])])
    zbranch = _trans(d, zbranch, _sym(d, _equation(d, zt, zero, d.hypothesis(hz))))
    var logarithm = _g7(d, p, hn, 3, [zt], [fz, nz])
    var el = d.and_left(d.and_right(logarithm))
    var power_power = d.use(hn, d.fact(profile.name("pow_pow_integer")), [zt, half, two[0]])
    power_power = d.imp_elim(power_power, _conjunction(d, hn, [fz, nz, half_facts[1], two[1]]))
    var first_power = d.use(hn, d.fact(profile.name("pow_integer")), [zt, one])
    first_power = d.imp_elim(first_power, _conjunction(d, hn, [fz, nz, integer_one]))
    var nbranch = d.eq_trans(d.eq_trans(power_power, d.eq_sym(first_power)), el)
    var em = d.use(h, d.fact(profile.name("excluded_middle")), [equation])
    var proof = d.or_elim(em, d.imp_intro(hz, zbranch.proof), d.imp_intro(hn, nbranch))
    var sqrt = d.import_symbol(profile.name("sqrt"))
    proof = d.convert(proof, s.eq(s.op(_POW, [sqrt(zt), two[0]]), zt), [sqrt])
    return d.discharge(_move_to(d, proof, h), [h, z[0]])
