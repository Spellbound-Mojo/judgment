"""Integer powers of finite fractions, with no nonzero guard for positive powers, over a proof-DAG session.

Exponents are literals (`_integer_literal`); excluded middle is the profile's role.
"""
from apn_mojo import Integer
from judgment_shell import LibError
from judgment_shell import Frame as DagFrame, Step as DagStep, Session as _DagSession
from judgment_shell import conjunction as _conjunction
from termbank import Budget
from ._dag_classical import _charge
from ._primitive_tags import _ZERO, _TIMES, _POW, _LT
from ._dag_carrier import _dag_table
from ._dag_literal_facts import _integer_literal
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _congr, _equation, _refl, _sym, _trans, _zero_product
from ._dag_transfer_fraction import _Fraction, _fraction_binary, _fraction_rewrite


def _positive_power(d: _DagSession, mut p: _DagProofs, c: DagFrame, base: _Fraction, n: Int,
                    mut budget: Budget) raises LibError -> _Fraction:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var equation = s.eq(base.term, zero)
    var result = base.copy()
    # Include n=1: power(x,1)=x also holds at x=0, unlike G6a's nonzero recurrence. No extra hypothesis escapes this
    # case split.
    for exponent in range(1, n + 1):
        _charge(budget)
        var e = _integer_literal(d, p, c, Integer(exponent), budget)
        var positive = d.convert(d.truth(c), s.op(_LT, [zero, e[0]]))
        var value = base.copy() if exponent == 1 else _fraction_binary(d, p, c, base, result, True, budget)
        var hz = p.assume(d, c, equation)
        var hn = p.assume(d, c, s.not_(equation))
        var zero_power = _congr(d, s, hz, _POW, [_equation(d, base.term, zero, d.hypothesis(hz)), _refl(d, hz, e[0])])
        var table = d.imp_elim(_dag_table(d, p, hz, "pow_zero_pos", [e[0]]), d.and_intro(e[1], positive))
        zero_power = _trans(d, zero_power, _equation(d, s.op(_POW, [zero, e[0]]), zero, table))
        var zero_value = _equation(d, base.term, zero, d.hypothesis(hz))
        if exponent > 1:
            zero_value = _congr(d, s, hz, _TIMES, [zero_value, _refl(d, hz, result.term)])
            zero_value = _trans(d, zero_value, _zero_product(d, p, hz, result.term, result.finite, budget))
        var zbranch = _trans(d, zero_power, _sym(d, zero_value))
        var nbranch: DagStep
        if exponent == 1:
            nbranch = d.imp_elim(_dag_table(d, p, hn, "pow_finite_one", [base.term]),
                                 d.and_intro(base.finite, d.hypothesis(hn)))
        else:
            var previous = _integer_literal(d, p, hn, Integer(exponent - 1), budget)
            var previous_positive = d.convert(d.truth(hn), s.op(_LT, [zero, previous[0]]))
            nbranch = d.imp_elim(_dag_table(d, p, hn, "pow_finite_succ", [base.term, previous[0]]),
                                 _conjunction(d, hn, [base.finite, d.hypothesis(hn), previous[1], previous_positive]))
        var em = d.use(c, d.fact(p.profile.name("excluded_middle")), [equation])
        var proof = d.or_elim(em, d.imp_intro(hz, zbranch.proof), d.imp_intro(hn, nbranch))
        var term = s.op(_POW, [base.term, e[0]])
        result = _fraction_rewrite(d, p, c, term, _equation(d, term, value.term, proof), value)
    return result^
