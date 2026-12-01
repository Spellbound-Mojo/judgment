"""Budgeted sparse polynomial normalization with checked distributive steps, over a proof-DAG session.

Terms are compared by their workspace nodes, as in `_dag_acu`.
"""
from std.collections import Dict
from judgment_shell import LibError, LibErrorKind
from judgment_shell import Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession
from termbank import Budget
from ._primitive_tags import _ZERO, _PLUS, _TIMES
from ._dag_proofs import _DagProofs
from ._dag_transfer_equalities import _Equation, _congr, _distribution, _equation, _refl, _sym, _trans, _zero_product
from ._dag_classical import _charge


@fieldwise_init
struct _Monomial(ImplicitlyCopyable):
    var coefficient: DagExpr
    var factor: DagExpr
    var coefficient_finite: DagStep
    var factor_finite: DagStep


@fieldwise_init
struct _Polynomial(Copyable):
    var rows: List[_Monomial]
    var term: DagExpr
    var finite: DagStep


def _capacity(size: Int, mut budget: Budget) raises LibError:
    _charge(budget)
    if size > 65_536:
        raise LibError(LibErrorKind.LIMIT, "scalar transfer polynomial capacity exceeded")


def _sum_range(d: _DagSession, p: _DagProofs, c: DagFrame, rows: List[_Monomial], lo: Int, hi: Int,
               mut budget: Budget) raises LibError -> Tuple[DagExpr, DagStep]:
    # Iterative balanced binary reduction keeps total intermediate ACU sum size O(N log N) without recursion.
    var s = p.s.copy()
    var cur = List[Tuple[DagExpr, DagStep]](capacity=hi - lo)
    for i in range(lo, hi):
        _charge(budget)
        var row = rows[i]
        var monomial = s.op(_TIMES, [row.coefficient, row.factor])
        var fm = p.g2(d, c, 4, [row.coefficient, row.factor], [row.coefficient_finite, row.factor_finite])
        cur.append((monomial, fm))
    while len(cur) > 1:
        var nxt = List[Tuple[DagExpr, DagStep]](capacity=(len(cur) + 1) // 2)
        var i = 0
        while i + 1 < len(cur):
            _charge(budget)
            var left = cur[i]
            var right = cur[i + 1]
            var finite = p.g2(d, c, 3, [left[0], right[0]], [left[1], right[1]])
            var term = s.op(_PLUS, [left[0], right[0]])
            nxt.append((term, finite))
            i += 2
        if i < len(cur):
            nxt.append(cur[i])
        cur = nxt^
    return cur[0]


def _congr_plus_range(d: _DagSession, p: _DagProofs, c: DagFrame, eqs: List[_Equation], lo: Int, hi: Int,
                      mut budget: Budget) raises LibError -> _Equation:
    var s = p.s.copy()
    var cur = List[_Equation](capacity=hi - lo)
    for i in range(lo, hi):
        cur.append(eqs[i])
    while len(cur) > 1:
        var nxt = List[_Equation](capacity=(len(cur) + 1) // 2)
        var i = 0
        while i + 1 < len(cur):
            _charge(budget)
            nxt.append(_congr(d, s, c, _PLUS, [cur[i], cur[i + 1]]))
            i += 2
        if i < len(cur):
            nxt.append(cur[i])
        cur = nxt^
    return cur[0]


def _sum(d: _DagSession, p: _DagProofs, c: DagFrame, rows: List[_Monomial],
         mut budget: Budget) raises LibError -> _Polynomial:
    _capacity(len(rows), budget)
    if len(rows) == 0:
        var s = p.s.copy()
        return _Polynomial(rows.copy(), s.op(_ZERO, []), p.g2(d, c, 0, [], []))
    var reduced = _sum_range(d, p, c, rows, 0, len(rows), budget)
    _charge(budget, len(rows))
    return _Polynomial(rows.copy(), reduced[0], reduced[1])


def _normal(d: _DagSession, p: _DagProofs, c: DagFrame, var rows: List[_Monomial],
            mut budget: Budget) raises LibError -> Tuple[_Polynomial, _Equation]:
    var s = p.s.copy()
    var initial = _sum(d, p, c, rows, budget)
    var zero = s.op(_ZERO, [])
    if len(rows) == 0:
        return (initial^, _refl(d, c, zero))
    # Group monomials by canonical factor node ID in first-occurrence order: O(N) expected.
    var group_of = Dict[UInt32, Int]()
    var groups = List[List[_Monomial]]()
    var needs_work = False
    for row in rows:
        _charge(budget)
        var key = row.factor.node()
        var found = group_of.get(key)
        if found:
            groups[found.value()].append(row)
            needs_work = True
        else:
            group_of[key] = len(groups)
            groups.append([row])
            if row.coefficient.node() == zero.node():
                needs_work = True
    if not needs_work:
        return (initial^, _refl(d, c, initial.term))
    var kept = List[_Monomial](capacity=len(groups))
    var group_eqs = List[_Equation](capacity=len(groups))
    for g in groups:
        _charge(budget)
        var a = g[0]
        var a_term = s.op(_TIMES, [a.coefficient, a.factor])
        var group_eq = _refl(d, c, a_term)
        for k in range(1, len(g)):
            _charge(budget)
            var b = g[k]
            var b_term = s.op(_TIMES, [b.coefficient, b.factor])
            var lifted = _congr(d, s, c, _PLUS, [group_eq, _refl(d, c, b_term)])
            var combine = _sym(d, _distribution(d, p, c, a.factor, a.coefficient, b.coefficient, a.factor_finite,
                                                a.coefficient_finite, b.coefficient_finite, budget))
            group_eq = _trans(d, lifted, combine)
            var fsum = p.g2(d, c, 3, [a.coefficient, b.coefficient], [a.coefficient_finite, b.coefficient_finite])
            a = _Monomial(s.op(_PLUS, [a.coefficient, b.coefficient]), a.factor, fsum, a.factor_finite)
        if a.coefficient.node() == zero.node():
            var vanishes = _zero_product(d, p, c, a.factor, a.factor_finite, budget)
            group_eq = _trans(d, group_eq, vanishes)
        else:
            kept.append(a)
        group_eqs.append(group_eq)
    var total_eq = _congr_plus_range(d, p, c, group_eqs, 0, len(group_eqs), budget)
    var result = _sum(d, p, c, kept, budget)
    var proof = _equation(d, initial.term, result.term, total_eq.proof)
    return (result^, proof)


def _poly_add(d: _DagSession, p: _DagProofs, c: DagFrame, a: _Polynomial, b: _Polynomial,
              mut budget: Budget) raises LibError -> Tuple[_Polynomial, _Equation]:
    _capacity(len(a.rows) + len(b.rows), budget)
    var rows = List[_Monomial]()
    for row in a.rows:
        _charge(budget)
        rows.append(row)
    for row in b.rows:
        _charge(budget)
        rows.append(row)
    return _normal(d, p, c, rows^, budget)


def _scale(d: _DagSession, p: _DagProofs, c: DagFrame, a: _Monomial, b: _Polynomial,
           mut budget: Budget) raises LibError -> Tuple[_Polynomial, _Equation]:
    var s = p.s.copy()
    var at = s.op(_TIMES, [a.coefficient, a.factor])
    var fa = p.g2(d, c, 4, [a.coefficient, a.factor], [a.coefficient_finite, a.factor_finite])
    var sum_ = s.op(_ZERO, [])
    var fs = p.g2(d, c, 0, [], [])
    var proof = _zero_product(d, p, c, at, fa, budget)
    var rows = List[_Monomial]()
    for row in b.rows:
        _charge(budget)
        var bt = s.op(_TIMES, [row.coefficient, row.factor])
        var fb = p.g2(d, c, 4, [row.coefficient, row.factor], [row.coefficient_finite, row.factor_finite])
        var distribution = _distribution(d, p, c, at, sum_, bt, fa, fs, fb, budget)
        proof = _trans(d, distribution, _congr(d, s, c, _PLUS, [proof, _refl(d, c, s.op(_TIMES, [at, bt]))]))
        fs = p.g2(d, c, 3, [sum_, bt], [fs, fb])
        sum_ = s.op(_PLUS, [sum_, bt])
        var coefficient = s.op(_TIMES, [a.coefficient, row.coefficient])
        var factor = s.op(_TIMES, [a.factor, row.factor])
        var fc = p.g2(d, c, 4, [a.coefficient, row.coefficient], [a.coefficient_finite, row.coefficient_finite])
        var ff = p.g2(d, c, 4, [a.factor, row.factor], [a.factor_finite, row.factor_finite])
        rows.append(_Monomial(coefficient, factor, fc, ff))
    return (_sum(d, p, c, rows, budget), proof)


def _poly_mul(d: _DagSession, p: _DagProofs, c: DagFrame, a: _Polynomial, b: _Polynomial,
              mut budget: Budget) raises LibError -> Tuple[_Polynomial, _Equation]:
    # Check before multiplying capacities, so host arithmetic cannot overflow.
    _capacity(len(a.rows), budget)
    _capacity(len(b.rows), budget)
    _capacity(len(a.rows) * len(b.rows), budget)
    var s = p.s.copy()
    var sum_ = s.op(_ZERO, [])
    var fs = p.g2(d, c, 0, [], [])
    var proof = _zero_product(d, p, c, b.term, b.finite, budget)
    var rows = List[_Monomial]()
    for row in a.rows:
        _charge(budget)
        var at = s.op(_TIMES, [row.coefficient, row.factor])
        var fa = p.g2(d, c, 4, [row.coefficient, row.factor], [row.coefficient_finite, row.factor_finite])
        var scaled = _scale(d, p, c, row, b, budget)
        var distribution = _distribution(d, p, c, b.term, sum_, at, b.finite, fs, fa, budget)
        proof = _trans(d, distribution, _congr(d, s, c, _PLUS, [proof, scaled[1]]))
        for r in scaled[0].rows:
            _charge(budget)
            rows.append(r)
        fs = p.g2(d, c, 3, [sum_, at], [fs, fa])
        sum_ = s.op(_PLUS, [sum_, at])
    var normalized = _normal(d, p, c, rows^, budget)
    return (normalized[0].copy(), _trans(d, proof, normalized[1]))
