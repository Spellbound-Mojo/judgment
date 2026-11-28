"""Integer closure and discreteness over a proof-DAG session.

`_integer_split` and `_integer_intro` unfold and fold `integer x := nat0 x ∨ nat0 (−x)`; weakening is `_move_to`.
"""
from judgment_shell import LibError
from judgment_shell import (
    Expr as DagExpr, Frame as DagFrame, Step as DagStep, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import (
    conjunction as _conjunction, contradiction_convertible as _contradiction_convertible, disjunction_elim as _disjunction_elim, exists_elim as _exists_elim, move_to as _move_to,
)
from ._primitive_tags import _ZERO, _ONE, _PLUS, _TIMES, _NEG, _FINITE, _REAL, _DINF, _INDET, _CINF, _LT, _LE
from ._dag_acu import _Value, _evaluate
from ._dag_carrier import _dag_negative_one_nonzero, _dag_table
from ._dag_field import _neg_add, _neg_neg, _neg_product, _zero_product
from ._dag_naturals import _induct, _integer, _nat, _nat_bounds, _nat_pred, _nat_real, _nat_step, _nat_zero
from ._dag_order import _g3, _g4, _le_add, _lt_le_absurd, _prop_transport
from ._dag_proofs import _DagProofs


def _finite_neg_back(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr,
                     fneg: DagStep) raises LibError -> DagStep:
    """finite x from finite (−x), by G1's classes: −x of a non-finite class is not finite."""
    var s = p.s.copy()
    var one = s.op(_ONE, [])
    var minus_one = s.op(_NEG, [one])
    var fm = p.g2(d, frame, 5, [one], [p.g2(d, frame, 1, [], [])])
    var nm = _dag_negative_one_nonzero(d, p, frame)
    var multiplier = _Value(5, minus_one, minus_one, [fm, nm], d.eq_refl(frame, minus_one))
    var finite = s.op(_FINITE, [x])
    var z = p.fix(d, frame, s.scalar, "direction")
    var zt = z[1]
    var valid = s.conj([s.op(_FINITE, [zt]), s.not_(s.eq(zt, s.op(_ZERO, [])))])
    var body = s.conj([valid, s.eq(x, s.op(_DINF, [zt]))])
    var exists = s.quantify(False, [zt], body)
    var propositions: List[DagExpr] = [finite, s.eq(x, s.op(_INDET, [])), s.eq(x, s.op(_CINF, [])), exists]
    var branches = List[DagStep]()
    for tag in range(4):
        var h = p.assume(d, z[0] if tag == 3 else frame, body if tag == 3 else propositions[tag])
        var evidence = d.hypothesis(h)
        var proof = evidence
        if tag != 0:
            var term = s.op(_DINF, [zt]) if tag == 3 else s.op(_INDET if tag == 1 else _CINF, [])
            var facts = List[DagStep]()
            var equality = evidence
            if tag == 3:
                facts = [d.and_left(d.and_left(evidence)), d.and_right(d.and_left(evidence))]
                equality = d.and_right(evidence)
            var operand = _Value(tag, term, zt if tag == 3 else term, facts^, equality)
            var product = _evaluate(d, p, h, _TIMES, multiplier, operand, [])
            var negation = _dag_table(d, p, h, "neg", [x])
            var rewritten = d.eq_trans(negation, product.equation)
            var impossible = d.eq_subst(s.op(_FINITE, []), rewritten, fneg)
            var nonfinite: DagStep
            if tag == 3:
                var facts_ = _conjunction(d, h, product.facts)
                nonfinite = d.and_left(d.imp_elim(p.clause(d, h, "G1", 2, 5, [product.data]), facts_))
            else:
                var exceptional = p.clause(d, h, "G1", 1, 5, [])
                nonfinite = d.and_left(exceptional) if tag == 1 else d.and_left(d.and_right(exceptional))
            proof = d.false_elim(_contradiction_convertible(d, nonfinite, impossible), finite)
        if tag == 3:
            var ex = p.assume(d, frame, exists)
            proof = _exists_elim(d, d.hypothesis(ex), z[0], h, _move_to(d, proof, h))
            proof = d.imp_intro(ex, proof)
        else:
            proof = d.imp_intro(h, _move_to(d, proof, h))
        branches.append(proof)
    return _disjunction_elim(d, p.clause(d, frame, "G1", 0, 5, [x]), propositions, branches)


def _integer_split(d: _DagSession, p: _DagProofs, x: DagExpr, integer: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var expanded = s.or_(_nat(d, p, x), _nat(d, p, s.op(_NEG, [x])))
    return d.convert(integer, expanded, [d.import_symbol(p.profile.name("integer"))])


def _integer_intro(d: _DagSession, p: _DagProofs, x: DagExpr, natural: DagStep,
                   positive: Bool) raises LibError -> DagStep:
    var s = p.s.copy()
    var disjunction = d.or_left(natural, _nat(d, p, s.op(_NEG, [x]))) if positive else d.or_right(
        _nat(d, p, x), natural)
    return d.convert(disjunction, _integer(d, p, x), [d.import_symbol(p.profile.name("integer"))])


def _integer_real(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr,
                  integer: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var nx = s.op(_NEG, [x])
    var a = p.assume(d, frame, _nat(d, p, x))
    var left = _nat_real(d, p, a, x, d.hypothesis(a))
    var b = p.assume(d, frame, _nat(d, p, nx))
    var real_neg = _nat_real(d, p, b, nx, d.hypothesis(b))
    var finite_neg = _g3(d, p, b, 0, [nx], [real_neg])
    var finite = _finite_neg_back(d, p, b, x, finite_neg)
    var double_neg = _neg_neg(d, p, b, x, finite)
    var real_double = _g3(d, p, b, 5, [nx], [real_neg])
    var right = d.eq_subst(s.op(_REAL, []), double_neg, real_double)
    return d.or_elim(_integer_split(d, p, x, integer), d.imp_intro(a, left), d.imp_intro(b, right))


def _integer_neg(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, integer: DagStep,
                 real: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var nx = s.op(_NEG, [x])
    var finite = _g3(d, p, frame, 0, [x], [real])
    var double_neg = _neg_neg(d, p, frame, x, finite)
    var a = p.assume(d, frame, _nat(d, p, x))
    var nat0 = d.import_symbol(p.profile.name("nat0"))
    var natural_double = d.eq_subst(nat0, d.eq_sym(double_neg), d.hypothesis(a))
    var left = _integer_intro(d, p, nx, natural_double, False)
    var b = p.assume(d, frame, _nat(d, p, nx))
    var right = _integer_intro(d, p, nx, d.hypothesis(b), True)
    return d.or_elim(_integer_split(d, p, x, integer), d.imp_intro(a, left), d.imp_intro(b, right))


def _integer_succ(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, integer: DagStep,
                  real: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var nx = s.op(_NEG, [x])
    var successor = s.op(_PLUS, [x, one])
    var nat0 = d.import_symbol(p.profile.name("nat0"))
    var fx = _g3(d, p, frame, 0, [x], [real])
    var fo = p.g2(d, frame, 1, [], [])
    var a = p.assume(d, frame, _nat(d, p, x))
    var left = _integer_intro(d, p, successor, _nat_step(d, p, a, x, d.hypothesis(a)), True)
    var b = p.assume(d, frame, _nat(d, p, nx))
    var branches = List[DagStep]()
    var iszero = s.eq(nx, zero)
    for positive in [True, False]:
        var h = p.assume(d, b, iszero if positive else s.not_(iszero))
        var proof: DagStep
        if positive:
            var inverse = p.g2(d, h, 12, [x], [fx])
            var replace = p.congr(d, h, _PLUS, [d.eq_refl(h, x), d.hypothesis(h)])
            var xzero = d.eq_trans(d.eq_sym(replace), inverse)
            var natural_zero = _nat_zero(d, p, h)
            var natural_x = d.eq_subst(nat0, d.eq_sym(xzero), natural_zero)
            proof = _integer_intro(d, p, successor, _nat_step(d, p, h, x, natural_x), True)
        else:
            var natural_pred = _nat_pred(d, p, h, nx, d.hypothesis(b, h), d.hypothesis(h))
            var negate_sum = _neg_add(d, p, h, x, one, fx, fo)
            var natural_neg = d.eq_subst(nat0, d.eq_sym(negate_sum), natural_pred)
            proof = _integer_intro(d, p, successor, natural_neg, False)
        branches.append(d.imp_intro(h, _move_to(d, proof, h)))
    var em = d.use(b, d.fact(p.profile.name("excluded_middle")), [iszero])
    var right = d.or_elim(em, branches[0], branches[1])
    return d.or_elim(_integer_split(d, p, x, integer), d.imp_intro(a, left), d.imp_intro(b, right))


def _integer_pred(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, integer: DagStep,
                  real: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var nx = s.op(_NEG, [x])
    var one = s.op(_ONE, [])
    var neg_real = _g3(d, p, frame, 5, [x], [real])
    var neg_integer = _integer_neg(d, p, frame, x, integer, real)
    var successor = s.op(_PLUS, [nx, one])
    var succ_integer = _integer_succ(d, p, frame, nx, neg_integer, neg_real)
    var ro = _g3(d, p, frame, 2, [], [])
    var succ_real = _g3(d, p, frame, 3, [nx, one], [neg_real, ro])
    var result = _integer_neg(d, p, frame, successor, succ_integer, succ_real)
    var fx = _g3(d, p, frame, 0, [x], [real])
    var fnx = _g3(d, p, frame, 0, [nx], [neg_real])
    var fo = p.g2(d, frame, 1, [], [])
    var simplify = _neg_add(d, p, frame, nx, one, fnx, fo)
    simplify = d.eq_trans(simplify, p.congr(d, frame, _PLUS, [_neg_neg(d, p, frame, x, fx),
                                                               d.eq_refl(frame, s.op(_NEG, [one]))]))
    return d.eq_subst(d.import_symbol(p.profile.name("integer")), simplify, result)


def _integer_add(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, y: DagExpr, ix: DagStep,
                 iy: DagStep, rx: DagStep, ry: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var integer_head = d.import_symbol(p.profile.name("integer"))
    var ny = s.op(_NEG, [y])
    var branches = List[DagStep]()
    for positive in [True, False]:
        var argument = y if positive else ny
        var h = p.assume(d, frame, _nat(d, p, argument))
        var n = p.fix(d, h, s.scalar, "n")
        var nt = n[1]
        var signed = nt if positive else s.op(_NEG, [nt])
        var sum_ = s.op(_PLUS, [x, signed])
        var body = s.conj([_nat(d, p, nt), _integer(d, p, sum_)])
        var predicate = dag_lambda(nt, body)
        var initial = ix
        if not positive:
            var fzero = p.g2(d, h, 0, [], [])
            var neg_zero = p.g2(d, h, 12, [zero], [fzero])
            var equality = p.congr(d, h, _PLUS, [d.eq_refl(h, x), neg_zero])
            initial = d.eq_subst(integer_head, d.eq_sym(equality), ix)
        var base = d.and_intro(_nat_zero(d, p, h), initial)
        var ih = p.assume(d, n[0], body)
        var natural_n = d.and_left(d.hypothesis(ih))
        var integer_sum = d.and_right(d.hypothesis(ih))
        var rn = _nat_real(d, p, ih, nt, natural_n)
        var real_signed = rn if positive else _g3(d, p, ih, 5, [nt], [rn])
        var real_sum = _g3(d, p, ih, 3, [x, signed], [rx, real_signed])
        var next: DagStep
        if positive:
            next = _integer_succ(d, p, ih, sum_, integer_sum, real_sum)
        else:
            next = _integer_pred(d, p, ih, sum_, integer_sum, real_sum)
            var finite_n = _g3(d, p, ih, 0, [nt], [rn])
            var fo = p.g2(d, ih, 1, [], [])
            var neg_sum = _neg_add(d, p, ih, nt, one, finite_n, fo)
            var equality = p.congr(d, ih, _PLUS, [d.eq_refl(ih, x), neg_sum])
            next = d.eq_subst(integer_head, d.eq_sym(equality), next)
        var step = d.and_intro(_nat_step(d, p, ih, nt, natural_n), next)
        step = d.forall_intro(n[0], d.imp_intro(ih, step))
        var at = argument if positive else s.op(_NEG, [argument])
        var instance = s.conj([_nat(d, p, argument), _integer(d, p, s.op(_PLUS, [x, at]))])
        var result = d.and_right(_induct(d, p, h, argument, d.hypothesis(h), predicate, base, step, instance))
        if not positive:
            var fy = _g3(d, p, h, 0, [y], [ry])
            var equality = p.congr(d, h, _PLUS, [d.eq_refl(h, x), _neg_neg(d, p, h, y, fy)])
            result = d.eq_subst(integer_head, equality, result)
        branches.append(d.imp_intro(h, result))
    return d.or_elim(_integer_split(d, p, y, iy), branches[0], branches[1])


def _integer_mul(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, y: DagExpr, ix: DagStep,
                 iy: DagStep, rx: DagStep, ry: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var integer_head = d.import_symbol(p.profile.name("integer"))
    var fx = _g3(d, p, frame, 0, [x], [rx])
    var fy = _g3(d, p, frame, 0, [y], [ry])
    var fo = p.g2(d, frame, 1, [], [])
    var ny = s.op(_NEG, [y])
    var branches = List[DagStep]()
    for positive in [True, False]:
        var argument = y if positive else ny
        var h = p.assume(d, frame, _nat(d, p, argument))
        var n = p.fix(d, h, s.scalar, "n")
        var nt = n[1]
        var product = s.op(_TIMES, [x, nt])
        var body = s.conj([_nat(d, p, nt), _integer(d, p, product)])
        var predicate = dag_lambda(nt, body)
        var integer_zero = _integer_intro(d, p, zero, _nat_zero(d, p, h), True)
        var initial = d.eq_subst(integer_head, d.eq_sym(_zero_product(d, p, h, x, fx)), integer_zero)
        var base = d.and_intro(_nat_zero(d, p, h), initial)
        var ih = p.assume(d, n[0], body)
        var natural_n = d.and_left(d.hypothesis(ih))
        var integer_product = d.and_right(d.hypothesis(ih))
        var rn = _nat_real(d, p, ih, nt, natural_n)
        var rp = _g3(d, p, ih, 4, [x, nt], [rx, rn])
        var next = _integer_add(d, p, ih, product, x, integer_product, ix, rp, rx)
        var finite_n = _g3(d, p, ih, 0, [nt], [rn])
        var distribution = p.g2(d, ih, 13, [x, nt, one], [fx, finite_n, fo])
        next = d.eq_subst(integer_head, d.eq_sym(distribution), next)
        var step = d.and_intro(_nat_step(d, p, ih, nt, natural_n), next)
        step = d.forall_intro(n[0], d.imp_intro(ih, step))
        var instance = s.conj([_nat(d, p, argument), _integer(d, p, s.op(_TIMES, [x, argument]))])
        var result = d.and_right(_induct(d, p, h, argument, d.hypothesis(h), predicate, base, step, instance))
        if not positive:
            var rny = _g3(d, p, h, 5, [y], [ry])
            var rproduct = _g3(d, p, h, 4, [x, ny], [rx, rny])
            var product_neg = s.op(_TIMES, [x, ny])
            result = _integer_neg(d, p, h, product_neg, result, rproduct)
            var neg_product = _neg_product(d, p, h, x, y, fx, fy)
            var equality = p.congr(d, h, _NEG, [neg_product])
            var product_xy = s.op(_TIMES, [x, y])
            var fproduct = p.g2(d, h, 4, [x, y], [fx, fy])
            equality = d.eq_trans(equality, _neg_neg(d, p, h, product_xy, fproduct))
            result = d.eq_subst(integer_head, equality, result)
        branches.append(d.imp_intro(h, result))
    return d.or_elim(_integer_split(d, p, y, iy), branches[0], branches[1])


def _integer_positive_bound(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, integer: DagStep,
                            real: DagStep, positive: DagStep) raises LibError -> DagStep:
    """A positive integer is at least one."""
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var one = s.op(_ONE, [])
    var nx = s.op(_NEG, [x])
    var target = s.op(_LE, [one, x])
    var a = p.assume(d, frame, _nat(d, p, x))
    var bounds = _nat_bounds(d, p, a, x, d.hypothesis(a))
    var hz = p.assume(d, a, s.eq(x, zero))
    var equality = p.congr(d, hz, _LT, [d.eq_refl(hz, zero), d.hypothesis(hz)])
    var cycle = _prop_transport(d, p, hz, equality, positive)
    var absurd = _contradiction_convertible(d, p.clause(d, hz, "G5", 3, 6, [zero]), cycle)
    var zero_branch = d.imp_intro(hz, d.false_elim(absurd, target))
    var hg = p.assume(d, a, target)
    var left = d.or_elim(d.and_right(bounds), zero_branch, d.imp_intro(hg, d.hypothesis(hg)))
    var b = p.assume(d, frame, _nat(d, p, nx))
    var nonnegative = d.and_left(_nat_bounds(d, p, b, nx, d.hypothesis(b)))
    var rn = _g3(d, p, b, 5, [x], [real])
    var rz = _g3(d, p, b, 1, [], [])
    var shifted = d.imp_elim(_g4(d, p, b, 3, [zero, x, nx], [rz, real, rn]), positive)
    var fx = _g3(d, p, b, 0, [x], [real])
    var cancellation = p.g2(d, b, 12, [x], [fx])
    shifted = _prop_transport(d, p, b, p.congr(d, b, _LT, [d.eq_refl(b, nx), cancellation]), shifted)
    absurd = _lt_le_absurd(d, p, b, nx, zero, rn, rz, shifted, nonnegative)
    var right = d.false_elim(absurd, target)
    return d.or_elim(_integer_split(d, p, x, integer), d.imp_intro(a, left), d.imp_intro(b, right))


def _integer_discrete(d: _DagSession, mut p: _DagProofs, frame: DagFrame, m: DagExpr, n: DagExpr, im: DagStep,
                      inn: DagStep, rm: DagStep, rn: DagStep, lt: DagStep) raises LibError -> DagStep:
    var s = p.s.copy()
    var one = s.op(_ONE, [])
    var nm = s.op(_NEG, [m])
    var difference = s.op(_PLUS, [n, nm])
    var rnm = _g3(d, p, frame, 5, [m], [rm])
    var inm = _integer_neg(d, p, frame, m, im, rm)
    var idiff = _integer_add(d, p, frame, n, nm, inn, inm, rn, rnm)
    var rdiff = _g3(d, p, frame, 3, [n, nm], [rn, rnm])
    var shifted = d.imp_elim(_g4(d, p, frame, 3, [m, n, nm], [rm, rn, rnm]), lt)
    var fm = _g3(d, p, frame, 0, [m], [rm])
    var cancels = p.g2(d, frame, 12, [m], [fm])
    shifted = _prop_transport(d, p, frame, p.congr(d, frame, _LT, [cancels, d.eq_refl(frame, difference)]), shifted)
    var bound = _integer_positive_bound(d, p, frame, difference, idiff, rdiff, shifted)
    var ro = _g3(d, p, frame, 2, [], [])
    var translated = _le_add(d, p, frame, one, difference, m, ro, rdiff, rm, bound)
    var simplify = p.congr(d, frame, _PLUS, [d.eq_refl(frame, n), cancels])
    return _prop_transport(d, p, frame, p.congr(d, frame, _LE, [d.eq_refl(frame, s.op(_PLUS, [m, one])), simplify]),
                           translated)


def _positive_integer_nat(d: _DagSession, mut p: _DagProofs, frame: DagFrame, x: DagExpr, integer: DagStep,
                          real: DagStep, positive: DagStep) raises LibError -> DagStep:
    """A positive integer is a natural: its negation's branch is absurd."""
    var s = p.s.copy()
    var zero = s.op(_ZERO, [])
    var nx = s.op(_NEG, [x])
    var a = p.assume(d, frame, _nat(d, p, x))
    var b = p.assume(d, frame, _nat(d, p, nx))
    var nonnegative = d.and_left(_nat_bounds(d, p, b, nx, d.hypothesis(b)))
    var rn = _g3(d, p, b, 5, [x], [real])
    var rz = _g3(d, p, b, 1, [], [])
    var shifted = d.imp_elim(_g4(d, p, b, 3, [zero, x, nx], [rz, real, rn]), positive)
    var fx = _g3(d, p, b, 0, [x], [real])
    var cancellation = p.g2(d, b, 12, [x], [fx])
    shifted = _prop_transport(d, p, b, p.congr(d, b, _LT, [d.eq_refl(b, nx), cancellation]), shifted)
    var absurd = _lt_le_absurd(d, p, b, nx, zero, rn, rz, shifted, nonnegative)
    var right = d.false_elim(absurd, _nat(d, p, x))
    return d.or_elim(_integer_split(d, p, x, integer), d.imp_intro(a, d.hypothesis(a)), d.imp_intro(b, right))
