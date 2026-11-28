"""Checked conversion elimination for ACU operators and exact rational literal kinds.

Reconstructs checked target equality proofs from plain target ACU laws (6 laws) and exact rational literal laws
(24 laws, Definitions C-5 / C1.4) without registering `DECL_ACU_OPERATOR` or `DECL_LITERAL_KIND` in the target
session. Every step is established through `Session`'s checked kernel rules; nothing here is trusted.
"""
from std.collections import Dict
from std.hash import Hasher
from apn_mojo import Integer, Rational
from termbank import Budget
from termbank.dag import NONE

from .errors import LibError, LibErrorKind, _charge
from .ws_session import Session
from ._ws_rows import TypeExpr
from ._ws_transactions import _address
from ._ws_handles import Expr, Fact, Frame, Step, compare, implies, dag_lambda
from .ws_session import Session
from ._dag_acu_proofs import AcuLaws, acu_normalize
from ._dag_derived import (_fresh_var, 
    _cases, _contradiction, equal_of_iff, fresh_name, iff_intro, iff_left, iff_right, move_to, not_intro, step_part,
)
from ._dag_views import TermView, _open_binder_with, open_binder_at, view_at


comptime _OP_ZERO = 0
comptime _OP_ONE = 1
comptime _OP_ADD = 2
comptime _OP_MUL = 3
comptime _OP_NEG = 4
comptime _OP_INV = 5
comptime _OP_POW = 6
comptime _OP_EXPONENT = 7
comptime _OP_LT = 8
comptime _OP_LE = 9

# LiteralLaw indices matching `literal_kinds.mojo` codes 0..23:
comptime _L_R1 = 0   # D(0)
comptime _L_R2 = 1   # D(1)
comptime _L_R3 = 2   # ∀x y. D(x) → D(y) → D(x+y)
comptime _L_R4 = 3   # ∀x y. D(x) → D(y) → D(x*y)
comptime _L_R5 = 4   # ∀x. D(x) → D(-x)
comptime _L_R6 = 5   # ∀x. D(x) → x + (-x) = 0
comptime _L_R7 = 6   # ∀x y z. D(x) → D(y) → D(z) → x*(y+z) = x*y + x*z
comptime _L_O1 = 7   # ∀x. D(x) → ¬(x < x)
comptime _L_O2 = 8   # ∀x y z. D(x) → D(y) → D(z) → x<y → y<z → x<z
comptime _L_O3 = 9   # ∀x y. D(x) → D(y) → x<y ∨ x=y ∨ y<x
comptime _L_O4 = 10  # ∀x y z. D(x) → D(y) → D(z) → x<y → x+z < y+z
comptime _L_O5 = 11  # ∀x y. D(x) → D(y) → 0<x → 0<y → 0 < x*y
comptime _L_O6 = 12  # 0 < 1
comptime _L_O7 = 13  # ∀x y. D(x) → D(y) → (x≤y ↔ x<y ∨ x=y)
comptime _L_F1 = 14  # ∀x. D(x) → ¬(x=0) → D(inv(x))
comptime _L_F2 = 15  # ∀x. D(x) → ¬(x=0) → x * inv(x) = 1
comptime _L_E1 = 16  # E(0)
comptime _L_E2 = 17  # ∀x. E(x) → E(x+1)
comptime _L_E3 = 18  # ∀x. E(x) → E(-x)
comptime _L_P1 = 20  # ∀x. D(x) → ¬(x=0) → x^0 = 1
comptime _L_P2 = 21  # ∀x y. D(x) → E(y) → ¬(x=0) → 0≤y → x^(y+1) = x * x^y
comptime _L_P3 = 22  # ∀x. E(x) → 0<x → 0^x = 0
comptime _L_P4 = 23  # ∀x y. D(x) → E(y) → ¬(x=0) → 0<y → x^(-y) = inv(x^y)


@fieldwise_init
struct EliminationAcu(Copyable, Movable):
    """Target checked ACU laws replacing a source `DECL_ACU_OPERATOR` without target registration."""

    var source_decl: UInt32
    """Source `DECL_ACU_OPERATOR` declaration id."""
    var laws: AcuLaws
    """Target operator, optional unit, and checked associativity/commutativity/unit facts."""


@fieldwise_init
struct EliminationRational(Copyable, Movable):
    """Target checked operations and laws replacing a source `EXACT_RATIONAL` `DECL_LITERAL_KIND`."""

    var source_decl: UInt32
    """Source `DECL_LITERAL_KIND` declaration id."""
    var carrier: TypeExpr
    """Target carrier type."""
    var domain: Optional[Expr]
    """Optional target domain predicate (e.g., `real`)."""
    var ops: List[Expr]
    """Ten target operations ordered by `LiteralOp` code (`zero, one, add, mul, neg, inv, pow, exponent, lt, le`)."""
    var laws: List[Fact]
    """Twenty-four target checked facts ordered by `LiteralLaw` code `0..23` (`R1..R7, O1..O7, F1..F2, E1..E4, P1..P4`)."""
    var add_acu: AcuLaws
    """Checked ACU laws for `ops[_OP_ADD]` with unit `ops[_OP_ZERO]`."""
    var mul_acu: AcuLaws
    """Checked ACU laws for `ops[_OP_MUL]` with unit `ops[_OP_ONE]`."""


def _iadd(a: Integer, b: Integer) raises LibError -> Integer:
    try:
        return a + b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("integer add: ", e))


def _isub(a: Integer, b: Integer) raises LibError -> Integer:
    try:
        return a - b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("integer sub: ", e))


def _imul(a: Integer, b: Integer) raises LibError -> Integer:
    try:
        return a * b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("integer mul: ", e))


def _idiv(a: Integer, b: Integer) raises LibError -> Integer:
    try:
        return a // b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("integer div: ", e))


def _imod(a: Integer, b: Integer) raises LibError -> Integer:
    try:
        return a % b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("integer mod: ", e))


def _radd(a: Rational, b: Rational) raises LibError -> Rational:
    try:
        return a + b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("rational add: ", e))


def _rsub(a: Rational, b: Rational) raises LibError -> Rational:
    try:
        return a - b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("rational sub: ", e))


def _rmul(a: Rational, b: Rational) raises LibError -> Rational:
    try:
        return a * b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("rational mul: ", e))


def _rlt(a: Rational, b: Rational) raises LibError -> Bool:
    try:
        return a < b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("rational lt: ", e))


def _rle(a: Rational, b: Rational) raises LibError -> Bool:
    try:
        return a <= b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("rational le: ", e))


def _rgt(a: Rational, b: Rational) raises LibError -> Bool:
    try:
        return a > b
    except e:
        raise LibError(LibErrorKind.SHAPE, String("rational gt: ", e))


def _gcd(var a: Integer, var b: Integer) raises LibError -> Integer:
    if a < Integer(0):
        a = -a
    if b < Integer(0):
        b = -b
    while b != Integer(0):
        var r = _imod(a, b)
        a = b.copy()
        b = r^
    return a^


def _nat_term(rat: EliminationRational, n: Integer, mut budget: Budget) raises LibError -> Expr:
    # Binary encoding: 0 -> zero, 1 -> one, 2 -> one + one, 2k -> two * nat(k), 2k+1 -> two * nat(k) + one.
    _charge(budget)
    var zero = rat.ops[_OP_ZERO]
    var one = rat.ops[_OP_ONE]
    if n == Integer(0):
        return zero
    if n == Integer(1):
        return one
    var plus = rat.ops[_OP_ADD]
    var two = plus(one, one)
    if n == Integer(2):
        return two
    var bits = List[Bool]()
    var cur = n.copy()
    while cur > Integer(2):
        _charge(budget)
        bits.append(_imod(cur, Integer(2)) != Integer(0))
        cur = _idiv(cur, Integer(2))
    var acc = two if cur == Integer(2) else one
    var times = rat.ops[_OP_MUL]
    for i in range(len(bits) - 1, -1, -1):
        _charge(budget)
        acc = times(two, acc)
        if bits[i]:
            acc = plus(acc, one)
    return acc


def _int_term(rat: EliminationRational, n: Integer, mut budget: Budget) raises LibError -> Expr:
    if n >= Integer(0):
        return _nat_term(rat, n, budget)
    return rat.ops[_OP_NEG](_nat_term(rat, -n, budget))


def encode_rational(rat: EliminationRational, q: Rational, mut budget: Budget) raises LibError -> Expr:
    """Encode an exact rational `q` into its canonical target expression over `rat.ops`.

    Args:
        rat: Target rational operation table.
        q: Exact rational value.
        budget: Work allowance.

    Returns:
        Canonical target expression `T(q)`.

    Raises:
        LibError: On invalid handles or exhaustion.
    """
    _charge(budget)
    var num = q.numerator()
    var den = q.denominator()
    if den == Integer(1):
        return _int_term(rat, num, budget)
    return rat.ops[_OP_MUL](_int_term(rat, num, budget), rat.ops[_OP_INV](_nat_term(rat, den, budget)))


def _eq_subst_prop(d: Session, frame: Frame, eq_step: Step, prop_step: Step) raises LibError -> Step:
    # From `frame ⊢ P = Q` and `frame ⊢ P`, derive `frame ⊢ Q` via `eq_subst(λx. x, eq_step, prop_step)`.
    _ = frame
    var v = _fresh_var(d, "_ce_p", d.prop_type())
    var motive = dag_lambda(v, v)
    var target = step_part(eq_step, 1)
    return d.convert(d.eq_subst(motive, eq_step, prop_step), target)


def _rewrite_in(d: Session, frame: Frame, f: Expr, eq_arg: Step) raises LibError -> Step:
    return d.congruence(d.eq_refl(frame, f), [eq_arg])


def _rewrite_bin(d: Session, frame: Frame, f: Expr, eq_l: Step, eq_r: Step) raises LibError -> Step:
    return d.congruence(d.eq_refl(frame, f), [eq_l, eq_r])


def _use_domain(d: Session, frame: Frame, law: Fact, terms: List[Expr],
                doms: List[Step], extra: List[Step] = List[Step]()) raises LibError -> Step:
    var step = d.use(frame, law, terms)
    for dom in doms:
        step = d.imp_elim(step, dom)
    for ex in extra:
        step = d.imp_elim(step, ex)
    return step


def _dom_zero(d: Session, frame: Frame, rat: EliminationRational) raises LibError -> Optional[Step]:
    if not rat.domain:
        return None
    return d.use(frame, rat.laws[_L_R1])


def _dom_one(d: Session, frame: Frame, rat: EliminationRational) raises LibError -> Optional[Step]:
    if not rat.domain:
        return None
    return d.use(frame, rat.laws[_L_R2])


def _dom_add(d: Session, frame: Frame, rat: EliminationRational,
             a: Expr, da: Optional[Step], b: Expr, db: Optional[Step]) raises LibError -> Optional[Step]:
    return _dom_binary(d, frame, rat, _L_R3, _OP_ADD, rat.add_acu, a, da, b, db)


def _dom_mul(d: Session, frame: Frame, rat: EliminationRational,
             a: Expr, da: Optional[Step], b: Expr, db: Optional[Step]) raises LibError -> Optional[Step]:
    return _dom_binary(d, frame, rat, _L_R4, _OP_MUL, rat.mul_acu, a, da, b, db)


def _dom_binary(d: Session, frame: Frame, rat: EliminationRational, law: Int, op: Int, acu: AcuLaws,
                a: Expr, da: Optional[Step], b: Expr, db: Optional[Step]) raises LibError -> Optional[Step]:
    # The domain law of a commutative operation at `a, b`, its conclusion turned to `op(a, b)` when the law states
    # `op(b, a)`.
    if not rat.domain:
        return None
    var raw = _use_domain(d, frame, rat.laws[law], [a, b], [da.value(), db.value()])
    var dom = rat.domain.value()
    var want = dom(rat.ops[op](a, b))
    if raw.statement().node() == want.node():
        return raw
    return _eq_subst_prop(d, frame, _rewrite_in(d, frame, dom, d.use(frame, acu.commutativity, [b, a])), raw)


def _dom_neg(d: Session, frame: Frame, rat: EliminationRational,
             a: Expr, da: Optional[Step]) raises LibError -> Optional[Step]:
    if not rat.domain:
        return None
    return _use_domain(d, frame, rat.laws[_L_R5], [a], [da.value()])


def _dom_inv(d: Session, frame: Frame, rat: EliminationRational,
             a: Expr, da: Optional[Step], nz: Step) raises LibError -> Optional[Step]:
    if not rat.domain:
        return None
    return _use_domain(d, frame, rat.laws[_L_F1], [a], [da.value()], [nz])


def _dom_list(d0: Optional[Step]) -> List[Step]:
    var out = List[Step]()
    if d0:
        out.append(d0.value())
    return out^


def _dom_list2(d0: Optional[Step], d1: Optional[Step]) -> List[Step]:
    var out = List[Step]()
    if d0:
        out.append(d0.value())
    if d1:
        out.append(d1.value())
    return out^


def _dom_list3(d0: Optional[Step], d1: Optional[Step], d2: Optional[Step]) -> List[Step]:
    var out = List[Step]()
    if d0:
        out.append(d0.value())
    if d1:
        out.append(d1.value())
    if d2:
        out.append(d2.value())
    return out^


def _acu_eq(d: Session, frame: Frame, acu: AcuLaws, a: Expr, b: Expr,
            mut budget: Budget) raises LibError -> Step:
    if a.node() == b.node():
        return d.eq_refl(frame, a)
    var na = acu_normalize(d, frame, acu, a, budget)
    var nb = acu_normalize(d, frame, acu, b, budget)
    return d.eq_trans(na, d.eq_sym(nb))


def _r6(d: Session, frame: Frame, rat: EliminationRational, a: Expr, da: Optional[Step]) raises LibError -> Step:
    # a + (-a) = 0
    var raw = _use_domain(d, frame, rat.laws[_L_R6], [a], _dom_list(da))
    var na = rat.ops[_OP_NEG](a)
    var want = rat.ops[_OP_ADD](a, na) == rat.ops[_OP_ZERO]
    if raw.statement().node() == want.node():
        return raw
    return d.eq_trans(d.use(frame, rat.add_acu.commutativity, [a, na]), raw)


def _r7(d: Session, frame: Frame, rat: EliminationRational,
        a: Expr, da: Optional[Step], b: Expr, db: Optional[Step],
        c: Expr, dc: Optional[Step]) raises LibError -> Step:
    # a * (b + c) = a*b + a*c
    var raw = _use_domain(d, frame, rat.laws[_L_R7], [a, b, c], _dom_list3(da, db, dc))
    var plus = rat.ops[_OP_ADD]
    var times = rat.ops[_OP_MUL]
    var want_l = times(a, plus(b, c))
    var want_r = plus(times(a, b), times(a, c))
    if raw.statement().node() == (want_l == want_r).node():
        return raw
    var raw_l = step_part(raw, 0)
    var raw_r = step_part(raw, 1)
    var lhs_eq: Step
    if raw_l.node() == want_l.node():
        lhs_eq = d.eq_refl(frame, want_l)
    elif raw_l.node() == times(a, plus(c, b)).node():
        lhs_eq = _rewrite_bin(d, frame, times, d.eq_refl(frame, a), d.use(frame, rat.add_acu.commutativity, [b, c]))
    elif raw_l.node() == times(plus(b, c), a).node():
        lhs_eq = d.use(frame, rat.mul_acu.commutativity, [a, plus(b, c)])
    else:
        lhs_eq = d.eq_trans(
            d.use(frame, rat.mul_acu.commutativity, [a, plus(b, c)]),
            _rewrite_bin(d, frame, times, d.use(frame, rat.add_acu.commutativity, [b, c]), d.eq_refl(frame, a)),
        )
    var ab = times(a, b)
    var ba = times(b, a)
    var ac = times(a, c)
    var ca = times(c, a)
    var rhs_eq: Step
    if raw_r.node() == want_r.node():
        rhs_eq = d.eq_refl(frame, want_r)
    elif raw_r.node() == plus(ab, ca).node():
        rhs_eq = _rewrite_bin(d, frame, plus, d.eq_refl(frame, ab), d.use(frame, rat.mul_acu.commutativity, [c, a]))
    elif raw_r.node() == plus(ba, ac).node():
        rhs_eq = _rewrite_bin(d, frame, plus, d.use(frame, rat.mul_acu.commutativity, [b, a]), d.eq_refl(frame, ac))
    elif raw_r.node() == plus(ba, ca).node():
        rhs_eq = _rewrite_bin(d, frame, plus, d.use(frame, rat.mul_acu.commutativity, [b, a]),
                              d.use(frame, rat.mul_acu.commutativity, [c, a]))
    elif raw_r.node() == plus(ac, ab).node():
        rhs_eq = d.use(frame, rat.add_acu.commutativity, [ac, ab])
    elif raw_r.node() == plus(ac, ba).node():
        rhs_eq = d.eq_trans(_rewrite_bin(d, frame, plus, d.eq_refl(frame, ac), d.use(frame, rat.mul_acu.commutativity, [b, a])),
                            d.use(frame, rat.add_acu.commutativity, [ac, ab]))
    elif raw_r.node() == plus(ca, ab).node():
        rhs_eq = d.eq_trans(_rewrite_bin(d, frame, plus, d.use(frame, rat.mul_acu.commutativity, [c, a]), d.eq_refl(frame, ab)),
                            d.use(frame, rat.add_acu.commutativity, [ac, ab]))
    else:
        rhs_eq = d.eq_trans(
            _rewrite_bin(d, frame, plus, d.use(frame, rat.mul_acu.commutativity, [c, a]),
                         d.use(frame, rat.mul_acu.commutativity, [b, a])),
            d.use(frame, rat.add_acu.commutativity, [ac, ab]),
        )
    return d.eq_trans(d.eq_trans(lhs_eq, raw), rhs_eq)


def _o4(d: Session, frame: Frame, rat: EliminationRational,
        a: Expr, da: Optional[Step], b: Expr, db: Optional[Step],
        c: Expr, dc: Optional[Step], lt_ab: Step) raises LibError -> Step:
    # a < b -> a + c < b + c
    var raw = _use_domain(d, frame, rat.laws[_L_O4], [a, b, c], _dom_list3(da, db, dc), [lt_ab])
    var plus = rat.ops[_OP_ADD]
    var lt = rat.ops[_OP_LT]
    var ac = plus(a, c)
    var bc = plus(b, c)
    var want = lt(ac, bc)
    if raw.statement().node() == want.node():
        return raw
    var ca = plus(c, a)
    var cb = plus(c, b)
    var l_eq: Step
    var r_eq: Step
    if raw.statement().node() == lt(ca, bc).node():
        l_eq = d.use(frame, rat.add_acu.commutativity, [c, a])
        r_eq = d.eq_refl(frame, bc)
    elif raw.statement().node() == lt(ac, cb).node():
        l_eq = d.eq_refl(frame, ac)
        r_eq = d.use(frame, rat.add_acu.commutativity, [c, b])
    else:
        l_eq = d.use(frame, rat.add_acu.commutativity, [c, a])
        r_eq = d.use(frame, rat.add_acu.commutativity, [c, b])
    return _eq_subst_prop(d, frame, _rewrite_bin(d, frame, lt, l_eq, r_eq), raw)


def _o5(d: Session, frame: Frame, rat: EliminationRational,
        a: Expr, da: Optional[Step], b: Expr, db: Optional[Step],
        pos_a: Step, pos_b: Step) raises LibError -> Step:
    # 0 < a -> 0 < b -> 0 < a * b
    var raw = _use_domain(d, frame, rat.laws[_L_O5], [a, b], _dom_list2(da, db), [pos_a, pos_b])
    var zero = rat.ops[_OP_ZERO]
    var lt = rat.ops[_OP_LT]
    var want = lt(zero, rat.ops[_OP_MUL](a, b))
    if raw.statement().node() == want.node():
        return raw
    var eq = _rewrite_bin(d, frame, lt, d.eq_refl(frame, zero), d.use(frame, rat.mul_acu.commutativity, [b, a]))
    return _eq_subst_prop(d, frame, eq, raw)


def _f2(d: Session, frame: Frame, rat: EliminationRational,
        a: Expr, da: Optional[Step], nz: Step) raises LibError -> Step:
    # a != 0 -> a * inv(a) = 1
    var raw = _use_domain(d, frame, rat.laws[_L_F2], [a], _dom_list(da), [nz])
    var ia = rat.ops[_OP_INV](a)
    var want = rat.ops[_OP_MUL](a, ia) == rat.ops[_OP_ONE]
    if raw.statement().node() == want.node():
        return raw
    return d.eq_trans(d.use(frame, rat.mul_acu.commutativity, [a, ia]), raw)


def _e2(d: Session, frame: Frame, rat: EliminationRational,
        a: Expr, ea: Step) raises LibError -> Step:
    # E(a) -> E(a + 1)
    var raw = d.imp_elim(d.use(frame, rat.laws[_L_E2], [a]), ea)
    var one = rat.ops[_OP_ONE]
    var exp = rat.ops[_OP_EXPONENT]
    var want = exp(rat.ops[_OP_ADD](a, one))
    if raw.statement().node() == want.node():
        return raw
    return _eq_subst_prop(d, frame, _rewrite_in(d, frame, exp, d.use(frame, rat.add_acu.commutativity, [one, a])), raw)


def _p2(d: Session, frame: Frame, rat: EliminationRational,
        a: Expr, da: Optional[Step], b: Expr, eb: Step,
        nz: Step, le_0_b: Step) raises LibError -> Step:
    # pow(a, b + 1) = a * pow(a, b)
    var raw = _use_domain(d, frame, rat.laws[_L_P2], [a, b], _dom_list(da), [eb, nz, le_0_b])
    var one = rat.ops[_OP_ONE]
    var plus = rat.ops[_OP_ADD]
    var times = rat.ops[_OP_MUL]
    var pow_op = rat.ops[_OP_POW]
    var pab = pow_op(a, b)
    var want_l = pow_op(a, plus(b, one))
    var want_r = times(a, pab)
    if raw.statement().node() == (want_l == want_r).node():
        return raw
    var raw_l = step_part(raw, 0)
    var raw_r = step_part(raw, 1)
    var lhs_eq: Step
    if raw_l.node() == want_l.node():
        lhs_eq = d.eq_refl(frame, want_l)
    else:
        lhs_eq = _rewrite_bin(d, frame, pow_op, d.eq_refl(frame, a), d.use(frame, rat.add_acu.commutativity, [b, one]))
    var rhs_eq: Step
    if raw_r.node() == want_r.node():
        rhs_eq = d.eq_refl(frame, want_r)
    else:
        rhs_eq = d.use(frame, rat.mul_acu.commutativity, [pab, a])
    return d.eq_trans(d.eq_trans(lhs_eq, raw), rhs_eq)


def _right_distrib(d: Session, frame: Frame, rat: EliminationRational,
                   a: Expr, da: Optional[Step], b: Expr, db: Optional[Step],
                   c: Expr, dc: Optional[Step], mut budget: Budget) raises LibError -> Step:
    # (a + b) * c = a*c + b*c
    var plus = rat.ops[_OP_ADD]
    var s1 = d.use(frame, rat.mul_acu.commutativity, [plus(a, b), c])
    var s2 = _r7(d, frame, rat, c, dc, a, da, b, db)
    var c1 = d.use(frame, rat.mul_acu.commutativity, [c, a])
    var c2 = d.use(frame, rat.mul_acu.commutativity, [c, b])
    var s3 = _rewrite_bin(d, frame, plus, c1, c2)
    return d.eq_trans(d.eq_trans(s1, s2), s3)


def _mul_zero_right(d: Session, frame: Frame, rat: EliminationRational,
                    a: Expr, da: Optional[Step], mut budget: Budget) raises LibError -> Step:
    # a * 0 = 0
    var zero = rat.ops[_OP_ZERO]
    var plus = rat.ops[_OP_ADD]
    var times = rat.ops[_OP_MUL]
    var neg = rat.ops[_OP_NEG]
    var dz = _dom_zero(d, frame, rat)
    var az = times(a, zero)
    var daz = _dom_mul(d, frame, rat, a, da, zero, dz)
    var dnaz = _dom_neg(d, frame, rat, az, daz)
    var z_eq_zz = d.eq_sym(d.use(frame, rat.add_acu.unit_law.value(), [zero]))
    var az_eq_azz = d.eq_trans(_rewrite_bin(d, frame, times, d.eq_refl(frame, a), z_eq_zz),
                               _r7(d, frame, rat, a, da, zero, dz, zero, dz))
    # 0 = az + (-az) = (az + az) + (-az) = az + (az + (-az)) = az + 0 = az
    var step1 = d.eq_sym(_r6(d, frame, rat, az, daz))
    var step2 = _rewrite_bin(d, frame, plus, az_eq_azz, d.eq_refl(frame, neg(az)))
    var step3 = d.use(frame, rat.add_acu.associativity, [az, az, neg(az)])
    var step4 = _rewrite_bin(d, frame, plus, d.eq_refl(frame, az), _r6(d, frame, rat, az, daz))
    var step5 = _acu_eq(d, frame, rat.add_acu, plus(az, zero), az, budget)
    _ = dnaz
    return d.eq_sym(d.eq_trans(d.eq_trans(d.eq_trans(d.eq_trans(step1, step2), step3), step4), step5))


def _mul_zero_left(d: Session, frame: Frame, rat: EliminationRational,
                   a: Expr, da: Optional[Step], mut budget: Budget) raises LibError -> Step:
    return d.eq_trans(d.use(frame, rat.mul_acu.commutativity, [rat.ops[_OP_ZERO], a]),
                      _mul_zero_right(d, frame, rat, a, da, budget))


def _neg_unique(d: Session, frame: Frame, rat: EliminationRational,
                a: Expr, da: Optional[Step], b: Expr, sum_zero: Step,
                mut budget: Budget) raises LibError -> Step:
    # Given a + b = 0, derive b = -a.
    var zero = rat.ops[_OP_ZERO]
    var plus = rat.ops[_OP_ADD]
    var na = rat.ops[_OP_NEG](a)
    var s1 = _acu_eq(d, frame, rat.add_acu, b, plus(zero, b), budget)
    var na_a = d.eq_trans(d.use(frame, rat.add_acu.commutativity, [na, a]), _r6(d, frame, rat, a, da))
    var s2 = _rewrite_bin(d, frame, plus, d.eq_sym(na_a), d.eq_refl(frame, b))
    var s3 = d.use(frame, rat.add_acu.associativity, [na, a, b])
    var s4 = _rewrite_bin(d, frame, plus, d.eq_refl(frame, na), sum_zero)
    var s5 = _acu_eq(d, frame, rat.add_acu, plus(na, zero), na, budget)
    return d.eq_trans(d.eq_trans(d.eq_trans(d.eq_trans(s1, s2), s3), s4), s5)


def _neg_zero(d: Session, frame: Frame, rat: EliminationRational,
              mut budget: Budget) raises LibError -> Step:
    # -0 = 0
    var zero = rat.ops[_OP_ZERO]
    var dz = _dom_zero(d, frame, rat)
    var zz = d.use(frame, rat.add_acu.unit_law.value(), [zero])
    return d.eq_sym(_neg_unique(d, frame, rat, zero, dz, zero, zz, budget))


def _neg_neg(d: Session, frame: Frame, rat: EliminationRational,
             a: Expr, da: Optional[Step], mut budget: Budget) raises LibError -> Step:
    # --a = a
    var na = rat.ops[_OP_NEG](a)
    var dna = _dom_neg(d, frame, rat, a, da)
    var sum = d.eq_trans(d.use(frame, rat.add_acu.commutativity, [na, a]), _r6(d, frame, rat, a, da))
    return d.eq_sym(_neg_unique(d, frame, rat, na, dna, a, sum, budget))


def _neg_add(d: Session, frame: Frame, rat: EliminationRational,
             a: Expr, da: Optional[Step], b: Expr, db: Optional[Step],
             mut budget: Budget) raises LibError -> Step:
    # -(a + b) = (-a) + (-b)
    var zero = rat.ops[_OP_ZERO]
    var plus = rat.ops[_OP_ADD]
    var neg = rat.ops[_OP_NEG]
    var dab = _dom_add(d, frame, rat, a, da, b, db)
    var na = neg(a)
    var nb = neg(b)
    var rearrange = _acu_eq(d, frame, rat.add_acu, plus(plus(a, b), plus(na, nb)),
                            plus(plus(a, na), plus(b, nb)), budget)
    var cancel = _rewrite_bin(d, frame, plus, _r6(d, frame, rat, a, da), _r6(d, frame, rat, b, db))
    var z0 = d.use(frame, rat.add_acu.unit_law.value(), [zero])
    var sum_zero = d.eq_trans(d.eq_trans(rearrange, cancel), z0)
    return d.eq_sym(_neg_unique(d, frame, rat, plus(a, b), dab, plus(na, nb), sum_zero, budget))


def _neg_mul_left(d: Session, frame: Frame, rat: EliminationRational,
                  a: Expr, da: Optional[Step], b: Expr, db: Optional[Step],
                  mut budget: Budget) raises LibError -> Step:
    # (-a) * b = -(a * b)
    var times = rat.ops[_OP_MUL]
    var na = rat.ops[_OP_NEG](a)
    var dna = _dom_neg(d, frame, rat, a, da)
    var dab = _dom_mul(d, frame, rat, a, da, b, db)
    var factor = d.eq_sym(_right_distrib(d, frame, rat, a, da, na, dna, b, db, budget))
    var cancel = _rewrite_bin(d, frame, times, _r6(d, frame, rat, a, da), d.eq_refl(frame, b))
    var z0 = _mul_zero_left(d, frame, rat, b, db, budget)
    var sum_zero = d.eq_trans(d.eq_trans(factor, cancel), z0)
    return _neg_unique(d, frame, rat, times(a, b), dab, times(na, b), sum_zero, budget)


def _neg_mul_right(d: Session, frame: Frame, rat: EliminationRational,
                   a: Expr, da: Optional[Step], b: Expr, db: Optional[Step],
                   mut budget: Budget) raises LibError -> Step:
    # a * (-b) = -(a * b)
    var nb = rat.ops[_OP_NEG](b)
    var s1 = d.use(frame, rat.mul_acu.commutativity, [a, nb])
    var s2 = _neg_mul_left(d, frame, rat, b, db, a, da, budget)
    var s3 = _rewrite_in(d, frame, rat.ops[_OP_NEG], d.use(frame, rat.mul_acu.commutativity, [b, a]))
    return d.eq_trans(d.eq_trans(s1, s2), s3)


def _neg_mul_neg(d: Session, frame: Frame, rat: EliminationRational,
                 a: Expr, da: Optional[Step], b: Expr, db: Optional[Step],
                 mut budget: Budget) raises LibError -> Step:
    # (-a) * (-b) = a * b
    var na = rat.ops[_OP_NEG](a)
    var nb = rat.ops[_OP_NEG](b)
    var dna = _dom_neg(d, frame, rat, a, da)
    var dab = _dom_mul(d, frame, rat, a, da, b, db)
    var s1 = _neg_mul_right(d, frame, rat, na, dna, b, db, budget)
    var s2 = _rewrite_in(d, frame, rat.ops[_OP_NEG], _neg_mul_left(d, frame, rat, a, da, b, db, budget))
    var s3 = _neg_neg(d, frame, rat, rat.ops[_OP_MUL](a, b), dab, budget)
    return d.eq_trans(d.eq_trans(s1, s2), s3)


def _inv_unique(d: Session, frame: Frame, rat: EliminationRational,
                a: Expr, da: Optional[Step], nz: Step, b: Expr, prod_one: Step,
                mut budget: Budget) raises LibError -> Step:
    # Given a != 0 and a * b = 1, derive b = inv(a).
    var one = rat.ops[_OP_ONE]
    var times = rat.ops[_OP_MUL]
    var ia = rat.ops[_OP_INV](a)
    var s1 = _acu_eq(d, frame, rat.mul_acu, b, times(one, b), budget)
    var ia_a = d.eq_trans(d.use(frame, rat.mul_acu.commutativity, [ia, a]),
                          _f2(d, frame, rat, a, da, nz))
    var s2 = _rewrite_bin(d, frame, times, d.eq_sym(ia_a), d.eq_refl(frame, b))
    var s3 = d.use(frame, rat.mul_acu.associativity, [ia, a, b])
    var s4 = _rewrite_bin(d, frame, times, d.eq_refl(frame, ia), prod_one)
    var s5 = _acu_eq(d, frame, rat.mul_acu, times(ia, one), ia, budget)
    return d.eq_trans(d.eq_trans(d.eq_trans(d.eq_trans(s1, s2), s3), s4), s5)


def _move_opt(d: Session, step: Optional[Step], frame: Frame) raises LibError -> Optional[Step]:
    if not step:
        return None
    return move_to(d, step.value(), frame)


def _lt_implies_ne(d: Session, frame: Frame, rat: EliminationRational,
                   a: Expr, da: Optional[Step], b: Expr, lt_ab: Step) raises LibError -> Step:
    # From a < b, derive ¬(a = b) and ¬(b = a); here returns ¬(a = b).
    var h_eq = d.assume(frame, a == b)
    var lt_aa = _eq_subst_prop(d, h_eq, _rewrite_bin(d, h_eq, rat.ops[_OP_LT], d.eq_refl(h_eq, a), d.eq_sym(d.hypothesis(h_eq))),
                               move_to(d, lt_ab, h_eq))
    var not_aa = _use_domain(d, h_eq, rat.laws[_L_O1], [a], _dom_list(_move_opt(d, da, h_eq)))
    return not_intro(d, h_eq, _contradiction(d, not_aa, lt_aa))


def _lt_implies_ne_sym(d: Session, frame: Frame, rat: EliminationRational,
                       a: Expr, da: Optional[Step], b: Expr, lt_ab: Step) raises LibError -> Step:
    # From a < b, derive ¬(b = a).
    var h_eq = d.assume(frame, b == a)
    var lt_aa = _eq_subst_prop(d, h_eq, _rewrite_bin(d, h_eq, rat.ops[_OP_LT], d.eq_refl(h_eq, a), d.hypothesis(h_eq)),
                               move_to(d, lt_ab, h_eq))
    var not_aa = _use_domain(d, h_eq, rat.laws[_L_O1], [a], _dom_list(_move_opt(d, da, h_eq)))
    return not_intro(d, h_eq, _contradiction(d, not_aa, lt_aa))


def _prove_nat_dom(d: Session, frame: Frame, rat: EliminationRational, n: Integer,
                   mut budget: Budget) raises LibError -> Optional[Step]:
    if not rat.domain:
        return None
    _charge(budget)
    if n == Integer(0):
        return _dom_zero(d, frame, rat)
    if n == Integer(1):
        return _dom_one(d, frame, rat)
    var one = rat.ops[_OP_ONE]
    var plus = rat.ops[_OP_ADD]
    var times = rat.ops[_OP_MUL]
    var d1 = _dom_one(d, frame, rat)
    var two = plus(one, one)
    var d2 = _dom_add(d, frame, rat, one, d1, one, d1)
    if n == Integer(2):
        return d2
    var bits = List[Bool]()
    var cur = n.copy()
    while cur > Integer(2):
        _charge(budget)
        bits.append(_imod(cur, Integer(2)) != Integer(0))
        cur = _idiv(cur, Integer(2))
    var acc_t = two if cur == Integer(2) else one
    var acc_d = d2 if cur == Integer(2) else d1
    for i in range(len(bits) - 1, -1, -1):
        _charge(budget)
        acc_d = _dom_mul(d, frame, rat, two, d2, acc_t, acc_d)
        acc_t = times(two, acc_t)
        if bits[i]:
            acc_d = _dom_add(d, frame, rat, acc_t, acc_d, one, d1)
            acc_t = plus(acc_t, one)
    return acc_d


def _prove_nat_pos(d: Session, frame: Frame, rat: EliminationRational, n: Integer,
                   mut budget: Budget) raises LibError -> Step:
    # Requires n > 0; proves 0 < nat_term(n).
    _charge(budget)
    var zero = rat.ops[_OP_ZERO]
    var one = rat.ops[_OP_ONE]
    var plus = rat.ops[_OP_ADD]
    var times = rat.ops[_OP_MUL]
    var lt = rat.ops[_OP_LT]
    var lt01 = d.use(frame, rat.laws[_L_O6])
    if n == Integer(1):
        return lt01
    var dz = _dom_zero(d, frame, rat)
    var d1 = _dom_one(d, frame, rat)
    var two = plus(one, one)
    var d2 = _dom_add(d, frame, rat, one, d1, one, d1)
    # 0 < 1 -> 0 + 1 < 1 + 1 -> 1 < 2 -> 0 < 2
    var lt_01_11 = _o4(d, frame, rat, zero, dz, one, d1, one, d1, lt01)
    var lt_1_2 = _eq_subst_prop(d, frame, _rewrite_bin(d, frame, lt, d.use(frame, rat.add_acu.unit_law.value(), [one]),
                                                       d.eq_refl(frame, two)), lt_01_11)
    var lt02 = _use_domain(d, frame, rat.laws[_L_O2], [zero, one, two], _dom_list3(dz, d1, d2), [lt01, lt_1_2])
    if n == Integer(2):
        return lt02
    var bits = List[Bool]()
    var cur = n.copy()
    while cur > Integer(2):
        _charge(budget)
        bits.append(_imod(cur, Integer(2)) != Integer(0))
        cur = _idiv(cur, Integer(2))
    var acc_t = two if cur == Integer(2) else one
    var acc_d = d2 if cur == Integer(2) else d1
    var acc_lt = lt02 if cur == Integer(2) else lt01
    for i in range(len(bits) - 1, -1, -1):
        _charge(budget)
        acc_lt = _o5(d, frame, rat, two, d2, acc_t, acc_d, lt02, acc_lt)
        acc_d = _dom_mul(d, frame, rat, two, d2, acc_t, acc_d)
        acc_t = times(two, acc_t)
        if bits[i]:
            var shifted = _o4(d, frame, rat, zero, dz, one, d1, acc_t, acc_d, lt01)
            var lt_a_a1 = _eq_subst_prop(
                d, frame,
                _rewrite_bin(d, frame, lt, d.use(frame, rat.add_acu.unit_law.value(), [acc_t]),
                             d.use(frame, rat.add_acu.commutativity, [one, acc_t])),
                shifted,
            )
            var next_t = plus(acc_t, one)
            var next_d = _dom_add(d, frame, rat, acc_t, acc_d, one, d1)
            acc_lt = _use_domain(d, frame, rat.laws[_L_O2], [zero, acc_t, next_t],
                                 _dom_list3(dz, acc_d, next_d), [acc_lt, lt_a_a1])
            acc_t = next_t
            acc_d = next_d
    return acc_lt


def _prove_nat_nz(d: Session, frame: Frame, rat: EliminationRational, n: Integer,
                  mut budget: Budget) raises LibError -> Step:
    # Requires n > 0; proves ¬(nat_term(n) = 0).
    var zero = rat.ops[_OP_ZERO]
    var dz = _dom_zero(d, frame, rat)
    var t = _nat_term(rat, n, budget)
    var pos = _prove_nat_pos(d, frame, rat, n, budget)
    return _lt_implies_ne_sym(d, frame, rat, zero, dz, t, pos)


def _prove_int_dom(d: Session, frame: Frame, rat: EliminationRational, n: Integer,
                   mut budget: Budget) raises LibError -> Optional[Step]:
    if not rat.domain:
        return None
    if n >= Integer(0):
        return _prove_nat_dom(d, frame, rat, n, budget)
    var pos = -n
    return _dom_neg(d, frame, rat, _nat_term(rat, pos, budget), _prove_nat_dom(d, frame, rat, pos, budget))


def _prove_rat_dom(d: Session, frame: Frame, rat: EliminationRational, q: Rational,
                   mut budget: Budget) raises LibError -> Optional[Step]:
    if not rat.domain:
        return None
    var num = q.numerator()
    var den = q.denominator()
    var dn = _prove_int_dom(d, frame, rat, num, budget)
    if den == Integer(1):
        return dn
    var dd = _prove_nat_dom(d, frame, rat, den, budget)
    var nz = _prove_nat_nz(d, frame, rat, den, budget)
    var di = _dom_inv(d, frame, rat, _nat_term(rat, den, budget), dd, nz)
    return _dom_mul(d, frame, rat, _int_term(rat, num, budget), dn,
                    rat.ops[_OP_INV](_nat_term(rat, den, budget)), di)


def _prove_nat_add(d: Session, frame: Frame, rat: EliminationRational,
                   m: Integer, n: Integer, mut budget: Budget) raises LibError -> Step:
    # Proves nat_term(m) + nat_term(n) = nat_term(m + n) for m >= 0, n >= 0.
    _charge(budget)
    var zero = rat.ops[_OP_ZERO]
    var one = rat.ops[_OP_ONE]
    var plus = rat.ops[_OP_ADD]
    var times = rat.ops[_OP_MUL]
    var two = plus(one, one)
    var tm = _nat_term(rat, m, budget)
    var tn = _nat_term(rat, n, budget)
    if m == Integer(0):
        return d.use(frame, rat.add_acu.unit_law.value(), [tn])
    if n == Integer(0):
        return _acu_eq(d, frame, rat.add_acu, plus(tm, zero), tm, budget)
    if m == Integer(1) and n == Integer(1):
        return d.eq_refl(frame, two)
    # Decompose m = 2*qm + rm, n = 2*qn + rn, where for m=2: 2 = 2*1 + 0, for m=1: 1 = 2*0 + 1.
    var d1 = _dom_one(d, frame, rat)
    var d2 = _dom_add(d, frame, rat, one, d1, one, d1)
    # Express tm as (two * nat(qm)) + (one if rm else 0), or directly for small cases:
    var qm = _idiv(m, Integer(2))
    var rm = _imod(m, Integer(2)) != Integer(0)
    var qn = _idiv(n, Integer(2))
    var rn = _imod(n, Integer(2)) != Integer(0)
    # Prove tm = split(qm, rm) and tn = split(qn, rn):
    var em: Step
    var tqm = _nat_term(rat, qm, budget)
    var dqm = _prove_nat_dom(d, frame, rat, qm, budget)
    if m == Integer(1):
        # 1 = (2*0) + 1
        var z_eq = d.eq_sym(_mul_zero_right(d, frame, rat, two, d2, budget))
        em = d.eq_trans(d.eq_sym(d.use(frame, rat.add_acu.unit_law.value(), [one])),
                        _rewrite_bin(d, frame, plus, z_eq, d.eq_refl(frame, one)))
    elif m == Integer(2):
        # 2 = 2 * 1
        em = _acu_eq(d, frame, rat.mul_acu, two, times(two, one), budget)
    else:
        em = d.eq_refl(frame, tm)
    var en: Step
    var tqn = _nat_term(rat, qn, budget)
    var dqn = _prove_nat_dom(d, frame, rat, qn, budget)
    if n == Integer(1):
        var z_eq = d.eq_sym(_mul_zero_right(d, frame, rat, two, d2, budget))
        en = d.eq_trans(d.eq_sym(d.use(frame, rat.add_acu.unit_law.value(), [one])),
                        _rewrite_bin(d, frame, plus, z_eq, d.eq_refl(frame, one)))
    elif n == Integer(2):
        en = _acu_eq(d, frame, rat.mul_acu, two, times(two, one), budget)
    else:
        en = d.eq_refl(frame, tn)
    var step = _rewrite_bin(d, frame, plus, em, en)
    var p_qm = times(two, tqm)
    var p_qn = times(two, tqn)
    var factor = d.eq_sym(_r7(d, frame, rat, two, d2, tqm, dqm, tqn, dqn))
    var q_sum = _prove_nat_add(d, frame, rat, qm, qn, budget)
    var q_total = _iadd(qm, qn)
    var carry = Integer(1) if (rm and rn) else Integer(0)
    var q_final = _iadd(q_total, carry)
    if rm and rn:
        # (2*qm + 1) + (2*qn + 1) = (2*qm + 2*qn) + 2 = 2*(qm + qn) + 2*1 = 2*((qm + qn) + 1)
        var rhs1 = step_part(step, 1)
        var group = _acu_eq(d, frame, rat.add_acu, rhs1, plus(plus(p_qm, p_qn), two), budget)
        var f1 = _rewrite_bin(d, frame, plus, d.eq_trans(factor, _rewrite_bin(d, frame, times, d.eq_refl(frame, two), q_sum)),
                              _acu_eq(d, frame, rat.mul_acu, two, times(two, one), budget))
        var tq_tot = _nat_term(rat, q_total, budget)
        var dq_tot = _prove_nat_dom(d, frame, rat, q_total, budget)
        var f2 = d.eq_sym(_r7(d, frame, rat, two, d2, tq_tot, dq_tot, one, d1))
        var q_inc = _prove_nat_add(d, frame, rat, q_total, Integer(1), budget)
        var f3 = _rewrite_bin(d, frame, times, d.eq_refl(frame, two), q_inc)
        step = d.eq_trans(d.eq_trans(d.eq_trans(d.eq_trans(step, group), f1), f2), f3)
        # Note q_final >= 1; if q_final == 1 then m+n == 2, so 2*1 = 2!
        if q_final == Integer(1):
            step = d.eq_trans(step, _acu_eq(d, frame, rat.mul_acu, times(two, one), two, budget))
        return step
    elif rm or rn:
        # 2*qm + 2*qn + 1 = 2*(qm + qn) + 1
        var rhs1 = step_part(step, 1)
        var group = _acu_eq(d, frame, rat.add_acu, rhs1, plus(plus(p_qm, p_qn), one), budget)
        var f1 = _rewrite_bin(d, frame, plus, d.eq_trans(factor, _rewrite_bin(d, frame, times, d.eq_refl(frame, two), q_sum)),
                              d.eq_refl(frame, one))
        step = d.eq_trans(d.eq_trans(step, group), f1)
        # Since m>=1 and n>=1 and one bit is odd, q_total >= 1 so m+n >= 3, already canonical `2*nat(q_total) + 1`!
        return step
    else:
        # 2*qm + 2*qn = 2*(qm + qn)
        var f1 = d.eq_trans(factor, _rewrite_bin(d, frame, times, d.eq_refl(frame, two), q_sum))
        step = d.eq_trans(step, f1)
        if q_final == Integer(1):
            step = d.eq_trans(step, _acu_eq(d, frame, rat.mul_acu, times(two, one), two, budget))
        return step


def _prove_nat_mul(d: Session, frame: Frame, rat: EliminationRational,
                   m: Integer, n: Integer, mut budget: Budget) raises LibError -> Step:
    # Proves nat_term(m) * nat_term(n) = nat_term(m * n) for m >= 0, n >= 0.
    _charge(budget)
    var one = rat.ops[_OP_ONE]
    var plus = rat.ops[_OP_ADD]
    var times = rat.ops[_OP_MUL]
    var two = plus(one, one)
    var tm = _nat_term(rat, m, budget)
    var tn = _nat_term(rat, n, budget)
    var dm = _prove_nat_dom(d, frame, rat, m, budget)
    var dn = _prove_nat_dom(d, frame, rat, n, budget)
    if m == Integer(0):
        return _mul_zero_left(d, frame, rat, tn, dn, budget)
    if n == Integer(0):
        return _mul_zero_right(d, frame, rat, tm, dm, budget)
    if m == Integer(1):
        return d.use(frame, rat.mul_acu.unit_law.value(), [tn])
    if n == Integer(1):
        return _acu_eq(d, frame, rat.mul_acu, times(tm, one), tm, budget)
    if m == Integer(2):
        # 2 * nat(n) = nat(2*n): for n >= 1, nat(2*n) IS `two * nat(n)` when 2*n > 2 (which holds for n >= 2),
        # and n == 1 was handled above!
        return d.eq_refl(frame, times(two, tn))
    var qm = _idiv(m, Integer(2))
    var rm = _imod(m, Integer(2)) != Integer(0)
    var d1 = _dom_one(d, frame, rat)
    var d2 = _dom_add(d, frame, rat, one, d1, one, d1)
    var tqm = _nat_term(rat, qm, budget)
    var dqm = _prove_nat_dom(d, frame, rat, qm, budget)
    var sub = _prove_nat_mul(d, frame, rat, qm, n, budget)
    var prod_q = _imul(qm, n)
    var t_pq = _nat_term(rat, prod_q, budget)
    var two_pq = _prove_nat_mul(d, frame, rat, Integer(2), prod_q, budget)
    # (2 * tqm) * tn = 2 * (tqm * tn) = 2 * t_pq = nat(2 * qm * n)
    var even_step = d.eq_trans(
        d.eq_trans(d.use(frame, rat.mul_acu.associativity, [two, tqm, tn]),
                   _rewrite_bin(d, frame, times, d.eq_refl(frame, two), sub)),
        two_pq,
    )
    if not rm:
        return even_step
    # (2 * tqm + 1) * tn = (2 * tqm) * tn + 1 * tn = nat(2*qm*n) + tn = nat(m*n)
    var d_2qm = _dom_mul(d, frame, rat, two, d2, tqm, dqm)
    var dist = _right_distrib(d, frame, rat, times(two, tqm), d_2qm, one, d1, tn, dn, budget)
    var rhs = _rewrite_bin(d, frame, plus, even_step, d.use(frame, rat.mul_acu.unit_law.value(), [tn]))
    var added = _prove_nat_add(d, frame, rat, _imul(Integer(2), prod_q), n, budget)
    return d.eq_trans(d.eq_trans(dist, rhs), added)


def _prove_int_neg(d: Session, frame: Frame, rat: EliminationRational,
                   a: Integer, mut budget: Budget) raises LibError -> Step:
    # Proves -(int_term(a)) = int_term(-a).
    if a == Integer(0):
        return _neg_zero(d, frame, rat, budget)
    if a > Integer(0):
        return d.eq_refl(frame, rat.ops[_OP_NEG](_nat_term(rat, a, budget)))
    var pos = -a
    return _neg_neg(d, frame, rat, _nat_term(rat, pos, budget), _prove_nat_dom(d, frame, rat, pos, budget), budget)


def _prove_int_add(d: Session, frame: Frame, rat: EliminationRational,
                   a: Integer, b: Integer, mut budget: Budget) raises LibError -> Step:
    # Proves int_term(a) + int_term(b) = int_term(a + b).
    _charge(budget)
    var plus = rat.ops[_OP_ADD]
    var neg = rat.ops[_OP_NEG]
    if a >= Integer(0) and b >= Integer(0):
        return _prove_nat_add(d, frame, rat, a, b, budget)
    if a < Integer(0) and b < Integer(0):
        var pa = -a
        var pb = -b
        var ta = _nat_term(rat, pa, budget)
        var tb = _nat_term(rat, pb, budget)
        var da = _prove_nat_dom(d, frame, rat, pa, budget)
        var db = _prove_nat_dom(d, frame, rat, pb, budget)
        var s1 = d.eq_sym(_neg_add(d, frame, rat, ta, da, tb, db, budget))
        var s2 = _rewrite_in(d, frame, neg, _prove_nat_add(d, frame, rat, pa, pb, budget))
        return d.eq_trans(s1, s2)
    if a < Integer(0) and b >= Integer(0):
        var ta = _int_term(rat, a, budget)
        var tb = _int_term(rat, b, budget)
        return d.eq_trans(d.use(frame, rat.add_acu.commutativity, [ta, tb]),
                          _prove_int_add(d, frame, rat, b, a, budget))
    # a >= 0, b < 0: let m = a, n = -b > 0.
    var m = a.copy()
    var n = -b
    var tm = _nat_term(rat, m, budget)
    var tn = _nat_term(rat, n, budget)
    var dn = _prove_nat_dom(d, frame, rat, n, budget)
    if m >= n:
        var r = _isub(m, n)
        var tr = _nat_term(rat, r, budget)
        var rn_eq_m = _prove_nat_add(d, frame, rat, r, n, budget)
        var s1 = _rewrite_bin(d, frame, plus, d.eq_sym(rn_eq_m), d.eq_refl(frame, neg(tn)))
        var s2 = d.use(frame, rat.add_acu.associativity, [tr, tn, neg(tn)])
        var s3 = _rewrite_bin(d, frame, plus, d.eq_refl(frame, tr), _r6(d, frame, rat, tn, dn))
        var s4 = _acu_eq(d, frame, rat.add_acu, plus(tr, rat.ops[_OP_ZERO]), tr, budget)
        return d.eq_trans(d.eq_trans(d.eq_trans(s1, s2), s3), s4)
    # m < n: let r = n - m > 0, m + r = n -> m + (-n) = m + ((-m) + (-r)) = (m + -m) + (-r) = -r
    var r = _isub(n, m)
    var tr = _nat_term(rat, r, budget)
    var dm = _prove_nat_dom(d, frame, rat, m, budget)
    var dr = _prove_nat_dom(d, frame, rat, r, budget)
    var mr_eq_n = _prove_nat_add(d, frame, rat, m, r, budget)
    var neg_n = d.eq_trans(_rewrite_in(d, frame, neg, d.eq_sym(mr_eq_n)),
                           _neg_add(d, frame, rat, tm, dm, tr, dr, budget))
    var s1 = _rewrite_bin(d, frame, plus, d.eq_refl(frame, tm), neg_n)
    var s2 = _acu_eq(d, frame, rat.add_acu, plus(tm, plus(neg(tm), neg(tr))),
                     plus(plus(tm, neg(tm)), neg(tr)), budget)
    var s3 = _rewrite_bin(d, frame, plus, _r6(d, frame, rat, tm, dm), d.eq_refl(frame, neg(tr)))
    var s4 = d.use(frame, rat.add_acu.unit_law.value(), [neg(tr)])
    return d.eq_trans(d.eq_trans(d.eq_trans(s1, s2), s3), s4)


def _prove_int_mul(d: Session, frame: Frame, rat: EliminationRational,
                   a: Integer, b: Integer, mut budget: Budget) raises LibError -> Step:
    # Proves int_term(a) * int_term(b) = int_term(a * b).
    _charge(budget)
    var neg = rat.ops[_OP_NEG]
    if a >= Integer(0) and b >= Integer(0):
        return _prove_nat_mul(d, frame, rat, a, b, budget)
    if a < Integer(0) and b < Integer(0):
        var pa = -a
        var pb = -b
        var s1 = _neg_mul_neg(d, frame, rat, _nat_term(rat, pa, budget), _prove_nat_dom(d, frame, rat, pa, budget),
                              _nat_term(rat, pb, budget), _prove_nat_dom(d, frame, rat, pb, budget), budget)
        return d.eq_trans(s1, _prove_nat_mul(d, frame, rat, pa, pb, budget))
    if a < Integer(0):
        var pa = -a
        var s1 = _neg_mul_left(d, frame, rat, _nat_term(rat, pa, budget), _prove_nat_dom(d, frame, rat, pa, budget),
                               _nat_term(rat, b, budget), _prove_nat_dom(d, frame, rat, b, budget), budget)
        var s2 = _rewrite_in(d, frame, neg, _prove_nat_mul(d, frame, rat, pa, b, budget))
        var out = d.eq_trans(s1, s2)
        if b == Integer(0):
            return d.eq_trans(out, _neg_zero(d, frame, rat, budget))
        return out
    var pb = -b
    var s1 = _neg_mul_right(d, frame, rat, _nat_term(rat, a, budget), _prove_nat_dom(d, frame, rat, a, budget),
                            _nat_term(rat, pb, budget), _prove_nat_dom(d, frame, rat, pb, budget), budget)
    var s2 = _rewrite_in(d, frame, neg, _prove_nat_mul(d, frame, rat, a, pb, budget))
    var out = d.eq_trans(s1, s2)
    if a == Integer(0):
        return d.eq_trans(out, _neg_zero(d, frame, rat, budget))
    return out


def _prove_inv_mul(d: Session, frame: Frame, rat: EliminationRational,
                   a: Expr, da: Optional[Step], nza: Step,
                   b: Expr, db: Optional[Step], nzb: Step,
                   nzab: Step, mut budget: Budget) raises LibError -> Step:
    # Proves inv(a * b) = inv(a) * inv(b).
    var times = rat.ops[_OP_MUL]
    var inv = rat.ops[_OP_INV]
    var dab = _dom_mul(d, frame, rat, a, da, b, db)
    var rearrange = _acu_eq(d, frame, rat.mul_acu, times(times(a, b), times(inv(a), inv(b))),
                            times(times(a, inv(a)), times(b, inv(b))), budget)
    var fa = _f2(d, frame, rat, a, da, nza)
    var fb = _f2(d, frame, rat, b, db, nzb)
    var prod_one = d.eq_trans(d.eq_trans(rearrange, _rewrite_bin(d, frame, times, fa, fb)),
                              d.use(frame, rat.mul_acu.unit_law.value(), [rat.ops[_OP_ONE]]))
    return d.eq_sym(_inv_unique(d, frame, rat, times(a, b), dab, nzab, times(inv(a), inv(b)), prod_one, budget))


def _prove_inv_one(d: Session, frame: Frame, rat: EliminationRational,
                   mut budget: Budget) raises LibError -> Step:
    var one = rat.ops[_OP_ONE]
    var d1 = _dom_one(d, frame, rat)
    var nz1 = _prove_nat_nz(d, frame, rat, Integer(1), budget)
    var p1 = d.use(frame, rat.mul_acu.unit_law.value(), [one])
    return d.eq_sym(_inv_unique(d, frame, rat, one, d1, nz1, one, p1, budget))


def _prove_rat_canon(d: Session, frame: Frame, rat: EliminationRational,
                     num: Integer, den: Integer, mut budget: Budget) raises LibError -> Step:
    # For any integer num and positive integer den > 0, proves int_term(num) * inv(nat_term(den)) = rat_term(num/den).
    _charge(budget)
    var times = rat.ops[_OP_MUL]
    var inv = rat.ops[_OP_INV]
    var one = rat.ops[_OP_ONE]
    var tn = _int_term(rat, num, budget)
    var td = _nat_term(rat, den, budget)
    var dd = _prove_nat_dom(d, frame, rat, den, budget)
    var nzd = _prove_nat_nz(d, frame, rat, den, budget)
    if num == Integer(0):
        var di = _dom_inv(d, frame, rat, td, dd, nzd)
        return _mul_zero_left(d, frame, rat, inv(td), di, budget)
    if den == Integer(1):
        var s1 = _rewrite_bin(d, frame, times, d.eq_refl(frame, tn), _prove_inv_one(d, frame, rat, budget))
        var s2 = _acu_eq(d, frame, rat.mul_acu, times(tn, one), tn, budget)
        return d.eq_trans(s1, s2)
    var g = _gcd(num, den)
    if g == Integer(1):
        return d.eq_refl(frame, times(tn, inv(td)))
    var p = _idiv(num, g)
    var q = _idiv(den, g)
    var tp = _int_term(rat, p, budget)
    var tq = _nat_term(rat, q, budget)
    var tg = _nat_term(rat, g, budget)
    var dq = _prove_nat_dom(d, frame, rat, q, budget)
    var dg = _prove_nat_dom(d, frame, rat, g, budget)
    var nzq = _prove_nat_nz(d, frame, rat, q, budget)
    var nzg = _prove_nat_nz(d, frame, rat, g, budget)
    var num_eq = d.eq_sym(_prove_int_mul(d, frame, rat, p, g, budget))
    var den_eq = d.eq_sym(_prove_nat_mul(d, frame, rat, q, g, budget))
    var nz_qg = _eq_subst_prop(d, frame, _rewrite_in(d, frame, _not_fn(d, frame),
                                                     _rewrite_bin(d, frame, _eq_fn(d, frame, rat.carrier), den_eq,
                                                                  d.eq_refl(frame, rat.ops[_OP_ZERO]))), nzd)
    var inv_split = d.eq_trans(_rewrite_in(d, frame, inv, den_eq),
                               _prove_inv_mul(d, frame, rat, tq, dq, nzq, tg, dg, nzg, nz_qg, budget))
    var s1 = _rewrite_bin(d, frame, times, num_eq, inv_split)
    var s2 = _acu_eq(d, frame, rat.mul_acu, times(times(tp, tg), times(inv(tq), inv(tg))),
                     times(times(tp, inv(tq)), times(tg, inv(tg))), budget)
    var cancel = _f2(d, frame, rat, tg, dg, nzg)
    var s3 = _rewrite_bin(d, frame, times, d.eq_refl(frame, times(tp, inv(tq))), cancel)
    var s4 = _acu_eq(d, frame, rat.mul_acu, times(times(tp, inv(tq)), one), times(tp, inv(tq)), budget)
    var out = d.eq_trans(d.eq_trans(d.eq_trans(s1, s2), s3), s4)
    if q == Integer(1):
        var drop1 = d.eq_trans(_rewrite_bin(d, frame, times, d.eq_refl(frame, tp), _prove_inv_one(d, frame, rat, budget)),
                               _acu_eq(d, frame, rat.mul_acu, times(tp, one), tp, budget))
        return d.eq_trans(out, drop1)
    return out


def _not_fn(d: Session, frame: Frame) raises LibError -> Expr:
    _ = frame
    var vx = _fresh_var(d, "_ce_not", d.prop_type())
    return dag_lambda(vx, ~vx)


def _eq_fn(d: Session, frame: Frame, ty: TypeExpr) raises LibError -> Expr:
    _ = frame
    var vx = _fresh_var(d, "_ce_eq1", ty)
    var vy = _fresh_var(d, "_ce_eq2", ty)
    return dag_lambda(vx, dag_lambda(vy, vx == vy))


def _rat_as_frac(d: Session, frame: Frame, rat: EliminationRational, q: Rational,
                 mut budget: Budget) raises LibError -> Step:
    # Proves rat_term(q) = int_term(q.num) * inv(nat_term(q.den)).
    var den = q.denominator()
    if den > Integer(1):
        return d.eq_refl(frame, encode_rational(rat, q, budget))
    var tn = _int_term(rat, q.numerator(), budget)
    var one = rat.ops[_OP_ONE]
    var s1 = _acu_eq(d, frame, rat.mul_acu, tn, rat.ops[_OP_MUL](tn, one), budget)
    var s2 = _rewrite_bin(d, frame, rat.ops[_OP_MUL], d.eq_refl(frame, tn), d.eq_sym(_prove_inv_one(d, frame, rat, budget)))
    return d.eq_trans(s1, s2)


def dag_prove_rat_add(d: Session, frame: Frame, rat: EliminationRational,
                      a: Rational, b: Rational, mut budget: Budget) raises LibError -> Step:
    """Prove `T(a) + T(b) = T(a + b)` using only target ACU and rational laws."""
    _charge(budget)
    var p1 = a.numerator()
    var d1 = a.denominator()
    var p2 = b.numerator()
    var d2 = b.denominator()
    if d1 == Integer(1) and d2 == Integer(1):
        return _prove_int_add(d, frame, rat, p1, p2, budget)
    var plus = rat.ops[_OP_ADD]
    var times = rat.ops[_OP_MUL]
    var inv = rat.ops[_OP_INV]
    var one = rat.ops[_OP_ONE]
    var f1 = _rat_as_frac(d, frame, rat, a, budget)
    var f2 = _rat_as_frac(d, frame, rat, b, budget)
    var tp1 = _int_term(rat, p1, budget)
    var td1 = _nat_term(rat, d1, budget)
    var tp2 = _int_term(rat, p2, budget)
    var td2 = _nat_term(rat, d2, budget)
    var dd1 = _prove_nat_dom(d, frame, rat, d1, budget)
    var dd2 = _prove_nat_dom(d, frame, rat, d2, budget)
    var nzd1 = _prove_nat_nz(d, frame, rat, d1, budget)
    var nzd2 = _prove_nat_nz(d, frame, rat, d2, budget)
    # p1 * inv(d1) = (p1 * d2) * (inv(d1) * inv(d2))
    var d2_id = d.eq_sym(_f2(d, frame, rat, td2, dd2, nzd2))
    var d1_id = d.eq_sym(_f2(d, frame, rat, td1, dd1, nzd1))
    var prod_d = _imul(d1, d2)
    var t_d1d2 = _nat_term(rat, prod_d, budget)
    var d_eq = _prove_nat_mul(d, frame, rat, d1, d2, budget)
    var nzd12 = _prove_nat_nz(d, frame, rat, prod_d, budget)
    var nz_prod = _eq_subst_prop(
        d, frame,
        _rewrite_in(d, frame, _not_fn(d, frame),
                    _rewrite_bin(d, frame, _eq_fn(d, frame, rat.carrier), d.eq_sym(d_eq),
                                 d.eq_refl(frame, rat.ops[_OP_ZERO]))),
        nzd12,
    )
    var inv_comb = d.eq_trans(d.eq_sym(_prove_inv_mul(d, frame, rat, td1, dd1, nzd1, td2, dd2, nzd2, nz_prod, budget)),
                              _rewrite_in(d, frame, inv, d_eq))
    var lhs1 = d.eq_trans(
        d.eq_trans(_acu_eq(d, frame, rat.mul_acu, times(tp1, inv(td1)), times(times(tp1, inv(td1)), one), budget),
                   _rewrite_bin(d, frame, times, d.eq_refl(frame, times(tp1, inv(td1))), d2_id)),
        d.eq_trans(_acu_eq(d, frame, rat.mul_acu, times(times(tp1, inv(td1)), times(td2, inv(td2))),
                           times(times(tp1, td2), times(inv(td1), inv(td2))), budget),
                   _rewrite_bin(d, frame, times, _prove_int_mul(d, frame, rat, p1, d2, budget), inv_comb)),
    )
    var rhs1 = d.eq_trans(
        d.eq_trans(_acu_eq(d, frame, rat.mul_acu, times(tp2, inv(td2)), times(times(tp2, inv(td2)), one), budget),
                   _rewrite_bin(d, frame, times, d.eq_refl(frame, times(tp2, inv(td2))), d1_id)),
        d.eq_trans(_acu_eq(d, frame, rat.mul_acu, times(times(tp2, inv(td2)), times(td1, inv(td1))),
                           times(times(tp2, td1), times(inv(td1), inv(td2))), budget),
                   _rewrite_bin(d, frame, times, _prove_int_mul(d, frame, rat, p2, d1, budget), inv_comb)),
    )
    var n1 = _imul(p1, d2)
    var n2 = _imul(p2, d1)
    var tn1 = _int_term(rat, n1, budget)
    var tn2 = _int_term(rat, n2, budget)
    var dn1 = _prove_int_dom(d, frame, rat, n1, budget)
    var dn2 = _prove_int_dom(d, frame, rat, n2, budget)
    var di12 = _dom_inv(d, frame, rat, t_d1d2, _prove_nat_dom(d, frame, rat, prod_d, budget), nzd12)
    var s1 = _rewrite_bin(d, frame, plus, d.eq_trans(f1, lhs1), d.eq_trans(f2, rhs1))
    var s2 = d.eq_sym(_right_distrib(d, frame, rat, tn1, dn1, tn2, dn2, inv(t_d1d2), di12, budget))
    var s3 = _rewrite_bin(d, frame, times, _prove_int_add(d, frame, rat, n1, n2, budget), d.eq_refl(frame, inv(t_d1d2)))
    var s4 = _prove_rat_canon(d, frame, rat, _iadd(n1, n2), prod_d, budget)
    return d.eq_trans(d.eq_trans(d.eq_trans(s1, s2), s3), s4)


def dag_prove_rat_mul(d: Session, frame: Frame, rat: EliminationRational,
                      a: Rational, b: Rational, mut budget: Budget) raises LibError -> Step:
    """Prove `T(a) * T(b) = T(a * b)` using only target ACU and rational laws."""
    _charge(budget)
    var p1 = a.numerator()
    var d1 = a.denominator()
    var p2 = b.numerator()
    var d2 = b.denominator()
    if d1 == Integer(1) and d2 == Integer(1):
        return _prove_int_mul(d, frame, rat, p1, p2, budget)
    var times = rat.ops[_OP_MUL]
    var inv = rat.ops[_OP_INV]
    var f1 = _rat_as_frac(d, frame, rat, a, budget)
    var f2 = _rat_as_frac(d, frame, rat, b, budget)
    var tp1 = _int_term(rat, p1, budget)
    var td1 = _nat_term(rat, d1, budget)
    var tp2 = _int_term(rat, p2, budget)
    var td2 = _nat_term(rat, d2, budget)
    var dd1 = _prove_nat_dom(d, frame, rat, d1, budget)
    var dd2 = _prove_nat_dom(d, frame, rat, d2, budget)
    var nzd1 = _prove_nat_nz(d, frame, rat, d1, budget)
    var nzd2 = _prove_nat_nz(d, frame, rat, d2, budget)
    var prod_d = _imul(d1, d2)
    var d_eq = _prove_nat_mul(d, frame, rat, d1, d2, budget)
    var nzd12 = _prove_nat_nz(d, frame, rat, prod_d, budget)
    var nz_prod = _eq_subst_prop(
        d, frame,
        _rewrite_in(d, frame, _not_fn(d, frame),
                    _rewrite_bin(d, frame, _eq_fn(d, frame, rat.carrier), d.eq_sym(d_eq),
                                 d.eq_refl(frame, rat.ops[_OP_ZERO]))),
        nzd12,
    )
    var inv_comb = d.eq_trans(d.eq_sym(_prove_inv_mul(d, frame, rat, td1, dd1, nzd1, td2, dd2, nzd2, nz_prod, budget)),
                              _rewrite_in(d, frame, inv, d_eq))
    var s1 = _rewrite_bin(d, frame, times, f1, f2)
    var s2 = _acu_eq(d, frame, rat.mul_acu, times(times(tp1, inv(td1)), times(tp2, inv(td2))),
                     times(times(tp1, tp2), times(inv(td1), inv(td2))), budget)
    var s3 = _rewrite_bin(d, frame, times, _prove_int_mul(d, frame, rat, p1, p2, budget), inv_comb)
    var s4 = _prove_rat_canon(d, frame, rat, _imul(p1, p2), prod_d, budget)
    return d.eq_trans(d.eq_trans(d.eq_trans(s1, s2), s3), s4)


def dag_prove_rat_neg(d: Session, frame: Frame, rat: EliminationRational,
                      a: Rational, mut budget: Budget) raises LibError -> Step:
    """Prove `-(T(a)) = T(-a)` using only target ACU and rational laws."""
    _charge(budget)
    var p = a.numerator()
    var den = a.denominator()
    if den == Integer(1):
        return _prove_int_neg(d, frame, rat, p, budget)
    var tp = _int_term(rat, p, budget)
    var td = _nat_term(rat, den, budget)
    var dp = _prove_int_dom(d, frame, rat, p, budget)
    var di = _dom_inv(d, frame, rat, td, _prove_nat_dom(d, frame, rat, den, budget),
                      _prove_nat_nz(d, frame, rat, den, budget))
    var s1 = d.eq_sym(_neg_mul_left(d, frame, rat, tp, dp, rat.ops[_OP_INV](td), di, budget))
    var s2 = _rewrite_bin(d, frame, rat.ops[_OP_MUL], _prove_int_neg(d, frame, rat, p, budget),
                          d.eq_refl(frame, rat.ops[_OP_INV](td)))
    return d.eq_trans(s1, s2)


def _prove_rat_pos(d: Session, frame: Frame, rat: EliminationRational,
                   q: Rational, mut budget: Budget) raises LibError -> Step:
    # Requires q > 0; proves 0 < T(q).
    _charge(budget)
    var p = q.numerator()
    var den = q.denominator()
    var pos_p = _prove_nat_pos(d, frame, rat, p, budget)
    if den == Integer(1):
        return pos_p
    # Prove 0 < inv(td) by O3 trichotomy on (0, inv(td)).
    var zero = rat.ops[_OP_ZERO]
    var one = rat.ops[_OP_ONE]
    var times = rat.ops[_OP_MUL]
    var lt = rat.ops[_OP_LT]
    var td = _nat_term(rat, den, budget)
    var dd = _prove_nat_dom(d, frame, rat, den, budget)
    var nzd = _prove_nat_nz(d, frame, rat, den, budget)
    var pos_d = _prove_nat_pos(d, frame, rat, den, budget)
    var itd = rat.ops[_OP_INV](td)
    var ditd = _dom_inv(d, frame, rat, td, dd, nzd)
    var dz = _dom_zero(d, frame, rat)
    var d1 = _dom_one(d, frame, rat)
    var lt01 = d.use(frame, rat.laws[_L_O6])
    var tri = _use_domain(d, frame, rat.laws[_L_O3], [zero, itd], _dom_list2(dz, ditd))
    var h_pos = d.assume(frame, lt(zero, itd))
    var h_rest = d.assume(frame, (zero == itd) | lt(itd, zero))
    var h_eq = d.assume(h_rest, zero == itd)
    # 0 = inv(td) -> 1 = td * inv(td) = td * 0 = 0 -> 0 < 0 contradiction!
    var td_itd_1 = _f2(d, h_eq, rat, td, _move_opt(d, dd, h_eq), move_to(d, nzd, h_eq))
    var td_itd_0 = d.eq_trans(
        _rewrite_bin(d, h_eq, times, d.eq_refl(h_eq, td), d.eq_sym(d.hypothesis(h_eq))),
        _mul_zero_right(d, h_eq, rat, td, _move_opt(d, dd, h_eq), budget),
    )
    var one_eq_0 = d.eq_trans(d.eq_sym(td_itd_1), td_itd_0)
    var lt00 = _eq_subst_prop(d, h_eq, _rewrite_bin(d, h_eq, lt, d.eq_refl(h_eq, zero), one_eq_0),
                              move_to(d, lt01, h_eq))
    var not00 = _use_domain(d, h_eq, rat.laws[_L_O1], [zero],
                            _dom_list(_move_opt(d, dz, h_eq)))
    var eq_contra = d.false_elim(_contradiction(d, not00, lt00), lt(zero, itd))

    var h_neg = d.assume(h_rest, lt(itd, zero))
    # itd < 0 -> 0 < -itd -> 0 < td * (-itd) = -(td * itd) = -1 -> 0 + 1 < (-1) + 1 = 0 -> 1 < 0 -> 0 < 0!
    var nitd = rat.ops[_OP_NEG](itd)
    var ditd_n = _move_opt(d, ditd, h_neg)
    var dnitd_n = _dom_neg(d, h_neg, rat, itd, ditd_n)
    var dz_n = _move_opt(d, dz, h_neg)
    var dd_n = _move_opt(d, dd, h_neg)
    var d1_n = _move_opt(d, d1, h_neg)
    var sh1 = _o4(d, h_neg, rat, itd, ditd_n, zero, dz_n, nitd, dnitd_n, d.hypothesis(h_neg))
    var pos_nitd = _eq_subst_prop(
        d, h_neg,
        _rewrite_bin(d, h_neg, lt, _r6(d, h_neg, rat, itd, ditd_n),
                     d.use(h_neg, rat.add_acu.unit_law.value(), [nitd])),
        sh1,
    )
    var pos_prod = _o5(d, h_neg, rat, td, dd_n, nitd, dnitd_n, move_to(d, pos_d, h_neg), pos_nitd)
    var prod_eq_n1 = d.eq_trans(
        _neg_mul_right(d, h_neg, rat, td, dd_n, itd, ditd_n, budget),
        _rewrite_in(d, h_neg, rat.ops[_OP_NEG], _f2(d, h_neg, rat, td, dd_n, move_to(d, nzd, h_neg))),
    )
    var lt_0_n1 = _eq_subst_prop(d, h_neg, _rewrite_bin(d, h_neg, lt, d.eq_refl(h_neg, zero), prod_eq_n1), pos_prod)
    var dn1_n = _dom_neg(d, h_neg, rat, one, d1_n)
    var sh2 = _o4(d, h_neg, rat, zero, dz_n, rat.ops[_OP_NEG](one), dn1_n, one, d1_n, lt_0_n1)
    var n1_p1 = d.eq_trans(d.use(h_neg, rat.add_acu.commutativity, [rat.ops[_OP_NEG](one), one]),
                           _r6(d, h_neg, rat, one, d1_n))
    var lt_1_0 = _eq_subst_prop(d, h_neg, _rewrite_bin(d, h_neg, lt, d.use(h_neg, rat.add_acu.unit_law.value(), [one]), n1_p1), sh2)
    var lt00_n = _use_domain(d, h_neg, rat.laws[_L_O2], [zero, one, zero],
                             _dom_list3(dz_n, d1_n, dz_n), [move_to(d, lt01, h_neg), lt_1_0])
    var not00_n = _use_domain(d, h_neg, rat.laws[_L_O1], [zero], _dom_list(dz_n))
    var neg_contra = d.false_elim(_contradiction(d, not00_n, lt00_n), lt(zero, itd))
    var rest_proof = _cases(d, d.hypothesis(h_rest), h_eq, eq_contra, h_neg, neg_contra)
    var pos_itd = _cases(d, tri, h_pos, d.hypothesis(h_pos), h_rest, rest_proof)
    var tp = _nat_term(rat, p, budget)
    var dp = _prove_nat_dom(d, frame, rat, p, budget)
    return _o5(d, frame, rat, tp, dp, itd, ditd, pos_p, pos_itd)


def _prove_rat_lt_true(d: Session, frame: Frame, rat: EliminationRational,
                       a: Rational, b: Rational, mut budget: Budget) raises LibError -> Step:
    # Requires a < b; proves T(a) < T(b).
    var diff = _rsub(b, a)
    var zero = rat.ops[_OP_ZERO]
    var lt = rat.ops[_OP_LT]
    var ta = encode_rational(rat, a, budget)
    var tb = encode_rational(rat, b, budget)
    var tdiff = encode_rational(rat, diff, budget)
    var dz = _dom_zero(d, frame, rat)
    var da = _prove_rat_dom(d, frame, rat, a, budget)
    var ddiff = _prove_rat_dom(d, frame, rat, diff, budget)
    var pos = _prove_rat_pos(d, frame, rat, diff, budget)
    var shifted = _o4(d, frame, rat, zero, dz, tdiff, ddiff, ta, da, pos)
    var lhs_eq = d.use(frame, rat.add_acu.unit_law.value(), [ta])
    var rhs_eq = dag_prove_rat_add(d, frame, rat, diff, a, budget)
    return _eq_subst_prop(d, frame, _rewrite_bin(d, frame, lt, lhs_eq, rhs_eq), shifted)


def _prop_eq_true(d: Session, frame: Frame, proof: Step) raises LibError -> Step:
    var p = proof.statement()
    var hp = d.assume(frame, p)
    var fwd = d.imp_intro(hp, d.truth(hp))
    var ht = d.assume(frame, d.true_())
    var bwd = d.imp_intro(ht, move_to(d, proof, ht))
    return equal_of_iff(d, iff_intro(d, fwd, bwd))


def _prop_eq_false(d: Session, frame: Frame, neg_proof: Step) raises LibError -> Step:
    # Given ¬P, prove P = False.
    var p = step_part(neg_proof, 0)
    var hp = d.assume(frame, p)
    var fwd = d.imp_intro(hp, _contradiction(d, move_to(d, neg_proof, hp), d.hypothesis(hp)))
    var hf = d.assume(frame, d.false_())
    var bwd = d.imp_intro(hf, d.false_elim(d.hypothesis(hf), p))
    return equal_of_iff(d, iff_intro(d, fwd, bwd))


def dag_prove_rat_nz(d: Session, frame: Frame, rat: EliminationRational,
                     a: Rational, mut budget: Budget) raises LibError -> Step:
    """Prove `¬(T(a) = 0)` for a nonzero rational `a`."""
    var zero = rat.ops[_OP_ZERO]
    var ta = encode_rational(rat, a, budget)
    var dz = _dom_zero(d, frame, rat)
    var da = _prove_rat_dom(d, frame, rat, a, budget)
    if _rgt(a, Rational(0)):
        return _lt_implies_ne_sym(d, frame, rat, zero, dz, ta, _prove_rat_pos(d, frame, rat, a, budget))
    var lt_a_0 = _prove_rat_lt_true(d, frame, rat, a, Rational(0), budget)
    return _lt_implies_ne(d, frame, rat, ta, da, zero, lt_a_0)


def dag_prove_rat_inv(d: Session, frame: Frame, rat: EliminationRational,
                      a: Rational, mut budget: Budget) raises LibError -> Step:
    """Prove `inv(T(a)) = T(1/a)` for nonzero rational `a`."""
    var inv_a: Rational
    try:
        inv_a = Rational(a.denominator(), a.numerator())
    except e:
        raise LibError(LibErrorKind.SHAPE, String("rational inverse: ", e))
    var ta = encode_rational(rat, a, budget)
    var tinv = encode_rational(rat, inv_a, budget)
    var da = _prove_rat_dom(d, frame, rat, a, budget)
    var nz = dag_prove_rat_nz(d, frame, rat, a, budget)
    var prod_one = dag_prove_rat_mul(d, frame, rat, a, inv_a, budget)
    return d.eq_sym(_inv_unique(d, frame, rat, ta, da, nz, tinv, prod_one, budget))


def _prove_int_exp(d: Session, frame: Frame, rat: EliminationRational,
                   n: Integer, mut budget: Budget) raises LibError -> Step:
    # Proves E(int_term(n)) for small integer n using E1, E2, E3 (via nat_add).
    _charge(budget)
    if n < Integer(0):
        var pos = _prove_int_exp(d, frame, rat, -n, budget)
        return d.imp_elim(d.use(frame, rat.laws[_L_E3], [_nat_term(rat, -n, budget)]), pos)
    var step = d.use(frame, rat.laws[_L_E1])
    var cur = Integer(0)
    while cur < n:
        _charge(budget)
        var tcur = _nat_term(rat, cur, budget)
        var next_e = _e2(d, frame, rat, tcur, step)
        var eq_next = _prove_nat_add(d, frame, rat, cur, Integer(1), budget)
        step = _eq_subst_prop(d, frame, _rewrite_in(d, frame, rat.ops[_OP_EXPONENT], eq_next), next_e)
        cur = _iadd(cur, Integer(1))
    return step


def dag_prove_rat_lt(d: Session, frame: Frame, rat: EliminationRational,
                     a: Rational, b: Rational, mut budget: Budget) raises LibError -> Step:
    """Prove `(T(a) < T(b)) = True` or `(T(a) < T(b)) = False`."""
    if _rlt(a, b):
        return _prop_eq_true(d, frame, _prove_rat_lt_true(d, frame, rat, a, b, budget))
    var ta = encode_rational(rat, a, budget)
    var tb = encode_rational(rat, b, budget)
    var da = _prove_rat_dom(d, frame, rat, a, budget)
    var db = _prove_rat_dom(d, frame, rat, b, budget)
    if a == b:
        var not_aa = _use_domain(d, frame, rat.laws[_L_O1], [ta], _dom_list(da))
        return _prop_eq_false(d, frame, not_aa)
    # b < a
    var lt_ba = _prove_rat_lt_true(d, frame, rat, b, a, budget)
    var h = d.assume(frame, rat.ops[_OP_LT](ta, tb))
    var da_h = _move_opt(d, da, h)
    var db_h = _move_opt(d, db, h)
    var lt_aa = _use_domain(d, h, rat.laws[_L_O2], [ta, tb, ta], _dom_list3(da_h, db_h, da_h),
                            [d.hypothesis(h), move_to(d, lt_ba, h)])
    var not_aa = _use_domain(d, h, rat.laws[_L_O1], [ta], _dom_list(da_h))
    var neg_ab = not_intro(d, h, _contradiction(d, not_aa, lt_aa))
    return _prop_eq_false(d, frame, neg_ab)


def dag_prove_rat_eq(d: Session, frame: Frame, rat: EliminationRational,
                     a: Rational, b: Rational, mut budget: Budget) raises LibError -> Step:
    """Prove `(T(a) = T(b)) = True` or `(T(a) = T(b)) = False`."""
    var ta = encode_rational(rat, a, budget)
    if a == b:
        return _prop_eq_true(d, frame, d.eq_refl(frame, ta))
    var tb = encode_rational(rat, b, budget)
    var da = _prove_rat_dom(d, frame, rat, a, budget)
    var db = _prove_rat_dom(d, frame, rat, b, budget)
    if _rlt(a, b):
        return _prop_eq_false(d, frame, _lt_implies_ne(d, frame, rat, ta, da, tb,
                                                       _prove_rat_lt_true(d, frame, rat, a, b, budget)))
    return _prop_eq_false(d, frame, _lt_implies_ne_sym(d, frame, rat, tb, db, ta,
                                                       _prove_rat_lt_true(d, frame, rat, b, a, budget)))


def dag_prove_rat_le(d: Session, frame: Frame, rat: EliminationRational,
                     a: Rational, b: Rational, mut budget: Budget) raises LibError -> Step:
    """Prove `(T(a) ≤ T(b)) = True` or `(T(a) ≤ T(b)) = False`."""
    var ta = encode_rational(rat, a, budget)
    var tb = encode_rational(rat, b, budget)
    var da = _prove_rat_dom(d, frame, rat, a, budget)
    var db = _prove_rat_dom(d, frame, rat, b, budget)
    var iff_step = _use_domain(d, frame, rat.laws[_L_O7], [ta, tb], _dom_list2(da, db))
    if _rle(a, b):
        var disj: Step
        if _rlt(a, b):
            disj = d.or_left(_prove_rat_lt_true(d, frame, rat, a, b, budget), ta == tb)
        else:
            disj = d.or_right(rat.ops[_OP_LT](ta, tb), d.eq_refl(frame, ta))
        return _prop_eq_true(d, frame, d.imp_elim(iff_right(d, iff_step), disj))
    # a > b: neither a < b nor a = b
    var h_le = d.assume(frame, rat.ops[_OP_LE](ta, tb))
    var disj = d.imp_elim(iff_left(d, move_to(d, iff_step, h_le)), d.hypothesis(h_le))
    var lt_ba = _prove_rat_lt_true(d, frame, rat, b, a, budget)
    var h_lt = d.assume(h_le, rat.ops[_OP_LT](ta, tb))
    var da_l = _move_opt(d, da, h_lt)
    var db_l = _move_opt(d, db, h_lt)
    var lt_aa = _use_domain(d, h_lt, rat.laws[_L_O2], [ta, tb, ta], _dom_list3(da_l, db_l, da_l),
                            [d.hypothesis(h_lt), move_to(d, lt_ba, h_lt)])
    var f_lt = _contradiction(d, _use_domain(d, h_lt, rat.laws[_L_O1], [ta], _dom_list(da_l)), lt_aa)
    var h_eq = d.assume(h_le, ta == tb)
    var ne_ab = _lt_implies_ne_sym(d, frame, rat, tb, db, ta, lt_ba)
    var f_eq = _contradiction(d, move_to(d, ne_ab, h_eq), d.hypothesis(h_eq))
    var neg_le = not_intro(d, h_le, _cases(d, disj, h_lt, f_lt, h_eq, f_eq))
    return _prop_eq_false(d, frame, neg_le)


def dag_prove_rat_pow(d: Session, frame: Frame, rat: EliminationRational,
                      a: Rational, k: Integer, mut budget: Budget) raises LibError -> Step:
    """Prove `pow(T(a), T(k)) = T(a^k)` for integer `k` (with `a != 0` when `k <= 0`)."""
    _charge(budget)
    var ta = encode_rational(rat, a, budget)
    var da = _prove_rat_dom(d, frame, rat, a, budget)
    var pow_op = rat.ops[_OP_POW]
    var times = rat.ops[_OP_MUL]
    if k == Integer(0):
        var nz = dag_prove_rat_nz(d, frame, rat, a, budget)
        return _use_domain(d, frame, rat.laws[_L_P1], [ta], _dom_list(da), [nz])
    if a == Rational(0):
        if k <= Integer(0):
            raise LibError(LibErrorKind.SHAPE, "zero raised to a nonpositive power does not fold")
        var ek = _prove_int_exp(d, frame, rat, k, budget)
        var pos_k = _prove_nat_pos(d, frame, rat, k, budget)
        var p3 = d.use(frame, rat.laws[_L_P3], [_nat_term(rat, k, budget)])
        return d.imp_elim(d.imp_elim(p3, ek), pos_k)
    if k < Integer(0):
        var pos = -k
        var tpos = _nat_term(rat, pos, budget)
        var epos = _prove_int_exp(d, frame, rat, pos, budget)
        var nz = dag_prove_rat_nz(d, frame, rat, a, budget)
        var lt_0_pos = _prove_nat_pos(d, frame, rat, pos, budget)
        var p4 = _use_domain(d, frame, rat.laws[_L_P4], [ta, tpos], _dom_list(da), [epos, nz, lt_0_pos])
        var pos_pow = dag_prove_rat_pow(d, frame, rat, a, pos, budget)
        var val_pos = Rational(1)
        var cur = Integer(0)
        while cur < pos:
            val_pos = _rmul(val_pos, a)
            cur = _iadd(cur, Integer(1))
        var inv_step = dag_prove_rat_inv(d, frame, rat, val_pos, budget)
        return d.eq_trans(d.eq_trans(p4, _rewrite_in(d, frame, rat.ops[_OP_INV], pos_pow)), inv_step)
    # k > 0, a != 0: iterate from 0 to k using P1 and P2.
    var nz = dag_prove_rat_nz(d, frame, rat, a, budget)
    var step = _use_domain(d, frame, rat.laws[_L_P1], [ta], _dom_list(da), [nz])
    var val = Rational(1)
    var cur = Integer(0)
    while cur < k:
        _charge(budget)
        var tcur = _nat_term(rat, cur, budget)
        var ecur = _prove_int_exp(d, frame, rat, cur, budget)
        var le_0_cur: Step
        var iff_le = _use_domain(d, frame, rat.laws[_L_O7], [rat.ops[_OP_ZERO], tcur],
                                 _dom_list2(_dom_zero(d, frame, rat), _prove_nat_dom(d, frame, rat, cur, budget)))
        if cur == Integer(0):
            le_0_cur = d.imp_elim(iff_right(d, iff_le),
                                  d.or_right(rat.ops[_OP_LT](rat.ops[_OP_ZERO], tcur), d.eq_refl(frame, rat.ops[_OP_ZERO])))
        else:
            le_0_cur = d.imp_elim(iff_right(d, iff_le),
                                  d.or_left(_prove_nat_pos(d, frame, rat, cur, budget), rat.ops[_OP_ZERO] == tcur))
        var p2 = _p2(d, frame, rat, ta, da, tcur, ecur, nz, le_0_cur)
        var eq_next = _prove_nat_add(d, frame, rat, cur, Integer(1), budget)
        var lhs_eq = _rewrite_bin(d, frame, pow_op, d.eq_refl(frame, ta), d.eq_sym(eq_next))
        var rhs_mul = d.eq_trans(_rewrite_bin(d, frame, times, d.eq_refl(frame, ta), step),
                                 dag_prove_rat_mul(d, frame, rat, a, val, budget))
        step = d.eq_trans(d.eq_trans(lhs_eq, p2), rhs_mul)
        val = _rmul(a, val)
        cur = _iadd(cur, Integer(1))
    return step


@fieldwise_init
struct _EquivKey(Equatable, Hashable, ImplicitlyCopyable):
    var ctx: UInt32
    var lhs: UInt32
    var rhs: UInt32

    def __eq__(self, other: Self) -> Bool:
        return self.ctx == other.ctx and self.lhs == other.lhs and self.rhs == other.rhs

    def __hash__[H: Hasher](self, mut hasher: H):
        self.ctx.__hash__(hasher)
        self.lhs.__hash__(hasher)
        self.rhs.__hash__(hasher)


struct ConversionEliminator(Movable):
    """Normalizes target expressions modulo eliminated ACU operators and exact rational literal kinds."""

    var acus: List[EliminationAcu]
    """Registered ACU operator eliminations and their target checked laws."""
    var rationals: List[EliminationRational]
    """Registered exact-rational literal eliminations and their target checked laws."""
    var _rat_values: Dict[UInt32, Tuple[Int, Rational]]
    var _non_rat_nodes: Dict[UInt32, Bool]
    var _rat_two_nodes: List[UInt32]
    var _rat_eq_heads: List[UInt32]
    var _norm_cache: Dict[UInt64, Step]
    var _equiv_cache: Dict[_EquivKey, Step]
    var _cache_session: UInt64
    var _cache_epoch: UInt32

    def __init__(out self, var acus: List[EliminationAcu] = List[EliminationAcu](),
                 var rationals: List[EliminationRational] = List[EliminationRational]()):
        """Initialize an eliminator with zero or more eliminated ACU and exact-rational entries.

        Args:
            acus: Eliminated ACU operators with their target checked laws.
            rationals: Eliminated exact-rational literal kinds with their target checked operations and laws.
        """
        var n_rat = len(rationals)
        self.acus = acus^
        self.rationals = rationals^
        self._rat_values = Dict[UInt32, Tuple[Int, Rational]]()
        self._non_rat_nodes = Dict[UInt32, Bool]()
        self._rat_two_nodes = List[UInt32](length=n_rat, fill=NONE)
        self._rat_eq_heads = List[UInt32](length=n_rat, fill=NONE)
        self._norm_cache = Dict[UInt64, Step]()
        self._equiv_cache = Dict[_EquivKey, Step]()
        self._cache_session = 0
        self._cache_epoch = 0

    def _sync_cache(mut self, d: Session):
        var sess = _address(d._state[])
        var epoch = d._state[].epoch
        if self._cache_session == 0:
            self._cache_session = sess
            self._cache_epoch = epoch
            return
        if self._cache_session != sess or self._cache_epoch != epoch:
            self._norm_cache.clear()
            self._equiv_cache.clear()
            self._non_rat_nodes.clear()
            self._rat_values.clear()
            for i in range(len(self._rat_two_nodes)):
                self._rat_two_nodes[i] = NONE
                self._rat_eq_heads[i] = NONE
            self._cache_session = sess
            self._cache_epoch = epoch

    def _rat_two_node(mut self, r_idx: Int) raises LibError -> UInt32:
        if self._rat_two_nodes[r_idx] == NONE:
            var one = self.rationals[r_idx].ops[_OP_ONE]
            self._rat_two_nodes[r_idx] = self.rationals[r_idx].ops[_OP_ADD](one, one).node()
        return self._rat_two_nodes[r_idx]

    def _rat_eq_head_node(mut self, d: Session, frame: Frame, r_idx: Int,
                          mut budget: Budget) raises LibError -> UInt32:
        if self._rat_eq_heads[r_idx] == NONE:
            var z = self.rationals[r_idx].ops[_OP_ZERO]
            var ev = view_at(d, frame, z == z, budget)
            if ev.kind() == TermView.APPLY:
                self._rat_eq_heads[r_idx] = ev.apply()[0].node()
        return self._rat_eq_heads[r_idx]

    def is_empty(self) -> Bool:
        """Report whether any ACU or literal elimination is configured.

        Returns:
            True when no eliminations are registered.
        """
        return len(self.acus) == 0 and len(self.rationals) == 0

    def find_rational(self, source_decl: UInt32) -> Int:
        """Find the index of an eliminated rational literal kind by its source declaration id.

        Args:
            source_decl: Source `DECL_LITERAL_KIND` id.

        Returns:
            Index in `self.rationals`, or -1 if absent.
        """
        for i in range(len(self.rationals)):
            if self.rationals[i].source_decl == source_decl:
                return i
        return -1

    def has_acu(self, source_decl: UInt32) -> Bool:
        """Report whether a source ACU declaration is eliminated by this eliminator.

        Args:
            source_decl: Source `DECL_ACU_OPERATOR` id.

        Returns:
            True if present.
        """
        for i in range(len(self.acus)):
            if self.acus[i].source_decl == source_decl:
                return True
        return False

    def encode_literal(mut self, source_decl: UInt32, q: Rational, mut budget: Budget) raises LibError -> Expr:
        """Encode a source rational literal into its canonical target expression and cache its rational value.

        Args:
            source_decl: Source `DECL_LITERAL_KIND` id.
            q: Exact rational value.
            budget: Work allowance.

        Returns:
            Canonical target expression `T(q)`.

        Raises:
            LibError: `NO_MATCH` if `source_decl` is not registered, or exhaustion.
        """
        var idx = self.find_rational(source_decl)
        if idx < 0:
            raise LibError(LibErrorKind.NO_MATCH, String("no rational eliminator for declaration ", source_decl))
        var expr = encode_rational(self.rationals[idx], q, budget)
        self._rat_values[expr.node()] = (idx, q.copy())
        return expr

    def _register_rat_expr(mut self, idx: Int, q: Rational, expr: Expr) raises LibError:
        var enode = expr.node()
        self._rat_values[enode] = (idx, q.copy())
        if enode in self._non_rat_nodes:
            _ = self._non_rat_nodes.pop(enode, False)

    def _decode_nat(self, d: Session, frame: Frame, rat: EliminationRational, two_node: UInt32,
                    expr: Expr, mut budget: Budget) raises LibError -> Optional[Integer]:
        _charge(budget)
        var enode = expr.node()
        var zero = rat.ops[_OP_ZERO]
        var one = rat.ops[_OP_ONE]
        var plus = rat.ops[_OP_ADD]
        var times = rat.ops[_OP_MUL]
        if enode == zero.node():
            return Integer(0)
        if enode == one.node():
            return Integer(1)
        if enode == two_node:
            return Integer(2)
        var v = view_at(d, frame, expr, budget)
        if v.kind() != TermView.APPLY:
            return None
        var head = v.apply()[0]
        ref args = v.apply()[1]
        if len(args) != 2:
            return None
        if head.node() == times.node() and args[0].node() == two_node:
            var q = self._decode_nat(d, frame, rat, two_node, args[1], budget)
            if q and q.value() >= Integer(2):
                return _imul(Integer(2), q.value())
            return None
        if head.node() == plus.node() and args[1].node() == one.node():
            var lv = view_at(d, frame, args[0], budget)
            if lv.kind() == TermView.APPLY:
                var lhead = lv.apply()[0]
                ref largs = lv.apply()[1]
                if len(largs) == 2 and lhead.node() == times.node() and largs[0].node() == two_node:
                    var q = self._decode_nat(d, frame, rat, two_node, largs[1], budget)
                    if q and q.value() >= Integer(1):
                        return _iadd(_imul(Integer(2), q.value()), Integer(1))
        return None

    def _decode_int(self, d: Session, frame: Frame, rat: EliminationRational, two_node: UInt32,
                    expr: Expr, mut budget: Budget) raises LibError -> Optional[Integer]:
        _charge(budget)
        var v = view_at(d, frame, expr, budget)
        if v.kind() == TermView.APPLY:
            var head = v.apply()[0]
            ref args = v.apply()[1]
            if len(args) == 1 and head.node() == rat.ops[_OP_NEG].node():
                var n = self._decode_nat(d, frame, rat, two_node, args[0], budget)
                if n and n.value() > Integer(0):
                    return -n.value()
                return None
        return self._decode_nat(d, frame, rat, two_node, expr, budget)

    def _decode_rat(self, d: Session, frame: Frame, rat: EliminationRational, two_node: UInt32,
                    expr: Expr, mut budget: Budget) raises LibError -> Optional[Rational]:
        _charge(budget)
        var v = view_at(d, frame, expr, budget)
        if v.kind() == TermView.APPLY:
            var head = v.apply()[0]
            ref args = v.apply()[1]
            if len(args) == 2 and head.node() == rat.ops[_OP_MUL].node():
                var rv = view_at(d, frame, args[1], budget)
                if rv.kind() == TermView.APPLY:
                    var rhead = rv.apply()[0]
                    ref rargs = rv.apply()[1]
                    if len(rargs) == 1 and rhead.node() == rat.ops[_OP_INV].node():
                        var p = self._decode_int(d, frame, rat, two_node, args[0], budget)
                        var den = self._decode_nat(d, frame, rat, two_node, rargs[0], budget)
                        if p and den and den.value() > Integer(1):
                            if _gcd(p.value(), den.value()) == Integer(1):
                                try:
                                    return Rational(p.value(), den.value())
                                except _:
                                    return None
                        return None
        var ip = self._decode_int(d, frame, rat, two_node, expr, budget)
        if ip:
            return Rational(ip.value())
        return None

    def _rational_of(mut self, d: Session, frame: Frame, expr: Expr,
                     mut budget: Budget) raises LibError -> Optional[Tuple[Int, Rational]]:
        self._sync_cache(d)
        var enode = expr.node()
        var cached = self._rat_values.get(enode)
        if cached:
            return cached.value().copy()
        if enode in self._non_rat_nodes:
            return None
        for idx in range(len(self.rationals)):
            var two_node = self._rat_two_node(idx)
            var q = self._decode_rat(d, frame, self.rationals[idx], two_node, expr, budget)
            if q:
                self._register_rat_expr(idx, q.value(), expr)
                return (idx, q.value().copy())
        self._non_rat_nodes[enode] = True
        return None

    def _flatten_acu_right(mut self, d: Session, frame: Frame, acu: AcuLaws, expr: Expr,
                           mut budget: Budget) raises LibError -> Tuple[Step, List[Expr]]:
        # Prove `expr = op(e_0, op(e_1, ... e_{k-1}))` stopping at any canonical rational literal leaf!
        _charge(budget)
        var rv = self._rational_of(d, frame, expr, budget)
        if rv:
            return (d.eq_refl(frame, expr), [expr])
        var v = view_at(d, frame, expr, budget)
        var op = acu.operator
        if v.kind() != TermView.APPLY or v.apply()[0].node() != op.node() or len(v.apply()[1]) != 2:
            return (d.eq_refl(frame, expr), [expr])
        var lhs = v.apply()[1][0]
        var rhs = v.apply()[1][1]
        var fl = self._flatten_acu_right(d, frame, acu, lhs, budget)
        var fr = self._flatten_acu_right(d, frame, acu, rhs, budget)
        var step = _rewrite_bin(d, frame, op, fl[0], fr[0])
        var items = fl[1].copy()
        var right_items = fr[1].copy()
        # Combine right-associated `fl` with right-associated `fr`:
        # If `len(fl) == 1`, `op(a, fr_rhs)` is already right-associated!
        if len(items) == 1:
            items.extend(right_items^)
            return (step, items^)
        # Otherwise, right-associate `op(op(a_0, rest_l), right_spine)`:
        var cur_step = step
        var cur_l = items.copy()
        var right_spine = step_part(fr[0], 1)
        # Re-associate iteratively by peeling from left:
        # `op(op(a, b), c) = op(a, op(b, c))`, then recurse on `op(b, c)`!
        var built_step = self._append_right_spine(d, frame, acu, cur_l, right_spine, budget)
        cur_step = d.eq_trans(cur_step, built_step)
        items.extend(right_items^)
        return (cur_step, items^)

    def _build_right_spine(self, op: Expr, items: List[Expr], start: Int = 0) raises LibError -> Expr:
        var res = items[len(items) - 1]
        for i in range(len(items) - 2, start - 1, -1):
            res = op(items[i], res)
        return res

    def _append_right_spine(self, d: Session, frame: Frame, acu: AcuLaws,
                            left_items: List[Expr], right_spine: Expr,
                            mut budget: Budget) raises LibError -> Step:
        # Proves `op(right_spine(left_items), right_spine) = right_spine(left_items ++ right_spine)`.
        _charge(budget)
        var op = acu.operator
        if len(left_items) == 1:
            return d.eq_refl(frame, op(left_items[0], right_spine))
        var head = left_items[0]
        var tail = List[Expr](capacity=len(left_items) - 1)
        for i in range(1, len(left_items)):
            tail.append(left_items[i])
        var tail_spine = self._build_right_spine(op, tail)
        var assoc = d.use(frame, acu.associativity, [head, tail_spine, right_spine])
        var rec = self._append_right_spine(d, frame, acu, tail, right_spine, budget)
        return d.eq_trans(assoc, _rewrite_bin(d, frame, op, d.eq_refl(frame, head), rec))

    def _swap_adjacent(self, d: Session, frame: Frame, acu: AcuLaws,
                       items: List[Expr], idx: Int, mut budget: Budget) raises LibError -> Step:
        # Proves `spine(items) = spine(items with idx and idx+1 swapped)`.
        _charge(budget)
        var op = acu.operator
        var a = items[idx]
        var b = items[idx + 1]
        var local_eq: Step
        if idx + 2 == len(items):
            local_eq = d.use(frame, acu.commutativity, [a, b])
        else:
            var tail = self._build_right_spine(op, items, idx + 2)
            # op(a, op(b, tail)) = op(op(a, b), tail) = op(op(b, a), tail) = op(b, op(a, tail))
            var s1 = d.eq_sym(d.use(frame, acu.associativity, [a, b, tail]))
            var s2 = _rewrite_bin(d, frame, op, d.use(frame, acu.commutativity, [a, b]), d.eq_refl(frame, tail))
            var s3 = d.use(frame, acu.associativity, [b, a, tail])
            local_eq = d.eq_trans(d.eq_trans(s1, s2), s3)
        var out = local_eq
        for k in range(idx - 1, -1, -1):
            out = _rewrite_bin(d, frame, op, d.eq_refl(frame, items[k]), out)
        return out

    def _drop_unit_at(self, d: Session, frame: Frame, acu: AcuLaws,
                      items: List[Expr], idx: Int, mut budget: Budget) raises LibError -> Step:
        # Given `len(items) >= 2` and `items[idx] == unit`, proves `spine(items) = spine(items without idx)`.
        _charge(budget)
        var op = acu.operator
        var unit_law = acu.unit_law.value()
        var local_eq: Step
        if idx + 1 == len(items):
            # Last element is unit: `op(prev, unit) = op(unit, prev) = prev` at position `idx - 1`!
            var prev = items[idx - 1]
            var u = items[idx]
            local_eq = d.eq_trans(d.use(frame, acu.commutativity, [prev, u]), d.use(frame, unit_law, [prev]))
            var out = local_eq
            for k in range(idx - 2, -1, -1):
                out = _rewrite_bin(d, frame, op, d.eq_refl(frame, items[k]), out)
            return out
        var rest = self._build_right_spine(op, items, idx + 1)
        local_eq = d.use(frame, unit_law, [rest])
        var out = local_eq
        for k in range(idx - 1, -1, -1):
            out = _rewrite_bin(d, frame, op, d.eq_refl(frame, items[k]), out)
        return out

    def _normalize_acu(mut self, d: Session, frame: Frame, acu: AcuLaws, rat_idx: Int, is_mul: Bool,
                       cur_step: Step, mut budget: Budget) raises LibError -> Step:
        # Literal-aware ACU normalization matching `checker_engine._acu_step` (without ever breaking `T(q)` leaves!).
        var op = acu.operator
        var flat = self._flatten_acu_right(d, frame, acu, step_part(cur_step, 1), budget)
        var step = d.eq_trans(cur_step, flat[0])
        var items = flat[1].copy()
        # Step 1: If this operator is bound to a rational kind's add/mul, pull all rational leaves to the front and fold!
        if rat_idx >= 0 and len(items) >= 2:
            var lit_count = 0
            var i = 0
            while i < len(items):
                var rv = self._rational_of(d, frame, items[i], budget)
                if rv and rv.value()[0] == rat_idx:
                    # Bubble `items[i]` left to position `lit_count`
                    var pos = i
                    while pos > lit_count:
                        step = d.eq_trans(step, self._swap_adjacent(d, frame, acu, items, pos - 1, budget))
                        var tmp = items[pos - 1]
                        items[pos - 1] = items[pos]
                        items[pos] = tmp
                        pos -= 1
                    lit_count += 1
                i += 1
            # Fold `items[0..lit_count]` pairwise from the front!
            if lit_count >= 2:
                var rat = self.rationals[rat_idx].copy()
                while lit_count >= 2:
                    var q0 = self._rational_of(d, frame, items[0], budget).value()[1]
                    var q1 = self._rational_of(d, frame, items[1], budget).value()[1]
                    var q_next = _rmul(q0, q1) if is_mul else _radd(q0, q1)
                    var pair_eq = (
                        dag_prove_rat_mul(d, frame, rat, q0, q1, budget) if is_mul
                        else dag_prove_rat_add(d, frame, rat, q0, q1, budget)
                    )
                    var folded = step_part(pair_eq, 1)
                    self._register_rat_expr(rat_idx, q_next, folded)
                    if len(items) == 2:
                        step = d.eq_trans(step, pair_eq)
                        items = [folded]
                    else:
                        var rest = self._build_right_spine(op, items, 2)
                        var s_assoc = d.eq_sym(d.use(frame, acu.associativity, [items[0], items[1], rest]))
                        var s_fold = _rewrite_bin(d, frame, op, pair_eq, d.eq_refl(frame, rest))
                        step = d.eq_trans(d.eq_trans(step, s_assoc), s_fold)
                        var next_items = List[Expr](capacity=len(items) - 1)
                        next_items.append(folded)
                        for k in range(2, len(items)):
                            next_items.append(items[k])
                        items = next_items^
                    lit_count -= 1
        # Step 2: Drop any ACU unit items while `len(items) >= 2`.
        if acu.unit:
            var u_node = acu.unit.value().node()
            var idx = 0
            while idx < len(items) and len(items) >= 2:
                if items[idx].node() == u_node:
                    step = d.eq_trans(step, self._drop_unit_at(d, frame, acu, items, idx, budget))
                    var next_items = List[Expr](capacity=len(items) - 1)
                    for k in range(len(items)):
                        if k != idx:
                            next_items.append(items[k])
                    items = next_items^
                else:
                    idx += 1
        # Step 3: Bubble-sort remaining items by alpha-invariant structural order `compare` (never interning order)!
        var n = len(items)
        for i in range(n):
            var swapped = False
            for j in range(0, n - 1 - i):
                if compare(d, items[j], items[j + 1]) > 0:
                    step = d.eq_trans(step, self._swap_adjacent(d, frame, acu, items, j, budget))
                    var tmp = items[j]
                    items[j] = items[j + 1]
                    items[j + 1] = tmp
                    swapped = True
            if not swapped:
                break
        return step

    def normalize(mut self, d: Session, frame: Frame, expr: Expr,
                  mut budget: Budget) raises LibError -> Step:
        """Prove `frame ⊢ expr = NF(expr)` on a `Session`.

        Args:
            d: Target session.
            frame: Proof frame.
            expr: Target expression.
            budget: Work allowance.

        Returns:
            Checked equality step `frame ⊢ expr = NF(expr)`.

        Raises:
            LibError: On invalid handles or exhaustion.
        """
        _charge(budget)
        if self.is_empty():
            return d.eq_refl(frame, expr)
        self._sync_cache(d)
        var ctx = frame.context()
        var enode = expr.node()
        var cache_key = (UInt64(ctx) << 32) | UInt64(enode)
        var cached = self._norm_cache.get(cache_key)
        if cached:
            return cached.value()
        var res = self._normalize_uncached(d, frame, expr, budget)
        self._norm_cache[cache_key] = res
        return res

    def _normalize_uncached(mut self, d: Session, frame: Frame, expr: Expr,
                            mut budget: Budget) raises LibError -> Step:
        # Canonical rational literals `T(q)` are atomic normal forms!
        if len(self.rationals) > 0:
            var existing_lit = self._rational_of(d, frame, expr, budget)
            if existing_lit:
                return d.eq_refl(frame, expr)
        var v = view_at(d, frame, expr, budget)
        var kind = v.kind()
        if kind == TermView.CONSTANT or kind == TermView.LOCAL or kind == TermView.LITERAL:
            return d.eq_refl(frame, expr)
        if kind == TermView.LAMBDA:
            var opened = open_binder_at(d, frame, expr, "_ce_b", budget, internal=True)
            var body_eq = self.normalize(d, opened[0], opened[2], budget)
            var abs_eq = d.eq_abstract(opened[0], body_eq)
            return d.convert(abs_eq, expr == step_part(abs_eq, 1))
        if kind != TermView.APPLY:
            return d.eq_refl(frame, expr)
        var head = v.apply()[0]
        ref args = v.apply()[1]
        if len(args) >= 1 and view_at(d, frame, head, budget).kind() == TermView.LAMBDA:
            var reduced = _open_binder_with(d, frame, head, args[0], budget)
            if len(args) > 1:
                var tail = List[Expr](capacity=len(args) - 1)
                for i in range(1, len(args)):
                    tail.append(args[i])
                reduced = d.apply_at(frame, reduced, tail)
            var beta_eq = d.convert(d.eq_refl(frame, expr), expr == reduced)
            return d.eq_trans(beta_eq, self.normalize(d, frame, reduced, budget))
        var head_eq = self.normalize(d, frame, head, budget)
        var arg_eqs = List[Step](capacity=len(args))
        var changed = step_part(head_eq, 1).node() != head.node()
        for arg in args:
            var ae = self.normalize(d, frame, arg, budget)
            if step_part(ae, 1).node() != arg.node():
                changed = True
            arg_eqs.append(ae)
        var cur_step = d.congruence(head_eq, arg_eqs) if changed else d.eq_refl(frame, expr)
        var cur_head = step_part(head_eq, 1)
        var cur_head_node = cur_head.node()
        var cur_args = List[Expr](capacity=len(arg_eqs))
        for ae in arg_eqs:
            cur_args.append(step_part(ae, 1))
        # Apply literal-aware ACU normalization if `cur_head` is an eliminated ACU operator!
        if len(cur_args) == 2:
            for i in range(len(self.acus)):
                if cur_head_node == self.acus[i].laws.operator.node():
                    var acu = self.acus[i].laws.copy()
                    var rat_idx = -1
                    var is_mul = False
                    for r_idx in range(len(self.rationals)):
                        if cur_head_node == self.rationals[r_idx].ops[_OP_ADD].node():
                            rat_idx = r_idx
                            is_mul = False
                            break
                        if cur_head_node == self.rationals[r_idx].ops[_OP_MUL].node():
                            rat_idx = r_idx
                            is_mul = True
                            break
                    return self._normalize_acu(d, frame, acu, rat_idx, is_mul, cur_step, budget)
        # Apply exact-rational unary/binary folding (`neg`, `inv`, `pow`, `lt`, `le`, `=`)!
        if len(cur_args) == 1:
            for r_idx in range(len(self.rationals)):
                if cur_head_node == self.rationals[r_idx].ops[_OP_NEG].node():
                    var rv = self._rational_of(d, frame, cur_args[0], budget)
                    if rv and rv.value()[0] == r_idx:
                        var rat = self.rationals[r_idx].copy()
                        var f = dag_prove_rat_neg(d, frame, rat, rv.value()[1], budget)
                        self._register_rat_expr(r_idx, -rv.value()[1], step_part(f, 1))
                        return d.eq_trans(cur_step, f)
                elif cur_head_node == self.rationals[r_idx].ops[_OP_INV].node():
                    var rv = self._rational_of(d, frame, cur_args[0], budget)
                    if rv and rv.value()[0] == r_idx and rv.value()[1] != Rational(0):
                        var rat = self.rationals[r_idx].copy()
                        var f = dag_prove_rat_inv(d, frame, rat, rv.value()[1], budget)
                        try:
                            var qinv = Rational(rv.value()[1].denominator(), rv.value()[1].numerator())
                            self._register_rat_expr(r_idx, qinv, step_part(f, 1))
                        except _:
                            pass
                        return d.eq_trans(cur_step, f)
        elif len(cur_args) == 2:
            for r_idx in range(len(self.rationals)):
                if cur_head_node == self.rationals[r_idx].ops[_OP_POW].node():
                    var la = self._rational_of(d, frame, cur_args[0], budget)
                    var lb = self._rational_of(d, frame, cur_args[1], budget)
                    if la and lb and la.value()[0] == r_idx and lb.value()[0] == r_idx:
                        if lb.value()[1].denominator() == Integer(1):
                            var k = lb.value()[1].numerator()
                            if la.value()[1] != Rational(0) or k > Integer(0):
                                var rat = self.rationals[r_idx].copy()
                                var f = dag_prove_rat_pow(d, frame, rat, la.value()[1], k, budget)
                                return d.eq_trans(cur_step, f)
                elif cur_head_node == self.rationals[r_idx].ops[_OP_LT].node():
                    var la = self._rational_of(d, frame, cur_args[0], budget)
                    var lb = self._rational_of(d, frame, cur_args[1], budget)
                    if la and lb and la.value()[0] == r_idx and lb.value()[0] == r_idx:
                        var rat = self.rationals[r_idx].copy()
                        return d.eq_trans(cur_step, dag_prove_rat_lt(d, frame, rat, la.value()[1], lb.value()[1], budget))
                elif cur_head_node == self.rationals[r_idx].ops[_OP_LE].node():
                    var la = self._rational_of(d, frame, cur_args[0], budget)
                    var lb = self._rational_of(d, frame, cur_args[1], budget)
                    if la and lb and la.value()[0] == r_idx and lb.value()[0] == r_idx:
                        var rat = self.rationals[r_idx].copy()
                        return d.eq_trans(cur_step, dag_prove_rat_le(d, frame, rat, la.value()[1], lb.value()[1], budget))
                elif self._is_rat_eq_head(d, frame, r_idx, cur_head_node, budget):
                    # Check primitive equality on rational literals (`T(a) = T(b)` -> `True`/`False`).
                    var la = self._rational_of(d, frame, cur_args[0], budget)
                    var lb = self._rational_of(d, frame, cur_args[1], budget)
                    if la and lb and la.value()[0] == r_idx and lb.value()[0] == r_idx:
                        var rat = self.rationals[r_idx].copy()
                        return d.eq_trans(cur_step, dag_prove_rat_eq(d, frame, rat, la.value()[1], lb.value()[1], budget))
        return cur_step

    def _is_rat_eq_head(mut self, d: Session, frame: Frame, r_idx: Int, head_node: UInt32,
                        mut budget: Budget) raises LibError -> Bool:
        var eq_head = self._rat_eq_head_node(d, frame, r_idx, budget)
        return eq_head != NONE and eq_head == head_node

    def _is_elim_head(mut self, d: Session, frame: Frame, head: Expr, arity: Int,
                      mut budget: Budget) raises LibError -> Bool:
        var hn = head.node()
        if arity == 2:
            for i in range(len(self.acus)):
                if hn == self.acus[i].laws.operator.node():
                    return True
        if len(self.rationals) > 0:
            for i in range(len(self.rationals)):
                if arity == 1 and (hn == self.rationals[i].ops[_OP_NEG].node() or hn == self.rationals[i].ops[_OP_INV].node()):
                    return True
                if arity == 2 and (
                    hn == self.rationals[i].ops[_OP_ADD].node()
                    or hn == self.rationals[i].ops[_OP_MUL].node()
                    or hn == self.rationals[i].ops[_OP_POW].node()
                    or hn == self.rationals[i].ops[_OP_LT].node()
                    or hn == self.rationals[i].ops[_OP_LE].node()
                    or self._is_rat_eq_head(d, frame, i, hn, budget)
                ):
                    return True
        return False

    def _is_acu_head(self, head: Expr) raises LibError -> Bool:
        var hn = head.node()
        for i in range(len(self.acus)):
            if hn == self.acus[i].laws.operator.node():
                return True
        return False

    def _is_rat_head(self, head: Expr) raises LibError -> Bool:
        var hn = head.node()
        for i in range(len(self.rationals)):
            ref rat = self.rationals[i]
            if (
                hn == rat.ops[_OP_ZERO].node()
                or hn == rat.ops[_OP_ONE].node()
                or hn == rat.ops[_OP_ADD].node()
                or hn == rat.ops[_OP_MUL].node()
                or hn == rat.ops[_OP_NEG].node()
                or hn == rat.ops[_OP_INV].node()
                or hn == rat.ops[_OP_POW].node()
            ):
                return True
        return False

    def _could_fold_rat(self, d: Session, frame: Frame, expr: Expr,
                        mut budget: Budget) raises LibError -> Bool:
        if len(self.rationals) == 0:
            return False
        if self._is_rat_head(expr):
            return True
        var v = view_at(d, frame, expr, budget)
        if v.kind() == TermView.APPLY:
            return self._is_rat_head(v.apply()[0])
        return False

    def _can_lockstep_apply(mut self, d: Session, frame: Frame, head: Expr,
                            al: List[Expr], ar: List[Expr], mut budget: Budget) raises LibError -> Bool:
        if not self._is_elim_head(d, frame, head, len(al), budget):
            return True
        if self._is_acu_head(head):
            return False
        # Non-ACU rational head (`neg`, `inv`, `pow`, `lt`, `le`, `=`): can only fold at root if all args of
        # either side are rational-headed expressions; otherwise lockstep preserves binders and avoids redundant work.
        var l_all = True
        for a in al:
            if not self._could_fold_rat(d, frame, a, budget):
                l_all = False
                break
        if l_all:
            return False
        var r_all = True
        for a in ar:
            if not self._could_fold_rat(d, frame, a, budget):
                r_all = False
                break
        return not r_all

    def prove_equiv(mut self, d: Session, frame: Frame, lhs: Expr, rhs: Expr,
                    mut budget: Budget) raises LibError -> Step:
        """Prove `frame ⊢ lhs = rhs` on a `Session`.

        Args:
            d: Target session.
            frame: Proof frame.
            lhs: Left-hand target expression.
            rhs: Right-hand target expression.
            budget: Work allowance.

        Returns:
            Checked equality step `frame ⊢ lhs = rhs`.

        Raises:
            LibError: On non-convertible normal forms or exhaustion.
        """
        _charge(budget)
        var ln = lhs.node()
        var rn = rhs.node()
        if ln == rn:
            return d.eq_refl(frame, lhs)
        self._sync_cache(d)
        var key = _EquivKey(frame.context(), ln, rn)
        var cached = self._equiv_cache.get(key)
        if cached:
            return cached.value()
        var res = self._prove_equiv_uncached(d, frame, lhs, rhs, budget)
        self._equiv_cache[key] = res
        return res

    def _prove_equiv_uncached(mut self, d: Session, frame: Frame, lhs: Expr, rhs: Expr,
                              mut budget: Budget) raises LibError -> Step:
        var vl = view_at(d, frame, lhs, budget)
        var vr = view_at(d, frame, rhs, budget)
        if vl.kind() == TermView.LAMBDA and vr.kind() == TermView.LAMBDA:
            if vl.lambda_()[0].node() == vr.lambda_()[0].node():
                var opened = open_binder_at(d, frame, lhs, "_ce_b", budget, internal=True)
                var body_r = _open_binder_with(d, opened[0], rhs, opened[1], budget)
                var body_eq = self.prove_equiv(d, opened[0], opened[2], body_r, budget)
                var abs_eq = d.eq_abstract(opened[0], body_eq)
                return d.convert(abs_eq, lhs == rhs)
        if vl.kind() == TermView.APPLY and vr.kind() == TermView.APPLY:
            var hl = vl.apply()[0]
            var hr = vr.apply()[0]
            ref al = vl.apply()[1]
            ref ar = vr.apply()[1]
            if hl.node() == hr.node() and len(al) == len(ar) and self._can_lockstep_apply(d, frame, hl, al, ar, budget):
                var arg_eqs = List[Step](capacity=len(al))
                for i in range(len(al)):
                    arg_eqs.append(self.prove_equiv(d, frame, al[i], ar[i], budget))
                return d.congruence(d.eq_refl(frame, hl), arg_eqs)
        var nl = self.normalize(d, frame, lhs, budget)
        var nr = self.normalize(d, frame, rhs, budget)
        var n_left = step_part(nl, 1)
        var n_right = step_part(nr, 1)
        var mid = d.convert(d.eq_refl(frame, n_left), n_left == n_right)
        return d.eq_trans(d.eq_trans(nl, mid), d.eq_sym(nr))

    def convert_step(mut self, d: Session, frame: Frame, step: Step, target_prop: Expr,
                     mut budget: Budget) raises LibError -> Step:
        """Convert a checked step to an equivalent proposition on a `Session`.

        Args:
            d: Target session.
            frame: Proof frame.
            step: Checked step concluding `P`.
            target_prop: Target proposition `Q` equivalent to `P`.
            budget: Work allowance.

        Returns:
            Checked step concluding `Q`.

        Raises:
            LibError: If `P` and `Q` are not equivalent or on exhaustion.
        """
        var src = step.statement()
        if src.node() == target_prop.node():
            return step
        if self.is_empty():
            return d.convert(step, target_prop)
        var eq_step = self.prove_equiv(d, frame, src, target_prop, budget)
        return _eq_subst_prop(d, frame, eq_step, step)

