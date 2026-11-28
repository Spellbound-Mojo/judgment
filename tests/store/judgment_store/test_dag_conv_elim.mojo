"""Unit tests for checked ACU + ExactRational conversion elimination (`_dag_conv_elim` and `reuse_eliminated`)."""
from std.testing import TestSuite, assert_equal, assert_true
from std.time import perf_counter_ns
from apn_mojo import Integer, Rational
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp, LiteralValue
from judgment_shell import (
    AcuLaws, ConversionEliminator, EliminationAcu, EliminationRational, Expr, Fact, LibError, LibErrorKind, Session,
    Snapshot, TypeExpr, arrow, encode_rational, exists, forall, iff, implies, interpretation_members, lambda_, shared_base,
)
from judgment_shell._dag_conv_elim import (
    dag_prove_rat_add, dag_prove_rat_eq, dag_prove_rat_inv, dag_prove_rat_le, dag_prove_rat_lt,
    dag_prove_rat_mul, dag_prove_rat_neg, dag_prove_rat_pow,
)
from judgment_shell._dag_replay import _lift_to_step, _replay_unfold
from judgment_shell._dag_views import view_at
from judgment_store import TypeImage, reuse_batch_eliminated, reuse_eliminated
from store.judgment_store.dag_interpret_fixture import _core
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_LITERAL_KIND


struct _RatModel(Movable):
    var d: Session
    var t: TypeExpr
    var real: Expr
    var zero: Expr
    var one: Expr
    var add: Expr
    var mul: Expr
    var neg: Expr
    var inv: Expr
    var pow: Expr
    var exp: Expr
    var lt: Expr
    var le: Expr
    var add_laws: List[Fact]
    var mul_laws: List[Fact]
    var rat_laws: List[Fact]

    def __init__(out self, var d: Session, prefix: String) raises:
        var t = d.declare_type(String(prefix, ".R"))
        var unary = arrow(t, t)
        var binary = arrow(t, unary)
        var pred = arrow(t, d.prop_type())
        var rel = arrow(t, pred)
        var real = d.symbol(String(prefix, ".real"), pred)
        var zero = d.symbol(String(prefix, ".zero"), t)
        var one = d.symbol(String(prefix, ".one"), t)
        var add = d.symbol(String(prefix, ".add"), binary)
        var mul = d.symbol(String(prefix, ".mul"), binary)
        var neg = d.symbol(String(prefix, ".neg"), unary)
        var inv = d.symbol(String(prefix, ".inv"), unary)
        var pow = d.symbol(String(prefix, ".pow"), binary)
        var exp = d.symbol(String(prefix, ".exp"), pred)
        var lt = d.symbol(String(prefix, ".lt"), rel)
        var le = d.symbol(String(prefix, ".le"), rel)
        var x = d.bound_var("x", t)
        var y = d.bound_var("y", t)
        var z = d.bound_var("z", t)
        var add_laws: List[Fact] = [
            d.axiom(String(prefix, ".add.assoc"), forall(x, forall(y, forall(z, add(add(x, y), z) == add(x, add(y, z)))))),
            d.axiom(String(prefix, ".add.comm"), forall(x, forall(y, add(x, y) == add(y, x)))),
            d.axiom(String(prefix, ".add.unit"), forall(x, add(zero, x) == x)),
        ]
        var mul_laws: List[Fact] = [
            d.axiom(String(prefix, ".mul.assoc"), forall(x, forall(y, forall(z, mul(mul(x, y), z) == mul(x, mul(y, z)))))),
            d.axiom(String(prefix, ".mul.comm"), forall(x, forall(y, mul(x, y) == mul(y, x)))),
            d.axiom(String(prefix, ".mul.unit"), forall(x, mul(one, x) == x)),
        ]
        var stmts: List[Expr] = [
            real(zero),
            real(one),
            forall(x, forall(y, implies(real(x), implies(real(y), real(add(x, y)))))),
            forall(x, forall(y, implies(real(x), implies(real(y), real(mul(x, y)))))),
            forall(x, implies(real(x), real(neg(x)))),
            forall(x, implies(real(x), add(x, neg(x)) == zero)),
            forall(x, forall(y, forall(z, implies(real(x), implies(real(y), implies(real(z), mul(x, add(y, z)) == add(mul(x, y), mul(x, z)))))))),
            forall(x, implies(real(x), ~lt(x, x))),
            forall(x, forall(y, forall(z, implies(real(x), implies(real(y), implies(real(z), implies(lt(x, y), implies(lt(y, z), lt(x, z))))))))),
            forall(x, forall(y, implies(real(x), implies(real(y), lt(x, y) | ((x == y) | lt(y, x)))))),
            forall(x, forall(y, forall(z, implies(real(x), implies(real(y), implies(real(z), implies(lt(x, y), lt(add(x, z), add(y, z))))))))),
            forall(x, forall(y, implies(real(x), implies(real(y), implies(lt(zero, x), implies(lt(zero, y), lt(zero, mul(x, y)))))))),
            lt(zero, one),
            forall(x, forall(y, implies(real(x), implies(real(y), iff(le(x, y), lt(x, y) | (x == y)))))),
            forall(x, implies(real(x), implies(~(x == zero), real(inv(x))))),
            forall(x, implies(real(x), implies(~(x == zero), mul(x, inv(x)) == one))),
            exp(zero),
            forall(x, implies(exp(x), exp(add(x, one)))),
            forall(x, implies(exp(x), exp(neg(x)))),
            forall(x, implies(exp(x), real(x))),
            forall(x, implies(real(x), implies(~(x == zero), pow(x, zero) == one))),
            forall(x, forall(y, implies(real(x), implies(exp(y), implies(~(x == zero), implies(le(zero, y), pow(x, add(y, one)) == mul(x, pow(x, y)))))))),
            forall(x, implies(exp(x), implies(lt(zero, x), pow(zero, x) == zero))),
            forall(x, forall(y, implies(real(x), implies(exp(y), implies(~(x == zero), implies(lt(zero, y), pow(x, neg(y)) == inv(pow(x, y)))))))),
        ]
        var rat_laws = List[Fact](capacity=24)
        for i in range(len(stmts)):
            rat_laws.append(d.axiom(String(prefix, ".law", i), stmts[i]))
        self.d = d^
        self.t = t
        self.real = real
        self.zero = zero
        self.one = one
        self.add = add
        self.mul = mul
        self.neg = neg
        self.inv = inv
        self.pow = pow
        self.exp = exp
        self.lt = lt
        self.le = le
        self.add_laws = add_laws^
        self.mul_laws = mul_laws^
        self.rat_laws = rat_laws^

    def ops(self) -> List[Expr]:
        return [self.zero, self.one, self.add, self.mul, self.neg, self.inv, self.pow, self.exp, self.lt, self.le]

    def bindings(self) -> List[Tuple[LiteralOp, Expr]]:
        var ops = self.ops()
        var out = List[Tuple[LiteralOp, Expr]](capacity=10)
        for i in range(10):
            out.append((LiteralOp(UInt8(i)), ops[i]))
        return out^

    def law_pairs(self) -> List[Tuple[LiteralLaw, Fact]]:
        var sizes = [7, 7, 2, 4, 4]
        var out = List[Tuple[LiteralLaw, Fact]](capacity=24)
        var k = 0
        for fam in range(len(sizes)):
            for num in range(1, sizes[fam] + 1):
                out.append((LiteralLaw(UInt8(fam), UInt8(num)), self.rat_laws[k]))
                k += 1
        return out^

    def add_acu(self) -> AcuLaws:
        return AcuLaws(self.add, List[TypeExpr](), self.zero, self.add_laws[0], self.add_laws[1], self.add_laws[2])

    def mul_acu(self) -> AcuLaws:
        return AcuLaws(self.mul, List[TypeExpr](), self.one, self.mul_laws[0], self.mul_laws[1], self.mul_laws[2])

    def elim_rat(self, source_decl: UInt32) -> EliminationRational:
        return EliminationRational(source_decl, self.t, self.real, self.ops(), self.rat_laws.copy(),
                                   self.add_acu(), self.mul_acu())


def _enc(rat: EliminationRational, q: Rational) raises -> Expr:
    var b = Budget(UInt64.MAX)
    return encode_rational(rat, q, b)


def test_direct_rational_proofs() raises:
    var base = _core()
    var m = _RatModel(Session.open(base, work=UInt64.MAX), "dir")
    var rat = m.elim_rat(0)
    var frame = m.d.root()
    var budget = Budget(UInt64.MAX)

    # Additions across small, multi-bit, negative, and fractional values
    var add_cases: List[Tuple[Rational, Rational]] = [
        (Rational(0), Rational(3)),
        (Rational(1), Rational(1)),
        (Rational(1), Rational(2)),
        (Rational(2), Rational(1)),
        (Rational(2), Rational(3)),
        (Rational(3), Rational(5)),
        (Rational(7), Rational(-3)),
        (Rational(3), Rational(-7)),
        (Rational(1, 2), Rational(1, 3)),
        (Rational(1, 2), Rational(1, 2)),
        (Rational(-3, 4), Rational(5, 6)),
    ]
    for pair in add_cases:
        var s = dag_prove_rat_add(m.d, frame, rat, pair[0], pair[1], budget)
        var expected = m.add(_enc(rat, pair[0]), _enc(rat, pair[1])) == _enc(rat, pair[0] + pair[1])
        assert_equal(s.statement().node(), expected.node())

    # Multiplications
    var mul_cases: List[Tuple[Rational, Rational]] = [
        (Rational(0), Rational(5, 3)),
        (Rational(2), Rational(3)),
        (Rational(2), Rational(1, 2)),
        (Rational(-3, 4), Rational(2, 9)),
        (Rational(-2, 3), Rational(-9, 4)),
    ]
    for pair in mul_cases:
        var s = dag_prove_rat_mul(m.d, frame, rat, pair[0], pair[1], budget)
        var expected = m.mul(_enc(rat, pair[0]), _enc(rat, pair[1])) == _enc(rat, pair[0] * pair[1])
        assert_equal(s.statement().node(), expected.node())

    # Negation & inverse
    for q in [Rational(0), Rational(1), Rational(3), Rational(-5), Rational(3, 2), Rational(-4, 7)]:
        var sn = dag_prove_rat_neg(m.d, frame, rat, q, budget)
        assert_equal(sn.statement().node(), (m.neg(_enc(rat, q)) == _enc(rat, -q)).node())
    for q in [Rational(1), Rational(2), Rational(-2), Rational(3, 5), Rational(-4, 7)]:
        var si = dag_prove_rat_inv(m.d, frame, rat, q, budget)
        var qinv = Rational(q.denominator(), q.numerator())
        assert_equal(si.statement().node(), (m.inv(_enc(rat, q)) == _enc(rat, qinv)).node())

    # Powers (0, positive, negative, zero base)
    var p0 = dag_prove_rat_pow(m.d, frame, rat, Rational(3, 2), Integer(0), budget)
    assert_equal(p0.statement().node(), (m.pow(_enc(rat, Rational(3, 2)), _enc(rat, Rational(0))) == _enc(rat, Rational(1))).node())
    var p1 = dag_prove_rat_pow(m.d, frame, rat, Rational(-3, 4), Integer(-2), budget)
    assert_equal(p1.statement().node(), (m.pow(_enc(rat, Rational(-3, 4)), _enc(rat, Rational(-2))) == _enc(rat, Rational(16, 9))).node())
    var p2 = dag_prove_rat_pow(m.d, frame, rat, Rational(-2, 3), Integer(3), budget)
    assert_equal(p2.statement().node(), (m.pow(_enc(rat, Rational(-2, 3)), _enc(rat, Rational(3))) == _enc(rat, Rational(-8, 27))).node())
    var p3 = dag_prove_rat_pow(m.d, frame, rat, Rational(0), Integer(3), budget)
    assert_equal(p3.statement().node(), (m.pow(_enc(rat, Rational(0)), _enc(rat, Rational(3))) == _enc(rat, Rational(0))).node())

    # Order & equality
    assert_equal(dag_prove_rat_lt(m.d, frame, rat, Rational(1, 3), Rational(1, 2), budget).statement().node(),
                 (m.lt(_enc(rat, Rational(1, 3)), _enc(rat, Rational(1, 2))) == m.d.true_()).node())
    assert_equal(dag_prove_rat_lt(m.d, frame, rat, Rational(1, 2), Rational(1, 3), budget).statement().node(),
                 (m.lt(_enc(rat, Rational(1, 2)), _enc(rat, Rational(1, 3))) == m.d.false_()).node())
    assert_equal(dag_prove_rat_le(m.d, frame, rat, Rational(1, 2), Rational(1, 2), budget).statement().node(),
                 (m.le(_enc(rat, Rational(1, 2)), _enc(rat, Rational(1, 2))) == m.d.true_()).node())
    assert_equal(dag_prove_rat_le(m.d, frame, rat, Rational(2, 3), Rational(1, 2), budget).statement().node(),
                 (m.le(_enc(rat, Rational(2, 3)), _enc(rat, Rational(1, 2))) == m.d.false_()).node())
    assert_equal(dag_prove_rat_eq(m.d, frame, rat, Rational(2), Rational(3), budget).statement().node(),
                 ((_enc(rat, Rational(2)) == _enc(rat, Rational(3))) == m.d.false_()).node())
    assert_equal(dag_prove_rat_eq(m.d, frame, rat, Rational(3, 2), Rational(3, 2), budget).statement().node(),
                 ((_enc(rat, Rational(3, 2)) == _enc(rat, Rational(3, 2))) == m.d.true_()).node())

    # Mixed ACU + Rational equivalence via ConversionEliminator
    var elim = ConversionEliminator(
        [EliminationAcu(1, m.add_acu()), EliminationAcu(2, m.mul_acu())],
        [rat.copy()],
    )
    var x = m.d.symbol("dir.x", m.t)
    var x_frame = m.d.root()
    var eq1 = elim.prove_equiv(
        m.d, x_frame,
        m.add(m.add(x, m.one), _enc(rat, Rational(2))),
        m.add(_enc(rat, Rational(3)), x),
        budget,
    )
    assert_equal(eq1.statement().node(), (m.add(m.add(x, m.one), _enc(rat, Rational(2))) == m.add(_enc(rat, Rational(3)), x)).node())
    var eq2 = elim.prove_equiv(
        m.d, x_frame,
        m.mul(m.mul(x, _enc(rat, Rational(2))), _enc(rat, Rational(1, 2))),
        x,
        budget,
    )
    assert_equal(eq2.statement().node(), (m.mul(m.mul(x, _enc(rat, Rational(2))), _enc(rat, Rational(1, 2))) == x).node())
    var eq3 = elim.prove_equiv(
        m.d, x_frame,
        m.mul(m.mul(x, _enc(rat, Rational(2))), m.inv(_enc(rat, Rational(3)))),
        m.mul(_enc(rat, Rational(2, 3)), x),
        budget,
    )
    assert_equal(eq3.statement().node(), (m.mul(m.mul(x, _enc(rat, Rational(2))), m.inv(_enc(rat, Rational(3)))) == m.mul(_enc(rat, Rational(2, 3)), x)).node())
    # Open compound subterms inside binders interned in opposite order (must sort by structural dag_compare, not node id!)
    var f_sym = m.d.symbol("dir.f", arrow(m.t, m.t))
    var g_sym = m.d.symbol("dir.g", arrow(m.t, m.t))
    var bv1 = m.d.bound_var("dir.bv1", m.t)
    var bv2 = m.d.bound_var("dir.bv2", m.t)
    var fg_lhs = forall(bv1, m.add(f_sym(bv1), g_sym(bv1)) == m.add(g_sym(bv1), f_sym(bv1)))
    var fg_rhs = forall(bv2, m.add(g_sym(bv2), f_sym(bv2)) == m.add(f_sym(bv2), g_sym(bv2)))
    var eq4 = elim.prove_equiv(m.d, m.d.root(), fg_lhs, fg_rhs, budget)
    assert_equal(eq4.statement().node(), (fg_lhs == fg_rhs).node())
    # Carrier-typed equality with nested binders and ACU-swapped product (mirrors `pi = eps (λy. ... ∀u. ...)`):
    var eps = m.d.symbol("dir.eps", arrow(arrow(m.t, m.d.prop_type()), m.t))
    var pi_sym = m.d.symbol("dir.pi", m.t)
    var imag_sym = m.d.symbol("dir.i", m.t)
    var y1 = m.d.bound_var("y1", m.t)
    var u1 = m.d.bound_var("u1", m.t)
    var y2 = m.d.bound_var("y2", m.t)
    var u2 = m.d.bound_var("u2", m.t)
    var pi_l = pi_sym == eps(lambda_(y1, (f_sym(m.mul(imag_sym, y1)) == m.neg(m.one)) & forall(u1, ~(f_sym(m.mul(imag_sym, u1)) == m.neg(m.one)))))
    var pi_r = pi_sym == eps(lambda_(y2, (f_sym(m.mul(y2, imag_sym)) == m.neg(m.one)) & forall(u2, ~(f_sym(m.mul(u2, imag_sym)) == m.neg(m.one)))))
    var eq5 = elim.prove_equiv(m.d, m.d.root(), pi_l, pi_r, budget)
    assert_equal(eq5.statement().node(), (pi_l == pi_r).node())


def test_reuse_eliminated_acu_and_rationals() raises:
    var base = _core()
    var src = _RatModel(Session.open(base, work=UInt64.MAX), "src")
    var tgt = _RatModel(Session.open(base, work=UInt64.MAX), "tgt")

    # Source registers ACU (+, *) AND EXACT_RATIONAL literal kind; target registers NEITHER!
    var src_add_acu = src.d.acu_operator(src.add, src.zero, src.add_laws[0], src.add_laws[1], src.add_laws[2])
    var src_mul_acu = src.d.acu_operator(src.mul, src.one, src.mul_laws[0], src.mul_laws[1], src.mul_laws[2])
    var src_rat = src.d.literal_kind("src.Q", LiteralImpl.EXACT_RATIONAL, src.t, src.real,
                                     src.bindings(), src.law_pairs())

    var q_two = src.d.literal(src_rat, LiteralValue(Rational(2, 1)))
    var q_half = src.d.literal(src_rat, LiteralValue(Rational(1, 2)))
    var q_third = src.d.literal(src_rat, LiteralValue(Rational(1, 3)))
    var q_five_sixths = src.d.literal(src_rat, LiteralValue(Rational(5, 6)))
    var q_neg2 = src.d.literal(src_rat, LiteralValue(Rational(-2, 1)))
    var q_three = src.d.literal(src_rat, LiteralValue(Rational(3, 1)))
    var q_neg8 = src.d.literal(src_rat, LiteralValue(Rational(-8, 1)))

    # 1. ∀x. x * inv(2) = x * (1/2) (rational inv folding inside quantified statement!)
    var fx1 = src.d.fix(src.d.root(), "x1_free", src.t)
    var th_inv = src.d.prove_step(
        "src.th_inv",
        src.d.forall_intro(fx1[0], src.d.convert(src.d.eq_refl(fx1[0], src.mul(fx1[1], src.inv(q_two))),
                                                 src.mul(fx1[1], src.inv(q_two)) == src.mul(fx1[1], q_half))),
    )
    # 2. ∀x. (x + 1/2) + 1/2 = 1 + x (3-ary ACU spine + rational folding!)
    var f_x = src.d.fix(src.d.root(), "x_free", src.t)
    var lhs_s = src.add(src.add(f_x[1], q_half), q_half)
    var rhs_s = src.add(src.one, f_x[1])
    var th_acu = src.d.prove_step("src.th_acu", src.d.forall_intro(f_x[0], src.d.convert(src.d.eq_refl(f_x[0], lhs_s), lhs_s == rhs_s)))
    # 3. ∀x. (x + 1/2) + 1/3 = 5/6 + x (fractional add + ACU!)
    var fx3 = src.d.fix(src.d.root(), "x3_free", src.t)
    var th_sum = src.d.prove_step(
        "src.th_sum",
        src.d.forall_intro(fx3[0], src.d.convert(src.d.eq_refl(fx3[0], src.add(src.add(fx3[1], q_half), q_third)),
                                                 src.add(src.add(fx3[1], q_half), q_third) == src.add(q_five_sixths, fx3[1]))),
    )
    # 4. ∀x. x + (-2)^3 = x + (-8) and 1/3 < 1/2
    var fx4 = src.d.fix(src.d.root(), "x4_free", src.t)
    var th_pow = src.d.prove_step(
        "src.th_pow",
        src.d.forall_intro(fx4[0], src.d.convert(src.d.eq_refl(fx4[0], src.add(fx4[1], src.pow(q_neg2, q_three))),
                                                 src.add(fx4[1], src.pow(q_neg2, q_three)) == src.add(fx4[1], q_neg8))),
    )
    var th_lt = src.d.prove_step("src.th_lt", src.d.convert(src.d.truth(src.d.root()), src.lt(q_third, q_half)))
    # 5. Real conversion-elimination trigger: ∀x. (x = 1/2) → (x + 1/3 = 5/6)
    #    In source, `1/2 + 1/3 = 5/6` folds by EXACT_RATIONAL, so `eq_subst` accepts `eq_refl(5/6)`.
    #    In target (no literal kind!), `T(1/2) + T(1/3)` != `T(5/6)` syntactically, exercising `_R_EQ_SUBST` repair!
    var fx5 = src.d.fix(src.d.root(), "x5_free", src.t)
    var h5 = src.d.assume(fx5[0], fx5[1] == q_half)
    var v5 = src.d.bound_var("v5_pred", src.t)
    var pred5 = lambda_(v5, src.add(v5, q_third) == q_five_sixths)
    var sub5 = src.d.eq_subst(pred5, src.d.eq_sym(src.d.hypothesis(h5)), src.d.eq_refl(h5, q_five_sixths))
    var th_real_conv = src.d.prove_step("src.th_real_conv", src.d.forall_intro(fx5[0], src.d.imp_intro(h5, sub5)))

    var types: List[TypeImage] = [TypeImage(src.d.import_type_constructor("src.R"), [], tgt.t)]
    var constants: List[Tuple[Expr, Expr]] = [
        (src.real, tgt.real), (src.zero, tgt.zero), (src.one, tgt.one), (src.add, tgt.add), (src.mul, tgt.mul),
        (src.neg, tgt.neg), (src.inv, tgt.inv), (src.pow, tgt.pow), (src.exp, tgt.exp), (src.lt, tgt.lt), (src.le, tgt.le),
    ]
    var proofs = List[Tuple[Fact, Fact]]()
    for i in range(3):
        proofs.append((src.add_laws[i], tgt.add_laws[i]))
        proofs.append((src.mul_laws[i], tgt.mul_laws[i]))
    for i in range(24):
        proofs.append((src.rat_laws[i], tgt.rat_laws[i]))

    var elim_acu: List[EliminationAcu] = [
        EliminationAcu(src_add_acu.declaration(), tgt.add_acu()),
        EliminationAcu(src_mul_acu.declaration(), tgt.mul_acu()),
    ]
    var elim_rat: List[EliminationRational] = [tgt.elim_rat(src_rat.declaration())]

    var budget = Budget(UInt64.MAX)
    var r_inv = reuse_eliminated(src.d, tgt.d, base, th_inv, "tgt.th_inv", constants, proofs,
                                 budget, types, elim_acu, elim_rat)
    var batch = reuse_batch_eliminated(
        src.d, tgt.d, base,
        [(th_acu, String("tgt.th_acu")), (th_sum, String("tgt.th_sum")),
         (th_pow, String("tgt.th_pow")), (th_lt, String("tgt.th_lt")),
         (th_real_conv, String("tgt.th_real_conv"))],
        constants, proofs, budget, types, elim_acu, elim_rat,
    )
    var r_acu = batch[0]
    var r_sum = batch[1]
    var r_pow = batch[2]
    var r_lt = batch[3]
    var r_real_conv = batch[4]

    # Verify target has ZERO ACU and ZERO literal kind registrations!
    var limit = shared_base(src.d, tgt.d, base, budget)
    var tgt_acu = 0
    var tgt_lit = 0
    for item in interpretation_members(tgt.d, limit, False, budget):
        tgt_acu += Int(item.kind == DECL_ACU_OPERATOR)
        tgt_lit += Int(item.kind == DECL_LITERAL_KIND)
    assert_equal(tgt_acu, 0)
    assert_equal(tgt_lit, 0)

    # Verify translated conclusions!
    var t_rat = tgt.elim_rat(src_rat.declaration())
    var t_half = encode_rational(t_rat, Rational(1, 2), budget)
    var t_five_sixths = encode_rational(t_rat, Rational(5, 6), budget)
    var t_neg8 = encode_rational(t_rat, Rational(-8, 1), budget)
    var tx = tgt.d.bound_var("x_check", tgt.t)
    # The target registers no ACU operator, so a replayed statement keeps the operand order of the source's
    # canonical form, which sorts a local against a literal by structural hash (T1.6). A local's hash is a
    # function of its binding depth, name and type (T1.5), so the order here is that of the source's names.
    assert_equal(r_inv.statement_node(), forall(tx, tgt.mul(t_half, tx) == tgt.mul(t_half, tx)).node())
    assert_equal(r_sum.statement_node(), forall(tx, tgt.add(tx, t_five_sixths) == tgt.add(tx, t_five_sixths)).node())
    assert_equal(r_pow.statement_node(), forall(tx, tgt.add(t_neg8, tx) == tgt.add(t_neg8, tx)).node())
    assert_equal(r_lt.statement_node(), tgt.d.true_().node())
    var t_third = encode_rational(t_rat, Rational(1, 3), budget)
    assert_equal(r_acu.statement_node(), forall(tx, tgt.add(tx, tgt.one) == tgt.add(tx, tgt.one)).node())
    assert_equal(
        r_real_conv.statement_node(),
        forall(tx, implies(tx == t_half, tgt.add(tx, t_third) == t_five_sixths)).node(),
    )
    # Verify replayed universally quantified facts have canonical authored universals for `d.use(...)`!
    var inst_acu = tgt.d.use(tgt.d.root(), r_acu, [tgt.zero])
    assert_equal(inst_acu.statement().node(), (tgt.add(tgt.zero, tgt.one) == tgt.add(tgt.zero, tgt.one)).node())

    # Plain (empty eliminator) multi-theorem batch across advancing target signature, including a polymorphic theorem
    # whose stored key renames its authored type parameter and is then reused as a proof image in a later stage!
    var base0 = _core()
    var s0 = Session.open(base0, work=UInt64.MAX)
    var t0 = Session.open(base0, work=UInt64.MAX)
    var sp = s0.symbol("s0.p", s0.prop_type())
    var tp = t0.symbol("t0.p", t0.prop_type())
    var sa = s0.axiom("s0.a", sp)
    var ta = t0.axiom("t0.a", tp)
    var sa_tv = s0.type_var("custom.poly.alpha")
    var sf_poly = s0.fix(s0.root(), "pv", sa_tv)
    var st_poly = s0.prove_step("s0.poly", s0.forall_intro(sf_poly[0], s0.eq_refl(sf_poly[0], sf_poly[1])))
    var st1 = s0.prove_step("s0.t1", s0.cite(sa))
    var st2 = s0.prove_step("s0.t2", s0.and_intro(s0.cite(st1), s0.cite(sa)))
    var plain_batch = reuse_batch_eliminated(
        s0, t0, base0, [(st_poly, String("t0.poly")), (st1, String("t0.t1")), (st2, String("t0.t2"))],
        [(sp, tp)], [(sa, ta)], budget,
    )
    assert_equal(len(plain_batch), 3)
    assert_equal(plain_batch[1].statement_node(), tp.node())
    assert_equal(plain_batch[2].statement_node(), (tp & tp).node())
    # Stage 2: pass the replayed polymorphic theorem `(st_poly, plain_batch[0])` back in `proofs`!
    var st3 = s0.prove_step("s0.t3", s0.use(s0.root(), st_poly, [sp], [s0.prop_type()]))
    var stage2 = reuse_batch_eliminated(
        s0, t0, base0, [(st3, String("t0.t3"))],
        [(sp, tp)], [(sa, ta), (st_poly, plain_batch[0])], budget,
    )
    assert_equal(stage2[0].statement_node(), (tp == tp).node())

    # Refusal check: omitting rational eliminator refuses cleanly with NO_MATCH!
    var refused = False
    try:
        _ = reuse_eliminated(src.d, tgt.d, base, th_sum, "tgt.th_sum_fail", constants, proofs,
                             budget, types, elim_acu, List[EliminationRational]())
    except e:
        refused = e.kind == LibErrorKind.NO_MATCH
    assert_true(refused)


def test_conversion_shared_unfolding_and_acu() raises:
    # An unfolded existential and a folded one with reversed summands need BOTH delta and ACU.
    # Build the target propositions explicitly so this exercises repair regardless of source canonical order.
    var model = _RatModel(Session.open(_core(), work=UInt64.MAX), "target")
    var d = Session(_state=model.d._state.copy())
    var p = d.bound_var("wrapper", d.prop_type())
    var wrapper = d.define("target.wrapper", lambda_(p, p), transparent=False)
    var x = d.fix(d.root(), "outer", model.t)
    var y = d.bound_var("witness", model.t)
    var q = d.bound_var("result", d.prop_type())
    var expanded = forall(q, implies(forall(y, implies(x[1] == model.add(y, x[1]), q)), q))
    var folded = exists(y, x[1] == model.add(x[1], y))
    var h = d.assume(x[0], expanded)
    var premise = d.hypothesis(h)
    var budget = Budget(UInt64.MAX)
    var head = view_at(d, h, folded, budget).apply()[0]
    var shared: List[UInt64] = [UInt64(view_at(d, h, head, budget)._constant_id())]
    var eliminator = ConversionEliminator([EliminationAcu(0, model.add_acu())])
    var direct = _replay_unfold(d, h, premise.proof(), folded.node(), [], shared, eliminator, budget)
    var result = _lift_to_step(d, h, direct)
    assert_equal(result.statement().node(), folded.node())
    assert_equal(len(result.hypotheses()), 1)
    var closed = d.forall_intro(x[0], d.imp_intro(h, result))
    assert_equal(len(closed.hypotheses()), 0)
    assert_equal(closed.statement().node(), forall(x[1], implies(expanded, folded)).node())
    # The same conversion with an additional mapped, opaque target definition exercises the mixed path.
    var wanted = wrapper.symbol()(folded)
    var mixed = _replay_unfold(d, h, premise.proof(), wanted.node(),
        [(wrapper.symbol(), wrapper.equation())], shared, eliminator, budget)
    var mixed_result = _lift_to_step(d, h, mixed)
    assert_equal(mixed_result.statement().node(), wanted.node())
    assert_equal(len(mixed_result.hypotheses()), 1)
    var mixed_closed = d.forall_intro(x[0], d.imp_intro(h, mixed_result))
    assert_equal(mixed_closed.statement().node(), forall(x[1], implies(expanded, wanted)).node())
    # Omitting exists from the unfolding list must still refuse, even though its definition is available.
    var tx = d.transaction()
    var refused = False
    try:
        _ = _replay_unfold(d, h, premise.proof(), folded.node(), [], [], eliminator, budget)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    tx.discard()
    assert_true(refused)


def test_reuse_eliminated_shared_unfolding() raises:
    # The Church encoding of exists adds a binder. Source ACU canonicalization can therefore order its
    # operands differently from the folded existential. Replay must retain delta while eliminating ACU.
    var base = _core()
    var src = _RatModel(Session.open(base, work=UInt64.MAX), "src")
    var tgt = _RatModel(Session.open(base, work=UInt64.MAX), "tgt")
    var registered = src.d.acu_operator(src.add, src.zero, src.add_laws[0], src.add_laws[1], src.add_laws[2])
    var prop = src.d.bound_var("wrapper_parameter", src.d.prop_type())
    var wrapper = src.d.define("src.wrapper", lambda_(prop, prop))
    var tprop = tgt.d.bound_var("wrapper_parameter", tgt.d.prop_type())
    var twrapper = tgt.d.define("tgt.wrapper", lambda_(tprop, tprop), transparent=False)
    var x = src.d.fix(src.d.root(), "outer_x", src.t)
    var q = src.d.fix(x[0], "result_q", src.d.prop_type())
    var y = src.d.fix(q[0], "witness_y", src.t)
    var h = src.d.assume(q[0], forall(y[1], implies(x[1] == src.add(y[1], x[1]), q[1])))
    var got = src.d.imp_elim(src.d.forall_elim(src.d.hypothesis(h), src.zero), src.d.eq_refl(h, x[1]))
    var general = src.d.forall_intro(q[0], src.d.imp_intro(h, got))
    var v = src.d.bound_var("existential_y", src.t)
    var goal = exists(v, x[1] == src.add(v, x[1]))
    var shared = src.d.prove_step("src.shared", src.d.forall_intro(x[0], src.d.convert(general, goal, [goal])))
    var mixed = src.d.prove_step("src.mixed", src.d.forall_intro(x[0],
        src.d.convert(general, wrapper.symbol()(goal), [goal, wrapper.symbol()])))
    var constants: List[Tuple[Expr, Expr]] = [
        (src.real, tgt.real), (src.zero, tgt.zero), (src.one, tgt.one), (src.add, tgt.add), (src.mul, tgt.mul),
        (src.neg, tgt.neg), (src.inv, tgt.inv), (src.pow, tgt.pow), (src.exp, tgt.exp), (src.lt, tgt.lt), (src.le, tgt.le),
        (wrapper.symbol(), twrapper.symbol()),
    ]
    var proofs: List[Tuple[Fact, Fact]] = [(wrapper.equation(), twrapper.equation())]
    for i in range(3):
        proofs.append((src.add_laws[i], tgt.add_laws[i]))
        proofs.append((src.mul_laws[i], tgt.mul_laws[i]))
    for i in range(24):
        proofs.append((src.rat_laws[i], tgt.rat_laws[i]))
    var budget = Budget(UInt64.MAX)
    var result = reuse_batch_eliminated(src.d, tgt.d, base,
        [(shared, String("tgt.shared")), (mixed, String("tgt.mixed"))], constants, proofs, budget,
        [TypeImage(src.d.import_type_constructor("src.R"), [], tgt.t)],
        [EliminationAcu(registered.declaration(), tgt.add_acu())])
    assert_equal(len(result), 2)
    for fact in result:
        assert_equal(len(tgt.d.cite(fact).hypotheses()), 0)
        # Both the existential and its opaque wrapper stay in the published conclusion.
        var instance = tgt.d.use(tgt.d.root(), fact, [tgt.zero])
        assert_true(instance.statement().node() != tgt.d.true_().node())


def test_acu_reordered_replayed_rational_laws() raises:
    # Mirrors H-2 Stage 2 -> Stage 3: source registers ACU first, proves all 24 rational laws under
    # source ACU (reordering `+`/`*` operands in R3, R4, R6, R7, O4, O5, F2, E2, P2), replays those
    # 24 laws into target without target ACU, then eliminates source rationals using those replayed laws!
    var base = _core()
    var src = _RatModel(Session.open(base, work=UInt64.MAX), "src2")
    var tgt = _RatModel(Session.open(base, work=UInt64.MAX), "tgt2")
    var src_add_acu = src.d.acu_operator(src.add, src.zero, src.add_laws[0], src.add_laws[1], src.add_laws[2])
    var src_mul_acu = src.d.acu_operator(src.mul, src.one, src.mul_laws[0], src.mul_laws[1], src.mul_laws[2])

    # Re-prove all 24 rational laws in `src` AFTER ACU registration so their stored statements have
    # ACU-sorted operand orders (e.g. O4 has `z + x < z + y`, F2 has `inv(x) * x = 1`, etc.).
    var re_laws = List[Fact](capacity=24)
    for i in range(24):
        var step = src.d.cite(src.rat_laws[i])
        re_laws.append(src.d.prove_step(String("src2.re_law", i), step))

    var types: List[TypeImage] = [TypeImage(src.d.import_type_constructor("src2.R"), [], tgt.t)]
    var constants: List[Tuple[Expr, Expr]] = [
        (src.real, tgt.real), (src.zero, tgt.zero), (src.one, tgt.one), (src.add, tgt.add), (src.mul, tgt.mul),
        (src.neg, tgt.neg), (src.inv, tgt.inv), (src.pow, tgt.pow), (src.exp, tgt.exp), (src.lt, tgt.lt), (src.le, tgt.le),
    ]
    var proofs = List[Tuple[Fact, Fact]]()
    for i in range(3):
        proofs.append((src.add_laws[i], tgt.add_laws[i]))
        proofs.append((src.mul_laws[i], tgt.mul_laws[i]))
    for i in range(24):
        proofs.append((src.rat_laws[i], tgt.rat_laws[i]))
    var elim_acu: List[EliminationAcu] = [
        EliminationAcu(src_add_acu.declaration(), tgt.add_acu()),
        EliminationAcu(src_mul_acu.declaration(), tgt.mul_acu()),
    ]
    var budget = Budget(UInt64.MAX)
    var stage2_reqs = List[Tuple[Fact, String]](capacity=24)
    for i in range(24):
        stage2_reqs.append((re_laws[i], String("tgt2.re_law", i)))
    var tgt_re_laws = reuse_batch_eliminated(
        src.d, tgt.d, base, stage2_reqs, constants, proofs, budget, types, elim_acu,
    )
    assert_equal(len(tgt_re_laws), 24)

    # Now register EXACT_RATIONAL on source using re_laws, build target EliminationRational from tgt_re_laws!
    var sizes = [7, 7, 2, 4, 4]
    var law_pairs = List[Tuple[LiteralLaw, Fact]](capacity=24)
    var k = 0
    for fam in range(len(sizes)):
        for num in range(1, sizes[fam] + 1):
            law_pairs.append((LiteralLaw(UInt8(fam), UInt8(num)), re_laws[k]))
            k += 1
    var src_rat = src.d.literal_kind("src2.Q", LiteralImpl.EXACT_RATIONAL, src.t, src.real, src.bindings(), law_pairs)
    var tgt_rat = EliminationRational(src_rat.declaration(), tgt.t, tgt.real, tgt.ops(), tgt_re_laws.copy(),
                                      tgt.add_acu(), tgt.mul_acu())

    # Direct proof exercises on ACU-reordered replayed laws (covers R3, R4, R6, R7, O4, O5, F2, E2, P2)
    var frame = tgt.d.root()
    _ = dag_prove_rat_add(tgt.d, frame, tgt_rat, Rational(1, 2), Rational(1, 3), budget)
    _ = dag_prove_rat_mul(tgt.d, frame, tgt_rat, Rational(-3, 4), Rational(2, 9), budget)
    _ = dag_prove_rat_neg(tgt.d, frame, tgt_rat, Rational(-4, 7), budget)
    _ = dag_prove_rat_inv(tgt.d, frame, tgt_rat, Rational(-4, 7), budget)
    _ = dag_prove_rat_pow(tgt.d, frame, tgt_rat, Rational(-2, 3), Integer(3), budget)
    _ = dag_prove_rat_pow(tgt.d, frame, tgt_rat, Rational(-3, 4), Integer(-2), budget)
    _ = dag_prove_rat_lt(tgt.d, frame, tgt_rat, Rational(1, 3), Rational(1, 2), budget)
    _ = dag_prove_rat_le(tgt.d, frame, tgt_rat, Rational(2, 3), Rational(1, 2), budget)
    _ = dag_prove_rat_eq(tgt.d, frame, tgt_rat, Rational(2), Rational(3), budget)

    # Full Stage 3 reuse using those ACU-reordered replayed laws!
    var q_half = src.d.literal(src_rat, LiteralValue(Rational(1, 2)))
    var q_third = src.d.literal(src_rat, LiteralValue(Rational(1, 3)))
    var q_five_sixths = src.d.literal(src_rat, LiteralValue(Rational(5, 6)))
    var fx = src.d.fix(src.d.root(), "x_re", src.t)
    var th_s3 = src.d.prove_step(
        "src2.th_s3",
        src.d.forall_intro(fx[0], src.d.convert(src.d.eq_refl(fx[0], src.add(src.add(fx[1], q_half), q_third)),
                                                src.add(src.add(fx[1], q_half), q_third) == src.add(q_five_sixths, fx[1]))),
    )
    for i in range(24):
        proofs.append((re_laws[i], tgt_re_laws[i]))
    var out = reuse_eliminated(src.d, tgt.d, base, th_s3, "tgt2.th_s3", constants, proofs,
                               budget, types, elim_acu, [tgt_rat.copy()])
    var tx = tgt.d.bound_var("x_re_chk", tgt.t)
    var t_56 = encode_rational(tgt_rat, Rational(5, 6), budget)
    # Operand order of the source's canonical form; see test_reuse_eliminated_acu_and_rationals.
    assert_equal(out.statement_node(), forall(tx, tgt.add(tx, t_56) == tgt.add(tx, t_56)).node())


def test_shared_dag_conv_elim_scale() raises:
    # Target #6: shared-DAG memoization in normalize/prove_equiv, cached two_node & eq_head_node,
    # negative rational cache, and epoch-safe rollback invalidation.
    var base = _core()
    var m = _RatModel(Session.open(base, work=UInt64.MAX), "dag_perf")
    var rat = m.elim_rat(0)
    var elim = ConversionEliminator(
        [EliminationAcu(1, m.add_acu()), EliminationAcu(2, m.mul_acu())],
        [rat.copy()],
    )
    var x = m.d.symbol("dag_perf.x", m.t)
    var combine = m.d.symbol("dag_perf.comb", arrow(m.t, arrow(m.t, m.t)))
    var frame = m.d.root()
    var half = _enc(rat, Rational(1, 2))
    var third = _enc(rat, Rational(1, 3))
    var five_sixths = _enc(rat, Rational(5, 6))

    # Build a depth-22 shared diamond DAG (`2^22 = 4,194,304` tree paths, only 23 unique DAG nodes).
    # Unmemoized normalize/prove_equiv would explode exponentially; memoized work is linear in depth.
    comptime DEPTH = 22
    var lhs = m.add(m.add(x, half), third)
    var rhs = m.add(five_sixths, x)
    for _ in range(DEPTH):
        lhs = combine(lhs, lhs)
        rhs = combine(rhs, rhs)

    var tight_norm = Budget(20_000)
    var t0 = perf_counter_ns()
    var norm_l = elim.normalize(m.d, frame, lhs, tight_norm)
    var norm_r = elim.normalize(m.d, frame, rhs, tight_norm)
    var norm_ms = (perf_counter_ns() - t0) // 1_000_000
    assert_true(tight_norm.remaining > 0, "memoized normalize stays well inside linear budget")
    assert_equal(norm_l.statement().node(), (lhs == rhs).node())
    assert_equal(norm_r.statement().node(), (rhs == rhs).node())

    var tight_eq = Budget(20_000)
    var t1 = perf_counter_ns()
    var eq_step = elim.prove_equiv(m.d, frame, lhs, rhs, tight_eq)
    var eq_ms = (perf_counter_ns() - t1) // 1_000_000
    assert_true(tight_eq.remaining > 0, "memoized prove_equiv stays well inside linear budget")
    assert_equal(eq_step.statement().node(), (lhs == rhs).node())

    # Epoch safety (G6): rollback invalidates cached proof steps so subsequent normalize builds fresh valid steps.
    var snap = m.d.snapshot()
    var tmp_lhs = m.add(m.add(x, m.one), _enc(rat, Rational(2)))
    var tmp_rhs = m.add(_enc(rat, Rational(3)), x)
    var before_rb = elim.prove_equiv(m.d, frame, tmp_lhs, tmp_rhs, tight_eq)
    assert_equal(before_rb.statement().node(), (tmp_lhs == tmp_rhs).node())
    m.d.rollback(snap)
    var after_frame = m.d.root()
    var after_rb_lhs = m.add(m.add(x, m.one), _enc(rat, Rational(2)))
    var after_rb_rhs = m.add(_enc(rat, Rational(3)), x)
    var after_rb = elim.prove_equiv(m.d, after_frame, after_rb_lhs, after_rb_rhs, tight_eq)
    assert_equal(after_rb.statement().node(), (after_rb_lhs == after_rb_rhs).node())
    print("dag conv elim shared diamond (depth", DEPTH, "):", norm_ms, "ms normalize (charged",
          20_000 - Int(tight_norm.remaining), "),", eq_ms, "ms prove_equiv (charged",
          20_000 - Int(tight_eq.remaining), ")")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
