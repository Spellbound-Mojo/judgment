"""Every literal law in the DAG theory pass, written by hand (Definitions C-5 and C-5P; C1.4; K2.2).

An `EXACT_RATIONAL` kind on `rat` with the domain `real`, `POW` and
`EXPONENT` cites all 24 laws: R1–R7, O1–O7, F1–F2, E1–E4 and P1–P4. A
`FORMAL_POLYNOMIAL` kind on `poly` over it, with `POW`, `INDET` and
`COEFF`, cites Q1–Q8. Each statement is written here with the
construction engine in C1.4's concrete form (the first-listed variable
outermost, implications and disjunctions nested to the right, the guards
first), independently of the pass's law builder, and both kinds are
accepted. All axioms are declared before the ACU declarations, so each is
canonical in its own parent; the pass lifts it into the kind's parent
signature.

The same with no domain on the rational kind is accepted too: its laws lose
their D guards, R1–R5, F1 and E4 are not cited, and Q5 and Q6 lose D_B.

Refused:
- P2 with its guard after the premise E n (`MISMATCH`);
- a polynomial kind whose base is not a literal kind (`MISMATCH`);
- an ACU operator declared over the instance bound to `POW`, at that
  declaration's own row (`SIDE_CONDITION`, operand 0).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_LITERAL_KIND, DagBank, DagWriter, HeadId, NodeId
from judgment_core.checker_base import (
    K_LITERAL, OP_ADD, OP_COEFF, OP_EXPONENT, OP_INDET, OP_INV, OP_LE, OP_LT, OP_MUL, OP_NEG, OP_ONE, OP_POW, OP_ZERO,
    Refusal, RefusalKind,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView, core_prefix
from judgment_core.checker.theory import check_theory
from checker_support import _arrow, _name, _theory


def _ap(mut c: Constructor, f: UInt64, args: List[UInt64]) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    var t = f
    for a in args:
        t = c.application(t, a, b)
    return t


def _const(mut c: Constructor, mut w: ArcPointer[DagWriter], name: String, type: UInt64) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return c.constant_term(c.constant(_name(w, name), b), type, b)


def _decl(w: ArcPointer[DagWriter], node: UInt64) raises -> UInt32:
    var v = DagCheckView(w[].view())
    return v.head_decl(v.node_head(UInt32(node)))


struct _Logic(Movable):
    var prop: UInt64
    var imp: UInt64
    var or_: UInt64
    var not_: UInt64
    var iff: UInt64

    def __init__(out self, mut c: Constructor, mut w: ArcPointer[DagWriter]) raises:
        self.prop = UInt64(w[].view().core().prop)
        var p_p_p = _arrow(w, self.prop, _arrow(w, self.prop, self.prop))
        self.imp = _const(c, w, "Data.Bool.==>", p_p_p)
        self.or_ = _const(c, w, "Data.Bool.\\/", p_p_p)
        self.not_ = _const(c, w, "Data.Bool.~", _arrow(w, self.prop, self.prop))
        self.iff = _const(c, w, "core.iff", p_p_p)

    def imp2(self, mut c: Constructor, a: UInt64, r: UInt64) raises -> UInt64:
        return _ap(c, self.imp, [a, r])

    def imps(self, mut c: Constructor, premises: List[UInt64], r: UInt64) raises -> UInt64:
        var t = r
        var i = len(premises) - 1
        while i >= 0:
            t = _ap(c, self.imp, [premises[i], t])
            i -= 1
        return t


struct _Num(Movable):
    # A carrier with its constants and quantification.
    var t: UInt64
    var zero: UInt64
    var one: UInt64
    var add: UInt64
    var mul: UInt64
    var neg: UInt64
    var eq: UInt64
    var all: UInt64

    def __init__(out self, mut c: Constructor, mut w: ArcPointer[DagWriter], lg: _Logic, ty: String, tag: String) raises:
        var b = Budget(UInt64.MAX)
        self.t = c.type_application(c.type_operator(_name(w, ty), b), List[UInt64](), b)
        var t_t = _arrow(w, self.t, self.t)
        var t_t_t = _arrow(w, self.t, t_t)
        self.zero = _const(c, w, String(tag, "zero"), self.t)
        self.one = _const(c, w, String(tag, "one"), self.t)
        self.add = _const(c, w, String(tag, "add"), t_t_t)
        self.mul = _const(c, w, String(tag, "mul"), t_t_t)
        self.neg = _const(c, w, String(tag, "neg"), t_t)
        self.eq = c.constant_term(UInt64(w[].view().core().eq), _arrow(w, self.t, _arrow(w, self.t, lg.prop)), b)
        self.all = c.constant_term(UInt64(w[].view().core().forall_), _arrow(w, _arrow(w, self.t, lg.prop), lg.prop), b)

    def forall(self, mut c: Constructor, x: UInt64, body: UInt64) raises -> UInt64:
        var b = Budget(UInt64.MAX)
        return c.application(self.all, c.abstraction(x, body, b), b)

    def eq2(self, mut c: Constructor, a: UInt64, r: UInt64) raises -> UInt64:
        return _ap(c, self.eq, [a, r])


def _acu(mut c: Constructor, mut w: ArcPointer[DagWriter], n: _Num, f: UInt64, unit: UInt64, tag: String) raises -> List[UInt32]:
    # f's three ACU laws as axioms; the declaration's operands after the constant: [0, 1, unit, assoc, comm, 1, law].
    var b = Budget(UInt64.MAX)
    var xa = c.variable(_name(w, "a"), n.t, b)
    var xb = c.variable(_name(w, "b"), n.t, b)
    var xc = c.variable(_name(w, "c"), n.t, b)
    var a = c.variable_term(xa, b)
    var bb = c.variable_term(xb, b)
    var cc = c.variable_term(xc, b)
    var assoc = n.forall(c, xa, n.forall(c, xb, n.forall(c, xc,
        n.eq2(c, _ap(c, f, [_ap(c, f, [a, bb]), cc]), _ap(c, f, [a, _ap(c, f, [bb, cc])])))))
    var comm = n.forall(c, xa, n.forall(c, xb, n.eq2(c, _ap(c, f, [a, bb]), _ap(c, f, [bb, a]))))
    var ul = n.forall(c, xa, n.eq2(c, _ap(c, f, [unit, a]), a))
    var out: List[UInt32] = [_decl(w, f), 0, 1, UInt32(unit)]
    out.append(c.axiom_named(_name(w, String(tag, ".assoc")), assoc, b).index)
    out.append(c.axiom_named(_name(w, String(tag, ".comm")), comm, b).index)
    out.append(1)
    out.append(c.axiom_named(_name(w, String(tag, ".unit")), ul, b).index)
    return out^


def _kind(mut c: Constructor, mut w: ArcPointer[DagWriter], name: String, impl: UInt32, carrier: UInt64, domain: UInt64,
          binds: List[Tuple[Int, UInt64]], laws: List[Tuple[Int, UInt32]], base: UInt32) raises -> UInt32:
    var b = Budget(UInt64.MAX)
    var ops: List[UInt32] = [UInt32(_name(w, name)), impl, UInt32(carrier)]
    if domain != UInt64.MAX:
        ops.append(1)
        ops.append(UInt32(domain))
    else:
        ops.append(0)
    ops.append(UInt32(len(binds)))
    for p in binds:
        ops.append(UInt32(p[0]))
        ops.append(UInt32(p[1]))
    ops.append(UInt32(len(laws)))
    for l in laws:
        ops.append(UInt32(l[0]))
        ops.append(l[1])
    if base != UInt32(0xFFFF_FFFF):
        ops.append(1)
        ops.append(base)
    else:
        ops.append(0)
    var d = c._declare(DECL_LITERAL_KIND, ops, b)
    _ = w[].register_head(String("lit:", name).as_bytes(), 0, False, 2, 0, False, 0, d, b, kind=K_LITERAL)
    return d.index


def test_all_laws() raises:
    for k in range(5):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var lg = _Logic(c, w)
        var q = _Num(c, w, lg, "rat", "q")
        var t_p = _arrow(w, q.t, lg.prop)
        var t_t_p = _arrow(w, q.t, t_p)
        var real = _const(c, w, "real", t_p)
        var lt = _const(c, w, "qlt", t_t_p)
        var le = _const(c, w, "qle", t_t_p)
        var inv = _const(c, w, "qinv", _arrow(w, q.t, q.t))
        var pow = _const(c, w, "qpow", _arrow(w, q.t, _arrow(w, q.t, q.t)))
        var expo = _const(c, w, "qint", t_p)
        var xx = c.variable(_name(w, "x"), q.t, b)
        var xy = c.variable(_name(w, "y"), q.t, b)
        var xw = c.variable(_name(w, "w"), q.t, b)
        var xn = c.variable(_name(w, "n"), q.t, b)
        var x = c.variable_term(xx, b)
        var y = c.variable_term(xy, b)
        var u = c.variable_term(xw, b)
        var n = c.variable_term(xn, b)

        def D(t: UInt64) capturing raises -> UInt64:
            return _ap(c, real, [t])

        def E(t: UInt64) capturing raises -> UInt64:
            return _ap(c, expo, [t])

        def LT(a: UInt64, r: UInt64) capturing raises -> UInt64:
            return _ap(c, lt, [a, r])

        def ADD(a: UInt64, r: UInt64) capturing raises -> UInt64:
            return _ap(c, q.add, [a, r])

        def MUL(a: UInt64, r: UInt64) capturing raises -> UInt64:
            return _ap(c, q.mul, [a, r])

        def NEG(a: UInt64) capturing raises -> UInt64:
            return _ap(c, q.neg, [a])

        def NOT(a: UInt64) capturing raises -> UInt64:
            return _ap(c, lg.not_, [a])

        def POW(a: UInt64, e: UInt64) capturing raises -> UInt64:
            return _ap(c, pow, [a, e])

        def OR(a: UInt64, r: UInt64) capturing raises -> UInt64:
            return _ap(c, lg.or_, [a, r])

        # k == 3: the rational kind has no domain, so its laws have no D guards and R1–R5, F1, E4 are not cited, and
        # the polynomial kind's Q5 and Q6 lose D_B (S2's coverage note).
        var dom = k != 3

        def P(vs: List[UInt64], rest: List[UInt64]) capturing raises -> List[UInt64]:
            var out = List[UInt64]()
            if dom:
                for t in vs:
                    out.append(D(t))
            for t in rest:
                out.append(t)
            return out^

        var nz = NOT(q.eq2(c, x, q.zero))
        var st = List[Tuple[Int, UInt64]]()
        st.append((0, D(q.zero)))
        st.append((1, D(q.one)))
        st.append((2, q.forall(c, xx, q.forall(c, xy, lg.imps(c, P([x, y], []), D(ADD(x, y)))))))
        st.append((3, q.forall(c, xx, q.forall(c, xy, lg.imps(c, P([x, y], []), D(MUL(x, y)))))))
        st.append((4, q.forall(c, xx, lg.imps(c, P([x], []), D(NEG(x))))))
        st.append((5, q.forall(c, xx, lg.imps(c, P([x], []), q.eq2(c, ADD(x, NEG(x)), q.zero)))))
        st.append((6, q.forall(c, xx, q.forall(c, xy, q.forall(c, xw, lg.imps(c, P([x, y, u], []),
            q.eq2(c, MUL(x, ADD(y, u)), ADD(MUL(x, y), MUL(x, u)))))))))
        st.append((7, q.forall(c, xx, lg.imps(c, P([x], []), NOT(LT(x, x))))))
        st.append((8, q.forall(c, xx, q.forall(c, xy, q.forall(c, xw, lg.imps(c, P([x, y, u], [LT(x, y), LT(y, u)]),
            LT(x, u)))))))
        st.append((9, q.forall(c, xx, q.forall(c, xy, lg.imps(c, P([x, y], []),
            OR(LT(x, y), OR(q.eq2(c, x, y), LT(y, x))))))))
        st.append((10, q.forall(c, xx, q.forall(c, xy, q.forall(c, xw, lg.imps(c, P([x, y, u], [LT(x, y)]),
            LT(ADD(x, u), ADD(y, u))))))))
        st.append((11, q.forall(c, xx, q.forall(c, xy, lg.imps(c, P([x, y], [LT(q.zero, x), LT(q.zero, y)]),
            LT(q.zero, MUL(x, y)))))))
        st.append((12, LT(q.zero, q.one)))
        st.append((13, q.forall(c, xx, q.forall(c, xy, lg.imps(c, P([x, y], []),
            _ap(c, lg.iff, [_ap(c, le, [x, y]), OR(LT(x, y), q.eq2(c, x, y))]))))))
        st.append((14, q.forall(c, xx, lg.imps(c, P([x], [nz]), D(_ap(c, inv, [x]))))))
        st.append((15, q.forall(c, xx, lg.imps(c, P([x], [nz]), q.eq2(c, MUL(x, _ap(c, inv, [x])), q.one)))))
        st.append((16, E(q.zero)))
        st.append((17, q.forall(c, xx, lg.imps(c, [E(x)], E(ADD(x, q.one))))))
        st.append((18, q.forall(c, xx, lg.imps(c, [E(x)], E(NEG(x))))))
        st.append((19, q.forall(c, xx, lg.imps(c, [E(x)], D(x)))))
        st.append((20, q.forall(c, xx, lg.imps(c, P([x], [nz]), q.eq2(c, POW(x, q.zero), q.one)))))
        if k == 1:
            # P2 with the guard D x after E n: the wrong concrete form.
            st.append((21, q.forall(c, xx, q.forall(c, xn, lg.imps(c, [E(n), D(x), nz, _ap(c, le, [q.zero, n])],
                q.eq2(c, POW(x, ADD(n, q.one)), MUL(x, POW(x, n))))))))
        else:
            st.append((21, q.forall(c, xx, q.forall(c, xn, lg.imps(c, P([x], [E(n), nz, _ap(c, le, [q.zero, n])]),
                q.eq2(c, POW(x, ADD(n, q.one)), MUL(x, POW(x, n))))))))
        st.append((22, q.forall(c, xn, lg.imps(c, [E(n), LT(q.zero, n)], q.eq2(c, POW(q.zero, n), q.zero)))))
        st.append((23, q.forall(c, xx, q.forall(c, xn, lg.imps(c, P([x], [E(n), nz, LT(q.zero, n)]),
            q.eq2(c, POW(x, NEG(n)), _ap(c, inv, [POW(x, n)])))))))
        # The polynomial kind's carrier, constants and laws Q1–Q8.
        var p = _Num(c, w, lg, "poly", "p")
        var ppow = _const(c, w, "ppow", _arrow(w, p.t, _arrow(w, q.t, p.t)))
        var indet = _const(c, w, "indet", _arrow(w, q.t, p.t))
        var coeff = _const(c, w, "coeff", _arrow(w, q.t, p.t))
        var xp = c.variable(_name(w, "p"), p.t, b)
        var xq = c.variable(_name(w, "q"), p.t, b)
        var xr = c.variable(_name(w, "r"), p.t, b)
        var pp = c.variable_term(xp, b)
        var pq = c.variable_term(xq, b)
        var pr = c.variable_term(xr, b)

        def PADD(a: UInt64, r: UInt64) capturing raises -> UInt64:
            return _ap(c, p.add, [a, r])

        def PMUL(a: UInt64, r: UInt64) capturing raises -> UInt64:
            return _ap(c, p.mul, [a, r])

        def CO(a: UInt64) capturing raises -> UInt64:
            return _ap(c, coeff, [a])

        var pst = List[Tuple[Int, UInt64]]()
        pst.append((24, p.forall(c, xp, p.eq2(c, PADD(pp, _ap(c, p.neg, [pp])), p.zero))))
        pst.append((25, p.forall(c, xp, p.forall(c, xq, p.forall(c, xr,
            p.eq2(c, PMUL(pp, PADD(pq, pr)), PADD(PMUL(pp, pq), PMUL(pp, pr))))))))
        pst.append((26, p.eq2(c, CO(q.zero), p.zero)))
        pst.append((27, p.eq2(c, CO(q.one), p.one)))
        pst.append((28, q.forall(c, xx, q.forall(c, xy, lg.imps(c, P([x, y], []), p.eq2(c, CO(ADD(x, y)), PADD(CO(x), CO(y))))))))
        pst.append((29, q.forall(c, xx, q.forall(c, xy, lg.imps(c, P([x, y], []), p.eq2(c, CO(MUL(x, y)), PMUL(CO(x), CO(y))))))))
        pst.append((30, p.forall(c, xp, p.eq2(c, _ap(c, ppow, [pp, q.zero]), p.one))))
        pst.append((31, p.forall(c, xp, q.forall(c, xn, lg.imps(c, [E(n), _ap(c, le, [q.zero, n])],
            p.eq2(c, _ap(c, ppow, [pp, ADD(n, q.one)]), PMUL(pp, _ap(c, ppow, [pp, n]))))))))
        # Every axiom before any ACU declaration.
        var laws = List[Tuple[Int, UInt32]]()
        for s in st:
            if not dom and (s[0] <= 4 or s[0] == 14 or s[0] == 19):
                continue
            laws.append((s[0], c.axiom_named(_name(w, String("q.law", s[0])), s[1], b).index))
        var plaws = List[Tuple[Int, UInt32]]()
        for s in pst:
            plaws.append((s[0], c.axiom_named(_name(w, String("p.law", s[0])), s[1], b).index))
        var pow_laws = _acu(c, w, q, pow, q.one, "qpow")
        var pow_assoc = pow_laws[4]
        var pow_comm = pow_laws[5]
        var qa = _acu(c, w, q, q.add, q.zero, "qadd")
        var qm = _acu(c, w, q, q.mul, q.one, "qmul")
        var pa = _acu(c, w, p, p.add, p.zero, "padd")
        var pm = _acu(c, w, p, p.mul, p.one, "pmul")
        _ = c._declare(DECL_ACU_OPERATOR, qa, b, acu_set=List[UInt32]())
        _ = c._declare(DECL_ACU_OPERATOR, qm, b, acu_set=List[UInt32]())
        _ = c._declare(DECL_ACU_OPERATOR, pa, b, acu_set=List[UInt32]())
        _ = c._declare(DECL_ACU_OPERATOR, pm, b, acu_set=List[UInt32]())
        var qb: List[Tuple[Int, UInt64]] = [(OP_ZERO, q.zero), (OP_ONE, q.one), (OP_ADD, q.add), (OP_MUL, q.mul),
            (OP_NEG, q.neg), (OP_INV, inv), (OP_POW, pow), (OP_EXPONENT, expo), (OP_LT, lt), (OP_LE, le)]
        var qd = _kind(c, w, "ratlit", 2, q.t, real if dom else UInt64.MAX, qb, laws, UInt32(0xFFFF_FFFF))
        var pb: List[Tuple[Int, UInt64]] = [(OP_ZERO, p.zero), (OP_ONE, p.one), (OP_ADD, p.add), (OP_MUL, p.mul),
            (OP_NEG, p.neg), (OP_POW, ppow), (OP_INDET, indet), (OP_COEFF, coeff)]
        var base = qd if k != 2 else _decl(w, real)
        var pd = _kind(c, w, "polylit", 3, p.t, UInt64.MAX, pb, plaws, base)
        if k == 4:
            # qpow (bound to POW) declared an ACU operator afterwards: its own declaration row is refused, at the
            # constant's operand (K1.3's AcuOperator row; S2's review), with its axioms made before the kinds.
            var acu_pow = List[UInt32]()
            acu_pow.append(_decl(w, pow))
            acu_pow.append(0)
            acu_pow.append(0)
            acu_pow.append(pow_assoc)
            acu_pow.append(pow_comm)
            acu_pow.append(0)
            _ = c._declare(DECL_ACU_OPERATOR, acu_pow, b, acu_set=List[UInt32]())
        var stop = _theory(bank, w)
        if k == 4:
            assert_true(Bool(stop), "an ACU operator over a POW-bound instance is refused")
            if stop.value().kind != RefusalKind.SIDE_CONDITION or stop.value().operand != 0:
                print("refused as", stop.value())
            assert_equal(UInt8(stop.value().kind.code), UInt8(RefusalKind.SIDE_CONDITION.code), "SIDE_CONDITION")
            assert_equal(stop.value().operand, UInt32(0), "at the declaration's constant, not a later theory row")
            continue
        if k == 0 or k == 3:
            if stop:
                print("stopped", stop.value())
            assert_true(not stop, "the rational kind (with or without its domain) and the polynomial kind over it are accepted")
            var v = DagCheckView(w[].view())
            assert_equal(v.sig_carrier(c.theory, UInt32(p.t)), pd, "the polynomial kind's CARRIER")
            assert_equal(v.sig_binding(c.theory, UInt32(coeff)), (pd << 4) | UInt32(OP_COEFF), "COEFF's BINDING")
            assert_equal(v.sig_binding(c.theory, UInt32(expo)), (qd << 4) | UInt32(OP_EXPONENT), "EXPONENT's BINDING")
        else:
            assert_true(Bool(stop), "refused")
            if stop.value().kind != RefusalKind.MISMATCH:
                print("refused as", stop.value())
            assert_equal(UInt8(stop.value().kind.code), UInt8(RefusalKind.MISMATCH.code), "MISMATCH")
    print("literal laws: R1–R7, O1–O7, F1–F2, E1–E4, P1–P4 and Q1–Q8 accepted as written, with and without a domain; a misordered guard, a non-kind base and an ACU operator over POW refused")


def run() raises:
    """Run the test's checks."""
    test_all_laws()


def main() raises:
    run()
