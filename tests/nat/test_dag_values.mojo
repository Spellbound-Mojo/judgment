"""Primitive recursive functions computed in a session against Python's integers (NR1.7)."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Expr, Fact, Frame, Session, Step, lambda_
from judgment_nat import NatArithmetic, NatName, build_arithmetic, build_nat, define_primrec, recognize

from nat.support.dag_profile import dag_session, declare_profile


struct Ev(Movable):
    """The constants and equations the evaluator rewrites with."""

    var zero: String
    var suc: String
    var ar: NatArithmetic
    var fact_zero: Fact
    var fact_suc: Fact
    var count: Int

    def __init__(out self, zero: String, suc: String, var ar: NatArithmetic, fact_zero: Fact, fact_suc: Fact):
        self.zero = zero
        self.suc = suc
        self.ar = ar^
        self.fact_zero = fact_zero
        self.fact_suc = fact_suc
        self.count = 0

    def num(self, s: Session, n: Int) raises -> Expr:
        var x = s.import_symbol(self.zero)
        var suc = s.import_symbol(self.suc)
        for _ in range(n):
            x = suc(x)
        return x

    def op(self, s: Session, name: String, args: List[Expr]) raises -> Expr:
        return s.import_symbol(name).apply(args)

    def law(self, s: Session, ctx: Frame, name: String, terms: List[Expr]) raises -> Step:
        return s.use(ctx, self.ar.get(name), terms)

    def under(mut self, s: Session, ctx: Frame, name: String, before: List[Expr], after: List[Expr],
              eq: Step) raises -> Step:
        """From `x = y`, `op (before…) x (after…) = op (before…) y (after…)`."""
        if name == "nat.suc":
            return s.congruence(s.eq_refl(ctx, s.import_symbol(self.suc)), [eq])
        self.count += 1
        var h = s.bound_var(String("test.h.", self.count), s.import_type("nat.nat"))
        var args = before.copy()
        args.append(h)
        for a in after:
            args.append(a)
        return s.congruence(s.eq_refl(ctx, lambda_(h, self.op(s, name, args))), [eq])


def evaluate(s: Session, mut e: Ev, ctx: Frame, op: String, a: Int, b: Int) raises -> Tuple[Step, Int]:
    """Prove `op (num a) (num b) = num r` (or `op (num a) = num r`); return the proof and r."""
    var na = e.num(s, a)
    if op == "add":
        if a == 0:
            return (e.law(s, ctx, "nat.add_zero_left", [e.num(s, b)]), b)
        var inner = evaluate(s, e, ctx, "add", a - 1, b)
        var unfold = e.law(s, ctx, "nat.add_suc_left", [e.num(s, a - 1), e.num(s, b)])
        return (s.eq_trans(unfold, e.under(s, ctx, "nat.suc", [], [], inner[0])), inner[1] + 1)
    if op == "mult":
        if a == 0:
            return (e.law(s, ctx, "nat.mult_zero_left", [e.num(s, b)]), 0)
        var inner = evaluate(s, e, ctx, "mult", a - 1, b)
        var unfold = e.law(s, ctx, "nat.mult_suc_left", [e.num(s, a - 1), e.num(s, b)])
        var moved = e.under(s, ctx, "nat.add", [], [e.num(s, b)], inner[0])
        var sum = evaluate(s, e, ctx, "add", inner[1], b)
        return (s.eq_trans(s.eq_trans(unfold, moved), sum[0]), sum[1])
    if op == "pred":
        if a == 0:
            return (e.law(s, ctx, "nat.pred.zero", []), 0)
        return (e.law(s, ctx, "nat.pred.suc", [e.num(s, a - 1)]), a - 1)
    if op == "sub":
        if b == 0:
            return (e.law(s, ctx, "nat.sub.zero", [na]), a)
        var inner = evaluate(s, e, ctx, "sub", a, b - 1)
        var unfold = e.law(s, ctx, "nat.sub.suc", [na, e.num(s, b - 1)])
        var moved = e.under(s, ctx, "nat.pred", [], [], inner[0])
        var last = evaluate(s, e, ctx, "pred", inner[1], 0)
        return (s.eq_trans(s.eq_trans(unfold, moved), last[0]), last[1])
    if a == 0:
        return (s.use(ctx, e.fact_zero), 1)
    var inner = evaluate(s, e, ctx, "fact", a - 1, 0)
    var unfold = s.use(ctx, e.fact_suc, [e.num(s, a - 1)])
    var moved = e.under(s, ctx, "nat.mult", [na], [], inner[0])
    var product = evaluate(s, e, ctx, "mult", a, inner[1])
    return (s.eq_trans(s.eq_trans(unfold, moved), product[0]), product[1])


def test_reference_values() raises:
    var s = dag_session()
    declare_profile(s)
    var budget = Budget(UInt64.MAX)
    var nt = build_nat(s, recognize(s, budget), budget)
    var ar = build_arithmetic(s, nt, budget)
    var zero = nt.get(NatName.ZERO).name
    var suc = nt.get(NatName.SUC).name
    var nat = s.import_type(nt.get(NatName.NAT).name)
    var x = s.bound_var("test.x", nat)
    var r = s.bound_var("test.r", nat)
    var one = s.import_symbol(suc)(s.import_symbol(zero))
    var step = lambda_(x, lambda_(r, s.import_symbol("nat.mult")(s.import_symbol(suc)(x), r)))
    var fact = define_primrec(s, nt, "test.fact", one, step, budget)
    var e = Ev(zero, suc, ar^, fact.zero_eq, fact.suc_eq)
    var ctx = s.base()
    var cases = 0
    var text = open("tests/reference/nat_vectors.txt", "r").read()
    for raw in text.splitlines():
        var line = String(raw)
        var parts = line.split(" ")
        var f = List[String]()
        for part in parts:
            f.append(String(part))
        if f[0] == "nat-vectors":
            continue
        var a = atol(f[1])
        var b = 0 if f[2] == "-" else atol(f[2])
        var expected = atol(f[3])
        var proved = evaluate(s, e, ctx, f[0], a, b)
        assert_equal(proved[1], expected, line)
        var args: List[Expr] = [e.num(s, a)]
        if f[2] != "-":
            args.append(e.num(s, b))
        var name = "test.fact" if f[0] == "fact" else String("nat.", f[0])
        var stated = e.op(s, name, args) == e.num(s, expected)
        assert_true(proved[0].statement().same_as(stated), line)
        cases += 1
    assert_equal(cases, 31)


def run() raises:
    """Run the test's checks."""
    test_reference_values()
    print("dag values: ok")


def main() raises:
    run()
