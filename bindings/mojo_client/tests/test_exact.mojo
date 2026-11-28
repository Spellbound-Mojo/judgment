"""Exact numbers and Scalar through the Mojo client (the default core).

    pixi run python bindings/build_core.py --run bindings/mojo_client/tests/test_exact.mojo --include docs/examples

- apn `Integer` and `Rational` arguments cross exactly, at any size; `number(Int)` and `number(Integer)`, and
  `rational(Int, Int)` and `rational(Integer, Integer)`, build the same terms.
- A `Budget` is charged, and written back when the call fails.
- Scalar's profiles are objects; `literal` takes the kernel's literal values.
"""

from apn_mojo import Integer, Rational

from judgment import Budget, GuardDecision, LibErrorKind, NativeNames, ProfileLevel, ScalarAtom, Session, build_scalar, session
from judgment.exact import (
    ExactPoint, ExactValue, FilterConfig, FilterVerdict, LiteralValue, NumericValue, PolyTerm, PolyValue, decide,
    evaluate, literal, number, polynomial, rational, refute,
)
from arithmetic_theory import arithmetic_theory


def check(label: String, ok: Bool) raises:
    if not ok:
        raise Error(String("FAILED: ", label))
    print("ok", label)


def main() raises:
    var s = Session()
    var t = arithmetic_theory(s)
    var q = t.rational
    var small: List[Int] = [0, 1, -1, 12345, -9223372036854775807 - 1, 9223372036854775807]
    for n in small:
        check(String("number(Int) = number(Integer) for ", n), number(q, Integer(n)).same_as(q.number(n)))
    var digits = String("1")
    for _ in range(10000):
        digits += "0"
    var big = Integer(digits)
    check("a 10,001-digit integer", number(q, big).same_as(q.number(digits)))
    check("negative big integer", number(q, -big).same_as(q.number(String("-", digits))))
    check("rational(Integer, Integer) is reduced", rational(q, Integer(-10), Integer(-12)).same_as(q.rational(5, 6)))
    check("rational(Int, Int) = rational(Integer, Integer)", rational(q, Integer(3), Integer(-9)).same_as(q.rational(3, -9)))
    var p = t.polynomial
    var x = p.indeterminate(0)
    var coefficients: List[Rational] = [Rational(-1), Rational(0), Rational(1)]
    check("polynomial(List[Rational])", polynomial(p, coefficients).same_as((x + p.number(1)) * (x - p.number(1))))

    var budget = Budget(100_000_000)
    var profile = build_scalar(budget, ProfileLevel.EXACT_ARITHMETIC)
    check("a charged budget", budget.remaining < 100_000_000)
    var ss = session(profile, work=10_000_000)
    var kind = profile.literal_kind(ss)
    var half = literal(ss, kind, LiteralValue(Rational(Integer(1), Integer(2))))
    var again = literal(ss, kind, LiteralValue(Rational(Integer(2), Integer(4))))
    check("literal values are reduced", half.same_as(again))
    var poly = PolyValue([PolyTerm([(Int64(0), UInt32(2))], Rational(Integer(1), Integer(3)))])
    check("a polynomial literal value writes", String(LiteralValue(poly^)).byte_length() > 0)

    var sx = session(profile, ["x"], work=100_000_000)
    var plus = profile.constant(sx, "plus")
    var one = profile.constant(sx, "one")
    var sym = sx.import_symbol("x")
    var h = literal(sx, profile.literal_kind(sx), LiteralValue(Rational(Integer(1), Integer(2))))
    var at = ExactPoint([(sym, ExactValue(Rational(3)))])
    var value = evaluate(sx, profile, plus(sym, h), at)
    check("evaluate gives a ball", value.kind == NumericValue.BALL)
    var ball = value.ball.value().copy()
    var gap = ball.real_mid - Rational(Integer(7), Integer(2))
    check("an enclosure of 7/2", gap <= ball.real_rad and -gap <= ball.real_rad)
    check("decide", decide(sx, profile, ScalarAtom(ScalarAtom.FINITE, [sym]), at) == GuardDecision.HOLDS)
    var verdict = refute(sx, profile, plus(sym, one), sym, profile.constant(sx, "finite")(sym), [sym])
    check("refute finds a counterexample", verdict.kind == FilterVerdict.REFUTED)
    check("its witness names x", verdict.witness.value().assignment[0][0].same_as(sym))

    var tiny = Budget(10)
    var refused = False
    try:
        _ = build_scalar(tiny, ProfileLevel.FOUNDATION)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    check("an exhausted budget is LIMIT", refused and tiny.remaining <= 10)

    var names = NativeNames()
    names.add("type", "bool", "HOL.bool")
    var copied = names.copy()
    names.add("type", "nat", "Nat.nat")
    check("a NativeNames copy is a new object", len(names) == 2 and len(copied) == 1)
    var c = FilterConfig()
    check("FilterConfig defaults", c.seed == 0x5CA1A7 and c.random_points == 256 and len(c.scales) == 3)
    _ = ExactValue(Rational(Integer(1), Integer(2)))
    print("EXACT CLIENT PASS")
