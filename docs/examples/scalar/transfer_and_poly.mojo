"""Prove guarded rational-function and polynomial identities, split carrier cases, and check literal facts."""
from apn_mojo import Integer, Rational
from judgment import (
    ProfileLevel, ScalarAtom, Session, TransferResult, build_scalar, build_scalar_poly, class_split,
    identity, implies, is_generic, literal_facts, reify, session, to_guard, transfer,
)
from std.testing import assert_equal, assert_false, assert_true
from termbank import Budget


def main() raises:
    var budget = Budget(1_000_000_000)
    var profile = build_scalar(budget, ProfileLevel.POWERS_AND_ROOTS)

    # 1. Rational-function transfer derives the exact generic guard and a checked proof.
    var s = session(profile, ["x"], work=200_000_000)
    var x = s.import_symbol("x")
    var zero = profile.constant(s, "zero")
    var one = profile.constant(s, "one")
    var plus = profile.constant(s, "plus")
    var times = profile.constant(s, "times")
    var neg = profile.constant(s, "neg")
    var inv = profile.constant(s, "inv")
    var finite = profile.constant(s, "finite")

    var x_minus_one = plus(x, neg(one))
    var lhs = times(plus(times(x, x), neg(one)), inv(x_minus_one))
    var rhs = plus(x, one)
    var tb = Budget(100_000_000)
    var proved = transfer(s, profile, s.base(), lhs, rhs, tb)
    assert_equal(Int(proved.kind()), Int(TransferResult.PROVED))
    var guard = proved.guard()
    assert_equal(len(guard), 2)
    assert_true(guard[0].same_as(finite(x)))
    assert_true(guard[1].same_as(~(x_minus_one == zero)))
    var step = proved.step()
    assert_equal(len(step.hypotheses()), 0)
    assert_true(step.statement().same_as(implies(guard[0] & guard[1], lhs == rhs)))
    print("Rational transfer guard atoms:", len(guard))
    print("Transfer guard:", guard[0].format(), "and", guard[1].format())

    # 2. Translate guard atoms, split G1's four carrier cases, and prove literal domain facts.
    var nz_atom = ScalarAtom(ScalarAtom.NONZERO, [x_minus_one])
    var real_atom = ScalarAtom(ScalarAtom.REAL, [x])
    assert_true(is_generic(nz_atom))
    assert_false(is_generic(real_atom))
    var nz_guard = to_guard(s, profile, nz_atom, tb)
    assert_true(nz_guard.same_as(guard[1]))

    var cases = class_split(s, profile, s.base(), x)
    assert_equal(len(cases), 4)
    assert_false(Bool(cases[0].witness))
    assert_true(Bool(cases[3].witness))

    var lit_steps = literal_facts(s, profile, Rational(Integer(1), Integer(2)), tb)
    assert_equal(len(lit_steps), 4)
    print("Guard atom generic:", is_generic(nz_atom), "| class_split cases:", len(cases), "| literal_facts for 1/2:", len(lit_steps))

    # 3. Polynomial reification proves algebraic identities under atom finiteness.
    var poly = build_scalar_poly(profile, budget)
    var ps = Session.open(poly.sealed_snapshot(), work=200_000_000)
    var scalar_ty = ps.import_type("scalar.Scalar")
    var a = ps.symbol("a", scalar_ty)
    var b = ps.symbol("b", scalar_ty)
    var p_plus = poly.constant(ps, "plus")
    var p_times = poly.constant(ps, "times")
    var p_one = poly.constant(ps, "one")
    var p_pow = poly.constant(ps, "pow")
    var p_finite = poly.constant(ps, "finite")

    var two = p_plus(p_one, p_one)
    var expanded = p_plus(p_plus(p_pow(a, two), p_times(two, p_times(a, b))), p_pow(b, two))
    var squared = p_pow(p_plus(a, b), two)
    var rb = Budget(50_000_000)
    var reified = reify(ps, poly, ps.base(), squared, rb)
    assert_equal(len(reified.atoms), 2)
    var id_step = identity(ps, poly, ps.base(), squared, expanded, rb)
    assert_true(Bool(id_step))
    assert_equal(len(id_step.value().hypotheses()), 0)
    var expected = implies(p_finite(reified.atoms[0]) & p_finite(reified.atoms[1]), squared == expanded)
    assert_true(id_step.value().statement().same_as(expected))
    print("Polynomial reification atoms:", len(reified.atoms))
    print("Polynomial identity: proved (a + b)^2 = a^2 + 2ab + b^2 under finite(a) and finite(b)")
