"""Behavioral tests for the switched public `judgment` and `scalar` APIs."""
from std.testing import TestSuite, assert_equal, assert_false, assert_true
from apn_mojo import Integer, Rational
from termbank import Budget

from judgment import (
    ExactPoint, ExactValue, FilterConfig, FilterVerdict, GuardDecision, NumericValue, ProfileLevel, Session,
    build_classical, build_scalar, build_scalar_poly, decide, default_context, evaluate, refute, session,
)
from judgment_core import LiteralValue
from judgment_shell import ClaimTable, DependencyClass, Fact, LibErrorKind, TermView, label, view as dag_view
from scalar import ScalarAtom, ScalarProfile, class_split, identity, is_generic, literal_facts, reify, to_guard


def _class(fact: Fact) raises -> DependencyClass:
    # The class of the fact's own declaration among its dependencies (an axiom assumes itself).
    for dependency in fact.dependencies():
        if dependency.declaration == fact.declaration():
            return dependency.cls
    raise Error("the fact's declaration is not among its dependencies")


def _profile_classes(s: Session, g1: Fact) raises:
    # X1.2 and Definition E-1: Scalar's axioms and the classical principles are PROFILE_AXIOM in a session over the
    # sealed profile; a user's axiom is UNCLASSIFIED; a theorem citing G1 is labelled with PROFILE_AXIOM.
    assert_true(_class(g1) == DependencyClass.PROFILE_AXIOM, "G1")
    for name in ["scalar.G7", "scalar.G6b", "classical.choice", "classical.excluded_middle", "classical.funext",
                 "classical.infinity"]:
        assert_true(_class(s.fact(name)) == DependencyClass.PROFILE_AXIOM, name)
    assert_true(_class(s.fact("scalar.nat0")) == DependencyClass.DEFINITION, "a definition's equation")
    var user = s.axiom("user.extra", s.true_())
    assert_true(_class(user) == DependencyClass.UNCLASSIFIED, "an axiom the user declares")
    var theorem = s.prove_step("user.from_g1", s.cite(g1))
    var budget = Budget(10_000_000)
    var cited = label(s, ClaimTable(s), s.cite(theorem), budget)
    var profile_axiom = False
    var unclassified = False
    for cls in cited.classes:
        profile_axiom = profile_axiom or cls == DependencyClass.PROFILE_AXIOM
        unclassified = unclassified or cls == DependencyClass.UNCLASSIFIED
    assert_true(profile_axiom, "a theorem citing G1 is labelled PROFILE_AXIOM")
    assert_true(not unclassified, "and rests on no ordinary axiom")
    # A fork carries the class; its merge keeps it.
    var fork = s.fork(work=20_000_000)
    assert_true(_class(fork.fact("scalar.G1")) == DependencyClass.PROFILE_AXIOM, "G1 in a fork")
    s.merge(fork)
    assert_true(_class(s.fact("classical.choice")) == DependencyClass.PROFILE_AXIOM, "choice after the merge")


def _rows(profile: ScalarProfile) raises -> List[String]:
    # Each declaration of the profile's catalog, in order: name, kind and id, then a fact's statement node and text.
    var s = Session.open(profile.snapshot, work=100_000_000)
    var out = List[String]()
    for entry in profile._declarations:
        var row = String(entry.name, " ", entry.kind, " ", entry.decl)
        try:
            var fact = s.fact(entry.name)
            row += String(" ", fact.statement_node(), " ", fact.format())
        except e:
            assert_equal(e.kind, LibErrorKind.NO_MATCH, "only types and constants have no fact")
        out.append(row^)
    return out^


def _deterministic_prefixes(arithmetic: ScalarProfile) raises:
    # Two independent foundation builds must agree. Reuse one for the prefix check.
    var first = Budget(20_000_000)
    var again = Budget(20_000_000)
    var foundation = build_scalar(first, ProfileLevel.FOUNDATION)
    var x1 = _rows(foundation)
    var x1_again = _rows(build_scalar(again, ProfileLevel.FOUNDATION))
    assert_equal(len(x1), len(x1_again))
    for i in range(len(x1)):
        assert_equal(x1[i], x1_again[i])
    # Arithmetic's ACU operators canonicalize statements read through its snapshot (x + 1 reads as 1 + x), so the prefix is
    # compared by declaration: name, kind and id.
    assert_true(len(arithmetic._declarations) > len(foundation._declarations), "arithmetic extends the foundation")
    for i in range(len(foundation._declarations)):
        ref a = foundation._declarations[i]
        ref b = arithmetic._declarations[i]
        assert_true(a.name == b.name and a.kind == b.kind and a.decl == b.decl,
                    String("foundation is a prefix of arithmetic: ", a.name))


def test_build_classical_and_x1_session() raises:
    var b_cl = Budget(5_000_000)
    var cl = build_classical(b_cl)
    var s_cl = Session.open(cl, work=1_000_000)
    assert_true(_class(s_cl.fact("classical.excluded_middle")) == DependencyClass.PROFILE_AXIOM,
                "build_classical's axioms are profile axioms")

    var b1 = Budget(20_000_000)
    var profile = build_scalar(b1, ProfileLevel.FOUNDATION)
    assert_true(profile.level == ProfileLevel.FOUNDATION)
    assert_false(profile.has_literal_kind())
    assert_equal(len(profile.definitions()), 8)
    assert_equal(len(profile.theorems()), 8)

    var s = session(profile, ["x", "y"], work=20_000_000)
    var base = default_context(s)
    assert_true(base.context() != s.root().context(), "session base carries finite hypotheses")
    var x = s.import_symbol("x")
    var y = s.import_symbol("y")
    var plus = profile.constant(s, "plus")
    assert_true(plus(x, y).format().byte_length() > 0)
    var g1 = profile.fact(s, "G1")
    assert_equal(len(s.cite(g1).hypotheses()), 0)
    var cases = class_split(s, profile, base, x)
    assert_equal(len(cases), 4)
    _profile_classes(s, g1)
    # A session over the profile, sealed, keeps the classes; so does a session over that snapshot.
    var plain = Session.open(profile.snapshot, work=20_000_000)
    var resealed = Session.open(plain.seal(), work=20_000_000)
    assert_true(_class(resealed.fact("scalar.G1")) == DependencyClass.PROFILE_AXIOM, "G1 after a seal")
    assert_true(_class(resealed.fact("classical.choice")) == DependencyClass.PROFILE_AXIOM, "choice after a seal")
    # Unsupported profile levels refuse with UNSUPPORTED.
    var bad_b = Budget(1_000_000)
    var refused = False
    try:
        _ = build_scalar(bad_b, ProfileLevel.LIBRARY)
    except e:
        refused = e.kind == LibErrorKind.UNSUPPORTED
    assert_true(refused)


def test_exact_arithmetic_profile() raises:
    var b2 = Budget(200_000_000)
    var profile = build_scalar(b2, ProfileLevel.EXACT_ARITHMETIC)
    assert_true(profile.level == ProfileLevel.EXACT_ARITHMETIC)
    assert_true(profile.has_literal_kind())
    _deterministic_prefixes(profile)

    var s = session(profile, ["x"], work=100_000_000)
    var kind = profile.literal_kind(s)
    var half = s.literal(kind, LiteralValue(Rational(Integer(1), Integer(2))))
    var third = s.literal(kind, LiteralValue(Rational(Integer(1), Integer(3))))
    var five_sixths = s.literal(kind, LiteralValue(Rational(Integer(5), Integer(6))))
    var plus = profile.constant(s, "plus")
    assert_equal(plus(half, third).node(), five_sixths.node())

    var lf_budget = Budget(50_000_000)
    var facts = literal_facts(s, profile, Rational(Integer(1), Integer(2)), lf_budget)
    assert_equal(len(facts), 4)
    # X2.3: the kernel evaluates (2/3)^(-2) to 9/4 and declines 0^0; the literal facts of the done-when values.
    var power = profile.constant(s, "pow")
    var two_thirds = s.literal(kind, LiteralValue(Rational(Integer(2), Integer(3))))
    var minus_two = s.literal(kind, LiteralValue(Rational(Integer(-2), Integer(1))))
    var nine_quarters = s.literal(kind, LiteralValue(Rational(Integer(9), Integer(4))))
    assert_equal(power(two_thirds, minus_two).node(), nine_quarters.node())
    var zero_literal = s.literal(kind, LiteralValue(Rational(Integer(0), Integer(1))))
    var view_budget = Budget(1_000)
    assert_true(dag_view(s, power(zero_literal, zero_literal), view_budget).kind() != TermView.LITERAL,
                "0^0 is not evaluated")
    var big = Integer(1)
    for _ in range(30):
        big = big * Integer(10)
    var values: List[Rational] = [Rational(Integer(0), Integer(1)), Rational(Integer(-7), Integer(1)),
                                  Rational(big, Integer(1)), Rational(Integer(0) - big, Integer(3))]
    for value in values:
        assert_equal(len(literal_facts(s, profile, value, lf_budget)), 4)

    # X2.1: conversion identifies a + (b + c) with c + (a + b), and x * 1 with x.
    var t = session(profile, ["a", "b", "c"], work=100_000_000)
    var ta = t.import_symbol("a")
    var tb = t.import_symbol("b")
    var tc = t.import_symbol("c")
    var tplus = profile.constant(t, "plus")
    var ttimes = profile.constant(t, "times")
    var shuffled = tplus(ta, tplus(tb, tc))
    _ = t.convert(t.refl(shuffled), shuffled == tplus(tc, tplus(ta, tb)))
    var scaled = ttimes(ta, profile.constant(t, "one"))
    _ = t.convert(t.refl(scaled), scaled == ta)

    var x = s.import_symbol("x")
    var fin_atom = ScalarAtom(ScalarAtom.FINITE, [x])
    assert_true(is_generic(fin_atom))
    for kind in range(10):
        assert_equal(is_generic(ScalarAtom(UInt8(kind), [x])), kind == Int(ScalarAtom.FINITE) or kind == Int(ScalarAtom.NONZERO),
                     "only finiteness and nonzero are generic (X4)")
    var gb = Budget(10_000_000)
    var guard = to_guard(s, profile, fin_atom, gb)
    assert_equal(guard.node(), profile.constant(s, "finite")(x).node())

    var pt = ExactPoint([(x, ExactValue(Rational(3)))])
    var val = evaluate(s, profile, plus(x, half), pt)
    assert_equal(val.kind, NumericValue.BALL)
    var dec = decide(s, profile, fin_atom, pt)
    assert_true(dec == GuardDecision.HOLDS)
    var verdict = refute(s, profile, plus(x, profile.constant(s, "one")), x, guard, [x], FilterConfig())
    assert_equal(verdict.kind, FilterVerdict.REFUTED)
    assert_true(Bool(verdict.witness))
    assert_equal(verdict.witness.value().assignment[0][0].node(), x.node())

    # X5 polynomial extension + reify / identity + literal_kind / theorems enumeration.
    var bp = Budget(200_000_000)
    var poly = build_scalar_poly(profile, bp)
    var poly_thms = poly.theorems()
    assert_equal(len(poly_thms), len(profile.theorems()), "poly theory keeps profile proven theorems")
    var poly_laws = poly.polynomial_laws()
    assert_equal(len(poly_laws), 20, "poly theory exposes all 20 polynomial extension laws")
    var sp = Session.open(poly.snapshot, work=100_000_000)
    var poly_kind = poly.literal_kind(sp)
    assert_equal(poly_kind.name(), "scalar.poly.polynomials")
    for law in poly_laws:
        assert_true(law.startswith("poly."))
        assert_true(poly.fact(sp, law).declaration() > 0)
    var eval_add_fact = poly.fact(sp, "poly.eval_add")
    assert_true(eval_add_fact.declaration() > 0)
    var first_poly_thm = poly.fact(sp, poly_thms[0])
    assert_true(first_poly_thm.declaration() > 0)
    var scalar_ty = sp.import_type("scalar.Scalar")
    var px = sp.symbol("px", scalar_ty)
    var py = sp.symbol("py", scalar_ty)
    var pplus = poly.constant(sp, "plus")
    var rb = Budget(50_000_000)
    var reified = reify(sp, poly, sp.base(), pplus(px, py), rb)
    assert_equal(len(reified.atoms), 2)
    var ib = Budget(50_000_000)
    var id_step = identity(sp, poly, sp.base(), pplus(px, py), pplus(py, px), ib)
    assert_true(Bool(id_step))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
