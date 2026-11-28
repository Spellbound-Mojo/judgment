"""Binder and computed numeral boundaries require explicit specialization."""

from judgment_shell import LibErrorKind, Session, arrow, forall
from library.support.authoring_numbers import numeric_setup
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_tactic_apply_inference")
    var s = Session()
    var T = s.declare_type("T")
    var D = s.symbol("D", arrow(T, s.prop_type()))
    var source = s.theorem("binder_rule")
    var A = source.type_var("A")
    var f = source.var("f", arrow(A, s.prop_type()))
    var z = source.bound_var("z", A)
    var body = forall(z, f(z))
    source.goal(body == body)
    source.rfl()
    var rule = source.finish()
    var proof = s.theorem("binder_use")
    var w = proof.bound_var("w", T)
    var target = forall(w, D(w))
    proof.goal(target == target)
    var t = proof.tactics()
    var before = proof.format()
    try:
        _ = proof.by(t.apply(rule).or_else(t.rfl()))
        c.check(False, "binder inference refusal silently selected reflexivity")
    except error:
        c.check(error.kind == LibErrorKind.NO_MATCH and not error.kernel_kind, "binder-shaped inference remains an explicit typed refusal")
    c.check(proof.format() == before, "unsupported binder inference preserves the draft")
    c.check(proof.by(t.apply(rule, type_args=[T], terms=[D])).status() == "solved", "explicit specialization checks the binder instance")
    c.check(len(proof.finish().axioms()) == 0, "binder specialization introduces no axioms")

    var generic = s.theorem("generic")
    var B = generic.type_var("B")
    var v = generic.var("v", B)
    _ = generic.given("condition", v == v)
    generic.goal(v == v)
    generic.rfl()
    var generic_rule = generic.finish()
    var a = s.symbol("a", T)
    var b = s.symbol("b", T)
    var replay = s.theorem("replay", a == a)
    before = replay.format()
    c.check(replay.by(t.apply(generic_rule, terms=[b], using=[replay.refl(b)])).status() == "no_match", "replay infers types from explicit terms and checks a pure target mismatch")
    c.check(replay.format() == before, "classification replay never changes the public draft")
    try:
        _ = replay.by(t.apply(generic_rule, terms=[b], using=[replay.refl(a)]).or_else(t.rfl()))
        c.check(False, "classification replay hid invalid explicit premise evidence")
    except error:
        c.check(error.kind == LibErrorKind.NO_MATCH and not error.kernel_kind, "failed checked replay retains the original inference error and provenance")
    c.check(replay.by(t.apply(generic_rule, terms=[b], using=[replay.refl(b)]).or_else(t.rfl())).status() == "solved", "bounded checked replay permits a genuine alternative")
    _ = replay.finish()

    var n = Session()
    var setup = numeric_setup(n, "Z", False)
    var numbers = setup.numbers.integers("Z.literals", setup.lt, setup.le, setup.laws)
    var arithmetic = n.theorem("numeral_rule")
    var x = arithmetic.var("x", setup.kind)
    arithmetic.goal((x + 1) == (x + 1))
    arithmetic.rfl()
    var numeric_rule = arithmetic.finish()
    var numeric = n.theorem("numeral_use", numbers.number(3) == numbers.number(3))
    var nt = numeric.tactics()
    before = numeric.format()
    try:
        _ = numeric.by(nt.apply(numeric_rule).or_else(nt.rfl()))
        c.check(False, "literal structural mismatch silently selected reflexivity")
    except error:
        c.check(error.kind == LibErrorKind.NO_MATCH and not error.kernel_kind, "numeral inference does not invert computation to guess an argument")
    c.check(numeric.format() == before, "numeral inference refusal preserves its goal")
    c.check(numeric.by(nt.apply(numeric_rule, terms=[numbers.number(2)])).status() == "solved", "chosen numeral instance is checked by kernel computation")
    var result = numeric.finish()
    c.check(result.statement().same_as(numbers.number(3) == numbers.number(3)) and len(result.axioms()) == 15 and len(result.admissions()) == 0, "computed specialization retains its explicit arithmetic laws")
    c.finish()
