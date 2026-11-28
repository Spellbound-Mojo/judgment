"""Explicitly selected rewrite theorems infer only determined arguments."""

from judgment_shell import Fact, LibErrorKind, Session, arrow, forall, implies
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_rewrite_inference")
    var s = Session()
    var source = s.theorem("congruence")
    var A = source.type_var("A")
    var x = source.var("x", A)
    var y = source.var("y", A)
    var f = source.var("f", arrow(A, A))
    var xy = source.given("xy", x == y)
    source.goal(f(x) == f(y))
    _ = source.lhs().at(x).rw(xy)
    source.rfl()
    var congruence = source.finish()

    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var b = s.symbol("b", T)
    var map_ = s.symbol("map", arrow(T, T))
    var consumer = s.theorem("nested", implies(a == b, map_(map_(a)) == map_(map_(b))))
    var ab = consumer.intro()
    var focus = consumer.lhs().at(map_(a))
    var original = consumer.target()
    var rejected = False
    try:
        _ = focus.rw(congruence)
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected and consumer.target().same_as(original), "a conditional rewrite never invents missing premise evidence")
    _ = focus.rw(congruence, using=[ab])
    consumer.rfl()
    c.check(len(consumer.finish().axioms()) == 0, "the selected occurrence and explicit premise determine type, function, and arguments")

    var inverse = s.theorem("injective")
    var B = inverse.type_var("B")
    var C = inverse.type_var("C")
    var F = inverse.var("F", arrow(B, C))
    var G = inverse.var("G", arrow(C, B))
    var u = inverse.bound_var("u", B)
    var left_inverse = inverse.given("left_inverse", forall(u, G(F(u)) == u))
    var v = inverse.var("v", B)
    var w = inverse.var("w", B)
    var same_image = inverse.given("same_image", F(v) == F(w))
    inverse.goal(v == w)
    _ = inverse.lhs().rw(left_inverse, reverse=True)
    _ = inverse.lhs().at(F(v)).rw(same_image)
    _ = inverse.lhs().rw(left_inverse)
    inverse.rfl()
    c.check(len(inverse.finish().axioms()) == 0, "reverse and forward rewrites infer local quantified instances in the selected scope")

    var under = s.theorem("under_forall")
    var equality = under.given("equality", a == b)
    var z = under.bound_var("z", T)
    under.goal(forall(z, map_(a) == z) == forall(z, map_(b) == z))
    var opened = under.lhs().under("z")
    _ = opened.body().at(map_(a)).rw(congruence, using=[equality])
    _ = opened.finish()
    under.rfl()
    c.check(len(under.finish().axioms()) == 0, "inferred rewrites also work inside explicit binder scopes")

    var scoped = s.theorem("fresh_binder_argument")
    var binder = scoped.bound_var("z", T)
    var pointwise = scoped.given("pointwise", forall(binder, map_(binder) == binder))
    scoped.goal(forall(binder, map_(map_(binder)) == binder) == forall(binder, binder == binder))
    var body_scope = scoped.lhs().under("z")
    var fresh = body_scope.variable()
    _ = body_scope.body().at(map_(fresh)).rw(pointwise)
    _ = body_scope.body().at(map_(fresh)).rw(pointwise)
    _ = body_scope.finish()
    scoped.rfl()
    c.check(len(scoped.finish().axioms()) == 0, "a fresh binder argument is inferred only in its opened scope")

    var identity = s.theorem("identity")
    var U = identity.type_var("U")
    _ = identity.type_var("Unused")
    var item = identity.var("item", U)
    _ = identity.var("unused", U)
    identity.goal(item == item)
    identity.rfl()
    var identity_rule = identity.finish()
    var explicit = s.theorem("explicit", a == a)
    var selected = explicit.lhs()
    rejected = False
    try:
        _ = selected.rw(identity_rule)
    except error:
        rejected = error.kind == LibErrorKind.SHAPE
    c.check(rejected and selected.expression().same_as(a), "unused rewrite parameters require explicit choices and leave the focus valid")
    _ = selected.rw(identity_rule, type_args=[T, T], terms=[a, b])
    explicit.rfl()
    _ = explicit.finish()

    var mismatch = s.theorem("mismatch", map_(a) == map_(a))
    var no_evidence = s.proof()
    var external = no_evidence.assume(a == b)
    rejected = False
    try:
        _ = mismatch.lhs().rw(congruence, using=[external])
    except error:
        rejected = True
    c.check(rejected and mismatch.lhs().expression().same_as(map_(a)), "inference cannot grant scope to external premise evidence")
    rejected = False
    try:
        _ = mismatch.lhs().rw(congruence, terms=[b], using=[mismatch.refl(a)])
    except error:
        rejected = error.kind == LibErrorKind.NO_MATCH
    c.check(rejected and mismatch.lhs().expression().same_as(map_(a)), "explicit arguments cannot contradict inferred occurrences or premises")
    mismatch.rfl()
    _ = mismatch.finish()
    c.finish()
