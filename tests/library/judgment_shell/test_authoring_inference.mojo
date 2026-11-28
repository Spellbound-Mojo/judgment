"""Unambiguous arguments are inferred without specializing rigid parameters."""

from judgment_shell import Session, arrow, implies
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_inference")
    var s = Session()
    var refl = s.theorem("reflexivity")
    var A = refl.type_var("A")
    var x = refl.var("x", A)
    refl.goal(x == x)
    refl.rfl()
    var reflexivity = refl.finish()
    var P = s.prop("P")
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var f = s.symbol("f", arrow(T, T))
    var consumer = s.theorem("consumer", P == P)
    consumer.exact(consumer.use(reflexivity, terms=[P]))
    c.check(len(consumer.finish().axioms()) == 0, "type argument is inferred at Prop")
    var function = s.theorem("function", f == f)
    function.exact(function.use(reflexivity, terms=[f]))
    _ = function.finish()
    c.check(True, "type inference accepts a function type")
    var inferred = s.theorem("inferred", a == a)
    c.check(len(inferred.apply(reflexivity)) == 0, "apply infers both type and term arguments from the goal")
    _ = inferred.finish()
    var generic = s.theorem("generic")
    var B = generic.type_var("B")
    var b = generic.var("b", B)
    generic.goal(b == b)
    _ = generic.apply(reflexivity)
    c.check(len(generic.finish().type_params()) == 1, "inference preserves the consumer's rigid type parameter")

    var join = s.theorem("join")
    var ps = join.props("p q")
    var hp = join.given("hp", ps[0])
    var hq = join.given("hq", ps[1])
    join.goal(ps[0] & ps[1])
    join.exact(join.conjoin(hp, hq))
    var conjunction = join.finish()
    var use_join = s.theorem("use_join", implies(P, P & P))
    _ = use_join.intro()
    var premises = use_join.apply(conjunction)
    c.check(len(premises) == 2, "inferred application exposes every missing premise")
    premises[0].assumption()
    premises[1].assumption()
    _ = use_join.finish()

    var mismatch = s.theorem("mismatch", a == f(a))
    var rejected = False
    try:
        _ = mismatch.apply(reflexivity)
    except error:
        rejected = True
    c.check(rejected and len(mismatch.obligations()) == 1, "conflicting repeated arguments fail atomically")
    var unused = s.theorem("unused")
    _ = unused.type_var("U")
    unused.goal(P == P)
    unused.rfl()
    var unused_fact = unused.finish()
    var ambiguous = s.theorem("ambiguous", P == P)
    rejected = False
    try:
        _ = ambiguous.use(unused_fact)
    except error:
        rejected = True
    c.check(rejected, "unused type arguments still require an explicit choice")
    ambiguous.exact(ambiguous.use(unused_fact, type_args=[T]))
    _ = ambiguous.finish()
    c.finish()
