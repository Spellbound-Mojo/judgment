"""Explicit endpoint steps infer arguments while retaining checked conditions."""

from judgment_shell import Session, Step, arrow, forall, implies
from library.support.authoring_numbers import numeric_setup
from library.support.check import Checker


def ordinary(mut c: Checker, focused: Bool, form: Int) raises:
    var s = Session()
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var b = s.symbol("b", T)
    var f = s.symbol("f", arrow(T, T))
    var D = s.symbol("D", arrow(T, s.prop_type()))
    var E = s.symbol("E", arrow(T, s.prop_type()))
    var proof = s.theorem("conditional")
    var t = proof.bound_var("t", T)
    var u = proof.bound_var("u", T)
    var statement = forall(t, implies(D(t), f(t) == t))
    var next = a
    if form == 1:
        statement = forall(t, implies(D(t) & E(t), f(t) == t))
    elif form == 2:
        statement = forall(t, implies(D(t), forall(u, implies(E(u), f(t) == u))))
        next = b
    elif form == 3:
        statement = implies(D(a), f(a) == a)
    var law = proof.given("law", statement)
    var da = proof.given("da", D(a))
    var en = proof.given("en", E(next))
    proof.goal(f(a) == next)
    var evidence: List[Step] = [da]
    if form == 1:
        evidence = [proof.conjoin(da, en)]
    elif form == 2:
        evidence.append(en)
    var chain = proof.calc(f(a))
    var after = proof.calc(f(a))
    var parent = proof.format()
    # The old third positional argument remains the label.
    chain.eq(next, law, "chosen αβ law", premises=evidence)
    c.check(proof.format() == parent and len(chain.obligations()) == 0, "an immediate conditional append creates no subgoals or parent edits")
    c.check(chain.format() == "f(a)\n= " + next.format() + " [chosen αβ law: checked]", "condition evidence leaves the authored label and endpoints visible")
    if focused:
        var selected = proof.lhs().to(next, using=law, premises=evidence)
        c.check(selected.expression().same_as(next), "focused conditional replacement returns the refreshed selection")
        proof.rfl()
    else:
        proof.exact(chain.finish())
    var theorem = proof.finish()
    var expected = implies(statement, implies(D(a), implies(E(next), f(a) == next)))
    c.check(theorem.statement().same_as(expected) and len(theorem.axioms()) == 0 and len(theorem.admissions()) == 0, "completion retains the exact header premises and original conclusion")
    after.eq(next, using=law, premises=evidence)
    c.check(after.finish().statement().same_as(f(a) == next), "captured conditions remain usable after parent completion")


def premise_parameters(mut c: Checker, focused: Bool) raises:
    var s = Session()
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var f = s.symbol("f", arrow(T, T))
    var D = s.symbol("D", arrow(T, s.prop_type()))
    var ax = s.axiom("guarded")
    var A = ax.type_var("A")
    var z = ax.var("z", A)
    var R = ax.var("R", arrow(A, s.prop_type()))
    var law = ax.finish(implies(R(z), f(a) == a))
    var missing = s.theorem("missing", D(a))
    missing.admit("domain_assumption", "Explicit endpoint premise")
    var domain = missing.finish()
    _ = s.axiom("unused", D(a))
    var proof = s.theorem("consumer", f(a) == a)
    if focused:
        _ = proof.lhs().to(a, using=law, premises=[proof.use(domain)])
        proof.rfl()
    else:
        var chain = proof.calc(f(a))
        chain.eq(a, using=law, premises=[proof.use(domain)])
        proof.exact(chain.finish())
    var result = proof.finish()
    c.check(result.statement().same_as(f(a) == a), "premise evidence alone determines the theorem's type and universal arguments")
    c.check(result.axioms() == ["guarded", "domain_assumption"], "only the chosen rule and actual premise dependencies become axioms")
    c.check(result.admissions() == ["domain_assumption: Explicit endpoint premise"], "premise admission provenance survives specialization and reconstruction")


def signatures(mut c: Checker, focused: Bool) raises:
    var s = Session()
    var setup = numeric_setup(s, "Z", False)
    var n = setup.numbers.integers("Z.literals", setup.lt, setup.le, setup.laws)
    var proof = s.theorem("numeric")
    var x = proof.var("x", setup.kind)
    var condition = n.number(2) + 3 == n.number(5)
    var law = proof.given("law", implies(condition, x == x))
    proof.goal(x == x)
    var evidence = proof.refl(n.number(5))
    if focused:
        _ = proof.lhs().to(x, using=law, premises=[evidence])
        proof.rfl()
    else:
        var chain = proof.calc(x)
        chain.eq(x, using=law, premises=[evidence])
        proof.exact(chain.finish())
    var result = proof.finish()
    c.check(result.statement().format() == "∀x:Z.T. (2 + 3 = 5 → x = x) → x = x", "literal conditions preserve their authored presentation")
    c.check(len(result.axioms()) == 15 and len(result.admissions()) == 0, "canonical-signature laws remain visible through premise evidence")


def main() raises:
    var c = Checker("authoring_endpoint_premises")
    for focused in [False, True]:
        for form in range(4):
            ordinary(c, focused, form)
        premise_parameters(c, focused)
        signatures(c, focused)
    c.finish()
