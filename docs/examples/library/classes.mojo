"""Declare a semigroup class, instances at a type and at list(α) by an instance definition, and use a theorem over a sorted parameter."""

from judgment import Class, Session, arrow, forall


def main() raises:
    var s = Session()
    var N = s.declare_type("N")
    var list_ = s.type_constructor("list", 1)

    # A class: one type variable, an overloaded parameter, and an axiom.
    var builder = s.class_("semigroup")
    var a = builder.type_var("a")
    var times = builder.parameter("times", arrow(a, arrow(a, a)))
    var x = builder.bound_var("x", a)
    var y = builder.bound_var("y", a)
    var z = builder.bound_var("z", a)
    var t = times.symbol([a])
    var semigroup = builder.finish(forall(x, forall(y, forall(z, t(t(x, y), z) == t(x, t(y, z))))))
    print(semigroup.intro())

    # N is a semigroup: prove membership by the class's definition.
    var tn = times.symbol([N])
    var law = s.axiom("times_N_assoc")
    var ns = law.vars("x y z", N)
    var assoc = law.finish(tn(tn(ns[0], ns[1]), ns[2]) == tn(ns[0], tn(ns[1], ns[2])))
    var witness = s.theorem("N_semigroup", semigroup.membership(N))
    var goals = witness.apply(semigroup.intro())
    goals[0].exact(assoc)
    s.instance(N, semigroup, witness.finish())

    # list(g) is a semigroup by a generic instance definition, times[list(g)] = append[g].
    var header = s.symbol("append")
    var b = header.type_var("b")
    var append = header.finish(arrow(list_(b), arrow(list_(b), list_(b))))
    var append_law = s.axiom("append_assoc")
    var e = append_law.type_var("e")
    var xs = append_law.vars("x y z", list_(e))
    var ap = append.symbol([e])
    var append_assoc = append_law.finish(ap(ap(xs[0], xs[1]), xs[2]) == ap(xs[0], ap(xs[1], xs[2])))
    var definition = s.instance_definition(times)
    var g = definition.type_var("g")
    var times_list = definition.finish([list_(g)], append.symbol([g]))
    print(times_list)
    var list_witness = s.theorem("list_semigroup")
    var f = list_witness.type_var("f")
    list_witness.goal(semigroup.membership(list_(f)))
    var list_goals = list_witness.apply(semigroup.intro())
    var x0 = list_goals[0].intro_var("x")
    var y0 = list_goals[0].intro_var("y")
    var z0 = list_goals[0].intro_var("z")
    var unfold = list_goals[0].use(times_list, [f])
    for _ in range(4):
        _ = list_goals[0].focus().at(times.symbol([list_(f)]), 1).rw(unfold)
    list_goals[0].exact(list_goals[0].use(append_assoc, [f], [x0, y0, z0]))
    var sorts = List[List[Class]]()
    sorts.append(List[Class]())
    s.instance(list_, sorts, semigroup, list_witness.finish())
    print(s.of_class(list_(list_(N)), semigroup))

    # A theorem over a sorted parameter, from the class axiom.
    var proof = s.theorem("reassociate")
    var m = proof.type_var("m", [semigroup])
    var p = proof.var("p", m)
    var tm = times.symbol([m])
    proof.goal(tm(tm(p, p), p) == tm(p, tm(p, p)))
    var axiom = proof.use(semigroup.elim(), [m], using=[s.of_class(m, semigroup)])
    proof.exact(proof.use(axiom, terms=[p, p, p]))
    var reassociate = proof.finish()
    print(reassociate)

    # Used at list(N), which the instances make a semigroup; an arrow is refused.
    var ln = list_(N)
    var use = s.theorem("at_lists")
    var q = use.var("q", ln)
    var tq = times.symbol([ln])
    use.goal(tq(tq(q, q), q) == tq(q, tq(q, q)))
    use.exact(use.use(reassociate, [ln], terms=[q]))
    print(use.finish())
    try:
        _ = s.theorem("at_arrows").use(reassociate, [arrow(N, N)])
    except error:
        print(error.kind)
