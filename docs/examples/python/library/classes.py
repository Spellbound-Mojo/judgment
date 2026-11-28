"""Declare a semigroup class, instances at a type and at list(α) by an instance definition, and use a theorem over a sorted parameter."""

from judgment import Class, Session, arrow, forall, JudgmentError


def main():
    s = Session()
    N = s.declare_type("N")
    list_ = s.type_constructor("list", 1)

    # A class: one type variable, an overloaded parameter, and an axiom.
    builder = s.class_("semigroup")
    a = builder.type_var("a")
    times = builder.parameter("times", arrow(a, arrow(a, a)))
    x = builder.bound_var("x", a)
    y = builder.bound_var("y", a)
    z = builder.bound_var("z", a)
    t = times.symbol([a])
    semigroup = builder.finish(forall(x, forall(y, forall(z, t(t(x, y), z) == t(x, t(y, z))))))
    print(semigroup.intro())

    # N is a semigroup: prove membership by the class's definition.
    tn = times.symbol([N])
    law = s.axiom("times_N_assoc")
    ns = law.vars("x y z", N)
    assoc = law.finish(tn(tn(ns[0], ns[1]), ns[2]) == tn(ns[0], tn(ns[1], ns[2])))
    witness = s.theorem("N_semigroup", semigroup.membership(N))
    goals = witness.apply(semigroup.intro())
    goals[0].exact(assoc)
    s.instance(N, semigroup, witness.finish())

    # list(g) is a semigroup by a generic instance definition, times[list(g)] = append[g].
    header = s.symbol("append")
    b = header.type_var("b")
    append = header.finish(arrow(list_(b), arrow(list_(b), list_(b))))
    append_law = s.axiom("append_assoc")
    e = append_law.type_var("e")
    xs = append_law.vars("x y z", list_(e))
    ap = append.symbol([e])
    append_assoc = append_law.finish(ap(ap(xs[0], xs[1]), xs[2]) == ap(xs[0], ap(xs[1], xs[2])))
    definition = s.instance_definition(times)
    g = definition.type_var("g")
    times_list = definition.finish([list_(g)], append.symbol([g]))
    print(times_list)
    list_witness = s.theorem("list_semigroup")
    f = list_witness.type_var("f")
    list_witness.goal(semigroup.membership(list_(f)))
    list_goals = list_witness.apply(semigroup.intro())
    x0 = list_goals[0].intro_var("x")
    y0 = list_goals[0].intro_var("y")
    z0 = list_goals[0].intro_var("z")
    unfold = list_goals[0].use(times_list, [f])
    for _ in range(4):
        _ = list_goals[0].focus().at(times.symbol([list_(f)]), 1).rw(unfold)
    list_goals[0].exact(list_goals[0].use(append_assoc, [f], [x0, y0, z0]))
    sorts = []
    sorts.append([])
    s.instance(list_, sorts, semigroup, list_witness.finish())
    print(s.of_class(list_(list_(N)), semigroup))

    # A theorem over a sorted parameter, from the class axiom.
    proof = s.theorem("reassociate")
    m = proof.type_var("m", [semigroup])
    p = proof.var("p", m)
    tm = times.symbol([m])
    proof.goal(tm(tm(p, p), p) == tm(p, tm(p, p)))
    axiom = proof.use(semigroup.elim(), [m], using=[s.of_class(m, semigroup)])
    proof.exact(proof.use(axiom, terms=[p, p, p]))
    reassociate = proof.finish()
    print(reassociate)

    # Used at list(N), which the instances make a semigroup; an arrow is refused.
    ln = list_(N)
    use = s.theorem("at_lists")
    q = use.var("q", ln)
    tq = times.symbol([ln])
    use.goal(tq(tq(q, q), q) == tq(q, tq(q, q)))
    use.exact(use.use(reassociate, [ln], terms=[q]))
    print(use.finish())
    try:
        _ = s.theorem("at_arrows").use(reassociate, [arrow(N, N)])
    except JudgmentError as error:
        print(error.kind)


if __name__ == "__main__":
    main()
