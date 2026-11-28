"""Build class hierarchies, class relations, parameterized subsets, and custom ACU operators."""

from judgment import Session, arrow, exists, forall, implies, lambda_


def main():
    s = Session()
    N = s.declare_type("N")

    # 1. Class hierarchy (monoid extends semigroup) and a checked class relation to pointed.
    sg_b = s.class_("semigroup")
    a1 = sg_b.type_var("a")
    op = sg_b.parameter("op", arrow(a1, arrow(a1, a1)))
    x1 = sg_b.bound_var("x", a1)
    y1 = sg_b.bound_var("y", a1)
    z1 = sg_b.bound_var("z", a1)
    op1 = op.symbol([a1])
    semigroup = sg_b.finish(forall(x1, forall(y1, forall(z1, op1(op1(x1, y1), z1) == op1(x1, op1(y1, z1))))))

    mon_b = s.class_("monoid")
    a2 = mon_b.type_var("a")
    mon_b.superclass(semigroup)
    unit = mon_b.parameter("unit", a2)
    x2 = mon_b.bound_var("m", a2)
    monoid = mon_b.finish(forall(x2, op.symbol([a2])(unit.symbol([a2]), x2) == x2))

    pt_b = s.class_("pointed")
    pt_b.type_var("a")
    pointed = pt_b.finish(s.true_())

    # Prove every monoid is pointed and register the class relation.
    rel = s.theorem("monoid_is_pointed")
    r = rel.type_var("r")
    rel.goal(implies(monoid.membership(r), pointed.membership(r)))
    rel.intro("hm")
    goals = rel.apply(pointed.intro())
    goals[0].exact(goals[0].truth())
    s.class_relation(monoid, pointed, rel.finish())

    # Register N as a monoid; semigroup and pointed membership follow automatically.
    op_n = op.symbol([N])
    u_n = unit.symbol([N])
    ax_assoc = s.axiom("N_assoc")
    ns = ax_assoc.vars("x y z", N)
    n_assoc = ax_assoc.finish(op_n(op_n(ns[0], ns[1]), ns[2]) == op_n(ns[0], op_n(ns[1], ns[2])))
    ax_unit = s.axiom("N_unit")
    nx = ax_unit.var("x", N)
    n_unit = ax_unit.finish(op_n(u_n, nx) == nx)

    n_sg = s.theorem("N_semigroup", semigroup.membership(N))
    sg_goals = n_sg.apply(semigroup.intro())
    sg_goals[0].exact(n_assoc)
    s.instance(N, semigroup, n_sg.finish())

    n_mon = s.theorem("N_monoid", monoid.membership(N))
    mon_goals = n_mon.apply(monoid.intro())
    parts = mon_goals[0].split()
    parts[0].exact(s.of_class(N, semigroup))
    parts[1].exact(n_unit)
    s.instance(N, monoid, n_mon.finish())
    assert s.of_class(N, pointed).statement().same_as(pointed.membership(N))
    print("Derived class membership via superclass and relation: pointed(N)")

    # 2. Parameterized subset type IdentityFn(A) carved from A -> A with zero axioms.
    wit = s.theorem("id_fn_nonempty")
    wa = wit.type_var("A")
    wv = wit.bound_var("v", wa)
    id_w = lambda_(wv, wv)
    wf = wit.bound_var("f", arrow(wa, wa))
    wit.goal(exists(wf, wf == id_w))
    wit.witness(id_w)
    wit.rfl()
    sb = s.subset("IdentityFn")
    sa = sb.type_var("A")
    sv = sb.bound_var("v", sa)
    sf = sb.bound_var("f", arrow(sa, sa))
    id_subset = sb.finish(lambda_(sf, sf == lambda_(sv, sv)), wit.finish())
    id_ctor = id_subset.constructor()
    assert id_ctor.arity() == 1
    assert len(id_subset.abs_rep().axioms()) == 0
    print("Parameterized subset type:", id_ctor(N).format())

    # 3. Custom ACU operator: kernel conversion normalizes reordering and unit removal.
    s2 = Session()
    M = s2.declare_type("M")
    empty = s2.symbol("empty", M)
    combine = s2.symbol("combine", arrow(M, arrow(M, M)))
    ca = s2.axiom("combine_assoc")
    ms = ca.vars("x y z", M)
    c_assoc = ca.finish(combine(combine(ms[0], ms[1]), ms[2]) == combine(ms[0], combine(ms[1], ms[2])))
    cc = s2.axiom("combine_comm")
    cs = cc.vars("x y", M)
    c_comm = cc.finish(combine(cs[0], cs[1]) == combine(cs[1], cs[0]))
    cu = s2.axiom("combine_unit")
    mx = cu.var("x", M)
    c_unit = cu.finish(combine(empty, mx) == mx)
    s2.acu_operator(combine, empty, c_assoc, c_comm, c_unit)

    norm = s2.theorem("combine_normalize")
    xy = norm.vars("x y", M)
    norm.goal(combine(xy[0], combine(empty, xy[1])) == combine(xy[1], xy[0]))
    norm.rfl()
    proved = norm.finish()
    assert len(proved.axioms()) == 3
    print("Custom ACU reflexivity:", proved.statement().format())


if __name__ == "__main__":
    main()
