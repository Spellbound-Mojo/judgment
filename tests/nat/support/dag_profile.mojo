"""Classical test profiles declared in a `Session` for `judgment_nat` tests.

`declare_profile` declares `profile.epsilon`, the decoy `classical.choice`
(stating `True`), optional `profile.choice`, optional `profile.funext`,
`profile.ind` (or `profile.box` of one argument with `boxed`), and
`profile.infinity` in the form `infinity` selects (0 witness form, 1 without
injectivity, 2 the quantifiers swapped, 3 none).
"""
from std.testing import assert_true

from termbank.dag import T_DECL
from judgment_shell import Expr, Fact, LibErrorKind, Session, TypeExpr, arrow, exists, forall, implies


def decl_count(s: Session) raises -> Int:
    """Count of declarations currently in `s`'s workspace."""
    return Int(s._state[].ws[][].view().count[T_DECL]())


def dag_session(work: UInt64 = 1000000000) raises -> Session:
    """A fresh session over the checked core prefix alone."""
    return Session(work=work)


def declare_profile(s: Session, choice: Bool = True, infinity: Int = 0, funext: Bool = True,
                    boxed: Bool = False) raises:
    """Declare classical test principles in `s`."""
    var a = s.type_var("profile.a")
    var b = s.type_var("profile.b")
    var prop = s.prop_type()
    _ = s.symbol("profile.epsilon", arrow(arrow(a, prop), a))
    _ = s.axiom("classical.choice", s.true_())
    if choice:
        var p = s.bound_var("profile.P", arrow(a, prop))
        var x = s.bound_var("profile.x", a)
        var eps = s.import_symbol("profile.epsilon", [a])
        _ = s.axiom("profile.choice", forall(p, forall(x, implies(p(x), p(eps(p))))))
    var f = s.bound_var("profile.f", arrow(a, b))
    var g = s.bound_var("profile.g", arrow(a, b))
    var y = s.bound_var("profile.y", a)
    var ext = forall(f, forall(g, implies(forall(y, f(y) == g(y)), f == g)))
    if funext:
        _ = s.axiom("profile.funext", ext)
    var ind: TypeExpr
    if boxed:
        var box = s.type_constructor("profile.box", 1)
        ind = box.apply([s.type_var("profile.c")])
    else:
        ind = s.declare_type("profile.ind")
    if infinity != 3:
        var sv = s.bound_var("profile.s", arrow(ind, ind))
        var z = s.bound_var("profile.z", ind)
        var u = s.bound_var("profile.u", ind)
        var w = s.bound_var("profile.w", ind)
        var injective = forall(u, forall(w, implies(sv(u) == sv(w), u == w)))
        var outside = forall(u, ~(sv(u) == z))
        var phi = (injective & outside) if infinity != 1 else outside
        var stmt = exists(sv, exists(z, phi)) if infinity != 2 else exists(z, exists(sv, phi))
        _ = s.axiom("profile.infinity", stmt)


def dag_profile(choice: Bool = True, infinity: Int = 0, funext: Bool = True, boxed: Bool = False) raises -> Session:
    """A fresh session with the classical test profile declared."""
    var s = dag_session()
    declare_profile(s, choice, infinity, funext, boxed)
    return s^


struct DagTarget(Movable):
    """An Isabelle-shaped `Nat.nat` in a session: type, zero, `Suc`, and three premise axioms."""

    var ty: TypeExpr
    var zero: Expr
    var suc: Expr
    var inject: Fact
    var distinct: Fact
    var induct: Fact

    def __init__(out self, s: Session) raises:
        self.ty = s.declare_type("Nat.nat")
        var n = self.ty
        self.zero = s.symbol("Groups.zero_class.zero", n)
        self.suc = s.symbol("Nat.Suc", arrow(n, n))
        var z = self.zero
        var suc = self.suc
        var x = s.bound_var("target.x", n)
        var y = s.bound_var("target.y", n)
        self.inject = s.axiom("Nat.nat.inject", forall(x, forall(y, implies(suc(x) == suc(y), x == y))))
        self.distinct = s.axiom("Nat.nat.distinct", forall(x, ~(suc(x) == z)))
        var pp = s.bound_var("target.P", arrow(n, s.prop_type()))
        var m = s.bound_var("target.n", n)
        var step = forall(m, implies(pp(m), pp(suc(m))))
        var ind = forall(pp, implies(pp(z), implies(step, forall(m, pp(m)))))
        self.induct = s.axiom("Nat.nat.induct", ind)


def no_open_transaction(s: Session, what: String) raises:
    """Assert no transaction is left open in `s`."""
    try:
        _ = s.snapshot()
    except e:
        assert_true(e.kind != LibErrorKind.SHAPE, String(what, ": a transaction is left open: ", e))
