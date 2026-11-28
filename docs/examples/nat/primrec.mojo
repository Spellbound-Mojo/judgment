"""Build the natural numbers by definitions and define a function by primitive recursion."""
from judgment_shell import Session, arrow, exists, forall, implies, lambda_
from judgment_nat import NatName, build_arithmetic, build_nat, define_primrec, recognize
from termbank import Budget


def classical_profile(s: Session) raises:
    """Declare choice, function extensionality, and infinity as axioms."""
    var a = s.type_var("demo.a")
    var b = s.type_var("demo.b")
    var prop = s.prop_type()
    _ = s.symbol("demo.epsilon", arrow(arrow(a, prop), a))
    var p = s.bound_var("P", arrow(a, prop))
    var x = s.bound_var("x", a)
    var eps = s.import_symbol("demo.epsilon", [a])
    _ = s.axiom("demo.choice", forall(p, forall(x, implies(p(x), p(eps(p))))))
    var f = s.bound_var("f", arrow(a, b))
    var g = s.bound_var("g", arrow(a, b))
    var y = s.bound_var("y", a)
    _ = s.axiom("demo.funext", forall(f, forall(g, implies(forall(y, f(y) == g(y)), f == g))))
    var ind = s.declare_type("demo.ind")
    var sv = s.bound_var("s", arrow(ind, ind))
    var z = s.bound_var("z", ind)
    var u = s.bound_var("u", ind)
    var w = s.bound_var("w", ind)
    var injective = forall(u, forall(w, implies(sv(u) == sv(w), u == w)))
    var outside = forall(u, ~(sv(u) == z))
    _ = s.axiom("demo.infinity", exists(sv, exists(z, injective & outside)))


def main() raises:
    var s = Session(work=100000000)
    var budget = Budget(UInt64.MAX)
    classical_profile(s)
    var inputs = recognize(s, budget)
    var nat = build_nat(s, inputs, budget)
    var arithmetic = build_arithmetic(s, nat, budget)
    print("Rows:", len(nat.rows), "then", len(arithmetic.names), "arithmetic declarations")
    print("Induction:", nat.get(NatName.INDUCT).name)
    # double := rec zero (λn r. suc (suc r)).
    var n_type = s.import_type(nat.get(NatName.NAT).name)
    var n = s.bound_var("n", n_type)
    var r = s.bound_var("r", n_type)
    var suc = s.import_symbol(nat.get(NatName.SUC).name)
    var zero = s.import_symbol(nat.get(NatName.ZERO).name)
    var step = lambda_(n, lambda_(r, suc(suc(r))))
    var double = define_primrec(s, nat, "demo.double", zero, step, budget)
    print("Zero:", double.zero_eq.statement().format())
    print("Suc:", double.suc_eq.statement().format())
    print("Axioms in double.zero_eq:", len(double.zero_eq.axioms()))
