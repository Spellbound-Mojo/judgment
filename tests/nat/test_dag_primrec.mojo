"""`define_primrec` over a session (Definition NR-6)."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Expr, TypeExpr, Session, LibErrorKind, arrow, exists, lambda_
from judgment_nat._dag_primrec import _type_vars, _term_type_vars
from judgment_nat._dag_syntax import _Fresh
from judgment_nat import NatErrorKind, NatName, NatTheory, build_nat, define_primrec, recognize

from nat.support.dag_profile import dag_session, decl_count, declare_profile


def _new(s: Session) raises -> NatTheory:
    var budget = Budget(UInt64.MAX)
    declare_profile(s)
    return build_nat(s, recognize(s, budget), budget)


def test_definitions() raises:
    var s = dag_session()
    var nt = _new(s)
    var budget = Budget(UInt64.MAX)
    var dnat = s.import_type(nt.get(NatName.NAT).name)
    var dsuc = s.import_symbol(nt.get(NatName.SUC).name)
    var dx = s.bound_var("t.n", dnat)
    var dr = s.bound_var("t.r", dnat)
    var first = decl_count(s)
    var dmade = define_primrec(s, nt, "test.succ", s.import_symbol(nt.get(NatName.ZERO).name),
                               lambda_(dx, lambda_(dr, dsuc(dr))), budget)
    assert_equal(decl_count(s) - first, 3, "three declarations")
    _ = dmade.zero_eq.statement()
    _ = dmade.suc_eq.statement()

    # Polymorphic: test.iterate at β = (α → α) → α → α.
    var da = s.type_var("test.a")
    var daa = arrow(da, da)
    var dbeta = arrow(daa, daa)
    var dg = s.bound_var("t.g", daa)
    var dxa = s.bound_var("t.x", da)
    var dm = s.bound_var("t.m", dnat)
    var drb = s.bound_var("t.rb", dbeta)
    var dg2 = s.bound_var("t.g2", daa)
    var dx2 = s.bound_var("t.x2", da)
    var dbase = lambda_(dg, lambda_(dxa, dxa))
    var dstep = lambda_(dm, lambda_(drb, lambda_(dg2, lambda_(dx2, dg2(drb(dg2, dx2))))))
    first = decl_count(s)
    var iter = define_primrec(s, nt, "test.iterate", dbase, dstep, budget)
    assert_equal(decl_count(s) - first, 3, "three declarations")
    assert_equal(len(iter.zero_eq.type_params()), 1)

    # Two type variables, second declared first.
    var db = s.type_var("test.b2")
    var dA = s.type_var("test.a2")
    var dba = arrow(db, dA)
    var dbeta2 = arrow(dba, dba)
    var dg3 = s.bound_var("t.g3", dba)
    var dx3 = s.bound_var("t.x3", db)
    var dm3 = s.bound_var("t.m3", dnat)
    var dr3 = s.bound_var("t.r3", dbeta2)
    var dg4 = s.bound_var("t.g4", dba)
    var dx4 = s.bound_var("t.x4", db)
    var dbase2 = lambda_(dg3, lambda_(dx3, dg3(dx3)))
    var dstep2 = lambda_(dm3, lambda_(dr3, lambda_(dg4, lambda_(dx4, dr3(dg4, dx4)))))
    first = decl_count(s)
    var applied = define_primrec(s, nt, "test.apply", dbase2, dstep2, budget)
    assert_equal(decl_count(s) - first, 3, "three declarations")
    assert_equal(len(applied.zero_eq.type_params()), 2)


def _refused(s: Session, nt: NatTheory, name: String, base: Expr, step: Expr, kind: NatErrorKind) raises:
    var before = decl_count(s)
    var budget = Budget(UInt64.MAX)
    var refused = False
    try:
        _ = define_primrec(s, nt, name, base, step, budget)
    except e:
        assert_true(e.kind == kind, String(name, ": ", e))
        refused = True
    assert_true(refused, name)
    assert_equal(decl_count(s), before, String(name, ": nothing is declared"))


def test_refusals() raises:
    var s = dag_session()
    var nt = _new(s)
    var dnat = s.import_type(nt.get(NatName.NAT).name)
    var prop = s.prop_type()
    var zero = s.import_symbol(nt.get(NatName.ZERO).name)
    var alpha = s.type_var("test.a")
    var x = s.bound_var("t.x", alpha)
    var y = s.bound_var("t.y", alpha)
    var distinct = exists(x, exists(y, ~(x == y)))
    var n = s.bound_var("t.n", dnat)
    var r = s.bound_var("t.r", prop)
    _refused(s, nt, "test.m5", distinct, lambda_(n, lambda_(r, r)), NatErrorKind.SHAPE)
    var rn = s.bound_var("t.rn", dnat)
    var nat_step = lambda_(n, lambda_(rn, rn))
    _refused(s, nt, "test.mismatch", zero == zero, nat_step, NatErrorKind.SHAPE)
    var free = s.fix(s.base(), "t.free", dnat)[1]
    _refused(s, nt, "test.open", free, nat_step, NatErrorKind.SHAPE)
    _refused(s, nt, nt.get(NatName.REC).name, zero, nat_step, NatErrorKind.NAME)
    var budget = Budget(UInt64.MAX)
    var first = decl_count(s)
    _ = define_primrec(s, nt, "test.ok", zero, nat_step, budget)
    assert_equal(decl_count(s) - first, 3, "a valid definition after the refusals")


def test_shared_validation_walks() raises:
    var s = dag_session()
    var a = s.type_var("walk.a")
    var b = s.type_var("walk.b")
    var ty = arrow(b, a)
    for _ in range(14):
        ty = arrow(ty, ty)
    var found = List[TypeExpr]()
    var small = Budget(2000)
    _type_vars(s, ty, found, small)
    assert_equal(len(found), 2)
    assert_equal(found[0].node(), b.node(), "first occurrence order")
    assert_equal(found[1].node(), a.node())
    var x = s.bound_var("walk.x", a)
    var identity = lambda_(x, x)
    var u = arrow(a, a)
    var f = s.symbol("walk.f", arrow(u, arrow(u, u)))
    var term = identity
    for _ in range(12):
        term = f(term, term)
    var fresh = _Fresh("walk")
    var opened = Dict[UInt32, Bool]()
    var seen = Dict[Tuple[UInt32, UInt32], Bool]()
    var types = Dict[UInt32, Bool]()
    var used = List[TypeExpr]()
    var term_budget = Budget(20_000)
    _term_type_vars(s, s.base(), term, fresh, opened, used, seen, types, term_budget)
    assert_equal(len(used), 1)
    assert_equal(used[0].node(), a.node())
    var free = s.fix(s.base(), "walk.free", u)[1]
    var bad = f(term, free)
    var refused = False
    try:
        _term_type_vars(s, s.base(), bad, fresh, opened, used, seen, types, term_budget)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a cached closed sibling cannot hide a free local")
    var tiny = Budget(0)
    refused = False
    try:
        _type_vars(s, ty, found, tiny)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    var retry = Budget(2000)
    _type_vars(s, ty, found, retry)
    assert_equal(len(found), 2)
    var foreign = dag_session()
    var foreign_type = foreign.type_var("foreign.a")
    refused = False
    try:
        _type_vars(s, foreign_type, found, retry)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "memo lookup cannot bypass type ownership")
    var foreign_term = foreign.symbol("foreign.term", foreign_type)
    seen[(s.base().context(), foreign_term.node())] = True
    refused = False
    try:
        _term_type_vars(s, s.base(), foreign_term, fresh, opened, used, seen, types, term_budget)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "colliding cached node ids cannot bypass term ownership")


def run() raises:
    """Run the test's checks."""
    test_definitions()
    test_refusals()
    test_shared_validation_walks()
    print("dag primrec: ok")


def main() raises:
    run()
