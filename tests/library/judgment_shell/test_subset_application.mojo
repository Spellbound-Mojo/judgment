"""A subset's stored operations: header order, checked laws, application, and its refusals.

Application through a handle a transaction expired is refused with `KERNEL` and changes nothing; a handle retained
through nested commits applies its operations in the outer scope; an exhausted application changes nothing, and the
same handle applies once the allowance is restored."""
from std.testing import TestSuite, assert_equal, assert_true
from judgment_shell import Expr, LibError, LibErrorKind, Session, Subset, TypeExpr, exists, lambda_
from judgment_shell._dag_proof_rules import _exhausted
from library.support.dag_session_state import _EliminationState


def _generic(mut s: Session, name: String) raises LibError -> Subset:
    # A subset of `Pair B A` over the type variables `A B`, in that header order.
    var pair = s.type_constructor(String(name, ".Pair"), 2)
    var choice = s.symbol(String(name, ".chosen"))
    var ca = choice.type_var("A")
    var cb = choice.type_var("B")
    var chosen = choice.finish(pair(cb, ca))
    var witness = s.theorem(String(name, ".inhabited"))
    var wa = witness.type_var(String(name, ".WitnessA"))
    var wb = witness.type_var(String(name, ".WitnessB"))
    var w = witness.bound_var("w", pair(wb, wa))
    witness.goal(exists(w, w == w))
    witness.witness(chosen.symbol([wa, wb]))
    witness.rfl()
    var builder = s.subset(name)
    var a = builder.type_var("A")
    var b = builder.type_var("B")
    var x = builder.bound_var("x", pair(b, a))
    return builder.finish(lambda_(x, x == x), witness.finish())


def test_generic_order_and_checked_laws() raises:
    var s = Session(work=50000000)
    var n = s.declare_type("N")
    var m = s.declare_type("M")
    var subset = _generic(s, "Swapped")
    var constructor = subset.constructor()
    assert_equal(constructor.name(), "Swapped")
    assert_equal(constructor.arity(), 2)
    var pair = s.import_constructor("Swapped.Pair")
    # The header is `A B`: `Swapped N M` is carved out of `Pair M N`.
    var at = constructor(n, m)
    var formal = s.bound_var("formal_subset_value", subset.kind())
    var round_trip = subset.abstract(subset.represent(formal))
    assert_equal(round_trip.node(), subset.abstraction()(subset.representation()(formal)).node(),
                 "application uses the stored formal operations")
    assert_true(len(subset.abs_rep().axioms()) == 0 and len(subset.rep_abs().axioms()) == 0,
                "both laws are checked consequences of the definition")
    var forward = s.cite(subset.abs_rep(), [n, m])
    var reverse = s.cite(subset.rep_abs(), [n, m])
    var value = s.bound_var("v", at)
    var source = s.bound_var("p", pair(m, n))
    var v_rep = s.forall_elim(forward, value).statement()
    var p_abs = s.forall_elim(reverse, source).statement()
    # `abs (rep v) = v` and `P p = (rep (abs p) = p)` at the instance `A := N, B := M`, the predicate unreduced.
    assert_equal(v_rep.format(), "Swapped_abs(Swapped_rep(v)) = v")
    assert_equal(p_abs.format(), "(λx:Swapped.Pair(M, N). x = x)(p) = (Swapped_rep(Swapped_abs(p)) = p)")


def test_monomorphic_application_and_refusals() raises:
    var s = Session(work=50000000)
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var b = s.symbol("b", T)
    var inhabited = s.theorem("inhabited")
    var x = inhabited.bound_var("x", T)
    inhabited.goal(exists(x, x == a))
    inhabited.witness(a)
    inhabited.rfl()
    var subset = s.subset("Singleton", lambda_(x, x == a), inhabited.finish())
    var actual = subset.represent(subset.abstract(a))
    assert_equal(actual.node(), subset.representation()(subset.abstraction()(a)).node())
    var reverse = s.forall_elim(s.cite(subset.rep_abs()), a)
    assert_equal(reverse.statement().node(), ((a == a) == (actual == a)).node(),
                 "the reverse law keeps the predicate condition; abstraction itself assumes nothing")
    var arbitrary = subset.represent(subset.abstract(b))
    var conditional = s.forall_elim(s.cite(subset.rep_abs()), b)
    assert_equal(conditional.statement().node(), ((b == a) == (arbitrary == b)).node(),
                 "the reverse law equates membership with round trip at an arbitrary carrier value")
    assert_true((b == a).node() != s.true_().node(), "membership is not assumed or reduced to True")

    var state = _EliminationState(s)
    var refused = False
    try:
        _ = subset.abstract(s.true_())
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "a value outside the carrier is not silently converted")
    state.unchanged(s)
    var foreign = Session(work=50000000)
    var alien = foreign.symbol("alien", foreign.prop_type())
    refused = False
    try:
        _ = subset.abstract(alien)
    except e:
        refused = e.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "a value of another session is refused")
    state.unchanged(s)
    assert_equal(subset.represent(subset.abstract(a)).node(), actual.node())


def _singleton(mut s: Session, name: String, T: TypeExpr, a: Expr) raises LibError -> Subset:
    var inhabited = s.theorem(String(name, ".inhabited"))
    var x = inhabited.bound_var("x", T)
    inhabited.goal(exists(x, x == a))
    inhabited.witness(a)
    inhabited.rfl()
    return s.subset(name, lambda_(x, x == a), inhabited.finish())


def _applies(subset: Subset, a: Expr, what: String) raises:
    var actual = subset.represent(subset.abstract(a))
    assert_equal(actual.node(), subset.representation()(subset.abstraction()(a)).node(), what)


def test_stale_subset_is_refused() raises:
    var s = Session(work=50000000)
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var discarded = s.transaction()
    var expired = _singleton(s, "Discarded", T, a)
    discarded.discard()
    var committed = s.transaction()
    var unretained = _singleton(s, "Unretained", T, a)
    _ = committed.commit()
    for i in range(2):
        var subset = expired if i == 0 else unretained
        var state = _EliminationState(s)
        for operation in range(2):
            var refused = False
            try:
                if operation == 0:
                    _ = subset.abstract(a)
                else:
                    _ = subset.represent(a)
            except e:
                refused = e.kind == LibErrorKind.KERNEL
            assert_true(refused, "a subset its transaction expired is stale")
            state.unchanged(s)


def test_retained_through_nested_commits() raises:
    var s = Session(work=50000000)
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var outer = s.transaction()
    var inner = s.transaction()
    var subset = _singleton(s, "Nested", T, a)
    _applies(subset, a, "inside the transaction that declared it")
    var once = inner.commit(subsets=[subset]).subsets()[0]
    _applies(once, a, "retained by the inner commit")
    var kind = once.kind().node()
    var twice = outer.commit(subsets=[once]).subsets()[0]
    _applies(twice, a, "retained again by the outer commit")
    assert_equal(twice.kind().node(), kind, "retention keeps the type")
    var refused = False
    try:
        _ = once.abstract(a)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the outer commit expires the inner commit's handle")


def test_exhausted_application_then_retry() raises:
    var s = Session(work=50000000)
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var subset = _singleton(s, "Bounded", T, a)
    var value = Optional[Expr]()
    for operation in range(2):
        var limited = 0
        var result = Optional[Expr]()
        for allowance in range(4096):
            var state = _EliminationState(s)
            s._state[].work.remaining = UInt64(1) << 40
            s._state[].budget.remaining = UInt64(allowance)
            var exhausted = False
            try:
                if operation == 0:
                    result = subset.abstract(a)
                else:
                    result = subset.represent(value.value())
            except e:
                exhausted = _exhausted(e)
            s._state[].budget.remaining = 50000000
            if result:
                break
            assert_true(exhausted, "an exhausted application is LIMIT")
            state.unchanged(s)
            limited += 1
        assert_true(Bool(result) and limited > 0, "the same handle applies once the allowance suffices")
        value = result
    assert_equal(value.value().node(), subset.representation()(subset.abstraction()(a)).node())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
