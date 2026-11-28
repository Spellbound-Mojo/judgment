"""Guarded conversions over the bank session (P5.2: `conversions`).

Root, sequential, fallback, identity, repeated, spine and binder
conversions prove the independently stated guarded equalities; dishonest
components, sibling evidence, foreign handles, unbounded loops and short
budgets are refused with their kinds.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._dag_conversion_core import Conversion, Converted
from judgment_shell._dag_conversions import (
    OrElse, Repeat, RewriteWith, Then, Try, UnderBinder, UnderHead,
)
from judgment_shell._dag_guards import Guard
from judgment_shell._dag_store import TheoremStore
from judgment_shell._dag_views import TermView, dag_view
from judgment_shell._ws_handles import Expr, Fact, Frame, Step, dag_arrow, forall, implies, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


@fieldwise_init
struct _Decline(Conversion):
    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        return None


@fieldwise_init
struct _Supplied(Conversion):
    var output: Expr
    var proof: Step

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        return Optional(Converted(self.output, Guard.top(d), self.proof))


@fieldwise_init
struct _Toggle(Conversion):
    var a: Expr
    var b: Expr
    var forward: Fact
    var backward: Fact

    def convert(mut self, d: Session, frame: Frame, t: Expr,
                mut budget: Budget) raises LibError -> Optional[Converted]:
        var at_a = t.node() == self.a.node()
        var proof = d.use(frame, self.forward if at_a else self.backward)
        return Optional(Converted(self.b if at_a else self.a, Guard.top(d), proof))


def _required(var result: Optional[Converted]) raises -> Converted:
    if not result:
        raise Error("expected a conversion result")
    return result.take()


def _statement(result: Converted) raises -> UInt32:
    return result.proof.statement().node()


def _kind[A: Conversion](d: Session, mut conversion: A, frame: Frame, input: Expr,
                            mut budget: Budget) raises -> Int:
    try:
        _ = conversion.convert(d, frame, input, budget)
    except e:
        return Int(e.kind.code)
    return -1


def _milestones[A: Conversion](d: Session, mut conversion: A, frame: Frame, input: Expr,
                                  expected: Expr) raises:
    # Every allowance short of the measured cost is refused with LIMIT, spending what it had; the exact one proves.
    var measured = Budget(100_000_000)
    _ = _required(conversion.convert(d, frame, input, measured))
    var cost = 100_000_000 - measured.remaining
    var allowances: List[UInt64] = [0, 1, cost // 4, cost // 2, cost - 1]
    for allowance in allowances:
        var short = Budget(allowance)
        assert_equal(_kind(d, conversion, frame, input, short), Int(LibErrorKind.LIMIT.code), "charged work")
        assert_true(short.remaining <= allowance, "failed conversion does not refund spent work")
    var exact = Budget(cost)
    var result = _required(conversion.convert(d, frame, input, exact))
    assert_true(exact.remaining == 0 and _statement(result) == expected.node(), "exact allowance proves the result")


def test_conversions() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var f = d.symbol("f", dag_arrow(t, t))
    var g = d.symbol("g", dag_arrow(t, t))
    var h = d.symbol("h", dag_arrow(t, t))
    var predicate = d.symbol("G", dag_arrow(t, d.prop_type()))
    var a = d.symbol("a", t)
    var x = d.bound_var("x", t)
    var first = d.axiom("first", forall(x, implies(predicate(x), f(x) == g(x))))
    var y = d.bound_var("y", t)
    var second = d.axiom("second", forall(y, implies(predicate(y), g(y) == h(y))))
    var base = d.base()
    var budget = Budget(100_000_000)
    var store = TheoremStore(d)
    var none = Optional[Step](None)
    var id = store.register(d, first, none, budget)
    var id2 = store.register(d, second, none, budget)
    var fa = f(a)
    var ga = g(a)
    var ha = h(a)
    var guard = predicate(a)
    var conversion = RewriteWith(d, store, id, budget)
    var one = _required(conversion.convert(d, base, fa, budget))
    assert_equal(one.output.node(), ga.node(), "root rewriting returns the right side")
    assert_equal(_statement(one), implies(guard, fa == ga).node(), "root rewriting keeps the guarded equation")
    assert_true(not conversion.convert(d, base, a, budget), "a nonmatching root is inapplicable")
    var chained = Then(RewriteWith(d, store, id, budget), RewriteWith(d, store, id2, budget))
    var two = _required(chained.convert(d, base, fa, budget))
    assert_equal(two.output.node(), ha.node(), "Then composes both outputs")
    assert_equal(_statement(two), implies(guard, fa == ha).node(), "Then deduplicates equal guards")
    var fallback = OrElse(_Decline(), RewriteWith(d, store, id, budget))
    assert_equal(_required(fallback.convert(d, base, fa, budget)).output.node(), ga.node(), "OrElse falls back")
    var safe = Try(_Decline())
    var same = _required(safe.convert(d, base, a, budget))
    assert_true(same.guard.kind() == Guard.TOP and same.output.node() == a.node(), "Try's identity")
    assert_equal(_statement(same), (a == a).node(), "Try proves reflexivity")
    var repeated = Repeat[RewriteWith](RewriteWith(d, store, id, budget), 3)
    var repeat_result = _required(repeated.convert(d, base, fa, budget))
    assert_true(repeat_result.output.node() == ga.node() and _statement(repeat_result) == _statement(one),
                "Repeat stops when the next root is inapplicable")
    var fixed = Repeat[Try[_Decline]](Try(_Decline()), 1)
    assert_true(_required(fixed.convert(d, base, a, budget)).guard.kind() == Guard.TOP,
                "Repeat stops at a verified identity in its final allowed step")
    var spine = UnderHead(RewriteWith(d, store, id, budget))
    var input = h(fa)
    var output = h(ga)
    var lifted = _required(spine.convert(d, base, input, budget))
    assert_true(lifted.output.node() == output.node()
                and _statement(lifted) == implies(guard, input == output).node(),
                "UnderHead proves the rebuilt application's equality")
    var binder = UnderBinder(RewriteWith(d, store, id, budget))
    var z = d.bound_var("z", t)
    var lambda_input = dag_lambda(z, f(z))
    var lambda_output = dag_lambda(z, g(z))
    var expected = implies(forall(z, predicate(z)), lambda_input == lambda_output)
    var abstracted = _required(binder.convert(d, base, lambda_input, budget))
    assert_true(abstracted.output.node() == lambda_output.node() and _statement(abstracted) == expected.node(),
                "A21: the body guard is universally closed before abstraction")
    assert_equal(len(abstracted.proof.hypotheses()), 0, "A21: no guard hypothesis escapes")
    # Exported at the base, so no fresh variable escapes either.
    _ = d.prove_step("abstracted", abstracted.proof)
    _milestones(d, binder, base, lambda_input, expected)
    _milestones(d, chained, base, fa, implies(guard, fa == ha))
    # A polymorphic equation whose statement's first type variable (β, a binder's type) is not its constant's first
    # parameter (α): use's type arguments follow the statement, the match's assignment the pattern.
    var u = d.declare_type("U")
    var b = d.symbol("b", u)
    var al = d.type_var("al")
    var be = d.type_var("be")
    _ = d.symbol("sw", dag_arrow(al, dag_arrow(be, be)))
    var pu = d.bound_var("pu", be)
    var pv = d.bound_var("pv", al)
    var generic = d.import_symbol("sw", [al, be])
    var swap_law = d.axiom("sw_right", forall(pu, forall(pv, generic(pv, pu) == pu)))
    var sw_id = store.register(d, swap_law, none, budget)
    var instance = d.import_symbol("sw", [t, u])(a, b)
    var sw_rewrite = RewriteWith(d, store, sw_id, budget)
    var rewritten = _required(sw_rewrite.convert(d, d.base(), instance, budget))
    assert_equal(rewritten.output.node(), b.node(), "a polymorphic equation rewrites at the matched types")
    assert_equal(_statement(rewritten), (instance == b).node(), "its instance at T and U")
    _ = bank.committed()


def test_failures() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var prop = d.prop_type()
    var p = d.symbol("P", prop)
    var q = d.symbol("Q", prop)
    var forward = d.axiom("forward", p == q)
    var backward = d.axiom("backward", q == p)
    var base = d.base()
    var budget = Budget(100_000_000)
    var truth = d.truth(base)
    var shape = Int(LibErrorKind.SHAPE.code)
    var wrong = Try(_Supplied(q, truth))
    assert_equal(_kind(d, wrong, base, p, budget), shape, "a step of True is not a conversion proof")
    var bad_identity = Repeat[_Supplied](_Supplied(p, truth), 1)
    assert_equal(_kind(d, bad_identity, base, p, budget), shape, "fixed-point detection follows validation")
    var fallback = OrElse(_Supplied(q, truth), _Supplied(p, d.eq_refl(base, p)))
    assert_equal(_kind(d, fallback, base, p, budget), shape, "OrElse falls back only for None")
    var branch = d.assume(base, p)
    var sibling = d.assume(base, q)
    var scoped = Try(_Supplied(p, d.eq_refl(branch, p)))
    assert_equal(_kind(d, scoped, sibling, p, budget), shape, "a sibling frame's proof is not imported")
    # A foreign session's output.
    var other_bank = DagBank()
    var ow = ArcPointer(other_bank.writer())
    checked_bank(other_bank, ow)
    var other_view = ow[].view()
    var other = Session._over(other_bank, other_view, 0, other_view.top())
    var mixed = Try(_Supplied(other.true_(), truth))
    assert_equal(_kind(d, mixed, base, p, budget), Int(LibErrorKind.WRONG_KERNEL.code), "output ownership")
    for limit in range(4):
        var loop = Repeat[_Toggle](_Toggle(p, q, forward, backward), limit)
        assert_equal(_kind(d, loop, base, p, budget), Int(LibErrorKind.LIMIT.code), "a cycle reaches its limit")
    var negative = Repeat[_Toggle](_Toggle(p, q, forward, backward), -1)
    assert_equal(_kind(d, negative, base, p, budget), Int(LibErrorKind.FORMAT.code), "a negative limit")
    var loop = Repeat[_Toggle](_Toggle(p, q, forward, backward), 1000)
    var short = Budget(1)
    assert_equal(_kind(d, loop, base, p, short), Int(LibErrorKind.LIMIT.code), "repetition uses the budget")
    assert_equal(short.remaining, 0, "spent allowance is not refunded")
    var head = UnderHead(_Supplied(p, truth))
    var binder = UnderBinder(_Supplied(p, truth))
    assert_true(not head.convert(d, base, p, budget), "UnderHead declines atoms")
    assert_true(not binder.convert(d, base, p, budget), "UnderBinder declines non-lambdas")
    # A step made stale by a rollback.
    var snapshot = d.snapshot()
    var expired = d.eq_refl(d.assume(base, q), p)
    d.rollback(snapshot)
    var stale = Try(_Supplied(p, expired))
    assert_equal(_kind(d, stale, base, p, budget), Int(LibErrorKind.KERNEL.code), "a stale proof")
    _ = bank.committed()
    _ = other_bank.committed()


def test_generated() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var f = d.symbol("f", dag_arrow(t, t))
    var g = d.symbol("g", dag_arrow(t, t))
    var join = d.symbol("join", dag_arrow(t, dag_arrow(t, t)))
    var predicate = d.symbol("guard", dag_arrow(t, d.prop_type()))
    var plus = d.symbol("plus", dag_arrow(t, dag_arrow(t, t)))
    var unit = d.symbol("unit", t)
    var u = d.bound_var("u", t)
    var v = d.bound_var("v", t)
    var s = d.bound_var("s", t)
    var associative = plus(plus(u, v), s) == plus(u, plus(v, s))
    var assoc = d.axiom("assoc", forall(u, forall(v, forall(s, associative))))
    var comm = d.axiom("comm", forall(u, forall(v, plus(u, v) == plus(v, u))))
    var unit_law = d.axiom("unit_law", forall(u, plus(unit, u) == u))
    _ = d.acu_operator(plus, unit, assoc, comm, unit_law)
    var atoms: List[Expr] = [d.symbol("a", t), d.symbol("b", t), d.symbol("c", t)]
    var x = d.bound_var("x", t)
    var unguarded = d.axiom("unconditional", forall(x, f(x) == g(x)))
    var y = d.bound_var("y", t)
    var guarded = d.axiom("conditional", forall(y, implies(predicate(y), f(y) == g(y))))
    var base = d.base()
    var budget = Budget(1_000_000_000)
    var store = TheoremStore(d)
    var none = Optional[Step](None)
    var plain = store.register(d, unguarded, none, budget)
    var conditional = store.register(d, guarded, none, budget)
    var spine = UnderHead(RewriteWith(d, store, plain, budget))
    var state: UInt64 = 971
    for iteration in range(24):
        state = state * 6364136223846793005 + 1442695040888963407
        var i = Int((state >> 33) % 3)
        state = state * 6364136223846793005 + 1442695040888963407
        var j = Int((state >> 33) % 3)
        var left = f(atoms[i])
        var right = f(atoms[j]) if iteration % 2 else atoms[j]
        var input = join(left, right)
        var expected_output = join(g(atoms[i]), g(atoms[j]) if iteration % 2 else atoms[j])
        var first = _required(spine.convert(d, base, input, budget))
        var second = _required(spine.convert(d, base, input, budget))
        assert_equal(first.output.node(), expected_output.node(), "generated congruence output")
        assert_equal(_statement(first), (input == expected_output).node(), "generated congruence equality")
        assert_true(second.output.node() == first.output.node() and _statement(second) == _statement(first),
                    "repeated conversion is deterministic")
    # A flattened ACU spine: six summands, each rewritten.
    var acu_input = f(atoms[0])
    var acu_output = g(atoms[0])
    for k in range(1, 6):
        acu_input = plus(acu_input, f(atoms[k % 3]))
        acu_output = plus(acu_output, g(atoms[k % 3]))
    var inspected_budget = Budget(1_000_000)
    assert_equal(len(dag_view(d, acu_input, inspected_budget).apply()[1]), 6, "a flattened spine")
    var acu_result = _required(spine.convert(d, base, acu_input, budget))
    assert_equal(acu_result.output.node(), acu_output.node(), "flat ACU spine congruence rebuilds all summands")
    assert_equal(_statement(acu_result), (acu_input == acu_output).node(), "flat ACU conversion's equality")
    # Nested binders close each guard, also over the unused outer parameter.
    var under = UnderBinder(UnderBinder(RewriteWith(d, store, conditional, budget)))
    var z0 = d.bound_var("z0", t)
    var z1 = d.bound_var("z1", t)
    var input = dag_lambda(z0, dag_lambda(z1, f(z0)))
    var output = dag_lambda(z0, dag_lambda(z1, g(z0)))
    var closed = forall(z0, forall(z1, predicate(z0)))
    var result = _required(under.convert(d, base, input, budget))
    var nested = implies(closed, input == output)
    assert_true(result.output.node() == output.node() and _statement(result) == nested.node(),
                "A21: nested binders close each guard even when one parameter is unused")
    _ = d.prove_step("nested", result.proof)
    var unguarded_binder = UnderBinder(RewriteWith(d, store, plain, budget))
    var plain_input = dag_lambda(z0, f(z0))
    var plain_output = dag_lambda(z0, g(z0))
    var plain_result = _required(unguarded_binder.convert(d, base, plain_input, budget))
    assert_equal(_statement(plain_result), (plain_input == plain_output).node(),
                 "an unconditional binder rewrite needs no quantified True guard")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_conversions()
    test_failures()
    test_generated()
    print("test_dag_conversions: ok")


def main() raises:
    run()
