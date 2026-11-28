"""Explicit calculations: captured scope, checked endpoints/inference, trace ownership and bounded atomicity.

The Proof.calc wrapper and its private implementation share the checked capture path. Deferred steps and
arithmetic/literal conversion are separate slices; these tests use ordinary symbols and explicit definitions.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core import ErrorKind
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import LibError, LibErrorKind, Session
from judgment_shell._ws_handles import Definition, Expr, Fact, Step, dag_arrow, forall, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import Calculation, _DagProof, dag_theorem


def _bank(mut bank: DagBank, mut writer: ArcPointer[DagWriter]) raises:
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(writer[], budget)
    var view = writer[].view()
    var top = view.top()
    var theory_scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var theory = check_theory(view, view.theory_mark(), top, Budget(UInt64.MAX), theory_scratch)
    _ = bank.submit(theory^.take())
    var checked = bank.check_view()
    var scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(checked), Chunk(0, top), Budget(UInt64.MAX), scratch)
    _ = bank.submit(rows_verdict(checked, verdict))


def _calc(proof: _DagProof, start: Expr) raises LibError -> Calculation:
    return proof.calc(start)


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _eq_failure(d: Session, mut chain: Calculation, to: Expr, reason: Fact,
                             kind: LibErrorKind, premises: List[Step] = List[Step]()) raises:
    var text = chain.format()
    var endpoint = chain.current().node()
    var count = len(chain._data._steps)
    var rows = _rows(d)
    var refused = False
    try:
        chain.eq(to, using=reason, premises=premises, label="must not appear")
    except error:
        refused = True
        assert_equal(error.kind, kind, "typed equality refusal")
    assert_true(refused, "an invalid equality must be refused")
    assert_equal(chain.format(), text, "refusal preserves all trace labels")
    assert_equal(chain.current().node(), endpoint, "refusal preserves the current endpoint")
    assert_equal(len(chain._data._steps), count, "refusal publishes no edge")
    assert_equal(_rows(d), rows, "refusal leaves no authored or proof row")


def _eq_failure(d: Session, mut chain: Calculation, to: Expr, reason: Step,
                             kind: LibErrorKind, premises: List[Step] = List[Step]()) raises:
    var text = chain.format()
    var endpoint = chain.current().node()
    var count = len(chain._data._steps)
    var rows = _rows(d)
    var refused = False
    try:
        chain.eq(to, using=reason, premises=premises, label="must not appear")
    except error:
        refused = True
        assert_equal(error.kind, kind, "typed equality refusal")
    assert_true(refused, "an invalid equality must be refused")
    assert_equal(chain.format(), text, "refusal preserves all trace labels")
    assert_equal(chain.current().node(), endpoint, "refusal preserves the current endpoint")
    assert_equal(len(chain._data._steps), count, "refusal publishes no edge")
    assert_equal(_rows(d), rows, "refusal leaves no authored or proof row")


def _change_failure(d: Session, mut chain: Calculation, to: Expr, kind: LibErrorKind,
                    unfold: List[Definition] = List[Definition]()) raises:
    var text = chain.format()
    var endpoint = chain.current().node()
    var rows = _rows(d)
    var refused = False
    try:
        chain.change(to, unfold=unfold, label="must not appear")
    except error:
        refused = True
        assert_equal(error.kind, kind, "typed conversion refusal")
    assert_true(refused, "an invalid conversion must be refused")
    assert_equal(chain.format(), text, "conversion refusal preserves the trace")
    assert_equal(chain.current().node(), endpoint, "conversion refusal preserves the endpoint")
    assert_equal(_rows(d), rows, "conversion refusal leaves no row")


def test_explicit_trace_and_empty_chain() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var R = s.prop("R")
    var alias = s.define("Alias", P)
    var pq = s.axiom("pq", P == Q)
    var qr = s.axiom("qr", Q == R)
    _ = s.axiom("unused", P)
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var dR = d.symbol("R", d.prop_type())
    var dalias = d.define("Alias", dP)
    var dpq = d.axiom("pq", dP == dQ)
    var dqr = d.axiom("qr", dQ == dR)
    _ = d.axiom("unused", dP)
    var old = s.theorem("chain", alias.symbol() == R)
    var proof = dag_theorem(d, "chain", dalias.symbol() == dR)
    var before = proof.format()
    var focus = proof.lhs()
    var declarations = len(d._state[].tables.names)
    var chain = old.calc(alias.symbol())
    var actual = _calc(proof, dalias.symbol())
    assert_equal(actual.format(), chain.format(), "empty chains display only their authored start")
    assert_equal(actual.finish().statement().node(), (dalias.symbol() == dalias.symbol()).node(),
                 "an empty chain yields checked reflexivity")
    assert_equal(len(actual.finish().axioms()), 0, "empty chains introduce no assumptions")
    var label = String("definition αβ")
    chain.change(P, unfold=[alias], label=label)
    actual.change(dP, unfold=[dalias], label=label)
    label += " changed"
    chain.eq(Q, using=pq, label="reflexivity")
    actual.eq(dQ, using=dpq, label="reflexivity")
    chain.eq(R, using=qr)
    actual.eq(dR, using=dqr)
    assert_equal(actual.format(), chain.format(), "checked traces match the old authoring surface")
    assert_equal(actual.format(), "Alias\n= P [definition αβ: checked]\n= Q [reflexivity: checked]\n= R [checked]",
                 "labels are owned literal text and cannot assert a different provenance")
    assert_equal(proof.format(), before, "chain operations leave the parent target and obligations")
    assert_equal(focus.expression().node(), dalias.symbol().node(), "the parent's old focus stays current")
    assert_equal(len(d._state[].tables.names), declarations, "calculation steps register no theorem")
    old.exact(chain.finish())
    proof.exact(actual.finish())
    var result = proof.finish()
    assert_equal(result.format(), old.finish().format(), "the finished theorem retains its actual assumptions")
    assert_true(result.axioms() == [String("pq"), String("qr")], "trace labels do not change evidence dependencies")
    actual.change(dR, label="after parent finish")
    assert_equal(actual.current().node(), dR.node(), "completion of the parent does not consume the chain")
    assert_true(actual.finish().axioms() == [String("pq"), String("qr")], "later reflexivity retains earlier evidence")


def test_generic_and_conditional_reasons() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var identity = dag_theorem(d, "identity")
    var A = identity.type_var("A")
    var x = d.bound_var("x", A)
    identity.goal(forall(x, x == x))
    _ = identity.intro_var("value")
    identity.rfl()
    var rule = identity.finish()
    var generic = dag_theorem(d, "generic")
    var B = generic.type_var("B")
    var y = d.bound_var("y", B)
    generic.goal(forall(y, y == y))
    var value = generic.intro_var("value")
    var chain = _calc(generic, value)
    assert_true(chain._data._proof[].identity != generic._state[].identity, "the captured draft has an independent identity")
    assert_equal(chain._data._proof[].goals[0].entry, generic._state[].goals[generic._goal].entry,
                 "the captured goal retains its context entry chain")
    assert_equal(len(chain._data._proof[].params), 1, "the rigid parameter metadata is retained")
    chain.eq(value, using=rule, label="generic identity")
    generic.exact(chain.finish())
    assert_equal(len(generic.finish().axioms()), 0, "generic specialization produces checked local evidence")
    chain.eq(value, using=rule)
    assert_equal(len(chain.finish().axioms()), 0, "generic inference uses the captured owner after parent finish")

    var T = d.declare_type("T")
    var a = d.symbol("a", T)
    var b = d.symbol("b", T)
    var f = d.symbol("f", dag_arrow(T, T))
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var t = d.bound_var("t", T)
    var reverse = d.axiom("reverse", b == a)
    var conditional = dag_theorem(d, "conditional")
    var law = conditional.given("law", forall(t, implies(P, f(t) == t)))
    var hp = conditional.given("hp", P)
    var hq = conditional.given("hq", Q)
    conditional.goal(f(a) == a)
    var selected = _calc(conditional, f(a))
    _eq_failure(d, selected, a, law, LibErrorKind.SHAPE)
    _eq_failure(d, selected, a, hp, LibErrorKind.SHAPE)
    _eq_failure(d, selected, a, law, LibErrorKind.NO_MATCH, [hq])
    selected.eq(a, using=law, premises=[hp], label="pointwise")
    conditional.exact(selected.finish())
    assert_equal(len(conditional.finish().axioms()), 0, "supplied premises remain header assumptions")
    var same = dag_theorem(d, "same", a == a)
    var inferred = _calc(same, a)
    _eq_failure(d, inferred, b, rule, LibErrorKind.NO_MATCH)
    _eq_failure(d, inferred, b, same.refl(a), LibErrorKind.SHAPE)
    _eq_failure(d, inferred, b, reverse, LibErrorKind.SHAPE)
    _eq_failure(d, inferred, P, rule, LibErrorKind.KERNEL)
    inferred.eq(a, using=rule)
    var functions = dag_theorem(d, "functions", f == f)
    var function_chain = _calc(functions, f)
    function_chain.eq(f, using=rule)
    functions.exact(function_chain.finish())
    assert_equal(len(functions.finish().axioms()), 0, "endpoint inference works at function types")


def test_rhs_inference() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var T = d.declare_type("T")
    var U = d.declare_type("U")
    var A = d.type_var("A")
    var B = d.type_var("B")
    var left = d.bound_var("left", dag_arrow(A, T))
    var right = d.bound_var("right", dag_arrow(B, T))
    var x = d.bound_var("x", A)
    var y = d.bound_var("y", B)
    var rule = d.axiom("images", forall(left, forall(right, forall(x, forall(y,
                                                                                       left(x) == right(y))))))
    var a = d.symbol("a", T)
    var b = d.symbol("b", U)
    var f = d.symbol("f", dag_arrow(T, T))
    var g = d.symbol("g", dag_arrow(U, T))
    var proof = dag_theorem(d, "rhs", f(a) == g(b))
    var chain = _calc(proof, f(a))
    chain.eq(g(b), using=rule)
    proof.exact(chain.finish())
    var fact = proof.finish()
    assert_true(fact.axioms() == [String("images")], "RHS-only type/term arguments preserve the chosen axiom")
    assert_equal(d.cite(fact).statement().node(), (f(a) == g(b)).node(), "both exact endpoints are checked")


def test_captured_scope_and_conversion_failures() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var alias = d.define("Alias", P)
    var opaque = d.define("Opaque", P, transparent=False)
    var proof = dag_theorem(d, "definition", alias.symbol() == P)
    var chain = _calc(proof, alias.symbol())
    _change_failure(d, chain, P, LibErrorKind.KERNEL)
    _change_failure(d, chain, Q, LibErrorKind.KERNEL, [alias])
    _change_failure(d, chain, P, LibErrorKind.KERNEL, [opaque])
    var later = d.define("Later", P)
    _change_failure(d, chain, P, LibErrorKind.KERNEL, [later])
    _change_failure(d, chain, later.symbol(), LibErrorKind.KERNEL)
    chain.change(P, unfold=[alias])
    proof.exact(chain.finish())
    assert_equal(len(proof.finish().axioms()), 0, "explicit visible conversion needs no assumption")

    var local = dag_theorem(d, "local", implies(P == Q, P == Q))
    var before = _calc(local, P)
    var introduced = local.intro("introduced")
    _eq_failure(d, before, Q, introduced, LibErrorKind.SHAPE)
    var inside = _calc(local, P)
    inside.eq(Q, using=introduced)
    local.exact(inside.finish())
    assert_equal(len(local.finish().axioms()), 0, "a later assumption is usable only by a later capture")

    var branching = dag_theorem(d, "branching", implies(P == Q, P == Q) & (P == P))
    var branches = branching.split()
    var right_branch = branches.pop()
    var left_branch = branches.pop()
    var premise = left_branch.intro("equation")
    var sibling = _calc(right_branch, P)
    _eq_failure(d, sibling, Q, premise, LibErrorKind.SHAPE)
    left_branch.exact(premise)
    right_branch.rfl()
    _ = branching.finish()
    var old = dag_theorem(d, "old", P == P)
    var captured = _calc(old, P)
    var late = d.axiom("late", P == P)
    _eq_failure(d, captured, P, late, LibErrorKind.SHAPE)
    var T = d.declare_type("T")
    var x = d.bound_var("x", T)
    var scope = dag_theorem(d, "scope", forall(x, x == x))
    var escaped = scope.intro_var("escaped")
    _change_failure(d, captured, escaped, LibErrorKind.SHAPE)
    var typed = dag_theorem(d, "typed", P == P)
    var type_chain = _calc(typed, P)
    var a = d.symbol("a", T)
    # The endpoint is both ill-typed here and declared too late; a fresh capture isolates its type refusal.
    var fresh = dag_theorem(d, "fresh", P == P)
    var type_only = _calc(fresh, P)
    _change_failure(d, type_only, a, LibErrorKind.KERNEL)
    var saved = d.snapshot()
    var expired = fresh.refl(P)
    d.checkout(saved)
    _eq_failure(d, type_only, P, expired, LibErrorKind.KERNEL)

    var foreign_bank = DagBank()
    var foreign_writer = ArcPointer(foreign_bank.writer())
    _bank(foreign_bank, foreign_writer)
    var foreign_view = foreign_writer[].view()
    var other = Session._over(foreign_bank, foreign_view, 0, foreign_view.top())
    var R = other.symbol("R", other.prop_type())
    var foreign_proof = dag_theorem(other, "foreign", R == R)
    _eq_failure(d, type_chain, P, foreign_proof.refl(R), LibErrorKind.WRONG_KERNEL)
    _change_failure(d, type_chain, R, LibErrorKind.WRONG_KERNEL)
    var foreign_definition = other.define("Foreign", R)
    _change_failure(d, type_chain, P, LibErrorKind.WRONG_KERNEL, [foreign_definition])


def test_expired_trace_and_context() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var proof = dag_theorem(d, "trace", P == P)
    var chain = _calc(proof, P)
    var checkpoint = d.snapshot()
    chain.eq(P, using=proof.refl(P))
    d.checkout(checkpoint)
    var rows = _rows(d)
    var refused = False
    try:
        _ = chain.format()
    except error:
        refused = error.kind == LibErrorKind.KERNEL
    assert_true(refused, "format validates the retained reason's lifetime")
    assert_equal(_rows(d), rows, "trace inspection never creates proof rows")
    refused = False
    try:
        _ = chain.finish()
    except error:
        refused = error.kind == LibErrorKind.KERNEL
    assert_true(refused, "an expired checked edge cannot be used to finish")
    assert_equal(_rows(d), rows, "failed finish rolls back partial reflexivity")
    var tx = d.transaction()
    var temporary = dag_theorem(d, "temporary", P == P)
    var expired_context = _calc(temporary, P)
    tx.discard()
    refused = False
    try:
        expired_context.change(P)
    except error:
        refused = error.kind == LibErrorKind.KERNEL
    assert_true(refused, "a discarded captured frame cannot receive new edges")
    assert_equal(len(expired_context._data._steps), 0, "expired-context refusal publishes nothing")


def test_later_cited_step_and_captured_conversion() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var alias = d.define("Alias", P)
    var proof = dag_theorem(d, "captured_conversion", alias.symbol() == P)
    var chain = _calc(proof, alias.symbol())
    var earlier = dag_theorem(d, "earlier", P == Q)
    var captured = _calc(earlier, P)
    var text = earlier.format()
    # Citing erases the Fact wrapper but cannot erase the checked proof's later axiom/theory requirements.
    var late = d.axiom("later_equation", P == Q)
    var cited = d.cite(late)
    _eq_failure(d, captured, Q, cited, LibErrorKind.SHAPE)
    assert_equal(earlier.format(), text, "later cited-step refusal preserves the parent")
    # An earlier visible definition remains usable after an unrelated declaration. The converted and composed
    # outputs must still pass the coordinator's checked scope query for the original captured frame.
    var names = len(d._state[].tables.names)
    var before = proof.format()
    chain.change(P, unfold=[alias], label="visible captured definition")
    d._require_step_scope(chain._data._steps[0].reason.value(), chain._data._proof[].goals[0].frame)
    var result = chain.finish()
    d._require_step_scope(result, chain._data._proof[].goals[0].frame)
    assert_equal(result.statement().node(), (alias.symbol() == P).node(), "the captured conversion has exact endpoints")
    assert_equal(len(result.axioms()), 0, "an unrelated later axiom cannot enter conversion evidence")
    assert_equal(proof.format(), before, "captured conversion leaves the parent")
    assert_equal(len(d._state[].tables.names), names, "captured conversion publishes no declaration")
    proof.exact(result)
    assert_equal(len(proof.finish().axioms()), 0, "only the original definition supports the finished theorem")


def _budget_case(mode: Int, allowance: UInt64) raises -> UInt64:
    # A fresh identical fixture for each allowance avoids retry-dependent truncation/name-cache costs.
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var alias = d.define("Alias", P)
    var pq = d.axiom("pq", P == Q)
    var proof = dag_theorem(d, "bounded", P == Q)
    var chain = _calc(proof, P)
    if mode == 2 or mode == 3:
        chain.eq(Q, using=pq, label="retained")
    var parent = proof.format()
    var trace = chain.format()
    var endpoint = chain.current().node()
    var count = len(chain._data._steps)
    var rows = _rows(d)
    var declarations = len(d._state[].tables.names)
    var identities = d._state[].proofs
    d._state[].work.remaining = UInt64(1) << 40
    d._state[].budget.remaining = allowance
    var refused = False
    try:
        if mode == 0:
            chain.eq(Q, using=pq, label="bounded αβ")
        elif mode == 1:
            chain.change(alias.symbol(), unfold=[alias], label="bounded αβ")
        elif mode == 2:
            _ = chain.finish()
        elif mode == 3:
            _ = chain.format()
        else:
            _ = _calc(proof, P)
    except error:
        refused = True
        assert_true(error.kind == LibErrorKind.LIMIT or
                    (error.kind == LibErrorKind.KERNEL and error.kernel_kind == ErrorKind.LIMIT),
                    "bounded work retains LIMIT classification")
    var spent = allowance - d._state[].budget.remaining
    d._state[].budget.remaining = 1000000
    assert_equal(proof.format(), parent, "the independent operation leaves its parent")
    assert_equal(len(d._state[].tables.names), declarations, "the operation registers no theorem")
    if refused:
        assert_equal(chain.format(), trace, "LIMIT preserves the old trace")
        assert_equal(chain.current().node(), endpoint, "LIMIT preserves the current endpoint")
        assert_equal(len(chain._data._steps), count, "LIMIT appends no edge")
        assert_equal(_rows(d), rows, "LIMIT leaves no authored or proof row")
        assert_equal(d._state[].proofs, identities, "failed capture publishes no proof identity")
        if mode == 0:
            chain.eq(Q, using=pq, label="bounded αβ")
            assert_equal(chain.current().node(), Q.node(), "the same chain can retry the failed append")
        elif mode == 1:
            chain.change(alias.symbol(), unfold=[alias], label="bounded αβ")
            assert_equal(chain.current().node(), alias.symbol().node(), "the same chain can retry conversion")
        elif mode == 2:
            var recovered = chain.finish()
            assert_equal(recovered.statement().node(), (P == Q).node(), "the same chain can retry checked finish")
            assert_true(recovered.axioms() == [String("pq")], "retry retains the actual checked dependency")
            assert_equal(chain.format(), trace, "successful finish retry leaves the trace")
            assert_equal(chain.current().node(), endpoint, "successful finish retry leaves the endpoint")
        elif mode == 3:
            assert_equal(chain.format(), trace, "the same chain can retry formatting")
        else:
            var recovered = _calc(proof, P)
            assert_equal(recovered.current().node(), P.node(), "the same parent can retry capture")
        assert_equal(proof.format(), parent, "successful retry still leaves the parent unchanged")
        return UInt64.MAX
    return spent


def test_limits() raises:
    for mode in range(5):
        var cost = _budget_case(mode, UInt64.MAX)
        assert_true(cost > 1 and cost != UInt64.MAX, "the operation has a finite measured cost")
        for cap in [UInt64(0), UInt64(1), cost // 2, cost - 1]:
            assert_equal(_budget_case(mode, cap), UInt64.MAX, "insufficient work refuses atomically")
        assert_equal(_budget_case(mode, cost), cost, "the measured budget suffices deterministically")


def run() raises:
    """Run the explicit calculation contract checks."""
    test_explicit_trace_and_empty_chain()
    test_generic_and_conditional_reasons()
    test_rhs_inference()
    test_captured_scope_and_conversion_failures()
    test_expired_trace_and_context()
    test_later_cited_step_and_captured_conversion()
    test_limits()


def main() raises:
    run()
