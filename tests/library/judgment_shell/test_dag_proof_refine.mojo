"""Typed recipes over the session: checked rules, stable shared holes, scope and atomic failure (LG1–LG6, G9).

The direct proof calls exercise the thin private _DagProof/Refinement integration. No public facade switch is
required. A checked tactic probe also distinguishes a valid wrong conclusion from a malformed recipe.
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
from judgment_shell import LibErrorKind, Session, hole, implies, recipe
from judgment_shell._ws_handles import forall, implies
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_proof, dag_theorem
from judgment_shell._dag_refinement import ProofRecipe, _p_refine_checked, hole, recipe


def _bank(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises:
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(w[], budget)
    var view = w[].view()
    var top = view.top()
    var theory_scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var theory = check_theory(view, view.theory_mark(), top, Budget(UInt64.MAX), theory_scratch)
    _ = bank.submit(theory^.take())
    var checked = bank.check_view()
    var scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(checked), Chunk(0, top), Budget(UInt64.MAX), scratch)
    _ = bank.submit(rows_verdict(checked, verdict))


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _refused(d: Session, mut proof: _DagProof, plan: ProofRecipe, what: String,
             kind: Optional[LibErrorKind] = None) raises:
    var text = proof.format()
    var rows = _rows(d)
    var selected = proof._goal
    var count = len(proof._state[].goals)
    var labels = len(proof._state[].goal_labels)
    var refused = False
    try:
        _ = proof.refine(plan)
    except error:
        refused = True
        if kind:
            assert_equal(error.kind, kind.value(), what)
    assert_true(refused, what)
    assert_equal(proof.format(), text, String(what, ": leaves the draft"))
    assert_equal(_rows(d), rows, String(what, ": leaves no row"))
    assert_equal(proof._goal, selected, String(what, ": leaves the selection"))
    assert_equal(len(proof._state[].goals), count, String(what, ": publishes no goal"))
    assert_equal(len(proof._state[].goal_labels), labels, String(what, ": publishes no label"))


def test_partial_and_shared() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var dP = d.symbol("P", d.prop_type())
    var dQ = d.symbol("Q", d.prop_type())
    var old = s.theorem("swap", implies(P & Q, Q & P))
    var new = dag_theorem(d, "swap", implies(dP & dQ, dQ & dP))
    var h = old.intro("h")
    var dh = new.intro("h")
    var before = _rows(d)
    var plan = recipe(dh).right().conjoin(hole("prove_P", dP))
    assert_equal(_rows(d), before, "recipe construction creates no evidence or assumptions")
    var holes = old.refine(recipe(h).right().conjoin(hole("prove_P", P)))
    var dholes = new.refine(plan)
    assert_equal(dholes.names()[0], holes.names()[0], "the original hole label")
    assert_equal(new.format(), old.format(), "the checked partial proof and hole path")
    var missing = holes["prove_P"]
    var dmissing = dholes["prove_P"]
    assert_equal(dmissing.target().node(), dP.node(), "the hole's expected statement")
    missing.exact(missing.left(h))
    dmissing.exact(dmissing.left(dh))
    assert_equal(new.finish().format(), old.finish().format(), "the reconstructed original theorem")
    assert_equal(dholes.names()[0], "prove_P", "solving a hole does not remove its name")
    var again = dholes["prove_P"]
    assert_equal(again._goal, dmissing._goal, "a solved hole retains its identity")
    var refused = False
    try:
        again.exact(dh)
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    assert_true(refused, "a consumed handle cannot become another active goal")

    var shared = dag_theorem(d, "shared", implies(dP & dQ, dQ & dP))
    var premise = shared.intro("pair_given")
    var leaf = hole("pair", dP & dQ)
    var repeated = shared.refine(leaf.right().conjoin(hole("pair", dP & dQ).left()))
    assert_equal(len(repeated.names()), 1, "both occurrences share one typed obligation")
    var one = repeated["pair"]
    var same = repeated["pair"]
    assert_equal(one._goal, same._goal, "lookup allocates no identity")
    one.exact(premise)
    assert_equal(len(shared.finish().axioms()), 0, "the shared hole uses checked premise evidence")

    var order = dag_theorem(d, "order", implies(dP, implies(dQ, dP & dQ)))
    _ = order.intro("p_given")
    _ = order.intro("q_given")
    var ordered = order.refine(hole("first", dP).conjoin(hole("second", dQ)))
    var second = ordered["second"]
    var first = ordered["first"]
    assert_true(first._goal < second._goal, "creation order is independent of lookup order")
    assert_equal(ordered.names()[0], "first", "names follow left-to-right recipe order")
    var copied = ordered.names()
    copied[0] = "changed"
    assert_equal(ordered.names()[0], "first", "names returns an owned copy")
    for which in range(2):
        d._state[].budget.remaining = 0
        refused = False
        try:
            if which == 0:
                _ = ordered.names()
            else:
                _ = ordered["first"]
        except error:
            refused = error.kind == LibErrorKind.LIMIT
        d._state[].budget.remaining = 1000000
        assert_true(refused, "refinement inspection respects its allowance")
    assert_equal(ordered["first"]._goal, first._goal, "exhausted lookups leave stable identities")
    refused = False
    try:
        _ = ordered["absent"]
    except error:
        refused = error.kind == LibErrorKind.NO_MATCH
    assert_true(refused, "unknown refinement names are NO_MATCH")
    second.assumption()
    first.assumption()
    assert_equal(len(order.finish().axioms()), 0, "holes are discharged by their separate checked solutions")


def test_apply_equality_and_declared_fact() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var mp = dag_theorem(d, "mp", implies(implies(P, Q), implies(P, Q)))
    var implication = mp.intro("implication")
    _ = mp.intro("premise")
    var args = mp.refine(recipe(implication).apply(hole("argument", P)))
    var argument = args["argument"]
    argument.assumption()
    var theorem = mp.finish()
    assert_equal(len(theorem.axioms()), 0, "implication elimination uses the checked premise")
    var reuse = dag_theorem(d, "reuse", implies(implies(P, Q), implies(P, Q)))
    var complete = reuse.refine(recipe(theorem))
    assert_equal(len(complete.names()), 0, "a declared-fact leaf needs no holes")
    assert_equal(len(reuse.obligations()), 0, "a complete checked recipe closes immediately")
    assert_equal(len(reuse.finish().axioms()), 0, "declared evidence remains a theorem")

    var T = d.declare_type("T")
    var a = d.symbol("a", T)
    var b = d.symbol("b", T)
    var c = d.symbol("c", T)
    var chain = dag_theorem(d, "chain")
    var ab = chain.given("ab", a == b)
    var bc = chain.given("bc", b == c)
    chain.goal(c == a)
    _ = chain.refine(recipe(bc).symm().trans(recipe(ab).symm()))
    var result = chain.finish()
    assert_equal(d.cite(result).statement().node(), implies(a == b, implies(b == c, c == a)).node(),
                 "symmetry and transitivity reverse a genuinely asymmetric chain")
    assert_equal(len(result.axioms()), 0, "the chain uses only its header assumptions")


def test_wrong_rules_and_no_authority() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var T = d.declare_type("T")
    var a = d.symbol("a", T)
    var atomic = dag_theorem(d, "atomic", P & Q)
    _refused(d, atomic, hole("retry", P).conjoin(hole("retry", Q)), "conflicting statements",
             LibErrorKind.SHAPE)
    _refused(d, atomic, hole("retry", P).left(), "left projection of a non-conjunction")
    _refused(d, atomic, hole("retry", P).right(), "right projection of a non-conjunction")
    _refused(d, atomic, hole("retry", P).symm(), "symmetry of a non-equality")
    _refused(d, atomic, hole("f", implies(P, Q)).apply(hole("x", Q)), "wrong antecedent")
    _refused(d, atomic, hole("xy", P == Q).trans(hole("zz", P == P)), "wrong middle term")
    _refused(d, atomic, hole("retry", P), "a valid recipe of another conclusion")
    _refused(d, atomic, hole("", P).conjoin(hole("other", Q)), "empty label", LibErrorKind.SHAPE)
    _refused(d, atomic, hole("P", P).conjoin(hole("other", Q)), "visible name collision",
             LibErrorKind.SHAPE)
    _refused(d, atomic, hole("not_prop", a), "a hole must have proposition type", LibErrorKind.SHAPE)
    var pending = atomic.refine(hole("retry", P).conjoin(hole("other", Q)))
    assert_equal(len(pending.names()), 2, "failed recipes reserve no hole names")
    var unresolved = pending["retry"]
    var refused = False
    try:
        unresolved.assumption()
    except error:
        refused = error.kind == LibErrorKind.NO_MATCH
    assert_true(refused, "a hole's temporary checking assumption is unavailable to the hole")
    refused = False
    try:
        _ = atomic.finish()
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    assert_true(refused, "unproved holes cannot finish a theorem")
    var forward = dag_proof(d)
    var rows = _rows(d)
    refused = False
    try:
        _ = forward.refine(hole("forward", P))
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    assert_true(refused, "refine requires a declared goal")
    assert_equal(_rows(d), rows, "refusing a forward proof leaves no row")


def test_scope_and_stale_handles() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var branch = dag_theorem(d, "branch", implies(P | P, P))
    var premise = branch.intro("either")
    var cases = branch.cases(premise, "from_left", "from_right")
    var right = cases.pop()
    var left = cases.pop()
    # A sibling's premise of another proposition is out of scope. Two branches that assume one proposition over one
    # frame share that hypothesis (authoring spec, "Variables and hypotheses"), so the check uses P ∨ Q.
    var Q = d.symbol("Q", d.prop_type())
    var apart = dag_theorem(d, "apart", implies(P | Q, P))
    var either = apart.intro("either")
    var apart_cases = apart.cases(either, "from_p", "from_q")
    var from_q = apart_cases.pop()
    var from_p = apart_cases.pop()
    _refused(d, from_p, recipe(from_q.fact()), "a sibling's fact is out of scope", LibErrorKind.SHAPE)
    _ = left.refine(recipe(left.fact()))
    _ = right.refine(recipe(right.fact()))
    assert_equal(len(branch.finish().axioms()), 0, "each branch uses only its own premise")

    var T = d.declare_type("T")
    var x = d.bound_var("x", T)
    var local = dag_theorem(d, "local", forall(x, x == x))
    var fixed = local.intro_var("fixed")
    var outside = dag_theorem(d, "outside", P)
    _refused(d, outside, hole("escaped", fixed == fixed), "a hole's fixed variable cannot escape",
             LibErrorKind.SHAPE)
    var typed = dag_theorem(d, "typed")
    var A = typed.type_var("A")
    var u = d.bound_var("u", A)
    _refused(d, outside, hole("rigid", forall(u, u == u)), "foreign rigid proof parameters",
             LibErrorKind.SHAPE)

    var stale = dag_theorem(d, "stale")
    var snapshot = d.snapshot()
    var dropped = P & P
    var plan = hole("dropped", dropped)
    d.checkout(snapshot)
    stale.goal(P & P)
    _refused(d, stale, plan, "a discarded expression is checked before row reuse", LibErrorKind.KERNEL)
    var stale_evidence = dag_theorem(d, "stale_evidence", P == P)
    var evidence_snapshot = d.snapshot()
    var dropped_evidence = recipe(stale_evidence.refl(P))
    d.checkout(evidence_snapshot)
    _refused(d, stale_evidence, dropped_evidence, "a discarded proof leaf cannot regain authority",
             LibErrorKind.KERNEL)

    var other_bank = DagBank()
    var other_writer = ArcPointer(other_bank.writer())
    _bank(other_bank, other_writer)
    var other_view = other_writer[].view()
    var other = Session._over(other_bank, other_view, 0, other_view.top())
    var foreign = hole("foreign", other.symbol("P", other.prop_type()))
    _refused(d, outside, foreign, "foreign recipe owner", LibErrorKind.WRONG_KERNEL)
    var refused = False
    try:
        _ = hole("own", P).conjoin(foreign)
    except error:
        refused = error.kind == LibErrorKind.WRONG_KERNEL
    assert_true(refused, "composition refuses foreign recipe ownership")


def test_checked_probe() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var proof = dag_theorem(d, "probe", P)
    var wrong = hole("other", Q)
    var rows = _rows(d)
    var text = proof.format()
    var selected = proof._goal
    var mismatch = False
    var empty = _p_refine_checked(proof._state, selected, True, wrong, True, mismatch)
    assert_true(mismatch, "only a checked derivation with another conclusion reports no match")
    assert_equal(len(empty.names()), 0, "no-match exposes no holes")
    assert_equal(_rows(d), rows, "no-match leaves no temporary assumptions or proofs")
    assert_equal(proof.format(), text, "no-match leaves the goal")
    var invalid = hole("bad", Q).left()
    mismatch = True
    var refused = False
    try:
        _ = _p_refine_checked(proof._state, selected, True, invalid, True, mismatch)
    except:
        refused = True
    assert_true(refused and not mismatch, "an invalid rule is an error, not recoverable no-match")
    assert_equal(_rows(d), rows, "a malformed probe leaves no row")
    assert_equal(proof.format(), text, "a malformed probe leaves the goal")


def test_restored_and_deferred_handles() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var proof = dag_theorem(d, "restored", implies(P, P))
    var premise = proof.intro("given_p")
    var checkpoint = proof.checkpoint()
    var before = proof.refine(hole("same", P))
    var discarded = before["same"]
    proof.restore(checkpoint)
    var after = proof.refine(hole("same", P))
    var current = after["same"]
    assert_true(current._goal != discarded._goal, "restore does not reuse a discarded hole's identity")
    assert_equal(before["same"]._goal, discarded._goal, "old refinement lookup retains the tombstone")
    var refused = False
    try:
        discarded.exact(premise)
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    assert_true(refused, "a captured hole cannot retarget a new same-named obligation")
    current.sorry()
    var deferred = after["same"]
    assert_equal(deferred._goal, current._goal, "deferred lookup preserves the same identity")
    assert_equal(after.names()[0], "same", "deferred holes remain in the name list")
    refused = False
    try:
        _ = proof.finish()
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    assert_true(refused, "a deferred hole still blocks completion")
    deferred.resume()
    deferred.exact(premise)
    assert_equal(len(proof.finish().axioms()), 0, "resumed holes require checked evidence")


def test_tactics() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var Q = d.symbol("Q", d.prop_type())
    var proof = dag_theorem(d, "tactic", implies(P, implies(Q, P & Q)))
    _ = proof.intro("p_given")
    _ = proof.intro("q_given")
    var tactics = proof.tactics()
    var plan = hole("first", P).conjoin(hole("second", Q))
    var tactic = tactics.refine(plan).then(tactics.assumption())
    var text = proof.format()
    var rows = _rows(d)
    var goals = len(proof._state[].goals)
    var labels = len(proof._state[].goal_labels)
    var cost = proof.trial(tactic).work_spent()
    for cap in [UInt64(0), UInt64(1), cost // 2]:
        var report = proof.by(tactic, work=cap)
        assert_equal(report.status(), "resource_exhausted", "capped refinement is an atomic attempt")
        assert_true(not report.changed() and report.work_spent() <= cap, "the cap is retained")
        assert_equal(proof.format(), text, "a capped attempt leaves the draft")
        assert_equal(_rows(d), rows, "a capped attempt leaves no rows")
        assert_equal(len(proof._state[].goals), goals, "a capped attempt leaves no holes")
        assert_equal(len(proof._state[].goal_labels), labels, "a capped attempt reserves no labels")
    assert_equal(proof.by(tactic).status(), "solved", "then runs the premise tactic on every named hole")
    assert_equal(len(proof.finish().axioms()), 0, "the tactic reconstructs checked evidence")

    var alternative = dag_theorem(d, "alternative", implies(P, P))
    _ = alternative.intro("given_p")
    var choices = alternative.tactics()
    var recoverable = choices.refine(hole("wrong", Q)).or_else(choices.assumption())
    assert_equal(alternative.by(recoverable).status(), "solved", "a checked wrong conclusion allows fallback")
    assert_equal(len(alternative.finish().axioms()), 0, "fallback uses the actual premise")

    var invalid = dag_theorem(d, "invalid", implies(P, P))
    _ = invalid.intro("given_p")
    var commands = invalid.tactics()
    var malformed = commands.refine(hole("bad", Q).left()).or_else(commands.assumption())
    text = invalid.format()
    rows = _rows(d)
    var refused = False
    try:
        _ = invalid.by(malformed)
    except:
        refused = True
    assert_true(refused, "malformed recipes are errors and never select the fallback")
    assert_equal(invalid.format(), text, "a malformed tactic leaves the draft")
    assert_equal(_rows(d), rows, "a malformed tactic leaves no rows")


def _limited(cap: UInt64) raises -> UInt64:
    # Identical fresh sessions make the measured allowance independent of prior retries and name caches.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var proof = dag_theorem(d, "bounded", implies(P, P & P))
    _ = proof.intro("given_p")
    var leaf = hole("need_p", P)
    var plan = leaf.conjoin(leaf)
    var text = proof.format()
    var rows = _rows(d)
    var goals = len(proof._state[].goals)
    var labels = len(proof._state[].goal_labels)
    d._state[].work.remaining = UInt64(1) << 40
    d._state[].budget.remaining = cap
    var refused = False
    try:
        _ = proof.refine(plan)
    except error:
        refused = True
        assert_true(error.kind == LibErrorKind.LIMIT or
                    (error.kind == LibErrorKind.KERNEL and error.kernel_kind == ErrorKind.LIMIT),
                    "exhaustion retains its LIMIT classification")
    var spent = cap - d._state[].budget.remaining
    d._state[].budget.remaining = 1000000
    if refused:
        assert_equal(proof.format(), text, "exhaustion leaves the draft")
        assert_equal(_rows(d), rows, "exhaustion leaves no temporary row")
        assert_equal(len(proof._state[].goals), goals, "exhaustion publishes no hole")
        assert_equal(len(proof._state[].goal_labels), labels, "exhaustion publishes no label")
        return UInt64.MAX
    var pending = proof.select([String("hole"), String("need_p")])
    pending.assumption()
    assert_equal(len(proof.finish().axioms()), 0, "the successful bounded recipe still needs checked evidence")
    return spent


def test_limits() raises:
    var cost = _limited(UInt64.MAX)
    assert_true(cost > 1 and cost != UInt64.MAX, "the recipe has a finite measured cost")
    for allowance in [UInt64(0), UInt64(1), cost // 2, cost - 1]:
        assert_equal(_limited(allowance), UInt64.MAX, "an insufficient allowance refuses atomically")
    assert_equal(_limited(cost), cost, "the measured allowance suffices deterministically")


def test_deep_recipe_limits() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var P = d.symbol("P", d.prop_type())
    var proof = dag_theorem(d, "deep", P == P)
    d._state[].budget.remaining = UInt64(1) << 40
    var plan = hole("missing", P == P)
    for _ in range(1024):
        plan = plan.symm()
    var text = proof.format()
    var rows = _rows(d)
    # The slow construction charge must visit and pay the root before attempting to reach the deep hole.
    d._state[].budget.remaining = 1
    var refused = False
    try:
        _ = plan.symm()
    except error:
        refused = error.kind == LibErrorKind.LIMIT
    assert_true(refused, "deep recipe composition respects a tiny allowance")
    assert_equal(d._state[].budget.remaining, UInt64(0), "the affordable root visit is paid before descent")
    d._state[].budget.remaining = 1
    refused = False
    try:
        _ = proof.refine(plan)
    except error:
        refused = error.kind == LibErrorKind.LIMIT
    d._state[].budget.remaining = 1000000
    assert_true(refused, "deep refinement refuses before traversing unbudgeted descendants")
    assert_equal(_rows(d), rows, "deep exhaustion creates no assumptions or proof rows")
    assert_equal(proof.format(), text, "deep exhaustion leaves the goal")
    assert_equal(len(proof._state[].goal_labels), 0, "deep exhaustion publishes no named holes")


def run() raises:
    """Run the focused recipe and refinement contract checks."""
    test_partial_and_shared()
    test_apply_equality_and_declared_fact()
    test_wrong_rules_and_no_authority()
    test_scope_and_stale_handles()
    test_checked_probe()
    test_restored_and_deferred_handles()
    test_tactics()
    test_limits()
    test_deep_recipe_limits()


def main() raises:
    run()
