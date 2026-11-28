"""Recipe execution over the bank session (P5.2: `run`, `run_persistent`), as the old `test_run`, `test_run_rules`,
`test_run_failures`, `test_run_expansions`, `test_run_generated` and the persistence part of
`test_recipe_persistence`.

Every supported rule tag agrees with the session's direct call (statement, frame and printed step); the tags with no
session counterpart are UNSUPPORTED. Failures name the first failing outer step with the old kinds; a failed run
leaves the session's rows as they were. Expansions, certificates and searches are checked against their claims;
citations are memoized; work is bounded at every allowance; persistent runs report the versioned expanders they used
and refuse unversioned ones, nondeterministic ones and SEARCH. The built-in derived rules expand through the
session's derived helpers.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core import RuleTag, rule_layout
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Expr, Fact, Frame, Step, dag_arrow, compare, forall, dag_iff, implies, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_recipes import (
    EngineRegistry, ExpanderRegistry, FactId, FactTable, Operand, Recipe, RecipeStep, RecipeStepRef,
)
from judgment_shell._dag_run import RunFailure, dag_register_derived_rules, dag_run, dag_run_persistent
from library.support.dag_identity import checked_bank


def _kind(e: LibError) -> Int:
    return Int(e.kind.code)


def _rows(d: Session) -> UInt64:
    # The workspace's sequence number: rows written so far.
    return d._state[].ws[][].mark().seq


def _agree(d: Session, actual: Step, expected: Step, what: String) raises:
    assert_equal(actual.format(), expected.format(), String(what, ": printed step"))
    assert_equal(compare(d, actual.statement(), expected.statement()), 0, String(what, ": statement"))


# ---------------------------------------------------------------------------------------------------------------------
# Callbacks.


def _copy(d: Session, step: RecipeStep, premises: List[Step],
          mut budget: Budget) raises LibError -> Recipe:
    var r = Recipe(d)
    var source = step.as_derived().operands[0].as_step().index
    var p = r.add(RecipeStep.stored(premises[source]))
    var both = r.add(RecipeStep.rule(RuleTag.AND_INTRO, [Operand.step(p), Operand.step(p)]))
    r.root = r.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(both)]))
    return r^


def _certificate(d: Session, step: RecipeStep, premises: List[Step],
                 mut budget: Budget) raises LibError -> Recipe:
    var r = Recipe(d)
    r.root = r.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(step.as_certificate().frame)]))
    return r^


def _search(d: Session, query: Expr, frame: Frame, mut budget: Budget) raises LibError -> Recipe:
    var r = Recipe(d)
    r.root = r.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(frame)]))
    return r^


def _recursive(d: Session, step: RecipeStep, premises: List[Step],
               mut budget: Budget) raises LibError -> Recipe:
    var r = Recipe(d)
    r.root = r.add(RecipeStep.derived("recursive", []))
    return r^


def _failing(d: Session, step: RecipeStep, premises: List[Step],
             mut budget: Budget) raises LibError -> Recipe:
    var r = Recipe(d)
    var p = r.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(step.as_certificate().frame)]))
    r.root = r.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(p)]))
    return r^


def _truth_at(d: Session, step: RecipeStep, previous: List[Step],
              mut budget: Budget) raises LibError -> Recipe:
    var r = Recipe(d)
    r.root = r.add(RecipeStep.rule(RuleTag.TRUTH, [step.as_derived().operands[0].copy()]))
    return r^


def _nested(d: Session, step: RecipeStep, previous: List[Step],
            mut budget: Budget) raises LibError -> Recipe:
    var r = Recipe(d)
    r.root = r.add(RecipeStep.derived("same", step.as_derived().operands.copy()))
    return r^


# ---------------------------------------------------------------------------------------------------------------------
# Rules.


def _case(d: Session, tag: RuleTag, var operands: List[Operand], premises: List[Step], expected: Step,
          mut seen: List[UInt8]) raises:
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var budget = Budget(1000000)
    var r = Recipe(d)
    for p in premises:
        _ = r.add(RecipeStep.stored(p))
    r.root = r.add(RecipeStep.rule(tag, operands^))
    var actual = dag_run(d, r, facts, expanders, engines, budget)
    _agree(d, actual.step, expected, String(tag))
    var replay = dag_run(d, r, facts, expanders, engines, budget)
    _agree(d, replay.step, expected, String(tag, " replay"))
    seen.append(tag.code)


def test_rules() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    # Every declaration and bound variable first: a frame sees only the declarations made before it.
    var t = d.declare_type("T")
    var prop = d.prop_type()
    var a = d.symbol("a", t)
    var f = d.symbol("f", dag_arrow(t, t))
    var pred = d.symbol("P", dag_arrow(t, prop))
    var p = d.symbol("p", prop)
    var q = d.symbol("q", prop)
    var y = d.bound_var("y", t)
    var all = d.axiom("all", forall(y, pred(y)))
    var z = d.bound_var("z", prop)
    var identity = dag_lambda(z, z)
    var top = d.define("top", d.true_()).symbol()
    var base = d.base()
    var ph = d.assume(base, p)
    var hp = d.hypothesis(ph)
    var qh = d.assume(ph, q)
    var hq = d.hypothesis(qh)
    var jt = d.truth(base)
    var seen = List[UInt8]()
    _case(d, RuleTag.HYPOTHESIS, [Operand.context(qh), Operand.hyp(ph)], [], d.hypothesis(ph, qh), seen)
    _case(d, RuleTag.TRUTH, [Operand.context(base)], [], jt, seen)
    _case(d, RuleTag.USE, [Operand.context(base), Operand.decl(all), Operand.term(a)], [],
          d.use(base, all, [a]), seen)
    var implication = d.imp_intro(ph, hp)
    _case(d, RuleTag.IMP_INTRO, [Operand.hyp(ph), Operand.step(RecipeStepRef(0))], [hp], implication, seen)
    _case(d, RuleTag.IMP_ELIM, [Operand.step(RecipeStepRef(0)), Operand.step(RecipeStepRef(1))], [implication, hp],
          d.imp_elim(implication, hp), seen)
    var both = d.and_intro(hp, hq)
    _case(d, RuleTag.AND_INTRO, [Operand.step(RecipeStepRef(0)), Operand.step(RecipeStepRef(1))], [hp, hq], both,
          seen)
    _case(d, RuleTag.AND_LEFT, [Operand.step(RecipeStepRef(0))], [both], d.and_left(both), seen)
    _case(d, RuleTag.AND_RIGHT, [Operand.step(RecipeStepRef(0))], [both], d.and_right(both), seen)
    _case(d, RuleTag.OR_LEFT, [Operand.step(RecipeStepRef(0)), Operand.term(q)], [hp], d.or_left(hp, q), seen)
    _case(d, RuleTag.OR_RIGHT, [Operand.term(p), Operand.step(RecipeStepRef(0))], [hq], d.or_right(p, hq), seen)
    var dh = d.assume(base, p | q)
    var jd = d.hypothesis(dh)
    var lh = d.assume(dh, p)
    var rh = d.assume(dh, q)
    var left = d.imp_intro(lh, d.truth(lh))
    var right = d.imp_intro(rh, d.truth(rh))
    _case(d, RuleTag.OR_ELIM, [Operand.step(RecipeStepRef(0)), Operand.step(RecipeStepRef(1)),
          Operand.step(RecipeStepRef(2))], [jd, left, right], d.or_elim(jd, left, right), seen)
    var fh = d.assume(base, d.false_())
    var jf = d.hypothesis(fh)
    _case(d, RuleTag.FALSE_ELIM, [Operand.step(RecipeStepRef(0)), Operand.term(q)], [jf], d.false_elim(jf, q),
          seen)
    var fixed = d.fix(base, "xp", prop)
    var inner_truth = d.truth(fixed[0])
    var every = d.forall_intro(fixed[0], inner_truth)
    _case(d, RuleTag.FORALL_INTRO, [Operand.local(fixed[0]), Operand.step(RecipeStepRef(0))], [inner_truth],
          every, seen)
    _case(d, RuleTag.FORALL_ELIM, [Operand.step(RecipeStepRef(0)), Operand.term(p)], [every],
          d.forall_elim(every, p), seen)
    var ep = d.eq_refl(base, p)
    _case(d, RuleTag.EQ_REFL, [Operand.context(base), Operand.term(p)], [], ep, seen)
    _case(d, RuleTag.EQ_SYM, [Operand.step(RecipeStepRef(0))], [ep], d.eq_sym(ep), seen)
    _case(d, RuleTag.EQ_TRANS, [Operand.step(RecipeStepRef(0)), Operand.step(RecipeStepRef(1))], [ep, ep],
          d.eq_trans(ep, ep), seen)
    var ef = d.eq_refl(base, f)
    var ea = d.eq_refl(base, a)
    _case(d, RuleTag.EQ_APPLY, [Operand.step(RecipeStepRef(0)), Operand.step(RecipeStepRef(1))], [ef, ea],
          d.congruence(ef, [ea]), seen)
    _case(d, RuleTag.EQ_APPLY, [Operand.step(RecipeStepRef(0))], [ef], d.congruence(ef, []), seen)
    var fx = d.fix(base, "x", t)
    var ex = d.eq_refl(fx[0], fx[1])
    _case(d, RuleTag.EQ_ABSTRACT, [Operand.local(fx[0]), Operand.step(RecipeStepRef(0))], [ex],
          d.eq_abstract(fx[0], ex), seen)
    _case(d, RuleTag.EQ_SUBST, [Operand.term(identity), Operand.step(RecipeStepRef(0)),
          Operand.step(RecipeStepRef(1))], [ep, hp], d.eq_subst(identity, ep, hp), seen)
    _case(d, RuleTag.CONVERT, [Operand.step(RecipeStepRef(0)), Operand.term(top), Operand.decls([top])], [jt],
          d.convert(jt, top, [top]), seen)
    _case(d, RuleTag.CONVERT, [Operand.step(RecipeStepRef(0)), Operand.term(p)], [hp], d.convert(hp, p), seen)
    var xh = d.assume(fixed[0], fixed[1])
    var hx = d.hypothesis(xh)
    var moved = d.transport(hx, base, [(fixed[0], d.true_())], [(xh, jt)])
    _case(d, RuleTag.TRANSPORT, [Operand.step(RecipeStepRef(0)), Operand.context(base), Operand.local(fixed[0]),
          Operand.term(d.true_()), Operand.hyp(xh), Operand.step(RecipeStepRef(1))], [hx, jt], moved, seen)
    _case(d, RuleTag.EXPORT, [Operand.step(RecipeStepRef(0)), Operand.context(base)], [hp],
          d.discharge(hp, [ph]), seen)
    _case(d, RuleTag.EXPORT, [Operand.step(RecipeStepRef(0)), Operand.context(base)], [hq],
          d.discharge(hq, [qh, ph]), seen)
    _case(d, RuleTag.EXPORT, [Operand.step(RecipeStepRef(0)), Operand.context(base)], [inner_truth],
          d.discharge(inner_truth, [fixed[0]]), seen)
    _case(d, RuleTag.LIFT, [Operand.step(RecipeStepRef(0))], [jt], d.lift(jt), seen)
    # OF_CLASS: the session's membership evidence (a sorted type variable of the class), at a frame made after it.
    var cb = d.class_("Inhabited")
    _ = cb.type_var("ci")
    var cls = cb.finish(d.true_())
    var sv = d.type_var("sv", [cls])
    _case(d, RuleTag.OF_CLASS, [Operand.context(d.base()), Operand.type_(sv), Operand.class_(cls)], [],
          d.of_class(sv, cls), seen)
    # A run inside the caller's own transaction nests, and its result survives the caller's commit.
    var outer = d.transaction()
    var nested = Recipe(d)
    nested.root = nested.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(d.base())]))
    var nested_budget = Budget(1000000)
    var inside = dag_run(d, nested, FactTable(d), ExpanderRegistry(), EngineRegistry(), nested_budget)
    var kept = outer.commit(steps=[inside.step])
    assert_equal(kept.steps()[0].statement().node(), d.true_().node(), "a run nests in the caller's transaction")
    # The tags with no session counterpart.
    var unsupported: List[RuleTag] = [RuleTag.UNCONSTRAIN, RuleTag.CERTIFICATE, RuleTag.SEALED, RuleTag(255)]
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var budget = Budget(1000000)
    for tag in unsupported:
        var r = Recipe(d)
        r.root = r.add(RecipeStep.rule(tag, []))
        var got = -1
        try:
            _ = dag_run(d, r, facts, expanders, engines, budget)
        except e:
            got = _kind(e.error)
        assert_equal(got, Int(LibErrorKind.UNSUPPORTED.code), String(tag, " is UNSUPPORTED"))
        seen.append(tag.code)
    for code in range(256):
        if len(rule_layout(RuleTag(UInt8(code))).as_bytes()) > 0:
            var found = False
            for tested in seen:
                found = found or tested == UInt8(code)
            assert_true(found, String("rule_layout coverage for tag ", code))
    _ = bank.committed()


def test_theorem() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var a = d.symbol("a", t)
    var alpha = d.type_var("alpha")
    var g = d.bound_var("g", alpha)
    var refl = d.axiom("refl", forall(g, g == g))
    var base = d.base()
    var r = Recipe(d)
    r.root = r.add(RecipeStep.theorem(refl, [t], [a], base))
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var budget = Budget(100000)
    var direct = dag_run(d, r, facts, expanders, engines, budget)
    _agree(d, direct.step, d.use(base, refl, [a], [t]), "THEOREM")
    assert_equal(direct.step.statement().format(), "a = a", "THEOREM instantiates type and term arguments")
    _ = bank.committed()


def test_run() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var base = d.base()
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var budget = Budget(100000)
    var r = Recipe(d)
    var a = r.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    var b = r.add(RecipeStep.rule(RuleTag.AND_INTRO, [Operand.step(a), Operand.step(a)]))
    r.root = r.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(b)]))
    var result = dag_run(d, r, facts, expanders, engines, budget)
    assert_equal(result.steps_run, 3, "count source steps")
    assert_equal(result.step.format(), "⊢ True", "the root's step")
    # A step after the root still runs; a failed run leaves no rows and the earlier result valid.
    _ = r.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(a)]))
    var before = _rows(d)
    var index = -1
    var got = -1
    try:
        _ = dag_run(d, r, facts, expanders, engines, budget)
    except e:
        index = e.step.index
        got = _kind(e.error)
    assert_equal(index, 3, "the first failing source step is reported")
    assert_equal(got, Int(LibErrorKind.SHAPE.code), "the session's refusal is kept")
    assert_equal(_rows(d), before, "a failed run leaves no rows")
    assert_equal(result.step.format(), "⊢ True", "an earlier result stays valid")
    _ = bank.committed()


def test_failures() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var ext = d.axiom("ext", d.true_())
    var base = d.base()
    var truth = d.true_()
    var assumed = d.assume(base, truth)
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var budget = Budget(1000000)
    var cases: List[RecipeStep] = [
        RecipeStep.rule(RuleTag.TRUTH, []),
        RecipeStep.rule(RuleTag.TRUTH, [Operand.term(truth)]),
        RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base), Operand.context(base)]),
        RecipeStep.rule(RuleTag.TRUTH, [Operand.hyp(assumed)]),
        RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(RecipeStepRef(-1))]),
        RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(RecipeStepRef(1))]),
        RecipeStep.rule(RuleTag.TRANSPORT, [Operand.step(RecipeStepRef(0)), Operand.context(base),
                                               Operand.hyp(assumed)]),
        RecipeStep.rule(RuleTag.USE, [Operand.context(base), Operand.decls([truth])]),
        RecipeStep.rule(RuleTag.CONVERT, [Operand.step(RecipeStepRef(0)), Operand.term(truth),
                                             Operand.decl(ext)]),
        RecipeStep.cite(FactId(1000)),
    ]
    for bad in cases:
        var r = Recipe(d)
        _ = r.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
        r.root = r.add(bad.copy())
        var index = -1
        var got = -1
        try:
            _ = dag_run(d, r, facts, expanders, engines, budget)
        except e:
            index = e.step.index
            got = _kind(e.error)
        assert_true(index == 1 and got == Int(LibErrorKind.FORMAT.code), "a malformed step is FORMAT at its index")
    var missing: List[RecipeStep] = [
        RecipeStep.derived("unknown", []), RecipeStep.certificate("unknown", [], truth, base),
        RecipeStep.search("unknown", truth, base),
    ]
    for bad in missing:
        var r = Recipe(d)
        r.root = r.add(bad.copy())
        var got = -1
        try:
            _ = dag_run(d, r, facts, expanders, engines, budget)
        except e:
            got = _kind(e.error)
        assert_equal(got, Int(LibErrorKind.UNSUPPORTED.code), "an absent callback is UNSUPPORTED")
    var empty = Recipe(d)
    var index = 0
    var got = -1
    try:
        _ = dag_run(d, empty, facts, expanders, engines, budget)
    except e:
        index = e.step.index
        got = _kind(e.error)
    assert_true(index == -1 and got == Int(LibErrorKind.FORMAT.code), "an invalid root names the invalid root")
    # A later structural error does not mask an earlier refusal.
    var ordered = Recipe(d)
    var first = ordered.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    _ = ordered.add(RecipeStep.rule(RuleTag.AND_LEFT, [Operand.step(first)]))
    ordered.root = ordered.add(RecipeStep.rule(RuleTag.TRUTH, []))
    index = -1
    got = -1
    try:
        _ = dag_run(d, ordered, facts, expanders, engines, budget)
    except e:
        index = e.step.index
        got = _kind(e.error)
    assert_true(index == 1 and got == Int(LibErrorKind.SHAPE.code), "a later FORMAT cannot mask an earlier refusal")
    # Foreign handles, a foreign recipe, a stale stored step.
    var other = Session._over(bank, view, 0, view.top())
    var alien = other.truth(other.base())
    var foreign = Recipe(d)
    foreign.root = foreign.add(RecipeStep.stored(alien))
    got = -1
    try:
        _ = dag_run(d, foreign, facts, expanders, engines, budget)
    except e:
        got = _kind(e.error)
    assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "a foreign stored step is WRONG_KERNEL")
    var alien_recipe = Recipe(other)
    alien_recipe.root = alien_recipe.add(RecipeStep.stored(alien))
    got = -1
    try:
        _ = dag_run(d, alien_recipe, facts, expanders, engines, budget)
    except e:
        got = _kind(e.error)
    assert_equal(got, Int(LibErrorKind.WRONG_KERNEL.code), "the recipe's owner is checked")
    var mark = d.snapshot()
    var stale = d.truth(base)
    d.rollback(mark)
    var dead = Recipe(d)
    dead.root = dead.add(RecipeStep.stored(stale))
    got = -1
    try:
        _ = dag_run(d, dead, facts, expanders, engines, budget)
    except e:
        got = _kind(e.error)
    assert_equal(got, Int(LibErrorKind.KERNEL.code), "a stale stored step is KERNEL")
    var cycle = Recipe(d)
    cycle.root = cycle.add(RecipeStep.cite(FactId(0)))
    _ = facts.add(base, truth, cycle.copy())
    index = -1
    got = -1
    try:
        _ = dag_run(d, cycle, facts, expanders, engines, budget)
    except e:
        index = e.step.index
        got = _kind(e.error)
    assert_true(index == 0 and got == Int(LibErrorKind.FORMAT.code), "a citation cycle fails before recursion")
    _ = bank.committed()


def test_expansions() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var base = d.base()
    var truth = d.true_()
    var falsehood = d.false_()
    var assumed = d.assume(base, truth)
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var budget = Budget(1000000)
    expanders.register_derived("copy", _copy, True, budget)
    expanders.register_derived("random", _copy, False, budget)
    expanders.register_derived("recursive", _recursive, True, budget)
    expanders.register_certificate("truth", _certificate, True, budget)
    expanders.register_certificate("failing", _failing, True, budget)
    engines.register("truth", _search, budget)
    var r = Recipe(d)
    r.root = r.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    var fact = facts.add(base, truth, r.copy())
    var outer = Recipe(d)
    var first = outer.add(RecipeStep.cite(fact))
    _ = outer.add(RecipeStep.cite(fact))
    outer.root = outer.add(RecipeStep.derived("copy", [Operand.step(first)]))
    var result = dag_run(d, outer, facts, expanders, engines, budget)
    assert_equal(result.steps_run, 7, "a citation is evaluated once; wrappers and expansion steps are counted")
    assert_equal(result.step.format(), "⊢ True", "a nested citation and a derived expansion")
    var cert = Recipe(d)
    cert.root = cert.add(RecipeStep.certificate("truth", [1, 2, 3], truth, base))
    assert_equal(dag_run(d, cert, facts, expanders, engines, budget).step.format(), "⊢ True",
                 "a certificate is checked against its result")
    var searched = Recipe(d)
    searched.root = searched.add(RecipeStep.search("truth", truth, base))
    assert_equal(dag_run(d, searched, facts, expanders, engines, budget).step.format(), "⊢ True",
                 "SEARCH executes its engine's recipe")
    for kind in range(4):
        var wrong = Recipe(d)
        if kind == 0:
            wrong.root = wrong.add(RecipeStep.certificate("truth", [], falsehood, base))
        elif kind == 1:
            wrong.root = wrong.add(RecipeStep.search("truth", falsehood, base))
        elif kind == 2:
            var lying = facts.add(base, falsehood, r.copy())
            wrong.root = wrong.add(RecipeStep.cite(lying))
        else:
            # The right proposition at another frame is not the advertised fact.
            var misplaced = facts.add(assumed, truth, r.copy())
            wrong.root = wrong.add(RecipeStep.cite(misplaced))
        var index = -1
        var got = -1
        try:
            _ = dag_run(d, wrong, facts, expanders, engines, budget)
        except e:
            index = e.step.index
            got = _kind(e.error)
        assert_true(index == 0 and got == Int(LibErrorKind.SHAPE.code), "a false advertised claim is SHAPE")
    var nested = Recipe(d)
    _ = nested.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    nested.root = nested.add(RecipeStep.certificate("failing", [], truth, base))
    var index = -1
    var got = -1
    try:
        _ = dag_run(d, nested, facts, expanders, engines, budget)
    except e:
        index = e.step.index
        got = _kind(e.error)
    assert_true(index == 1 and got == Int(LibErrorKind.SHAPE.code), "a nested failure names the outer step")
    var endless = Recipe(d)
    endless.root = endless.add(RecipeStep.derived("recursive", []))
    var finite = Budget(400)
    index = -1
    got = -1
    try:
        _ = dag_run(d, endless, facts, expanders, engines, finite)
    except e:
        index = e.step.index
        got = _kind(e.error)
    assert_true(index == 0 and got == Int(LibErrorKind.LIMIT.code), "recursive expansion ends by the shared budget")
    var random = Recipe(d)
    var stored = random.add(RecipeStep.stored(d.truth(base)))
    random.root = random.add(RecipeStep.derived("random", [Operand.step(stored)]))
    assert_true(not random.is_closed(facts, expanders, budget), "a nondeterministic expander is open")
    _ = dag_run(d, random, facts, expanders, engines, budget)
    _ = bank.committed()


def test_budget() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var base = d.base()
    var truth = d.true_()
    var facts = FactTable(d)
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var simple = Recipe(d)
    var p = simple.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    simple.root = simple.add(RecipeStep.rule(RuleTag.AND_INTRO, [Operand.step(p), Operand.step(p)]))
    var measured = Budget(10000)
    _ = dag_run(d, simple, facts, expanders, engines, measured)
    var cost = 10000 - measured.remaining
    for allowance in range(Int(cost)):
        var small = Budget(UInt64(allowance))
        var index = -1
        var got = -1
        var kernel = True
        try:
            _ = dag_run(d, simple, facts, expanders, engines, small)
        except e:
            index = e.step.index
            got = _kind(e.error)
            kernel = Bool(e.error.kernel_kind)
        assert_true(got == Int(LibErrorKind.LIMIT.code) and not kernel, "an insufficient allowance is LIMIT")
        assert_true(index >= 0 and index < len(simple.steps), "a budget failure names an actual step")
        assert_true(small.remaining <= UInt64(allowance), "consumed work is not refunded")
    var exact = Budget(cost)
    _ = dag_run(d, simple, facts, expanders, engines, exact)
    assert_equal(Int(exact.remaining), 0, "the exact allowance succeeds")
    var budget = Budget(10000000)
    var chain = Recipe(d)
    chain.root = chain.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    for _ in range(256):
        var id = facts.add(base, truth, chain^)
        chain = Recipe(d)
        chain.root = chain.add(RecipeStep.cite(id))
    assert_true(chain.is_closed(facts, expanders, budget), "a deep citation DAG is closed, iteratively")
    assert_equal(dag_run(d, chain, facts, expanders, engines, budget).steps_run, 257,
                 "a deep citation chain runs without recursion")
    _ = bank.committed()


def test_persistent() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var base = d.base()
    var truth = d.true_()
    var facts = FactTable(d)
    var engines = EngineRegistry()
    var budget = Budget(1000000)
    var expanders = ExpanderRegistry()
    expanders.register_derived("legacy", _truth_at, True, budget)
    var old = Recipe(d)
    old.root = old.add(RecipeStep.derived("legacy", [Operand.context(base)]))
    assert_equal(dag_run(d, old, facts, expanders, engines, budget).step.format(), "⊢ True",
                 "an unversioned expander runs outside persistence")
    var before = _rows(d)
    var index = -1
    var got = -1
    try:
        _ = dag_run_persistent(d, old, facts, expanders, budget)
    except e:
        index = e.step.index
        got = _kind(e.error)
    assert_true(index == 0 and got == Int(LibErrorKind.UNSUPPORTED.code), "persistence refuses an unversioned expander")
    assert_equal(_rows(d), before, "a refused persistent run leaves no rows")
    expanders.register_derived_versioned("same", "derived-v2", _truth_at, True, budget)
    expanders.register_derived_versioned("nested", "outer-v1", _nested, True, budget)
    expanders.register_derived_versioned("random", "r-v1", _truth_at, False, budget)
    var indirect = Recipe(d)
    indirect.root = indirect.add(RecipeStep.derived("nested", [Operand.context(base)]))
    _ = indirect.add(RecipeStep.derived("same", [Operand.context(base)]))
    var traced = dag_run_persistent(d, indirect, facts, expanders, budget)
    assert_equal(traced[0].step.format(), "⊢ True", "a persistent run's result")
    assert_true(len(traced[1]) == 2 and traced[1][0].name == "nested" and traced[1][0].version == "outer-v1"
                and traced[1][1].name == "same" and traced[1][1].version == "derived-v2",
                "nested versions are reported once each, in first execution order")
    # A versioned expander reached through a cited fact is reported too.
    var cited = Recipe(d)
    cited.root = cited.add(RecipeStep.derived("same", [Operand.context(base)]))
    var fact = facts.add(base, truth, cited^)
    var citing = Recipe(d)
    citing.root = citing.add(RecipeStep.cite(fact))
    var through = dag_run_persistent(d, citing, facts, expanders, budget)
    assert_true(len(through[1]) == 1 and through[1][0].version == "derived-v2", "a cited fact's expander is reported")
    var legacy_nested = ExpanderRegistry()
    legacy_nested.register_derived_versioned("nested", "outer-v1", _nested, True, budget)
    legacy_nested.register_derived("same", _truth_at, True, budget)
    index = -1
    got = -1
    try:
        _ = dag_run_persistent(d, indirect, facts, legacy_nested, budget)
    except e:
        index = e.step.index
        got = _kind(e.error)
    assert_true(index == 0 and got == Int(LibErrorKind.UNSUPPORTED.code), "a nested unversioned expander is refused")
    var random = Recipe(d)
    random.root = random.add(RecipeStep.derived("random", [Operand.context(base)]))
    got = -1
    try:
        _ = dag_run_persistent(d, random, facts, expanders, budget)
    except e:
        got = _kind(e.error)
    assert_equal(got, Int(LibErrorKind.UNSUPPORTED.code), "persistence refuses a nondeterministic expander")
    var open = Recipe(d)
    open.root = open.add(RecipeStep.search("missing", truth, base))
    got = -1
    try:
        _ = dag_run_persistent(d, open, facts, expanders, budget)
    except e:
        got = _kind(e.error)
    assert_equal(got, Int(LibErrorKind.UNSUPPORTED.code), "persistence refuses SEARCH")
    var builtin = ExpanderRegistry()
    dag_register_derived_rules(builtin, budget)
    for name in ["move_to", "guarded_export", "connective_laws.or_unit"]:
        var info = builtin.inspect(name, False, budget)
        assert_true(info.version == "1" and info.deterministic, "built-in derived rules expose their version")
    got = -1
    try:
        dag_register_derived_rules(builtin, budget)
    except e:
        got = _kind(e)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "registering the built-ins twice is FORMAT")
    _ = bank.committed()


def test_derived() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var prop = d.prop_type()
    var a = d.symbol("a", t)
    var pred = d.symbol("P", dag_arrow(t, prop))
    var p = d.symbol("p", prop)
    var q = d.symbol("q", prop)
    var pa = d.axiom("pa", pred(a))
    var x = d.bound_var("x", t)
    var lam = dag_lambda(x, pred(x))
    var base = d.base()
    var facts = FactTable(d)
    var engines = EngineRegistry()
    var budget = Budget(10000000)
    var expanders = ExpanderRegistry()
    dag_register_derived_rules(expanders, budget)
    var ph = d.assume(base, p)
    var qh = d.assume(ph, q)
    # move_to: True moved under two assumptions.
    var r = Recipe(d)
    var top = r.add(RecipeStep.rule(RuleTag.TRUTH, [Operand.context(base)]))
    r.root = r.add(RecipeStep.derived("move_to", [Operand.step(top), Operand.context(qh)]))
    var moved = dag_run_persistent(d, r, facts, expanders, budget)
    assert_equal(moved[0].step.format(), "[local] ⊢ True", "move_to")
    assert_true(len(moved[1]) == 1 and moved[1][0].name == "move_to", "a built-in's version is reported")
    # guarded_export: `q` under p and q, guarded by both, out to the base.
    var g = Recipe(d)
    var hq = g.add(RecipeStep.rule(RuleTag.HYPOTHESIS, [Operand.context(qh), Operand.hyp(qh)]))
    g.root = g.add(RecipeStep.derived("guarded_export", [Operand.step(hq), Operand.context(base)]))
    var guarded = dag_run(d, g, facts, expanders, engines, budget).step.statement().format()
    assert_equal(guarded, "p ∧ q → q", "guarded_export over the chain to the base")
    # iff_intro, then iff_left: (p → p) both ways.
    var i = Recipe(d)
    var hp = i.add(RecipeStep.rule(RuleTag.HYPOTHESIS, [Operand.context(ph), Operand.hyp(ph)]))
    var imp = i.add(RecipeStep.rule(RuleTag.IMP_INTRO, [Operand.hyp(ph), Operand.step(hp)]))
    var both = i.add(RecipeStep.derived("iff_intro", [Operand.step(imp), Operand.step(imp)]))
    i.root = i.add(RecipeStep.derived("iff_left", [Operand.step(both)]))
    assert_equal(dag_run(d, i, facts, expanders, engines, budget).step.statement().format(), "p → p",
                 "iff_intro then iff_left")
    # exists_intro at a λ predicate.
    var e = Recipe(d)
    var evidence = e.add(RecipeStep.theorem(pa, [], [], base))
    e.root = e.add(RecipeStep.derived("exists_intro", [Operand.term(lam), Operand.term(a),
                                                          Operand.step(evidence)]))
    var witnessed = dag_run(d, e, facts, expanders, engines, budget).step.statement().format()
    assert_equal(witnessed, "∃x:T. P(x)", "exists_intro")
    # A connective law at a frame.
    var law = Recipe(d)
    law.root = law.add(RecipeStep.derived("connective_laws.and_comm", [Operand.context(base)]))
    var comm = dag_run(d, law, facts, expanders, engines, budget).step.statement().format()
    assert_true(comm.startswith("∀") and comm.endswith("a ∧ b ↔ b ∧ a"),
                String("connective_laws.and_comm: ", comm))
    var short = Recipe(d)
    short.root = short.add(RecipeStep.derived("move_to", [Operand.context(base)]))
    var got = -1
    try:
        _ = dag_run(d, short, facts, expanders, engines, budget)
    except err:
        got = _kind(err.error)
    assert_equal(got, Int(LibErrorKind.FORMAT.code), "a built-in's operands are checked")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_rules()
    test_theorem()
    test_run()
    test_failures()
    test_expansions()
    test_budget()
    test_persistent()
    test_derived()
    print("test_dag_run: ok")


def main() raises:
    run()
