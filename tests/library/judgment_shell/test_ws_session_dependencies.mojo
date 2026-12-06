"""Dependency walks in a session over a bank snapshot: the axioms a fact or a step assumes (G6).

`axioms()` lists distinct axiom names in declaration order, transitively:
an axiom assumes itself; a step citing two axioms lists both in
declaration order, whatever order it cites them in; a theorem proved from
them lists them, and a step citing the theorem too; a step under an
assumption lists no hypothesis; an instance's evidence and a
specification's law list their witnesses' axioms. A stale fact is
refused. `hypotheses()` gives the assumptions a natural-deduction step
rests on, in frame order, none once discharged, a sequent step's own,
and an assumption made in a committed transaction. `dependencies()`
classifies each declaration: a theorem, an ordinary axiom
(unclassified), a definition, an instance, and the core's ¬ a
definition (only propext is CORE). An external claim
registered on an assume frame is carried by the steps resting on it, at
its position, and by none once discharged; another proposition, a fix
frame and a conflicting registration are refused; a commit keeps it.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell.dependency_class import DependencyClass
from judgment_shell._ws_details import Dependency
from judgment_shell._ws_handles import forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _names(xs: List[String]) -> String:
    var out = String()
    for i in range(len(xs)):
        if i:
            out += ","
        out += xs[i]
    return out


def test_axioms() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var q_ax = d.axiom("q_ax", q)
    var p_ax = d.axiom("p_ax", p)
    assert_equal(_names(p_ax.axioms()), "p_ax", "an axiom assumes itself")
    # Cited in the other order, still in declaration order.
    var both = d.and_intro(d.cite(p_ax), d.cite(q_ax))
    assert_equal(_names(both.axioms()), "q_ax,p_ax", "a step lists its axioms in declaration order")
    var thm = d.prove_step("pq", both)
    assert_equal(_names(thm.axioms()), "q_ax,p_ax", "a theorem lists its proof's axioms")
    assert_equal(_names(d.cite(thm).axioms()), "q_ax,p_ax", "and a step citing the theorem")
    # A hypothesis is not an axiom.
    var a = d.assume(d.base(), p, "h")
    var imp = d.imp_intro(a, d.hypothesis(a))
    assert_equal(len(d.hypothesis(a).axioms()), 0, "a hypothesis assumes no axiom")
    assert_equal(len(imp.axioms()), 0, "nor does p → p")
    # An instance's evidence lists its witness's axiom; a specification's law, its witness's.
    var t = d.declare_type("t")
    var cb = d.class_("C")
    _ = cb.type_var("a")
    var c = cb.finish(d.true_())
    d.instance(t, c, d.axiom("t_in_C", c.membership(t)))
    assert_equal(_names(d.of_class(t, c).axioms()), "t_in_C", "an instance's evidence")
    var x = d.bound_var("x", t)
    var z = d.symbol("z", t)
    var spec = d.specification(["e"], d.axiom("some_z", forall(x, implies(x == z, x == z))))
    assert_equal(_names(spec.law().axioms()), "some_z", "a specification's law")
    # A stale fact is refused.
    var tx = d.transaction()
    var gone = d.axiom("gone", p)
    tx.discard()
    var stale = False
    try:
        _ = gone.axioms()
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "a stale fact")
    _ = bank.committed()


def test_hypotheses() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var ap = d.assume(d.base(), p, "hp")
    var aq = d.assume(ap, q, "hq")
    # A natural-deduction step rests on the assumptions it uses, in frame order.
    var both = d.and_intro(d.hypothesis(ap, aq), d.hypothesis(aq))
    var hs = both.hypotheses()
    assert_equal(len(hs), 2, "two assumptions")
    assert_equal(hs[0].format(), "p")
    assert_equal(hs[1].format(), "q")
    var only_q = d.hypothesis(aq)
    assert_equal(len(only_q.hypotheses()), 1, "a step uses only what it rests on")
    assert_equal(only_q.hypotheses()[0].format(), "q")
    # Discharged: p → q → p ∧ q rests on none.
    assert_equal(len(d.imp_intro(ap, d.imp_intro(aq, both)).hypotheses()), 0, "discharged")
    # A sequent step's hypotheses are its own.
    var seq = d.sequent_assume(p)
    assert_equal(len(seq.hypotheses()), 1, "a sequent step's hypothesis")
    assert_equal(seq.hypotheses()[0].format(), "p")
    # Through a transaction's commit, the frame's assumption is still found.
    var tx = d.transaction()
    var ar = d.assume(d.base(), q, "hr")
    var kept = tx.commit(steps=[d.hypothesis(ar)])
    assert_equal(kept.steps()[0].hypotheses()[0].format(), "q", "after a commit")
    _ = bank.committed()


def _classes(deps: List[Dependency]) -> String:
    var out = String()
    for i in range(len(deps)):
        if i:
            out += ","
        out += String(deps[i].cls.code())
    return out


def test_classes() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var p_ax = d.axiom("p_ax", p)
    var thm = d.prove_step("p_thm", d.cite(p_ax))
    # A step citing the theorem rests on it (THEOREM) and, through its proof, on the axiom (an unregistered ordinary
    # axiom: UNCLASSIFIED), in declaration order.
    var deps = d.cite(thm).dependencies()
    assert_equal(len(deps), 2, "the theorem and its axiom")
    assert_equal(deps[0].declaration, p_ax.declaration())
    assert_true(deps[0].cls == DependencyClass.UNCLASSIFIED, "an ordinary axiom")
    assert_equal(deps[1].declaration, thm.declaration())
    assert_true(deps[1].cls == DependencyClass.THEOREM, "a theorem")
    assert_equal(_classes(thm.dependencies()), _classes(deps), "the fact's own, itself among them")
    # A definition's equation rests on the definition (DEFINITION); an instance's evidence on the instance (INSTANCE)
    # and its witness.
    var df = d.define("pp", p & p)
    var dd = d.cite(df.equation()).dependencies()
    assert_true(dd[len(dd) - 1].cls == DependencyClass.DEFINITION, "a definition")
    var t = d.declare_type("t")
    var cb = d.class_("C")
    _ = cb.type_var("a")
    var c = cb.finish(d.true_())
    d.instance(t, c, d.axiom("t_in_C", c.membership(t)))
    var found_instance = False
    for x in d.of_class(t, c).dependencies():
        if x.cls == DependencyClass.INSTANCE:
            found_instance = True
    assert_true(found_instance, "an instance's evidence rests on the instance")
    # Through ¬: unfolding the core's ¬ makes the step rest on its definition, a DEFINITION (only propext is CORE),
    # beside the axiom.
    var np = d.axiom("np", ~p)
    var unfolded = d.convert(d.cite(np), implies(p, d.false_()), [d.import_symbol("Data.Bool.~")])
    var through = unfolded.dependencies()
    var not_def = False
    for x in through:
        assert_true(x.cls != DependencyClass.CORE, "no core declaration but propext is CORE")
        if x.cls == DependencyClass.DEFINITION:
            not_def = True
    assert_true(not_def, "¬'s definition is a DEFINITION")
    _ = bank.committed()


def test_claims() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.symbol("p", d.prop_type())
    var q = d.symbol("q", d.prop_type())
    var ap = d.assume(d.base(), p, "hp")
    var aq = d.assume(ap, q, "hq")
    d.register_claim(aq, q, "is q?", "oracle", "1.0")
    d.register_claim(aq, q, "is q?", "oracle", "1.0")
    # A step resting on the claimed hypothesis carries it, at its position among the step's hypotheses.
    var both = d.and_intro(d.hypothesis(ap, aq), d.hypothesis(aq))
    var cs = both.claims()
    assert_equal(len(cs), 1, "one claim")
    assert_equal(cs[0].position, 1, "the second hypothesis")
    assert_equal(cs[0].proposition.format(), "q")
    assert_equal(cs[0].decider, "oracle")
    assert_equal(len(d.hypothesis(ap, aq).claims()), 0, "a step not resting on it")
    assert_equal(len(d.imp_intro(aq, both).claims()), 0, "discharged")
    # Refusals: another proposition, another frame, a conflicting registration.
    var kinds = List[Int]()
    try:
        d.register_claim(aq, p, "is p?", "oracle", "1.0")
    except e:
        kinds.append(Int(e.kind.code))
    var fx = d.fix(d.base(), "x", d.prop_type())
    try:
        d.register_claim(fx[0], q, "is q?", "oracle", "1.0")
    except e:
        kinds.append(Int(e.kind.code))
    try:
        d.register_claim(aq, q, "is q?", "oracle", "2.0")
    except e:
        kinds.append(Int(e.kind.code))
    assert_equal(len(kinds), 3, "three refusals")
    assert_equal(kinds[0], Int(LibErrorKind.SHAPE.code), "another proposition")
    assert_equal(kinds[1], Int(LibErrorKind.SHAPE.code), "a fix frame")
    assert_equal(kinds[2], Int(LibErrorKind.FORMAT.code), "a conflicting registration")
    # Through a transaction's commit, the claim stays on its frame.
    var tx = d.transaction()
    var ar = d.assume(d.base(), p, "hr")
    d.register_claim(ar, p, "is p?", "oracle", "1.0")
    var kept = tx.commit(steps=[d.hypothesis(ar)])
    assert_equal(len(kept.steps()[0].claims()), 1, "after a commit")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_axioms()
    test_hypotheses()
    test_classes()
    test_claims()
    print("test_ws_session_dependencies: ok")


def main() raises:
    run()
