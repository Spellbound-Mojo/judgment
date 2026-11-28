"""A class predicate's definition in the DAG session (Definition Y-8): `Class.definition`, `predicate`, `token`.

A class with no axiom states `⊢ class.H = λt. True`; a type's membership `class.H(TYPE[t])` is proved from it, as
the old flow proved a class premise, under the base frame: `congruence` of the definition at t with
`eq_refl(TYPE[t])`, β by `convert`, `eq_sym`, `eq_subst` along `λb. b` onto `truth`, and β. `convert` does not
unfold the predicate (`predicate()` in its list): it is not a transparent definition. A class with an axiom proves
its membership the same way from evidence of the axiom at the type; a refused `definition_at` leaves the session
unchanged (G9).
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
from judgment_shell._ws_handles import forall, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def main() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var hb = d.class_("H")
    _ = hb.type_var("a")
    var h = hb.finish(d.true_())
    var definition = h.definition()
    var text = definition.statement().format()
    assert_true(text.startswith("class.H = ") and "λ" in text and "True" in text, String("the definition: ", text))
    var membership = h.membership(t)
    # The definition's route, under the base frame as the old flow ran it: congruence of the definition at t with
    # eq_refl(TYPE[t]), β, eq_sym, eq_subst along λb. b onto truth, then β again.
    var base = d.base()
    var at_t = h.definition_at(t)
    var applied = d.congruence(at_t, [d.eq_refl(base, h.token(t))])
    var reduced = d.convert(applied, membership == d.true_())
    var b = d.bound_var("b", d.prop_type())
    var substituted = d.eq_subst(dag_lambda(b, b), d.eq_sym(reduced), d.truth(base))
    var proved = d.convert(substituted, membership)
    assert_equal(proved.statement().format(), membership.format(), "the membership, from the definition")
    # The predicate is not a transparent definition: convert does not unfold it (the definition's route is the one).
    var refused = False
    try:
        _ = d.convert(d.truth(base), membership, [h.predicate()])
    except e:
        refused = "SIDE_CONDITION" in String(e)
    assert_true(refused, "convert does not unfold a class predicate")
    # A class with an axiom, `∀x:a. x = x`: the definition at t applied to TYPE[t] reduces to the axiom at t, and the
    # membership is proved from evidence of it (∀-introduction over a reflexivity), not from truth.
    var eb = d.class_("E")
    var alpha = eb.type_var("a")
    var x = d.bound_var("x", alpha)
    var e = eb.finish(forall(x, x == x))
    var e_text = e.definition().statement().format()
    assert_true(e_text.startswith("class.E = ") and "∀" in e_text, String("the definition with an axiom: ", e_text))
    var e_membership = e.membership(t)
    var e_applied = d.congruence(e.definition_at(t), [d.eq_refl(base, e.token(t))])
    var y = d.bound_var("y", t)
    var e_reduced = d.convert(e_applied, e_membership == forall(y, y == y))
    var fixed = d.fix(base, "z", t)
    var evidence = d.forall_intro(fixed[0], d.eq_refl(fixed[0], fixed[1]))
    var e_substituted = d.eq_subst(dag_lambda(b, b), d.eq_sym(e_reduced), evidence)
    var e_proved = d.convert(e_substituted, e_membership)
    assert_equal(e_proved.statement().format(), e_membership.format(), "the membership, from the axiom's evidence")
    # A refused definition_at leaves the session's rows as they were (G9). The equation at a fresh type makes new rows
    # (its instance, its transport to the base frame, its authored statement). Its cost is measured in a transaction
    # that is then discarded (its rows gone, the session as before); the same call is then given one unit less, so it
    # makes its rows and is refused when it pays for them, at the end, and its rows are rolled back. Reading the
    # equation's type variables is charged first and stays spent.
    var v = d.declare_type("v")
    var top = d._state[].ws[][].view().top()
    var tx = d.transaction()
    var before = d.work_remaining()
    _ = h.definition_at(v)
    var cost = before - d.work_remaining()
    assert_true(d._state[].ws[][].view().top() > top, "the equation at a fresh type makes rows")
    tx.discard()
    assert_equal(d._state[].ws[][].view().top(), top, "the measuring transaction is gone")
    var keep = d.work_remaining()
    d.spend(keep - (cost - 1))
    var limited = False
    try:
        _ = h.definition_at(v)
    except err:
        limited = err.kind == LibErrorKind.LIMIT
    assert_true(limited, "definition_at past the allowance is LIMIT")
    assert_equal(d._state[].ws[][].view().top(), top, "the refused call's rows are rolled back")
    d.add_work(keep)
    assert_true(h.definition_at(v).statement().format().startswith("class.H"), "the same call, paid for")
    assert_true(d._state[].ws[][].view().top() > top, "and its rows are made again")
    _ = bank.committed()
    print("test_ws_session_class_definition: ok")
