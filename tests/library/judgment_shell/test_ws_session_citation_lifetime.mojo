"""Generic citation retains type order and fact lifetime through commit/reopen (I-5, Q-8; G6, G9)."""
from std.testing import assert_equal, assert_true
from termbank.dag import DeclId, T_DECL, T_NODE, T_PROOF
from judgment_shell import LibErrorKind
from judgment_shell._ws_replay import _type_row
from judgment_shell._ws_handles import Fact, forall, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.judgment_shell.ws_citation_fixture import _same_equation


def _counts(session: Session) raises -> Tuple[UInt32, UInt32, UInt32]:
    var view = session._state[].ws[][].view()
    var counts = view.counts_at(view.top())
    return (counts[T_NODE], counts[T_PROOF], counts[T_DECL])


def _refused(session: Session, fact: Fact) -> Int:
    try:
        _ = session.cite(fact)
        return -1
    except error:
        return Int(error.kind.code)


def test_type_order_and_lifetime() raises:
    var session = Session.open(_core(), work=50000000)
    var zero = session.type_var("?0")
    var one = session.type_var("?1")
    var t = session.declare_type("T")
    var u = session.declare_type("U")
    var pair = session.type_constructor("OrderPair", 2)
    var changed_order = False
    var checked_limit = False
    var first_key: UInt32 = 0
    for i in range(2):
        var first = zero if i == 0 else one
        var second = one if i == 0 else zero
        var name = String("projection", i)
        var outer = session.transaction()
        var inner = session.transaction()
        var x = session.bound_var(String("x", i), first)
        var y = session.bound_var(String("y", i), second)
        var body = dag_lambda(x, dag_lambda(y, x))
        var definition = session.define(name, body, transparent=False)
        var original = session.cite(definition.equation())
        var fact = session.prove_step(String(name, "_equation"), original)
        # One shared type head makes the opposite source orders alpha-equivalent, forcing a key permutation.
        var fixed = session.fix(session.base(), String("fixed", i), pair(first, second))
        var order_step = session.forall_intro(fixed[0], session.eq_refl(fixed[0], fixed[1]))
        var order_fact = session.prove_step(String(name, "_order"), order_step)
        var view = session._state[].ws[][].verified_view()
        assert_equal(view.decl(DeclId(order_fact.declaration())).params, 2)
        var stored_first = view.decl_param(DeclId(order_fact.declaration()), 0).index
        var stored_name = _type_row(session._state, stored_first).format()
        assert_true(stored_name == first.format() or stored_name == second.format())
        changed_order = changed_order or (stored_name == second.format() and stored_name != first.format())
        _same_equation(session, session.cite(fact), original)
        var inside = inner.commit(facts=[fact, order_fact], steps=[original, order_step])
        var kept = outer.commit(facts=inside.facts(), steps=inside.steps())
        _same_equation(session, session.cite(kept.facts()[0]), kept.steps()[0])
        assert_equal(session.cite(kept.facts()[1]).statement().node(), kept.steps()[1].statement().node())
        var concrete = session.bound_var(String("concrete", i), pair(t, u))
        var order_expected = forall(concrete, concrete == concrete)
        assert_equal(session.cite(kept.facts()[1], [t, u]).statement().node(), order_expected.node())
        if i == 0:
            first_key = kept.facts()[1].statement_node()
        else:
            assert_equal(kept.facts()[1].statement_node(), first_key, "opposite variable orders have the same checked declaration key")
        var expected = session.definition_equation(session.import_symbol(name, [t, u]))
        _same_equation(session, session.cite(kept.facts()[0], [t, u]), expected)
        assert_equal(_refused(session, fact), Int(LibErrorKind.KERNEL.code), "closed-scope fact is stale")

        # A genuinely renamed citation must pay for correspondence; refusal leaves the same rows for retry.
        if kept.facts()[1].statement_node() != kept.steps()[1].statement().node():
            checked_limit = True
            var before = _counts(session)
            session.spend(session.work_remaining())
            assert_equal(_refused(session, kept.facts()[1]), Int(LibErrorKind.LIMIT.code))
            var after = _counts(session)
            assert_equal(after[0], before[0])
            assert_equal(after[1], before[1])
            assert_equal(after[2], before[2])
            session.add_work(50000000)
            _same_equation(session, session.cite(kept.facts()[0]), kept.steps()[0])
            assert_equal(session.cite(kept.facts()[1]).statement().node(), kept.steps()[1].statement().node())

        var scope = session.transaction()
        var dropped = session.prove_step(String("dropped", i), kept.steps()[0])
        var dropped_id = dropped.declaration()
        scope.discard()
        var replacement = session.prove_step(String("replacement", i), kept.steps()[0])
        assert_equal(replacement.declaration(), dropped_id, "the discarded declaration row is actually reused")
        assert_equal(_refused(session, dropped), Int(LibErrorKind.KERNEL.code))
        _same_equation(session, session.cite(replacement), kept.steps()[0])
    assert_true(checked_limit, "a renamed retained fact exercised typed exhaustion and retry")
    assert_true(changed_order, "at least one actual key permutation changes the two named variable positions")

    var mono = session.define("mono", session.true_())
    var mono_original = session.cite(mono.equation())
    var mono_fact = session.prove_step("mono_equation", mono_original)
    _same_equation(session, session.cite(mono_fact), mono_original)
    var other = Session.open(_core())
    assert_equal(_refused(other, mono_fact), Int(LibErrorKind.WRONG_KERNEL.code))

    var reopened = Session.open(session.seal(), work=50000000)
    for name in [String("projection0_equation"), String("projection1_equation"), String("mono_equation")]:
        var imported = reopened.import_fact(name)
        var cited = reopened.cite(imported)
        assert_equal(cited.statement().node(), imported.statement_node(), "reopened fact uses its imported statement")
        assert_equal(len(cited.hypotheses()), 0)
        assert_equal(len(cited.axioms()), 0)
    var rt = reopened.import_type("T")
    var ru = reopened.import_type("U")
    var expected = reopened.definition_equation(reopened.import_symbol("projection0", [rt, ru]))
    _same_equation(reopened, reopened.cite(reopened.import_fact("projection0_equation"), [rt, ru]), expected)


def run() raises:
    test_type_order_and_lifetime()
    print("PASS citation type order, retained/reopened facts, monomorphic control, typed LIMIT/retry and stale row reuse")


def main() raises:
    run()
