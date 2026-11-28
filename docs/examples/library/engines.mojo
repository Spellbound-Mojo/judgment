"""Apply checked equality rewrites and inspect read-only engine query views over a session."""
from std.testing import assert_equal, assert_true
from judgment_shell import (
    EngineEvent, EngineRegistry, ExpanderRegistry, FactTable, GoalRequest,
    LawBundle, Session, TheoremStore, arrow, lambda_, query_view, rewrite,
)
from termbank import Budget


def main() raises:
    var s = Session()
    var prop = s.prop_type()
    var a = s.prop("a")
    var b = s.prop("b")
    var f = s.symbol("f", arrow(prop, prop))
    var eq_ab = s.axiom("ab", a == b)
    var root = s.base()
    var eq_step = s.use(root, eq_ab)
    var rewritten = rewrite(s, eq_step, s.eq_refl(root, f(a)), [[2, 0]])
    assert_true(rewritten.statement().same_as(f(a) == f(b)))

    var x = s.bound_var("x", prop)
    var lam = lambda_(x, x)
    var expected = lam == lam
    var store = TheoremStore(s)
    var facts = FactTable(s)
    var bundles = List[LawBundle]()
    var expanders = ExpanderRegistry()
    var engines = EngineRegistry()
    var query = query_view(s, store, facts, bundles, expanders, engines)
    var event = EngineEvent.new_goal(GoalRequest(root, expected, 100000))
    assert_equal(event.kind(), EngineEvent.NEW_GOAL)
    assert_equal(query.fact_count(), 0)
    print("conversions and checked engine candidates: ok")
