"""Indexed discovery, stable structural ordering and assignment rollback regressions."""
from std.collections import Dict
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_matching import _match_type, _State, _clone
from judgment_shell._dag_metavars import MetaStore, instantiate
from judgment_shell._dag_order import _sort_term_indices
from judgment_shell._dag_supports import _sorted_terms
from judgment_shell._ws_handles import Expr, dag_arrow, compare
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _names(d: Session) raises:
    var fact = d.axiom("seed", d.true_())
    var base = Dict[String, UInt32]()
    base["fact.1030"] = fact._decl
    base["fact.9000"] = fact._decl
    d._state[].prefix_facts = base^
    var costs = List[UInt64]()
    for direction in range(2):
        d._state[].tables.names.clear()
        for j in range(128):
            var i = j if direction == 0 else 127 - j
            d._state[].tables.names[String("fact.", 1000 + i)] = fact._decl
        for limit in [1, 2, 3, 20, 127, 128, 129, 256]:
            var before = d.work_remaining()
            var found = d.find("fact.", limit)
            var spent = before - d.work_remaining()
            if direction == 0:
                costs.append(spent)
            else:
                assert_equal(spent, costs.pop(0), "lookup cost is independent of dictionary insertion order")
            assert_equal(len(found), min(limit, 129))
            for i in range(min(limit, 128)):
                assert_equal(found[i], String("fact.", 1000 + i))
            if limit > 128:
                assert_equal(found[128], String("fact.9000"))
    assert_equal(len(d.find("absent")), 0)
    assert_equal(len(d.find(limit=0)), 0)
    assert_equal(len(d.find(limit=-1)), 0)


def _ordering(d: Session) raises:
    var a = d.prop("sort.A")
    var b = d.prop("sort.B")
    if compare(d, b, a) < 0:
        swap(a, b)
    # Alternating equal keys distinguish stability from just sorted output.
    var terms: List[Expr] = [b, a, b, a]
    var items: List[Int] = [0, 1, 2, 3]
    var budget = Budget(10_000)
    _sort_term_indices(d, terms, items, budget)
    assert_equal(items, [1, 3, 0, 2])
    var reversed = List[Expr]()
    for _ in range(128):
        reversed.append(b)
    for _ in range(128):
        reversed.append(a)
    var bounded = Budget(256 * 30)
    var unique = _sorted_terms(d, reversed, bounded)
    assert_equal(len(unique), 2)
    assert_equal(unique[0].node(), a.node())
    assert_equal(unique[1].node(), b.node())
    assert_true(bounded.remaining > 0, "sorting fits n log n work even on reversed runs")


def _type_undo(d: Session) raises:
    var t = d.declare_type("undo.T")
    var u = d.declare_type("undo.U")
    var alpha = d.type_var("undo.alpha")
    var beta = d.type_var("undo.beta")
    var gamma = d.type_var("undo.gamma")
    var triple = d.type_constructor("undo.triple", 3)
    var pattern = triple.apply([alpha, beta, alpha]).node()
    var bad = triple.apply([t, u, u]).node()
    var good = triple.apply([t, u, t]).node()
    var members = Dict[Int, Bool]()
    var values: List[Tuple[UInt32, UInt32]] = [(gamma.node(), t.node())]
    var index = Dict[UInt32, UInt32]()
    index[gamma.node()] = t.node()
    var budget = Budget(10_000)
    assert_true(not _match_type(d, pattern, bad, values, index, members, budget))
    assert_equal(len(values), 1, "a late conflict undoes both fresh assignments")
    assert_equal(len(index), 1)
    assert_equal(index.get(gamma.node(), UInt32.MAX), t.node())
    var failures = 0
    for amount in range(30):
        var trial = values.copy()
        var table = index.copy()
        var short = Budget(UInt64(amount))
        var matched: Bool
        try:
            matched = _match_type(d, pattern, good, trial, table, members, short)
        except e:
            assert_equal(e.kind, LibErrorKind.LIMIT)
            failures += 1
            assert_equal(len(trial), 1, "LIMIT restores the ordered assignments")
            assert_equal(len(table), 1, "LIMIT restores the index")
            assert_equal(table.get(gamma.node(), UInt32.MAX), t.node())
            continue
        assert_true(matched)
        assert_equal(len(trial), 3)
    assert_true(failures > 0)
    var state = _State()
    state.types = values.copy()
    state.type_index = index.copy()
    var branch = _clone(state, budget)
    assert_true(_match_type(d, pattern, good, branch.types, branch.type_index, members, budget))
    assert_equal(len(state.types), 1, "branch extension leaves the source state unchanged")
    assert_equal(len(state.type_index), 1)


def _metavars(d: Session) raises:
    var t = d.declare_type("meta.T")
    var a = d.symbol("meta.a", t)
    var f = d.symbol("meta.f", dag_arrow(t, t))
    var template = a
    for _ in range(128):
        template = f(template)
    var store = MetaStore(d)
    var setup = Budget(1_000_000)
    for _ in range(32):
        var m = store.fresh(d, t, d.base(), setup)
        store.assign(d, m, a, setup)
    var bounded = Budget(2048)
    var result = instantiate(d, store, d.base(), template, bounded)
    assert_equal(result.node(), template.node())
    assert_true(bounded.remaining > 0, "absent placeholders share a single term scan")
    var tx = d.transaction()
    var stale = MetaStore(d)
    var m = stale.fresh(d, t, d.base(), setup)
    stale.assign(d, m, a, setup)
    tx.discard()
    var refused = False
    try:
        _ = instantiate(d, stale, d.base(), a, setup)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "discarded placeholder handles are validated before indexing")


def run() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top(), work=100_000_000)
    _names(d)
    _ordering(d)
    _type_undo(d)
    _metavars(d)


def main() raises:
    run()
