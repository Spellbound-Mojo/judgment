"""The classical foundation over a proof-DAG `Session`: declarations, roles, and atomic rollback (G6, G9)."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_CONSTANT, DECL_TYPE_CONSTRUCTOR, NONE, T_DECL, DeclId as DagDecl
from judgment_shell import LibErrorKind, Session, TypeExpr, declarations
from judgment_shell._ws_state import _pool_string
from scalar._dag_classical import _DagProfile, _classical_into, _dag_build_classical


def _decl_count(d: Session) raises -> Int:
    var v = d._state[].ws[][].view()
    return Int(v.counts_at(v.top())[T_DECL])


def test_foundation_declarations() raises:
    var d = Session(work=10_000_000)
    var first = _decl_count(d)
    var profile = _dag_build_classical(d)
    var expected_names: List[String] = [
        "classical.epsilon",
        "classical.excluded_middle",
        "classical.funext",
        "classical.choice",
        "classical.ind",
        "classical.successor",
        "classical.infinity",
    ]
    var expected_kinds: List[UInt8] = [
        DECL_CONSTANT,
        DECL_AXIOM,
        DECL_AXIOM,
        DECL_AXIOM,
        DECL_TYPE_CONSTRUCTOR,
        DECL_CONSTANT,
        DECL_AXIOM,
    ]
    assert_equal(_decl_count(d) - first, len(expected_names), "seven foundation declarations")
    assert_equal(len(profile.order), len(expected_names), "seven roles")
    var v = d._state[].ws[][].view()
    for i in range(len(expected_names)):
        assert_equal(profile.order[i], expected_names[i], String("role ", i, "'s name"))
        var row = v.decl(DagDecl(UInt32(first + i)))
        assert_true(row.name.index != NONE)
        assert_equal(_pool_string(v, row.name), expected_names[i])
        assert_equal(row.kind, expected_kinds[i], expected_names[i])
        if expected_kinds[i] == DECL_AXIOM:
            var f = d.fact(expected_names[i])
            assert_equal(len(d.cite(f, [d.prop_type()] if Int(row.params) == 1 else (
                [d.prop_type(), d.prop_type()] if Int(row.params) == 2 else List[TypeExpr]())).hypotheses()), 0)
    # Roles are names.
    assert_equal(profile.name("choice"), "classical.choice")
    var missing = False
    try:
        _ = profile.name("nothing")
    except e:
        missing = e.kind == LibErrorKind.NO_MATCH
    assert_true(missing, "an unknown role is NO_MATCH")


def test_failure_leaves_nothing() raises:
    # A second foundation clashes on its first name: the transaction is discarded, the first stays.
    var d = Session(work=10_000_000)
    _ = _dag_build_classical(d)
    var before = _decl_count(d)
    var refused = False
    try:
        _ = _dag_build_classical(d)
    except e:
        refused = True
    assert_true(refused, "a second foundation is refused")
    assert_equal(_decl_count(d), before, "the refused construction declared nothing")
    _ = d.fact("classical.infinity")


def test_commit_failure_leaves_nothing() raises:
    # An allowance that pays for the declarations but not for the commit's adoption (G9):
    # the construction fails with LIMIT, no transaction stays open and none of the roles remains.
    var d = Session(work=10_000_000)
    var start = d._state[].budget.remaining
    var tx = d.transaction()
    var scratch = _DagProfile()
    _classical_into(d, scratch)
    var cost = start - d._state[].budget.remaining
    tx.discard()
    assert_true(cost > 0, "the foundation costs something")
    var allowance = cost + cost // 2
    # At this allowance the declarations alone succeed.
    var probe = Session(work=10_000_000)
    probe._state[].budget.remaining = allowance
    var inner = probe.transaction()
    var probed = _DagProfile()
    _classical_into(probe, probed)
    inner.discard()
    # The whole construction fails at its commit, and leaves nothing.
    var e3 = Session(work=10_000_000)
    var before = _decl_count(e3)
    e3._state[].budget.remaining = allowance
    var kind = LibErrorKind.SHAPE
    var refused = False
    try:
        _ = _dag_build_classical(e3)
    except e:
        refused = True
        kind = e.kind
    assert_true(refused, "the commit cannot be paid for")
    assert_true(kind == LibErrorKind.LIMIT, "the refusal is LIMIT")
    assert_equal(len(e3._state[].scopes), 0, "no transaction stays open")
    assert_equal(_decl_count(e3), before, "nothing was declared")
    var gone = False
    try:
        _ = e3.fact("classical.choice")
    except e:
        gone = True
    assert_true(gone, "no role's declaration remains")


def test_stale_roles() raises:
    # Roles declared in a transaction that is then discarded are stale: their names no longer resolve (G6).
    var d = Session(work=10_000_000)
    var outer = d.transaction()
    var profile = _dag_build_classical(d)
    assert_equal(profile.name("successor"), "classical.successor", "a live role resolves")
    outer.discard()
    var stale = False
    try:
        _ = profile.name("successor")
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "a discarded role is stale, not resolved by name")


def main() raises:
    test_foundation_declarations()
    test_failure_leaves_nothing()
    test_commit_failure_leaves_nothing()
    test_stale_roles()
    print("dag classical: ok")
