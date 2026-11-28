"""X2's first eight theorems over a proof-DAG `Session`, plus atomic rollback on failure (G9)."""
from std.testing import assert_equal, assert_true

from termbank.dag import DECL_PROVEN, NONE, T_DECL, DeclId as DagDecl
from judgment_shell import LibErrorKind, Session, TypeExpr
from judgment_shell._ws_state import _pool_string
from scalar._dag_classical import _dag_build_classical
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2, _dag_x2_theorems, _x2_theorem_names


def _decl_count(d: Session) raises -> Int:
    var v = d._state[].ws[][].view()
    return Int(v.counts_at(v.top())[T_DECL])


def test_theorems() raises:
    var d = Session(work=100_000_000)
    var x1 = _dag_build_x1(d, _dag_build_classical(d))
    var skip = len(x1.order)
    var first = _decl_count(d)
    var profile = _dag_x2_theorems(d, x1^)
    var names = _x2_theorem_names()
    assert_equal(len(names), 8)
    assert_equal(_decl_count(d) - first, len(names), "eight proven theorems")
    assert_equal(len(profile.order) - skip, len(names), "eight roles")
    var v = d._state[].ws[][].view()
    var scalar = d.import_type("scalar.Scalar")
    for i in range(len(names)):
        var expected = String("scalar.", names[i])
        assert_equal(profile.order[skip + i], expected)
        var row = v.decl(DagDecl(UInt32(first + i)))
        assert_true(row.name.index != NONE)
        assert_equal(_pool_string(v, row.name), expected)
        assert_equal(row.kind, DECL_PROVEN)
        assert_equal(Int(row.params), 1 if i < 2 else 0)
        var fact = d.fact(expected)
        var step = d.cite(fact, [scalar] if i < 2 else List[TypeExpr]())
        assert_equal(len(step.hypotheses()), 0)
    assert_equal(profile.name("ite_true"), "scalar.ite_true")


def test_failure_leaves_nothing() raises:
    # The theorems declared twice: the second construction clashes on its first name and leaves nothing.
    var d = Session(work=100_000_000)
    var x1 = _dag_build_x1(d, _dag_build_classical(d))
    var profile = _dag_x2_theorems(d, x1.copy())
    var before = _decl_count(d)
    var refused = False
    try:
        _ = _dag_x2_theorems(d, x1^)
    except e:
        refused = True
    assert_true(refused, "a second construction is refused")
    assert_equal(_decl_count(d), before, "the refused construction declared nothing")
    assert_equal(len(d._state[].scopes), 0, "no transaction stays open")
    assert_equal(profile.name("infinity_sub_self"), "scalar.infinity_sub_self")


def test_x2_is_atomic() raises:
    # A failure in X2's last group (literals: its first law's name is taken) leaves no X2
    # declaration, role or open transaction; X1 stays.
    var d = Session(work=1_000_000_000)
    var x1 = _dag_build_x1(d, _dag_build_classical(d))
    _ = d.axiom("scalar.literal_R1", d.true_())
    var before = _decl_count(d)
    var refused = False
    try:
        _ = _dag_build_x2(d, x1.copy())
    except e:
        refused = True
    assert_true(refused, "the literal group's clash refuses X2")
    assert_equal(_decl_count(d), before, "no X2 declaration remains")
    assert_equal(len(d._state[].scopes), 0, "no transaction stays open")
    var gone = False
    try:
        _ = d.fact("scalar.ite_true")
    except e:
        gone = e.kind == LibErrorKind.NO_MATCH
    assert_true(gone, "the first group's theorem is gone with the rest")
    assert_equal(x1.name("G6b"), "scalar.G6b", "X1's roles stay live")
    # A retry in the same session: the failed attempt's variable names stay used, and fresh ones are drawn.
    var again = _dag_x2_theorems(d, x1.copy())
    assert_equal(again.name("ite_true"), "scalar.ite_true", "the theorems declare on a second attempt")


def main() raises:
    test_theorems()
    test_failure_leaves_nothing()
    test_x2_is_atomic()
    print("dag x2: ok")
