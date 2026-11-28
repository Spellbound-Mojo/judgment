"""X1 over a proof-DAG `Session`: choice prefix and complete X1 axioms/definitions."""
from std.testing import assert_equal, assert_true

from termbank.dag import DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_TYPE_CONSTRUCTOR, NONE, T_DECL, DeclId as DagDecl
from judgment_shell import Session
from judgment_shell._ws_state import _pool_string
from scalar._dag_classical import _dag_build_classical
from scalar._dag_x1 import _dag_choice_prefix
from scalar._dag_x1_axioms import _dag_build_x1


def _decl_count(d: Session) raises -> Int:
    var v = d._state[].ws[][].view()
    return Int(v.counts_at(v.top())[T_DECL])


def _check_x1(full: Bool) raises:
    var d = Session(work=100_000_000)
    var classical = _dag_build_classical(d)
    var skip = len(classical.order)
    var first = _decl_count(d)
    var profile = _dag_build_x1(d, classical^) if full else _dag_choice_prefix(d, classical^)
    var added = _decl_count(d) - first
    assert_equal(len(profile.order) - skip, added, "every X1 declaration has a role")
    # Carrier + 17 primitives + 8 definitions + axioms (5 in choice prefix, 8 in full X1).
    var expected_axioms = 8 if full else 5
    var expected_defs = 8 if full else 7
    var v = d._state[].ws[][].view()
    var types = 0
    var consts = 0
    var defs = 0
    var axioms = 0
    for i in range(added):
        var row = v.decl(DagDecl(UInt32(first + i)))
        assert_true(row.name.index != NONE)
        var name = _pool_string(v, row.name)
        assert_equal(profile.order[skip + i], name, String("role ", i))
        assert_true(name.startswith("scalar."), name)
        if row.kind == DECL_TYPE_CONSTRUCTOR:
            types += 1
        elif row.kind == DECL_CONSTANT:
            consts += 1
        elif row.kind == DECL_DEFINITION:
            defs += 1
        elif row.kind == DECL_AXIOM:
            axioms += 1
            var f = d.fact(name)
            assert_equal(len(d.cite(f).hypotheses()), 0)
    assert_equal(types, 1, "one carrier type")
    assert_equal(consts, 17, "17 primitive constants")
    assert_equal(defs, expected_defs, "expected X1 definitions")
    assert_equal(axioms, expected_axioms, "expected X1 axioms")
    assert_equal(profile.name("G5"), "scalar.G5")
    if full:
        assert_equal(profile.name("G6b"), "scalar.G6b")
        assert_equal(added, 34, "full X1 adds 34 declarations")


def test_prefix() raises:
    _check_x1(False)


def test_x1() raises:
    _check_x1(True)


def main() raises:
    test_prefix()
    test_x1()
    print("dag x1: ok")
