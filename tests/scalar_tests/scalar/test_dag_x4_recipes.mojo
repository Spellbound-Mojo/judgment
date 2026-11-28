"""X4's elementary recipes (kinds 0–81) and four algebraic zero endpoints over a proof-DAG `Session`."""
from std.testing import assert_equal

from termbank import Budget
from termbank.dag import DECL_PROVEN, DeclId as DagDecl
from judgment_shell import Session
from scalar._dag_classical import _dag_build_classical
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_elementary_endpoints import _endpoint_names, _zero_endpoint
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from scalar._dag_x4_recipes import _dag_x4_proof, _x4_names
from library.support.dag_identity import decl_count, decl_name


def test_x4_recipes() raises:
    var budget = Budget(100_000_000)
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var definitions = _DagProofs(d, profile, "test.x4.definitions")
    _elementary_definitions_into(d, definitions, profile)
    var first = decl_count(d)
    var p = _DagProofs(d, profile, "test.x4")
    var names = _x4_names()
    assert_equal(len(names), 82, "82 X4 elementary laws")
    var expected = List[String]()
    for kind in range(len(names)):
        var name = String("scalar.", names[kind])
        var fact = d.prove_step(name, _dag_x4_proof(d, p, kind, budget))
        assert_equal(len(d.cite(fact).hypotheses()), 0, name)
        expected.append(name)
    for kind in range(4):
        var name = String("scalar.", _endpoint_names()[kind])
        var fact = d.prove_step(name, _zero_endpoint(d, p, kind, budget))
        assert_equal(len(d.cite(fact).hypotheses()), 0, name)
        expected.append(name)
    assert_equal(decl_count(d) - first, len(expected), "86 X4 proven theorems")
    var v = d._state[].ws[][].view()
    for i in range(len(expected)):
        assert_equal(decl_name(d, UInt32(first + i)), expected[i], String("theorem ", i))
        assert_equal(v.decl(DagDecl(UInt32(first + i))).kind, DECL_PROVEN, expected[i])


def main() raises:
    test_x4_recipes()
    print("dag x4 recipes: ok")
