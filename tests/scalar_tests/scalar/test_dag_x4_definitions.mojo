"""X4's elementary definitions and branch-cut predicates over a proof-DAG `Session`."""
from std.testing import assert_equal

from termbank.dag import DECL_DEFINITION, DeclId as DagDecl
from judgment_shell import Session
from scalar._handles import _cut_names, _elementary_names
from scalar._dag_classical import _dag_build_classical
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from library.support.dag_identity import decl_count, decl_name


def _expected() -> List[String]:
    var result = List[String]()
    for name in _elementary_names():
        result.append(String("scalar.", name))
    for cut in _cut_names():
        result.append(String("scalar.offcut_", cut))
    return result^


def test_definitions() raises:
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var first = decl_count(d)
    var p = _DagProofs(d, profile, "test.x4.definitions")
    _elementary_definitions_into(d, p, profile)
    var expected = _expected()
    assert_equal(len(expected), 38, "24 elementary functions + 14 branch-cut predicates")
    assert_equal(decl_count(d) - first, len(expected), "exact X4 definition count")
    var v = d._state[].ws[][].view()
    for i in range(len(expected)):
        assert_equal(decl_name(d, UInt32(first + i)), expected[i], String("definition ", i))
        assert_equal(v.decl(DagDecl(UInt32(first + i))).kind, DECL_DEFINITION, expected[i])


def main() raises:
    test_definitions()
    print("dag x4 definitions: ok")
