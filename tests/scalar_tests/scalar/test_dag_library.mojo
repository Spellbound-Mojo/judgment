"""X6's 40 library derivations (including polynomial constant evaluation) over a proof-DAG `Session`."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Session
from scalar._dag_classical import _dag_build_classical
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_library_derivations import _dag_library_derivation
from scalar._dag_poly import _dag_build_poly
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3


def test_library() raises:
    var budget = Budget(100_000_000)
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var definitions = _DagProofs(d, profile, "test.library.definitions")
    _elementary_definitions_into(d, definitions, profile)
    profile = _dag_build_poly(d, profile^)
    var p = _DagProofs(d, profile, "test.library")
    for kind in range(40):
        var step = _dag_library_derivation(d, p, kind, budget)
        assert_equal(len(step.hypotheses()), 0, String("library kind ", kind, " is closed"))
        assert_true(step.format().byte_length() > 0, String("library kind ", kind))


def main() raises:
    test_library()
    print("dag library: ok")
