"""X3 over a proof-DAG `Session`: ten power laws, rational literal kind, roots, `sqrt_sq`, and `re x = x`."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_DEFINITION, DECL_LITERAL_KIND, DECL_PROVEN, DeclId as DagDecl
from judgment_shell import Session
from scalar._dag_classical import _dag_build_classical
from scalar._dag_coordinates import _closed_real_part as _dag_closed_real_part
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from scalar._dag_x3_recipes import _x3_names
from library.support.dag_identity import NewReader, canonical, decl_count, decl_name


def _expected() -> List[String]:
    # Ruling (b): the ten laws, the kind, the roots, then sqrt_sq.
    var names = _x3_names()
    var result = List[String]()
    for i in range(10):
        result.append(String("scalar.", names[i]))
    result.extend(["scalar.rationals", "scalar.sqrt", "scalar.surd", String("scalar.", names[10])])
    return result^


def test_x3() raises:
    var budget = Budget(100_000_000)
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    var first = decl_count(d)
    profile = _dag_build_x3(d, profile^)
    var expected = _expected()
    assert_equal(decl_count(d) - first, len(expected), "exact X3 declaration count (14)")
    var v = d._state[].ws[][].view()
    for i in range(len(expected)):
        assert_equal(decl_name(d, UInt32(first + i)), expected[i], String("X3 declaration ", i))
        var kind = v.decl(DagDecl(UInt32(first + i))).kind
        if i == 10:
            assert_equal(kind, DECL_LITERAL_KIND)
        elif i == 11 or i == 12:
            assert_equal(kind, DECL_DEFINITION)
        else:
            assert_equal(kind, DECL_PROVEN)
            assert_equal(len(d.cite(d.fact(expected[i])).hypotheses()), 0)
    # sqrt_sq's real-coordinate lemma: ∀x. real(x) → re(x) = x.
    var p = _DagProofs(d, profile, "test.x3.coordinates")
    var real_part = _dag_closed_real_part(d, p)
    assert_equal(len(real_part.hypotheses()), 0)
    var reader = NewReader(["scalar.plus", "scalar.times"])
    var shape = canonical(reader.term(d, real_part.statement().node(), budget))
    assert_true("C:scalar.real[]" in shape and "C:scalar.re[]" in shape, shape)


def main() raises:
    test_x3()
    print("dag x3: ok")
