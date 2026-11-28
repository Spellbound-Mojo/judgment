"""X5's polynomial theory over a proof-DAG `Session`: declarations, ACU operators, and polynomial literal kind."""
from std.testing import assert_equal, assert_true

from termbank.dag import DECL_ACU_OPERATOR, DECL_LITERAL_KIND, DeclId as DagDecl
from judgment_shell import DependencyClass, Session
from scalar._dag_classical import _dag_build_classical
from scalar._dag_poly import _dag_build_poly
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from library.support.dag_identity import decl_count, decl_name


def test_poly() raises:
    var d = Session(work=1_000_000_000)
    var x2 = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)))
    var role = len(x2.order)
    var first = decl_count(d)
    var profile = _dag_build_poly(d, x2^)
    var added = decl_count(d) - first
    assert_true(added > 10, "polynomial theory declares types, ops, laws, ACU, and literal kind")
    var v = d._state[].ws[][].view()
    var acu_seen = 0
    var kinds_seen = 0
    for i in range(added):
        var row = v.decl(DagDecl(UInt32(first + i)))
        if row.kind == DECL_ACU_OPERATOR:
            acu_seen += 1
            continue
        if row.kind == DECL_LITERAL_KIND:
            kinds_seen += 1
            assert_equal(decl_name(d, UInt32(first + i)), "scalar.poly.polynomials")
            continue
        assert_equal(profile.order[role], decl_name(d, UInt32(first + i)), String("role ", role))
        role += 1
    assert_equal(role, len(profile.order), "every polynomial role accounted for")
    assert_equal(acu_seen, 2, "both polynomial ACU operators declared (padd, pmul)")
    assert_equal(kinds_seen, 1, "polynomial literal kind declared")
    _ = d.literal_kind_named("scalar.poly.polynomials")
    # X5.1: the theory's axioms are profile axioms, as are X1's and the classical foundation's it extends.
    for name in ["scalar.poly.padd_assoc", "scalar.poly.pmul_unit", "scalar.poly.Q1", "scalar.poly.Q8",
                 "scalar.G1", "classical.choice"]:
        var found = False
        var fact = d.fact(name)
        for dependency in fact.dependencies():
            if dependency.declaration == fact.declaration():
                found = dependency.cls == DependencyClass.PROFILE_AXIOM
        assert_true(found, String(name, " is a profile axiom"))


def main() raises:
    test_poly()
    print("dag poly: ok")
