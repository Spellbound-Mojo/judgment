"""X6's law bundles over a proof-DAG `Session`: schemas, slots, validation, and missing-slot refusals."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import Fact, LawBundle, LibErrorKind, Session, schemas, validate
from scalar._dag_classical import _dag_build_classical
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_library import _dag_build_library
from scalar._dag_library_bundles import _bundle_constant_roles, _bundle_law_roles, _dag_law_bundles
from scalar._dag_poly import _dag_build_poly
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3


def test_bundles() raises:
    var budget = Budget(100_000_000)
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var definitions = _DagProofs(d, profile, "test.bundles.definitions")
    _elementary_definitions_into(d, definitions, profile)
    profile = _dag_build_poly(d, profile^)
    profile = _dag_build_library(d, profile^, budget)
    var bundles = _dag_law_bundles(d, profile, budget)
    assert_equal(len(bundles), 3, "CommutativeRing, OrderedField, PolynomialEvaluation")

    var expected_schemas: List[String] = ["CommutativeRing", "OrderedField", "PolynomialEvaluation"]
    var expected_acu: List[Int] = [2, 2, 0]
    for i in range(len(bundles)):
        ref fresh = bundles[i]
        assert_equal(fresh.schema, expected_schemas[i], String("bundle ", i, "'s schema"))
        var constant_roles = _bundle_constant_roles(i)
        assert_equal(len(fresh.constants), len(constant_roles), String(fresh.schema, "'s constants"))
        for j in range(len(constant_roles)):
            assert_equal(fresh.constants[j][0], constant_roles[j][0])
            _ = profile.name(constant_roles[j][1])
        assert_equal(len(fresh.acu_laws), expected_acu[i], String(fresh.schema, "'s ACU laws"))
        var law_roles = _bundle_law_roles(i)
        assert_equal(len(fresh.laws), len(law_roles), String(fresh.schema, "'s laws"))
        for j in range(len(law_roles)):
            assert_equal(fresh.laws[j][0], law_roles[j][0])
            _ = profile.name(law_roles[j][1])

    var standard = schemas()
    for i in range(len(bundles)):
        validate(d, bundles[i], standard[i], budget)
        for missing in range(len(bundles[i].laws)):
            var laws = List[Tuple[String, Fact]]()
            for j in range(len(bundles[i].laws)):
                if j != missing:
                    laws.append(bundles[i].laws[j].copy())
            var broken = LawBundle(d, String(bundles[i].schema), bundles[i].constants.copy(), laws^,
                                   bundles[i].acu_laws.copy())
            var refused = False
            try:
                validate(d, broken, standard[i], budget)
            except e:
                refused = e.kind == LibErrorKind.FORMAT
            assert_true(refused, String(bundles[i].schema, " without ", bundles[i].laws[missing][0], " is refused"))
        # An ACU law is a law of the bundle (X6.2).
        for missing in range(len(bundles[i].acu_laws)):
            var acu_laws = bundles[i].acu_laws.copy()
            _ = acu_laws.pop(missing)
            var broken = LawBundle(d, String(bundles[i].schema), bundles[i].constants.copy(),
                                   bundles[i].laws.copy(), acu_laws^)
            var refused = False
            try:
                validate(d, broken, standard[i], budget)
            except e:
                refused = e.kind == LibErrorKind.FORMAT
            assert_true(refused, String(bundles[i].schema, " without the ACU law ", bundles[i].acu_laws[missing][0],
                                        " is refused"))
        # A constant the schema requires.
        for missing in range(len(bundles[i].constants)):
            var optional = False
            for slot in standard[i].constants:
                if slot[0] == bundles[i].constants[missing][0]:
                    optional = slot[1].optional
            if optional:
                continue
            var constants = bundles[i].constants.copy()
            _ = constants.pop(missing)
            var broken = LawBundle(d, String(bundles[i].schema), constants^, bundles[i].laws.copy(),
                                   bundles[i].acu_laws.copy())
            var refused = False
            try:
                validate(d, broken, standard[i], budget)
            except e:
                refused = e.kind == LibErrorKind.FORMAT
            assert_true(refused, String(bundles[i].schema, " without the constant ",
                                        bundles[i].constants[missing][0], " is refused"))
    print("dag library bundles: each validates, and none without one of its laws, ACU laws or required constants")


def main() raises:
    test_bundles()
