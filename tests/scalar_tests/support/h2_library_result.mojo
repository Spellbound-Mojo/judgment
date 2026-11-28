"""Full 382/383 index qualification only for an already completed genuine checked Scalar profile.

The full interpretation calls this after its source mathematical/provenance checks. The polynomial
entry is explicit but remains unqualified until a genuine completed polynomial profile is supplied; this helper
does not construct missing recipes, append a stand-in law, or promote a prefix test into full coverage.
"""
from std.testing import assert_equal, assert_true
from judgment_shell import Session, TypeExpr, schemas as dag_schemas, validate as dag_validate
from library.support.dag_identity import decl_count
from scalar._dag_classical import _DagProfile
from scalar._dag_domains import _domain_names
from scalar._dag_elementary_axes import _axis_names
from scalar._dag_elementary_endpoints import _endpoint_names
from scalar._dag_elementary_quadrants import _quadrant_names
from scalar._dag_library_derivations import _library_names
from scalar._dag_library_result import _dag_library_result, _library_group as _group
from scalar._dag_x2 import _literal_law_names as _literal_names
from scalar._dag_x3_recipes import _x3_names
from scalar._dag_x4_recipes import _x4_names
from termbank import Budget


def _old_names(poly: Bool) -> List[String]:
    var result: List[String] = ["ite_true", "ite_false", "one_div_zero", "zero_div_zero", "zero_times_infinity",
        "finite_sub_self", "infinity_sub_self", "infinity_sub_self_not_zero", "plus_assoc", "plus_comm", "plus_unit",
        "times_assoc", "times_comm", "times_unit"]
    result.extend(_domain_names())
    result.extend(_literal_names())
    result.extend(_x3_names())
    result.extend(_x4_names())
    result.extend(_axis_names())
    result.extend(_quadrant_names())
    result.extend(_endpoint_names())
    result.extend(_library_names(poly))
    return result^


def _completed_result(d: Session, profile: _DagProfile, poly: Bool, mut budget: Budget) raises:
    assert_equal("poly.peval" in profile.roles, poly, "the caller supplies the actual completed profile variant")
    var names = _old_names(poly)
    assert_equal(len(names), 383 if poly else 382)
    var declarations = decl_count(d)
    var result = _dag_library_result(d, profile, budget)
    assert_equal(decl_count(d), declarations, "index/bundle assembly adds no mathematical declaration")
    assert_equal(len(result.by_name), len(names))
    var groups: List[String] = ["arithmetic", "order", "domains", "infinity", "powers", "exp-log", "trig",
                                "law-adapters", "polynomials"]
    var counts: List[Int] = [20, 8, 25, 226, 6, 6, 60, 31, 1 if poly else 0]
    assert_equal(len(result.groups), 9)
    for group in range(9):
        assert_equal(result.groups[group][0], groups[group])
        assert_equal(len(result.groups[group][1]), counts[group])
        var position = 0
        for i in range(len(names)):
            if _group(names[i]) == group:
                assert_equal(result.groups[group][1][position].index, i, "old semantic groups preserve index order")
                position += 1
        assert_equal(position, counts[group])
    var cancel = -1
    for i in range(len(names)):
        assert_equal(result.by_name[i][0], names[i])
        assert_equal(result.by_name[i][1].index, i)
        var role = names[i].copy() if i < 343 else String("library.", names[i])
        var record = result.store.get(result.by_name[i][1], budget)
        assert_equal(record.fact.declaration(), profile.entries[profile.roles[role]].fact.value().declaration())
        for variable in record.variables:
            _ = variable.node()
        _ = record.frame.context()
        if names[i] == "add_neg_cancel_finite":
            cancel = i
    assert_true(cancel >= 0)
    var schemas = dag_schemas()
    assert_equal(len(result.bundles), 3 if poly else 2)
    for i in range(len(result.bundles)):
        assert_equal(result.bundles[i].schema, String(schemas[i].name))
        dag_validate(d, result.bundles[i], schemas[i], budget)
    var scalar = d.import_type(profile.name("carrier"))
    var zero = d.import_symbol(profile.name("zero"))
    var one = d.import_symbol(profile.name("one"))
    var type_args: List[TypeExpr] = [scalar]
    var condition = d.true_()
    for i in range(2):
        var fact = profile.entries[profile.roles[names[i]]].fact.value()
        var expected = d.forall_elim(d.forall_elim(d.forall_elim(d.cite(fact, type_args=type_args), condition),
                                                  zero), one)
        var actual = result.store.instantiate(d, result.by_name[i][1], d.base(), type_args,
                                               [condition, zero, one], budget)
        assert_equal(actual.statement().node(), expected.statement().node(), "the two generic ite entries instantiate")
    var fixed = d.fix(d.base(), "library.result.probe", scalar)
    var x = fixed[1]
    var target = d.import_symbol(profile.name("plus"))(x, d.import_symbol(profile.name("neg"))(x))
    var candidates = result.store.candidates(d, target, budget)
    var found = False
    for candidate in candidates:
        found = found or candidate.index == cancel
    assert_true(found, "the completed index finds the real finite cancellation theorem")
    var finite = d.import_symbol(profile.name("finite"))(x)
    var assumed = d.assume(fixed[0], finite)
    var applied = result.store.apply(d, result.by_name[cancel][1], assumed, [], [x], d.hypothesis(assumed), budget)
    assert_equal(applied.statement().node(), (target == zero).node())
    assert_equal(len(applied.hypotheses()), 1, "full result use actually discharges the finite guard")
    assert_equal(applied.hypotheses()[0].node(), finite.node())
    assert_equal(decl_count(d), declarations)


def h2_qualify_library_result(d: Session, profile: _DagProfile, poly: Bool, mut budget: Budget) raises:
    """Qualify the exact stock full index and bundles; restore the completed input profile on any check failure."""
    var mark = d.snapshot()
    try:
        _completed_result(d, profile, poly, budget)
    except e:
        d.rollback(mark)
        raise e
