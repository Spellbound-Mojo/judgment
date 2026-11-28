"""Source catalog, provenance, retention and refusal checks at the full interpretation's construction boundaries.

These checks borrow the live source profile; they never load a library or reconstruct its completed proof batch.
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from apn_mojo import Rational
from judgment_core import LiteralImpl, LiteralValue
from judgment_shell import (
    DependencyClass, Expr, Fact, LibErrorKind, Session, TypeExpr, acu_binding as dag_acu_binding,
    core_declarations as dag_core_declarations, declarations as dag_declarations, forall as dag_forall,
    implies as dag_implies, literal_binding as dag_literal_binding,
)
from scalar._dag_classical import _DagProfile
from scalar._dag_domains import _domain_names
from scalar._dag_elementary_axes import _axis_names
from scalar._dag_elementary_endpoints import _endpoint_names
from scalar._dag_elementary_quadrants import _quadrant_names
from scalar._dag_library_derivations import _library_names
from scalar._dag_library_result import _library_group as _group
from scalar._dag_x2 import _literal_law_names as _literal_names
from scalar._dag_x3_recipes import _x3_names
from scalar._dag_x4_recipes import _x4_names
from scalar._handles import _cut_names, _elementary_names
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.h2_full_catalog import h2_source_facts, h2_source_names
from scalar_tests.support.h2_full_source import h2_source_complete, h2_source_elementary, h2_source_roots
from scalar_tests.support.h2_genuine_source import h2_source_powers_and_kind
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_AXIOM, DECL_LITERAL_KIND, DECL_PROVEN, NONE


def expected_source_names() -> List[String]:
    # builder._assemble's literal prefix, followed by the old implementation's independent inventories.
    var names: List[String] = ["ite_true", "ite_false", "one_div_zero", "zero_div_zero", "zero_times_infinity",
        "finite_sub_self", "infinity_sub_self", "infinity_sub_self_not_zero", "plus_assoc", "plus_comm", "plus_unit",
        "times_assoc", "times_comm", "times_unit"]
    names.extend(_domain_names())
    names.extend(_literal_names())
    names.extend(_x3_names())
    names.extend(_x4_names())
    names.extend(_axis_names())
    names.extend(_quadrant_names())
    names.extend(_endpoint_names())
    names.extend(_library_names(False))
    return names^


def check_source_inventory(names: List[String]) raises:
    assert_equal(len(names), 382)
    var budget = Budget(UInt64.MAX)
    assert_equal(h2_source_names(budget), names)
    var counts: List[Int] = [8, 6, 12, 24, 11, 82, 96, 96, 8, 39]
    var ends: List[Int] = [8, 14, 26, 50, 61, 143, 239, 335, 343, 382]
    var total = 0
    for i in range(len(counts)):
        total += counts[i]
        assert_equal(total, ends[i])
    assert_equal(names[49], "literal_P4")
    assert_equal(names[50], "annihilate_finite")
    assert_equal(names[59], "distrib_finite")
    assert_equal(names[60], "sqrt_sq")
    assert_equal(names[61], "sin_finite_formula")
    assert_equal(names[143], "sin_at_positive_infinity")
    assert_equal(names[239], "sin_at_first_quadrant_infinity")
    assert_equal(names[335], "arcsec_at_zero")
    assert_equal(names[343], "finite_R1")
    assert_equal(names[381], "trichotomy_real")
    var groups: List[Int] = [0, 0, 0, 0, 0, 0, 0, 0, 0]
    var seen = Dict[String, Bool]()
    for name in names:
        assert_true(name not in seen)
        seen[name] = True
        assert_true(not name.startswith("quadrant_fact."))
        assert_true(name != "eval_real_constant")
        groups[_group(name)] += 1
    var expected: List[Int] = [20, 8, 25, 226, 6, 6, 60, 31, 0]
    assert_equal(groups, expected, "the old non-polynomial library's semantic groups")


def source_prefix(d: Session, profile: _DagProfile, names: List[String], count: Int) raises -> List[Fact]:
    var result = List[Fact]()
    for i in range(count):
        result.append(d.fact(profile.name(names[i])))
    return result^


def check_source_retained(d: Session, profile: _DagProfile, names: List[String], earlier: List[Fact]) raises:
    for i in range(len(earlier)):
        var old_id = earlier[i].declaration()  # check the original captured generation, not only a fresh lookup
        assert_equal(d.fact(profile.name(names[i])).declaration(), old_id)
        assert_equal(profile.entries[profile.roles[names[i]]].fact.value().declaration(), old_id)


def _absent(d: Session, name: String) raises:
    var refused = False
    try:
        _ = d.fact(name)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.NO_MATCH)
    assert_true(refused, "a refused stage publishes no theorem prefix")


def check_powers_refusals(d: Session, profile: _DagProfile, names: List[String], earlier: List[Fact]) raises:
    # Both attempts stop before the ten expensive recipes. The same borrowed profile then succeeds exactly once.
    for mode in range(2):
        var candidate = profile.copy()
        if mode == 1:
            candidate.entries[candidate.roles["literal_P4"]].fact = earlier[0]
        var before = BridgeState(d)
        var budget = Budget(0 if mode == 0 else UInt64.MAX)
        var refused = False
        try:
            _ = h2_source_powers_and_kind(d, candidate, budget)
        except e:
            refused = True
            assert_equal(e.kind, LibErrorKind.LIMIT if mode == 0 else LibErrorKind.SHAPE)
            if mode == 1:
                assert_true(e.message.startswith("an H2 power-prefix fact name differs from its handle"))
        assert_true(refused)
        before.unchanged(d)
        check_source_retained(d, profile, names, earlier)
        _absent(d, "scalar.annihilate_finite")
        _absent(d, "scalar.distrib_finite")
        var no_kind = False
        try:
            _ = d.literal_kind_named("scalar.rationals")
        except e:
            no_kind = True
            assert_equal(e.kind, LibErrorKind.NO_MATCH)
        assert_true(no_kind)


def check_continuation_refusal(d: Session, profile: _DagProfile, stage: Int) raises:
    var before = BridgeState(d)
    var budget = Budget(0)
    var refused = False
    try:
        if stage == 0:
            _ = h2_source_roots(d, profile, budget)
        elif stage == 1:
            _ = h2_source_elementary(d, profile, budget)
        else:
            _ = h2_source_complete(d, profile, budget)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.LIMIT)
    assert_true(refused, "zero caller work refuses before genuine continuation")
    before.unchanged(d)
    # These are entrance refusals, not late proof/adoption LIMIT qualification.


def _statement(d: Session, profile: _DagProfile, role: String, expected: Expr) raises:
    var fact = d.fact(profile.name(role))
    var checked = d.cite(fact)
    assert_equal(len(checked.hypotheses()), 0)
    assert_equal(checked.statement().node(), expected.node(), role)


def check_source_unit(d: Session, profile: _DagProfile) raises:
    # Before ACU registration, the independently authored left-unit equation has not been normalized away.
    var scalar = d.import_type(profile.name("carrier"))
    var x = d.bound_var("h2.genuine.check.unit", scalar)
    var one = d.import_symbol(profile.name("one"))
    var times = d.import_symbol(profile.name("times"))
    _statement(d, profile, "times_unit", dag_forall(x, times(one, x) == x))


def check_source_sentinels(d: Session, profile: _DagProfile) raises:
    # Direct normative formulas, not any expression generator called by the recipes under test.
    var scalar = d.import_type(profile.name("carrier"))
    var x = d.bound_var("h2.genuine.check.x", scalar)
    var y = d.bound_var("h2.genuine.check.y", scalar)
    var one = d.import_symbol(profile.name("one"))
    var plus = d.import_symbol(profile.name("plus"))
    var times = d.import_symbol(profile.name("times"))
    var neg = d.import_symbol(profile.name("neg"))
    var inv = d.import_symbol(profile.name("inv"))
    var exp = d.import_symbol(profile.name("exp"))
    var pow = d.import_symbol(profile.name("pow"))
    var finite = d.import_symbol(profile.name("finite"))
    var real = d.import_symbol(profile.name("real"))
    var lt = d.import_symbol(profile.name("lt"))
    var dinf = d.import_symbol(profile.name("dinf"))
    var positive = d.import_symbol(profile.name("positive"))
    var sqrt = d.import_symbol(profile.name("sqrt"))
    var cosh = d.import_symbol(profile.name("cosh"))
    var arctanh = d.import_symbol(profile.name("arctanh"))
    _statement(d, profile, "positive_infinity", positive(dinf(one)))
    var two = d.literal(d.literal_kind_named("scalar.rationals"), LiteralValue(Rational(2, 1)))
    _statement(d, profile, "sqrt_sq", dag_forall(x, dag_implies(finite(x), pow(sqrt(x), two) == x)))
    # F-1: cosh(x) = (exp(x) + exp(-x)) / 2 for finite x.
    var hyperbolic = times(plus(exp(x), exp(neg(x))), inv(plus(one, one)))
    _statement(d, profile, "cosh_finite_formula", dag_forall(x, dag_implies(finite(x), cosh(x) == hyperbolic)))
    # Endpoint table / docs/examples/scalar/library.md: arctanh(1) = directed positive infinity.
    _statement(d, profile, "arctanh_at_one", arctanh(one) == dinf(one))
    var total = lt(x, y) | ((x == y) | lt(y, x))
    _statement(d, profile, "library.trichotomy_real",
               dag_forall(x, dag_forall(y, dag_implies(real(x) & real(y), total))))


def check_completed_source(d: Session, profile: _DagProfile, names: List[String]) raises:
    var budget = Budget(UInt64.MAX)
    var facts = h2_source_facts(d, profile, 382, budget)
    assert_equal(len(facts), 382)
    assert_equal(len(profile.entries), 7 + 1 + 71 + 8 + 382,
                 "seven foundation roles, carrier, 71 operations, eight axioms and 382 theorem roles")
    var kinds = Dict[UInt32, UInt8]()
    var parameters = Dict[UInt32, Int]()
    # Core names are already in B. Other allowable axiom names are obtained only from checked AXIOM declarations.
    var allowed_axioms = dag_core_declarations(d, budget)
    var expected_axioms: List[String] = ["scalar.G1", "scalar.G2", "scalar.G3", "scalar.G4", "scalar.G5",
                                        "scalar.G6a", "scalar.G7", "scalar.G6b"]
    var new_axioms = List[String]()
    var proven = List[UInt32]()
    var acu = List[UInt32]()
    var literal = List[UInt32]()
    for item in dag_declarations(d, budget):
        kinds[item.decl] = item.kind
        parameters[item.decl] = item.params
        if item.kind == DECL_AXIOM:
            allowed_axioms[item.name] = item.decl
        if d.snapshot_declares(item.decl):
            continue
        if item.kind == DECL_AXIOM:
            new_axioms.append(item.name)
        elif item.kind == DECL_PROVEN:
            proven.append(item.decl)
        elif item.kind == DECL_ACU_OPERATOR:
            acu.append(item.decl)
        elif item.kind == DECL_LITERAL_KIND:
            literal.append(item.decl)
    assert_equal(new_axioms, expected_axioms, "only the eight intended X1 axioms extend B")
    assert_equal(len(proven), 382, "no internal helpers or toy replacements enter the source theorem inventory")
    var scalar = d.import_type(profile.name("carrier"))
    for i in range(len(facts)):
        assert_equal(facts[i][0], names[i])
        var fact = facts[i][1]
        var id = fact.declaration()
        assert_equal(id, proven[i])
        assert_equal(kinds[id], DECL_PROVEN)
        assert_true(not d.snapshot_declares(id))
        assert_true(not fact.imported())
        assert_true(not fact.trusted_class_layer())
        assert_equal(parameters[id], 1 if i < 2 else 0, "the two ite laws retain their generic parameter")
        var args = List[TypeExpr]()
        if i < 2:
            args.append(scalar)
        var cited = d.cite(fact, args)
        assert_equal(len(cited.hypotheses()), 0)
        d._require_step_scope(cited, d.base())
        var self_dependency = False
        for dependency in fact.dependencies():
            assert_true(dependency.cls != DependencyClass.IMPORTED_STATEMENT)
            self_dependency = self_dependency or dependency.declaration == id
            if not d.snapshot_declares(dependency.declaration):
                assert_true(dependency.declaration in kinds, "each post-B dependency is a checked source declaration")
        assert_true(self_dependency)
        for axiom in fact.axioms():
            assert_true(axiom in allowed_axioms, "no unaccounted axiom ancestry")
    assert_equal(len(acu), 2)
    assert_equal(len(literal), 1)
    for i in range(2):
        var binding = dag_acu_binding(d, acu[i], budget)
        assert_true(binding.operator.same_as(d.import_symbol(profile.name("plus" if i == 0 else "times"))))
        assert_true(Bool(binding.unit))
        assert_true(binding.unit.value().same_as(d.import_symbol(profile.name("zero" if i == 0 else "one"))))
        for j in range(8, 14):
            assert_true(facts[j][1].declaration() < acu[i], "all six law facts precede either ACU registration")
    var kind = d.literal_kind_named("scalar.rationals")
    assert_equal(kind.declaration(), literal[0])
    var binding = dag_literal_binding(d, literal[0], budget)
    assert_true(binding.kind.same_as(kind))
    assert_equal(binding.implementation, LiteralImpl.EXACT_RATIONAL.code)
    assert_equal(binding.base, NONE)
    assert_true(binding.carrier.same_as(scalar))
    assert_true(Bool(binding.domain))
    assert_true(binding.domain.value().same_as(d.import_symbol(profile.name("real"))))
    var roles: List[String] = ["zero", "one", "plus", "times", "neg", "inv", "pow", "integer", "lt", "le"]
    assert_equal(len(binding.operations), len(roles))
    for i in range(len(roles)):
        assert_equal(binding.operations[i][0], i)
        assert_true(binding.operations[i][1].same_as(d.import_symbol(profile.name(roles[i]))))
    # The stock kind producer submits R1..R7/O1..O7/F1..F2/E1..E4/P1..P4 in that order; its checked schemas bind
    # those providers. Verify the independent old names and publication order across all 24 laws and ten powers.
    for i in range(26, 60):
        assert_true(facts[i][1].declaration() < literal[0])
    assert_true(literal[0] < facts[60][1].declaration())
    assert_true("poly.peval" not in profile.roles)


def check_elementary_definitions(profile: _DagProfile, before: Int) raises:
    var definitions = _elementary_names()
    assert_equal(len(definitions), 24)
    var cuts = _cut_names()
    assert_equal(len(cuts), 14)
    for cut in cuts:
        definitions.append(String("offcut_", cut))
    assert_equal(len(profile.entries), before + 38)
    for i in range(len(definitions)):
        ref entry = profile.entries[before + i]
        assert_equal(entry.name, String("scalar.", definitions[i]))
        assert_equal(profile.roles[definitions[i]], before + i)
        assert_true(Bool(entry.fact))
        _ = entry.fact.value().declaration()
