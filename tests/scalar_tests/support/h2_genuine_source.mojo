"""The genuine H2 source's missing ten-powers-before-kind stop, without a model or target replay.

The caller's Budget pays for validation, names and profile/staging copies. Existing X3 recipes have no caller
Budget parameter; their checked work uses the session's allowance. This adapter makes no adoption-LIMIT claim.
"""
from std.collections import Dict
from judgment_shell import (
    LibError, LibErrorKind, Session, TermView, acu_binding as dag_acu_binding,
    declarations as dag_declarations, view as dag_view,
)
from judgment_shell._ws_rows import _same
from scalar._dag_classical import _DagProfile, _MAX_TYPE_PARAMS, _abandon, _charge, _import_constant
from scalar._dag_native_proofs import _dag_native_checked
from scalar._dag_proofs import _DagProofs
from scalar._dag_x2 import _x2_literal_kind_into
from scalar._dag_x3_recipes import _dag_x3_proof, _x3_names
from scalar_tests.support.h2_full_catalog import h2_source_facts, h2_source_names, h2_source_profile_charge
from termbank import Budget
from termbank.dag import DECL_ACU_OPERATOR, DECL_DEFINITION, DECL_LITERAL_KIND, DECL_PROVEN


def _before_powers(d: Session, profile: _DagProfile, mut budget: Budget) raises LibError:
    # The shared catalog deliberately accepts only 60/61/343/382. Authenticate this earlier 50-law boundary here.
    h2_source_profile_charge(profile, budget)
    var names = h2_source_names(budget)
    var catalog = dag_declarations(d, budget)
    _charge(budget, UInt64(len(catalog)) * 2)
    var kinds = Dict[UInt32, UInt8]()
    var declared = Dict[String, UInt32]()
    var acu = List[UInt32]()
    for item in catalog:
        _charge(budget, UInt64(item.name.byte_length()) + 1)
        kinds[item.decl] = item.kind
        declared[item.name] = item.decl
        if not d.snapshot_declares(item.decl):
            if item.kind == DECL_LITERAL_KIND:
                raise LibError(LibErrorKind.SHAPE, "H2 power proofs must precede the source literal kind")
            if item.kind == DECL_ACU_OPERATOR:
                _charge(budget)
                acu.append(item.decl)
    _charge(budget, 4 * 16)
    for role in [String("sqrt"), String("surd"), String("sin"), String("poly.peval")]:
        _charge(budget, UInt64(role.byte_length()) + 8)
        if role in profile.roles or String("scalar.", role) in declared:
            raise LibError(LibErrorKind.SHAPE, "H2 power proofs must precede roots and elementary definitions")
    for item in profile.roles.items():
        _charge(budget, UInt64(item.key.byte_length()) * 2 + 32)
        var foundation = item.key == "epsilon" or item.key == "excluded_middle" or item.key == "funext" or (
            item.key == "choice" or item.key == "ind" or item.key == "successor" or item.key == "infinity")
        var expected = String("scalar.Scalar") if item.key == "carrier" else String(
            "classical." if foundation else "scalar.", item.key)
        if profile.entries[item.value].name != expected:
            raise LibError(LibErrorKind.SHAPE, "an H2 power-prefix role names another declaration")
    for entry in profile.entries:
        _charge(budget, UInt64(entry.name.byte_length()) + 1)
        entry.check()
        if entry.expr:
            var expression = entry.expr.value()
            _same(d._state, expression._state)
            var inspected = dag_view(d, expression, budget)
            if inspected.kind() != TermView.CONSTANT or not d.import_symbol(
                entry.name, inspected.constant()[1]).same_as(expression):
                raise LibError(LibErrorKind.SHAPE, "an H2 power-prefix symbol name differs from its handle")
        elif entry.type_:
            var type_ = entry.type_.value()
            _same(d._state, type_._state)
            if not d.import_type(entry.name).same_as(type_):
                raise LibError(LibErrorKind.SHAPE, "an H2 power-prefix type name differs from its handle")
        else:
            var fact = entry.fact.value()
            _same(d._state, fact._state)
            var id = fact.declaration()
            var kind = kinds.get(id)
            if not kind:
                raise LibError(LibErrorKind.SHAPE, "an H2 power-prefix fact is not visible")
            if kind.value() == DECL_DEFINITION:
                _charge(budget, UInt64(_MAX_TYPE_PARAMS) + 1)
                var inspected = dag_view(d, _import_constant(d, entry.name), budget)
                if inspected.kind() != TermView.CONSTANT or inspected._constant_id() != id:
                    raise LibError(LibErrorKind.SHAPE, "an H2 power-prefix definition has another equation")
            elif d.fact(entry.name).declaration() != id:
                raise LibError(LibErrorKind.SHAPE, "an H2 power-prefix fact name differs from its handle")
            _dag_native_checked(fact, entry.name, budget)
    var previous_entry = -1
    var previous_decl = -1
    for i in range(len(names)):
        _charge(budget, UInt64(names[i].byte_length()) * 3 + 32)
        var role = String("library.", names[i]) if i >= 343 else names[i].copy()
        var name = String("scalar.", role)
        var found = profile.roles.get(role)
        if i >= 50:
            if found or name in declared:
                raise LibError(LibErrorKind.SHAPE, "H2 power prefix already contains a later indexed theorem")
            continue
        if not found:
            raise LibError(LibErrorKind.NO_MATCH, String("missing H2 power-prefix theorem: ", role))
        var index = found.value()
        ref entry = profile.entries[index]
        if index <= previous_entry or entry.name != name or not entry.fact:
            raise LibError(LibErrorKind.SHAPE, "H2 power-prefix theorem order or captured role differs")
        var fact = entry.fact.value()
        var id = fact.declaration()
        var kind = kinds.get(id)
        if not kind or kind.value() != DECL_PROVEN or Int(id) <= previous_decl:
            raise LibError(LibErrorKind.SHAPE, "H2 power prefix requires fifty ordered Proven declarations")
        _dag_native_checked(fact, role, budget)
        previous_entry = index
        previous_decl = Int(id)
    if len(acu) != 2:
        raise LibError(LibErrorKind.SHAPE, "H2 power proofs require exactly two source ACU registrations")
    for i in range(2):
        var binding = dag_acu_binding(d, acu[i], budget)
        _charge(budget, 2 * 32)  # the authenticated scalar.plus/zero or scalar.times/one label copies
        var operator = d.import_symbol(profile.name("plus" if i == 0 else "times"))
        var unit = d.import_symbol(profile.name("zero" if i == 0 else "one"))
        if not binding.operator.same_as(operator) or not binding.unit or not binding.unit.value().same_as(unit):
            raise LibError(LibErrorKind.SHAPE, "H2 power-prefix ACU operator or unit differs")


def h2_source_powers_and_kind(d: Session, profile: _DagProfile,
                              mut budget: Budget) raises LibError -> _DagProfile:
    """Top-level, atomic 50-to-60 source continuation; publish ten genuine power proofs before the rational kind.

    The borrowed input survives every refusal. Public rollback also covers validation caches and failures after
    the inner commit, including the final authenticated catalog and kind lookup. No target is accessed.
    """
    var snapshot = d.snapshot()
    try:
        _before_powers(d, profile, budget)
        h2_source_profile_charge(profile, budget)
        var built = profile.copy()
        var since = len(built.entries)
        var tx = d.transaction()
        try:
            _charge(budget, 11 * 65 + 32)
            var names = _x3_names()
            h2_source_profile_charge(built, budget)
            var p = _DagProofs(d, built, "h2.genuine.powers")
            for i in range(10):
                _charge(budget, UInt64(names[i].byte_length()) * 5 + 48)
                var name = String("scalar.", names[i])
                var step = _dag_x3_proof(d, p, i)
                built.record(names[i], name, d.prove_step(name, step))
            # This helper constructs its own _DagProofs and copies the profile before checking the 24 law inputs.
            h2_source_profile_charge(built, budget)
            _charge(budget, 2 * 24 * 65 + 10 * 16)
            _x2_literal_kind_into(d, built)
            h2_source_profile_charge(built, budget)
            built.commit(tx, since)
        except e:
            raise _abandon(tx, e^)
        _ = h2_source_facts(d, built, 60, budget)
        _ = d.literal_kind_named("scalar.rationals")
        return built^
    except e:
        d.rollback(snapshot)
        raise e^
