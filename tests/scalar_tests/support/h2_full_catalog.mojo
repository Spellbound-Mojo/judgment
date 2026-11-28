"""H-2's exact source index and atomic checked publication, without Store or model admission.

The index is the old builder/library order: 343 profile laws and 39 non-polynomial X6 laws. Definition equations,
Scalar axioms and internal quadrant helpers are not indexed. Toy callers can exercise publication, but their
checked propositions do not qualify the genuine source recipes or any target interpretation.
"""
from std.collections import Dict
from judgment_shell import (
    Fact, LibError, LibErrorKind, Session, Step, TermView, declarations as dag_declarations,
    view as dag_view,
)
from judgment_shell._ws_rows import _same
from scalar._dag_classical import _DagProfile, _MAX_TYPE_PARAMS, _abandon, _charge, _import_constant
from scalar._dag_domains import _domain_names
from scalar._dag_elementary_axes import _axis_names
from scalar._dag_elementary_endpoints import _endpoint_names
from scalar._dag_elementary_quadrants import _quadrant_names
from scalar._dag_library_derivations import _library_names
from scalar._dag_x2 import _acu_law_names, _literal_law_names, _x2_theorem_names
from scalar._dag_x3_recipes import _x3_names
from scalar._dag_x4_recipes import _x4_names
from termbank import Budget
from termbank.dag import DECL_DEFINITION, DECL_PROVEN


def h2_source_names(mut budget: Budget) raises LibError -> List[String]:
    # Fixed inventories only, no input-sized work: reserve their list slots and <=64-byte strings before their
    # builders allocate, including the temporary group lists and the final copy. This is not a term-work estimate.
    _charge(budget, 2 * 382 * 65)
    var names = _x2_theorem_names()
    names.extend(_acu_law_names())
    names.extend(_domain_names())
    names.extend(_literal_law_names())
    names.extend(_x3_names())
    names.extend(_x4_names())
    names.extend(_axis_names())
    names.extend(_quadrant_names())
    names.extend(_endpoint_names())
    names.extend(_library_names(False))
    if len(names) != 382:
        raise LibError(LibErrorKind.SHAPE, "H2 source inventory changed")
    var seen = Dict[String, Bool]()
    for name in names:
        _charge(budget, UInt64(name.byte_length()) + 1)
        if name.byte_length() > 64 or name in seen:
            raise LibError(LibErrorKind.SHAPE, "H2 source names are not distinct bounded entries")
        seen[name] = True
    return names^


def h2_source_profile_charge(profile: _DagProfile, mut budget: Budget) raises LibError:
    """Prepay a profile copy/retainer and validate all indices before helper code borrows its entries."""
    _charge(budget, UInt64(len(profile.entries) + len(profile.roles) + len(profile.order)) * 4)
    if len(profile.entries) != len(profile.roles) or len(profile.entries) != len(profile.order):
        raise LibError(LibErrorKind.SHAPE, "H2 source profile has inconsistent tables")
    var seen = Dict[Int, Bool]()
    for item in profile.roles.items():
        _charge(budget, UInt64(item.key.byte_length()) * 2 + 1)
        if item.value < 0 or item.value >= len(profile.entries) or item.value in seen:
            raise LibError(LibErrorKind.SHAPE, "H2 source role has an invalid or duplicate index")
        seen[item.value] = True
    for i in range(len(profile.entries)):
        _charge(budget, UInt64(profile.entries[i].name.byte_length() + profile.order[i].byte_length()) * 2 + 1)
        ref entry = profile.entries[i]
        if Int(Bool(entry.expr)) + Int(Bool(entry.type_)) + Int(Bool(entry.fact)) != 1:
            raise LibError(LibErrorKind.SHAPE, "H2 source role must capture exactly one handle")
        if profile.entries[i].name != profile.order[i]:
            raise LibError(LibErrorKind.SHAPE, "H2 source profile order differs from its captured names")


def _source_facts(d: Session, profile: _DagProfile, count: Int,
                     mut budget: Budget) raises LibError -> List[Tuple[String, Fact]]:
    """Authenticate an exact indexed prefix (60, 61, 343 or 382), preserving captured generic statements.

    No proof citation is needed; checked imports authenticate non-indexed roles in the wrapper's temporary scope.
    Every indexed handle must be live in this owner, match its exact named
    Proven declaration, and occur in both profile and declaration order. Later index entries must be absent.
    This checks the source index only; it does not certify source axioms as target evidence.
    """
    if count != 60 and count != 61 and count != 343 and count != 382:
        raise LibError(LibErrorKind.SHAPE, "H2 source index is not at a continuation boundary")
    h2_source_profile_charge(profile, budget)
    var names = h2_source_names(budget)
    var kinds = Dict[UInt32, UInt8]()
    for declaration in dag_declarations(d, budget):
        _charge(budget)
        kinds[declaration.decl] = declaration.kind
    for item in profile.roles.items():
        _charge(budget, UInt64(item.key.byte_length()) * 2 + 32)
        var foundation = item.key == "epsilon" or item.key == "excluded_middle" or item.key == "funext" or (
            item.key == "choice" or item.key == "ind" or item.key == "successor" or item.key == "infinity")
        var expected = String("scalar.Scalar") if item.key == "carrier" else String(
            "classical." if foundation else "scalar.", item.key)
        if profile.entries[item.value].name != expected:
            raise LibError(LibErrorKind.SHAPE, "an H2 source role names another declaration")
    for entry in profile.entries:
        _charge(budget, UInt64(entry.name.byte_length()) + 1)
        entry.check()
        if entry.expr:
            var expression = entry.expr.value()
            _same(d._state, expression._state)
            var inspected = dag_view(d, expression, budget)
            if inspected.kind() != TermView.CONSTANT:
                raise LibError(LibErrorKind.SHAPE, "an H2 source operation is not a constant")
            if not d.import_symbol(entry.name, inspected.constant()[1]).same_as(expression):
                raise LibError(LibErrorKind.SHAPE, "an H2 source constant name differs from its handle")
        elif entry.type_:
            var kind = entry.type_.value()
            _same(d._state, kind._state)
            if not d.import_type(entry.name).same_as(kind):
                raise LibError(LibErrorKind.SHAPE, "an H2 source type name differs from its handle")
        else:
            var fact = entry.fact.value()
            _same(d._state, fact._state)
            var declared = fact.declaration()
            var kind = kinds.get(declared)
            if not kind:
                raise LibError(LibErrorKind.SHAPE, "an H2 source fact is not a visible declaration")
            if kind.value() == DECL_DEFINITION:
                # Inferred generic definitions can have no explicit Fact header. Use the bounded checked scheme
                # import, preserving the declaration rather than specializing ite to the carrier.
                _charge(budget, UInt64(_MAX_TYPE_PARAMS) + 1)
                var constant = dag_view(d, _import_constant(d, entry.name), budget)
                if constant.kind() != TermView.CONSTANT or constant._constant_id() != declared:
                    raise LibError(LibErrorKind.SHAPE, "an H2 source definition name differs from its equation")
            elif d.fact(entry.name).declaration() != declared:
                raise LibError(LibErrorKind.SHAPE, "an H2 source fact name differs from its handle")
    var out = List[Tuple[String, Fact]]()
    _charge(budget, UInt64(count))
    var previous_entry = -1
    var previous_decl = -1
    for i in range(len(names)):
        _charge(budget, UInt64(names[i].byte_length()) * 4 + 32)
        var role = String("library.", names[i]) if i >= 343 else names[i].copy()
        var found = profile.roles.get(role)
        if i >= count:
            if found:
                raise LibError(LibErrorKind.SHAPE, "H2 source already passed this continuation boundary")
            continue
        if not found:
            raise LibError(LibErrorKind.NO_MATCH, String("missing H2 source theorem: ", role))
        var index = found.value()
        ref entry = profile.entries[index]
        var expected = String("scalar.", role)
        if index <= previous_entry or entry.name != expected or not entry.fact or entry.expr or entry.type_:
            raise LibError(LibErrorKind.SHAPE, "H2 source theorem role/name/order differs")
        var fact = entry.fact.value()
        _same(d._state, fact._state)
        var declaration = fact.declaration()
        var kind = kinds.get(declaration)
        if not kind or kind.value() != DECL_PROVEN or Int(declaration) <= previous_decl:
            raise LibError(LibErrorKind.SHAPE, "H2 source index requires ordered Proven declarations")
        if d.fact(expected).declaration() != declaration:
            raise LibError(LibErrorKind.SHAPE, "H2 source theorem name points to another declaration")
        previous_entry = index
        previous_decl = Int(declaration)
        out.append((names[i], fact))
    return out^


def h2_source_facts(d: Session, profile: _DagProfile, count: Int,
                     mut budget: Budget) raises LibError -> List[Tuple[String, Fact]]:
    """Read an authenticated source prefix without leaving imports or validation caches on either path.

    Returned facts are the original captured handles, which predate this validation scope. Its temporary imports
    are always discarded. This scope also composes inside a genuine source stage's publication transaction.
    """
    var tx = d.transaction()
    try:
        var facts = _source_facts(d, profile, count, budget)
        tx.discard()
        return facts^
    except e:
        raise _abandon(tx, e^)


def h2_publish_source_batch(d: Session, var profile: _DagProfile, names: List[String], steps: List[Step],
                             library: Bool, mut budget: Budget) raises LibError -> _DagProfile:
    """Publish already checked steps in exact order; discard the entire batch on any refusal, including retention.

    The caller owns construction of the steps (the genuine continuation has an outer rollback boundary). No
    statement is inferred from a name, and there is no admission path. The owned profile is returned only on success.
    """
    if len(names) != len(steps):
        raise LibError(LibErrorKind.SHAPE, "H2 source batch has different name and proof counts")
    h2_source_profile_charge(profile, budget)
    _charge(budget, UInt64(len(names)))
    var seen = Dict[String, Bool]()
    for name in names:
        _charge(budget, UInt64(name.byte_length()) + 1)
        if name.byte_length() == 0 or name in seen:
            raise LibError(LibErrorKind.SHAPE, "H2 source batch needs distinct nonempty names")
        seen[name] = True
    var since = len(profile.entries)
    var tx = d.transaction()
    try:
        for i in range(len(names)):
            _charge(budget, UInt64(names[i].byte_length()) * 5 + 48)
            var role = String("library.", names[i]) if library else names[i].copy()
            var name = String("scalar.", role)
            var fact = d.prove_step(name, steps[i])
            profile.record(role, name, fact)
        h2_source_profile_charge(profile, budget)
        profile.commit(tx, since)
        return profile^
    except e:
        raise _abandon(tx, e^)
