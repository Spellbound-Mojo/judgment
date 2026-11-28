"""Live-session Scalar theorem indexes and complete theorem results (G6, G9).

These private consumers index already checked facts; they construct no mathematical law or declaration. Success
keeps the store's opened variables, frames and guard receipts in the caller's live session. Failure rolls back a
public session snapshot and discards the unpublished local result. No child transaction is committed and no session
is sealed: either would invalidate the store's unretained frames. The new private entry points therefore require a
site at which Session.snapshot is supported. They impose no restriction on an existing public builder signature.
"""
from std.collections import Dict
from judgment_shell import (
    DeclInfo, DependencyClass, Fact, LawBundle, LibError, LibErrorKind, Session, Step, TermView, TheoremId, TheoremStore,
    declarations, view,
)
from termbank import Budget
from termbank.dag import DECL_DEFINITION, DECL_PROVEN
from ._dag_classical import _DagProfile, _charge
from ._dag_domains import _domain_names
from ._dag_elementary_axes import _axis_names
from ._dag_elementary_endpoints import _endpoint_names
from ._dag_elementary_quadrants import _quadrant_names
from ._dag_library_bundles import _dag_law_bundles
from ._dag_library_derivations import _library_names
from ._dag_x2 import _acu_law_names, _literal_law_names, _x2_theorem_names
from ._dag_x3_recipes import _x3_names
from ._dag_x4_recipes import _x4_names

comptime _WORK = "Scalar library result work: "
"""Before the bank's error when the caller's allowance runs out."""


def _name_charge(mut budget: Budget, name: String, copies: Int) raises LibError:
    # Fixed, caller-chosen repetitions avoid overflowing an aggregate byte count for an arbitrary input name.
    for _ in range(copies):
        _charge(budget, UInt64(name.byte_length()), _WORK)


@fieldwise_init
struct _DagLibraryResult(Movable):
    """A store and its ordered names/groups, valid only in the original live session and surviving workspace rows.

    A prefix index has no bundles. The complete-profile entry point supplies two validated bundles, or three with
    the polynomial extension. Reopening/sealing/retaining this object is not an owning public-profile interface.
    """

    var store: TheoremStore
    var by_name: List[Tuple[String, TheoremId]]
    var groups: List[Tuple[String, List[TheoremId]]]
    var bundles: List[LawBundle]


def _library_group(name: String) -> Int:
    # The priority is significant: e.g. finite_R precedes domains and infinity precedes trig.
    if name.startswith("finite_R") or name.startswith("literal_"):
        return 7
    if "infinity" in name or "infinite" in name:
        return 3
    if name.startswith("lt_") or name.startswith("le_") or name == "trichotomy_real":
        return 1
    if name.startswith("exp_") or name.startswith("log_"):
        return 5
    if name.startswith("pow_") or name.startswith("sqrt") or name.startswith("surd"):
        return 4
    for prefix in ["sin", "cos", "tan", "cot", "sec", "csc", "arc"]:
        if name.startswith(prefix):
            return 6
    for prefix in ["real_", "integer_", "rational_", "nat0_", "finite_", "positive_", "nonnegative_"]:
        if name.startswith(prefix):
            return 2
    return 8 if name.startswith("eval_") else 0


@fieldwise_init
struct _LibraryCatalog(Movable):
    var entries: List[DeclInfo]
    var positions: Dict[UInt32, Int]


def _catalog(d: Session, mut budget: Budget) raises LibError -> _LibraryCatalog:
    var listed = declarations(d, budget)
    _charge(budget, UInt64(len(listed)), _WORK)
    var positions = Dict[UInt32, Int]()
    for i in range(len(listed)):
        _charge(budget, context=_WORK)
        positions[listed[i].decl] = i
    return _LibraryCatalog(listed^, positions^)


def _checked_fact(d: Session, fact: Fact, catalog: _LibraryCatalog,
                   mut budget: Budget) raises LibError:
    _charge(budget, context=_WORK)
    _ = d.cite(fact)  # Checks the exact owner/generation, including unused supplied facts and explicit headers.
    var info = catalog.positions.get(fact.declaration())
    if not info or catalog.entries[info.value()].kind != DECL_PROVEN:
        raise LibError(LibErrorKind.SHAPE, "a Scalar library entry must be a checked Proven fact")
    if fact.trusted_class_layer():
        raise LibError(LibErrorKind.SHAPE, "a Scalar library entry uses a trusted class layer")
    for dependency in fact.dependencies():
        _charge(budget, context=_WORK)
        if dependency.cls == DependencyClass.IMPORTED_STATEMENT:
            raise LibError(LibErrorKind.SHAPE, "a Scalar library entry uses a statement-only import")


def _index(d: Session, entries: List[Tuple[String, Fact]], catalog: _LibraryCatalog,
            mut budget: Budget) raises LibError -> _DagLibraryResult:
    var seen = Dict[String, Bool]()
    for pair in entries:
        _name_charge(budget, pair[0], 4)
        _charge(budget, context=_WORK)
        if not pair[0].byte_length() or pair[0] in seen:
            raise LibError(LibErrorKind.SHAPE, "Scalar library names must be distinct and nonempty")
        seen[pair[0]] = True
        _checked_fact(d, pair[1], catalog, budget)
    _charge(budget, 9 * 32 + UInt64(len(entries)), _WORK)
    var groups = List[Tuple[String, List[TheoremId]]]()
    for name in ["arithmetic", "order", "domains", "infinity", "powers", "exp-log", "trig",
                 "law-adapters", "polynomials"]:
        groups.append((String(name), List[TheoremId]()))
    var store = TheoremStore(d)
    var by_name = List[Tuple[String, TheoremId]]()
    for pair in entries:
        # Pay the bounded number of group-name comparisons and each owned label copy before either operation.
        _name_charge(budget, pair[0], 32)
        _charge(budget, 3, _WORK)
        var group = _library_group(pair[0])
        var id: TheoremId
        try:
            id = store.register(d, pair[1], Optional[Step](None), budget)
        except e:
            e.message = String("indexing Scalar library entry ", len(by_name), ": ", e.message)
            raise e^
        by_name.append((pair[0].copy(), id))
        groups[group][1].append(id)
    try:
        _charge(budget, context=_WORK)
    except e:
        e.message = String("finishing the Scalar library index: ", e.message)
        raise e^
    return _DagLibraryResult(store^, by_name^, groups^, List[LawBundle]())


def _dag_index_scalar_facts(d: Session, entries: List[Tuple[String, Fact]],
                            mut budget: Budget) raises LibError -> _DagLibraryResult:
    """Index an explicit ordered checked prefix, atomically, without claiming a complete Scalar inventory.

    Requires the public snapshot boundary (in particular, no open transaction). All input facts predate the call;
    they are borrowed and never replaced. A rollback below success invalidates the result's opened store handles.
    """
    _charge(budget, context=_WORK)
    var mark = d.snapshot()
    try:
        var catalog = _catalog(d, budget)
        return _index(d, entries, catalog, budget)
    except e:
        d.rollback(mark)
        raise e^


def _profile_names(mut budget: Budget) raises LibError -> List[String]:
    # Stock bounded inventories; reserve both their intermediate lists and the final owned names before building.
    _charge(budget, 2 * 343 * 65, _WORK)
    var names = _x2_theorem_names()
    names.extend(_acu_law_names())
    names.extend(_domain_names())
    names.extend(_literal_law_names())
    names.extend(_x3_names())
    names.extend(_x4_names())
    names.extend(_axis_names())
    names.extend(_quadrant_names())
    names.extend(_endpoint_names())
    if len(names) != 343:
        raise LibError(LibErrorKind.SHAPE, "the Scalar profile theorem inventory changed")
    return names^


def _profile(d: Session, profile: _DagProfile, catalog: _LibraryCatalog,
              mut budget: Budget) raises LibError:
    _charge(budget, UInt64(len(profile.entries)), _WORK)
    _charge(budget, UInt64(len(profile.roles)), _WORK)
    _charge(budget, UInt64(len(profile.order)), _WORK)
    if len(profile.entries) != len(profile.roles) or len(profile.entries) != len(profile.order):
        raise LibError(LibErrorKind.SHAPE, "the Scalar profile tables disagree")
    var seen = Dict[Int, Bool]()
    for role in profile.roles.items():
        _name_charge(budget, role.key, 2)
        _charge(budget, 32, _WORK)
        if role.value < 0 or role.value >= len(profile.entries) or role.value in seen:
            raise LibError(LibErrorKind.SHAPE, "the Scalar profile has invalid role positions")
        seen[role.value] = True
        var foundation = role.key == "epsilon" or role.key == "excluded_middle" or role.key == "funext" or (
            role.key == "choice" or role.key == "ind" or role.key == "successor" or role.key == "infinity")
        var expected = String("scalar.Scalar") if role.key == "carrier" else String(
            "classical." if foundation else "scalar.", role.key)
        if profile.entries[role.value].name != expected:
            raise LibError(LibErrorKind.SHAPE, "a Scalar profile role names another declaration")
    for i in range(len(profile.entries)):
        ref entry = profile.entries[i]
        _charge(budget, UInt64(entry.name.byte_length()) + UInt64(profile.order[i].byte_length()) + 1, _WORK)
        if entry.name != profile.order[i] or Int(Bool(entry.expr)) + Int(Bool(entry.type_)) + Int(Bool(entry.fact)) != 1:
            raise LibError(LibErrorKind.SHAPE, "a Scalar profile entry has inconsistent name or handle kind")
        entry.check()
        if entry.expr:
            var value = entry.expr.value()
            var viewed = view(d, value, budget)
            if viewed.kind() != TermView.CONSTANT:
                raise LibError(LibErrorKind.SHAPE, "a Scalar operation must be a constant")
            _charge(budget, UInt64(len(viewed.constant()[1])) + UInt64(entry.name.byte_length()) + 1, _WORK)
            if not d.import_symbol(entry.name, viewed.constant()[1]).same_as(value):
                raise LibError(LibErrorKind.SHAPE, "a Scalar operation name disagrees with its captured handle")
        elif entry.type_:
            if not d.import_type(entry.name).same_as(entry.type_.value()):
                raise LibError(LibErrorKind.SHAPE, "a Scalar carrier name disagrees with its captured handle")
        else:
            var fact = entry.fact.value()
            _ = d.cite(fact)
            var info = catalog.positions.get(fact.declaration())
            if not info or catalog.entries[info.value()].name != entry.name:
                raise LibError(LibErrorKind.SHAPE, "a Scalar fact name disagrees with its captured handle")
            if catalog.entries[info.value()].kind != DECL_DEFINITION:
                if d.fact(entry.name).declaration() != fact.declaration():
                    raise LibError(LibErrorKind.SHAPE, "a Scalar fact lookup disagrees with its captured handle")


def _named_fact(profile: _DagProfile, role: String) raises LibError -> Fact:
    var found = profile.roles.get(role)
    if not found:
        raise LibError(LibErrorKind.NO_MATCH, String("missing Scalar library theorem: ", role))
    ref entry = profile.entries[found.value()]  # The complete table was validated before this lookup.
    if not entry.fact:
        raise LibError(LibErrorKind.SHAPE, "a Scalar theorem role must contain a fact")
    return entry.fact.value()


def _entries(profile: _DagProfile, catalog: _LibraryCatalog,
              mut budget: Budget) raises LibError -> List[Tuple[String, Fact]]:
    var result = List[Tuple[String, Fact]]()
    var names = _profile_names(budget)
    for name in names:
        _charge(budget, 2 * UInt64(name.byte_length()) + 1, _WORK)
        result.append((name.copy(), _named_fact(profile, name)))
    var poly = "poly.peval" in profile.roles
    if poly:
        for entry in profile.entries:
            _charge(budget, 2 * UInt64(entry.name.byte_length()) + 1, _WORK)
            if not entry.name.startswith("scalar.poly.") or not entry.fact:
                continue
            var info = catalog.positions.get(entry.fact.value().declaration())
            if info and catalog.entries[info.value()].kind == DECL_PROVEN:
                result.append((String(entry.name.removeprefix("scalar.poly.")), entry.fact.value()))
    _charge(budget, 2 * 40 * 65, _WORK)
    var library = _library_names(poly)
    for name in library:
        _charge(budget, 3 * UInt64(name.byte_length()) + 16, _WORK)
        result.append((name.copy(), _named_fact(profile, String("library.", name))))
    return result^


def _dag_library_result(d: Session, profile: _DagProfile,
                        mut budget: Budget) raises LibError -> _DagLibraryResult:
    """Assemble a completed profile's index, exact groups, and validated law bundles.

    The caller must already have built all mathematical declarations, including the optional polynomial extension
    and the associated additional library law. This helper neither fills missing proofs nor substitutes a shorter prefix. Its supported
    public snapshot/rollback boundary and live-session lifetime are the same as _dag_index_scalar_facts.
    """
    _charge(budget, context=_WORK)
    var mark = d.snapshot()
    try:
        var catalog = _catalog(d, budget)
        _profile(d, profile, catalog, budget)
        var entries = _entries(profile, catalog, budget)
        var result = _index(d, entries, catalog, budget)
        # The stock bundle assembler builds fixed schema/role tables and copies only these authenticated short
        # role names. Reserve their temporary and retained slots/labels before entering it; its semantic walks
        # and checked construction continue to charge the shared caller/session allowances themselves.
        _charge(budget, 3 * 128 * 65, _WORK)
        result.bundles = _dag_law_bundles(d, profile, budget)
        return result^
    except e:
        d.rollback(mark)
        raise e^
