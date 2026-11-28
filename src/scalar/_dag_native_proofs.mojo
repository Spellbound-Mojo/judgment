"""Shared checked native admission for bridge and analysis facts, committed atomically (G9).

Family wrappers own the transaction from target preparation through retention. Sources and transport evidence are
captured first; every proof step is constructed and checked before any result declaration is introduced. Thus the
analysis proofs cannot see their own or an earlier result of this batch. Proof rows are the recipes.
"""
from std.collections import Dict
from termbank import Budget
from termbank.dag import DECL_PROVEN
from judgment_shell import DependencyClass, LibError, LibErrorKind
from judgment_shell import (
    Expr as DagExpr, Fact as DagFact, Step as DagStep, Transaction as DagTransaction, Session as _DagSession, arrow as dag_arrow,
)
from judgment_shell import move_to as _move_to
from judgment_shell import declarations as dag_declarations
from ._dag_classical import _DagProfile, _abandon, _charge
from ._dag_model_carrier import _DagModelCarrier
from ._dag_model_proofs import (
    _DagModelTransport, _dag_model_definitions, _dag_model_helpers, _dag_model_proof, _dag_native_aliases,
    _dag_type_premise, _staged,
)


@fieldwise_init
struct _DagNativeProofs(Copyable, Movable):
    """Retained checked facts in target order, with plain ordered group names; no theorem index."""
    var by_name: List[Tuple[String, DagFact]]
    var groups: List[Tuple[String, List[String]]]


def _dag_native_profile(d: _DagSession, profile: _DagProfile, mut budget: Budget) raises LibError:
    # The unfolding collector reads names. Check the captured handles before a stale/foreign role can resolve a
    # namesake. Public session operations validate both owner and generation.
    for entry in profile.entries:
        _charge(budget)
        entry.check()
        if entry.expr:
            _ = d.refl(entry.expr.value())
        elif entry.type_:
            _ = dag_arrow(entry.type_.value(), d.prop_type())
        else:
            _ = d.cite(entry.fact.value())


def _dag_native_checked(fact: DagFact, label: String, mut budget: Budget) raises LibError:
    for dependency in fact.dependencies():
        _charge(budget)
        if dependency.cls == DependencyClass.IMPORTED_STATEMENT:
            raise LibError(LibErrorKind.SHAPE, String(label, " uses a trusted statement"))
    if fact.trusted_class_layer():
        raise LibError(LibErrorKind.SHAPE, String(label, " uses a trusted class layer"))


def _dag_native_names(targets: List[Tuple[String, DagExpr]], mut budget: Budget) raises LibError -> List[String]:
    _charge(budget, UInt64(len(targets)))
    var names = List[String]()
    var seen = Dict[String, Bool]()
    for target in targets:
        _charge(budget, UInt64(target[0].byte_length()) + 1)
        if target[0].byte_length() == 0 or target[0] in seen:
            raise LibError(LibErrorKind.SHAPE, "native targets must have distinct nonempty names")
        seen[target[0]] = True
        names.append(target[0])
    return names^


def _dag_native_sources(d: _DagSession, names: List[String], roots: Dict[String, String], alias_prefix: String,
                        mut budget: Budget) raises LibError -> List[DagFact]:
    """Resolve the entire ordered root set before outputs exist; no target statement supplies evidence."""
    _charge(budget, UInt64(len(names)))
    if len(roots) != len(names):
        raise LibError(LibErrorKind.SHAPE, String("native admission requires exactly ", len(names), " roots"))
    var seen = Dict[String, Bool]()
    for name in names:
        _charge(budget, UInt64(name.byte_length()) + 1)
        if name.byte_length() == 0 or name in seen:
            raise LibError(LibErrorKind.SHAPE, "native source targets must have distinct nonempty names")
        seen[name] = True
    var kinds = Dict[UInt32, UInt8]()
    for declaration in dag_declarations(d, budget):
        kinds[declaration.decl] = declaration.kind
    var facts = List[DagFact]()
    for name in names:
        var alias = String(alias_prefix, name)
        var source = roots.get(alias)
        if not source:
            raise LibError(LibErrorKind.NO_MATCH, String("native admission requires the checked root ", alias))
        var fact = d.fact(source.value())
        var kind = kinds.get(fact.declaration())
        if not kind or kind.value() != DECL_PROVEN:
            raise LibError(LibErrorKind.SHAPE, String("the native root ", alias, " is not a checked theorem"))
        _dag_native_checked(fact, String("the native root ", alias), budget)
        facts.append(fact)
    return facts^


def _dag_native_environment(d: _DagSession, model: _DagModelCarrier, profile: _DagProfile, sources: List[DagFact],
                            extra_definitions: List[DagExpr], mut budget: Budget) raises LibError -> _DagModelTransport:
    var scalar = model.subset.kind()
    var definitions = _dag_model_definitions(d, model, profile, scalar, budget)
    _charge(budget, UInt64(len(extra_definitions)))
    for definition in extra_definitions:
        definitions.append(definition)
    var helpers = _dag_model_helpers(d, sources, budget)
    var premise = _dag_type_premise(d, scalar)
    return _dag_native_aliases(d, helpers, definitions^, d.fact("classical.funext"), premise, budget)


def _dag_native_pair(d: _DagSession, target: DagExpr, step: DagStep, label: String,
                     mut budget: Budget) raises LibError -> DagStep:
    # Node identity is meaningful only after checked owner/generation validation on both operands.
    _charge(budget)
    var checked = d.lift(step)
    _ = d.refl(target)
    if checked.statement().node() != target.node():
        raise LibError(LibErrorKind.NO_MATCH, String(label, " does not prove the exact target"))
    if len(checked.hypotheses()) != 0:
        raise LibError(LibErrorKind.SHAPE, String(label, " has undischarged hypotheses"))
    checked = _move_to(d, checked, d.base())
    for dependency in checked.dependencies():
        _charge(budget)
        if dependency.cls == DependencyClass.IMPORTED_STATEMENT:
            raise LibError(LibErrorKind.SHAPE, String(label, " uses a trusted statement"))
    return checked


def _dag_native_steps(d: _DagSession, model: _DagModelCarrier, targets: List[Tuple[String, DagExpr]],
                      sources: List[DagFact], environment: _DagModelTransport, label: String,
                      mut budget: Budget) raises LibError -> List[DagStep]:
    """Construct every exact checked target proof while the input signature contains no result of this batch."""
    if len(targets) != len(sources):
        raise LibError(LibErrorKind.SHAPE, "native targets and sources must have equal lengths")
    _ = _dag_native_names(targets, budget)
    var steps = List[DagStep]()
    for i in range(len(targets)):
        _charge(budget)
        try:
            var proof = _dag_model_proof(d, model, sources[i], targets[i][1], environment, budget)
            steps.append(_dag_native_pair(d, targets[i][1], proof, targets[i][0], budget))
        except e:
            raise _staged(String(label, " ", targets[i][0]), e)
    return steps^


def _dag_native_declarations(d: _DagSession, targets: List[Tuple[String, DagExpr]], steps: List[DagStep],
                             destination_prefix: String, label: String,
                             mut budget: Budget) raises LibError -> List[DagFact]:
    """Preflight every pair, then declare in target order. The caller's transaction owns partial failure."""
    if len(targets) != len(steps):
        raise LibError(LibErrorKind.SHAPE, "native targets and steps must have equal lengths")
    var names = _dag_native_names(targets, budget)
    var checked = List[DagStep]()
    # Check all inputs before the first output: a foreign/stale last pair cannot leave an admitted prefix.
    for i in range(len(targets)):
        checked.append(_dag_native_pair(d, targets[i][1], steps[i], names[i], budget))
    var facts = List[DagFact]()
    for i in range(len(targets)):
        _charge(budget)
        try:
            var fact = d.prove_step(String(destination_prefix, names[i]), checked[i])
            _dag_native_checked(fact, String("the completed ", label, " ", names[i]), budget)
            facts.append(fact)
        except e:
            raise _staged(String(label, " ", names[i]), e)
    return facts^


def _dag_native_commit(tx: DagTransaction, names: List[String], facts: List[DagFact],
                       var groups: List[Tuple[String, List[String]]]) raises LibError -> _DagNativeProofs:
    # The caller supplies its innermost transaction; every refusal abandons that scope, including validation
    # failures before commit starts and adoption failures that already closed it.
    if len(names) != len(facts):
        tx.discard()
        raise LibError(LibErrorKind.SHAPE, "native names and retained facts must have equal lengths")
    var kept: List[DagFact]
    try:
        kept = tx.commit(facts=facts).facts().copy()
    except e:
        raise _abandon(tx, e^)
    var result = List[Tuple[String, DagFact]]()
    for i in range(len(names)):
        result.append((names[i], kept[i]))
    return _DagNativeProofs(result^, groups^)
