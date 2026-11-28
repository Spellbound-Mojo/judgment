"""Checked H-8 assembly over an already prepared actual-operation model (G9).

The eight model G providers are checked native theorems, not statements or newly assumed axioms. Six law proofs
precede every law output; both explicit memberships precede either witness output or instance admission. One owning
transaction retains the eight facts and adopts exactly four operation equations, eight theorems and two instances.
The expensive model obligations belong to the caller; this module never repeats their native proof batch.
"""
from std.collections import Dict
from termbank import Budget
from termbank.dag import DECL_DEFINITION, DECL_PROVEN
from judgment_shell import DependencyClass, LibError, LibErrorKind
from judgment_shell import (
    Class as DagClass, Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, TypeConstructor as DagTypeConstructor, Session as _DagSession, arrow as dag_arrow, forall as dag_forall,
)
from judgment_shell import DeclInfo as DagDeclInfo, TermView as DagTermView, declarations as dag_declarations, view as dag_view
from ._dag_acu import _dag_acu_goal, _dag_acu_proof
from ._dag_classical import _DagProfile, _DagRole, _Fresh, _abandon, _charge
from ._dag_class_witness import _dag_class_witness
from ._dag_model_carrier import _DagModelCarrier
from ._dag_model_obligations import _model_targets
from ._dag_native_proofs import (
    _DagNativeProofs, _dag_native_checked, _dag_native_commit, _dag_native_declarations, _dag_native_pair,
    _dag_native_profile,
)
from ._dag_natives import _DagNatives
from ._dag_proofs import _DagProofs
from ._dag_x2 import _acu_law_names
from ._handles import _primitive_names


comptime _CLASSES_PREFIX = "scalar.model.classes."


def _classes_g_names() -> List[String]:
    return ["G1", "G2", "G3", "G4", "G5", "G6a", "G7", "G6b"]


def _classes_no_scalar(axioms: List[String], label: String, mut budget: Budget) raises LibError:
    for name in axioms:
        _charge(budget, UInt64(name.byte_length()) + 1)
        if name.startswith("scalar."):
            raise LibError(LibErrorKind.SHAPE, String(label, " depends on a Scalar axiom: ", name))


def _classes_independent(step: DagStep, constructor: DagTypeConstructor, label: String,
                         mut budget: Budget) raises LibError:
    # Check the transitive checked evidence, not all instances in today's theory or declaration age. Native
    # instances for another constructor remain usable even when they were admitted after this model carrier.
    _charge(budget)
    if step.depends_on_instance_of(constructor):
        raise LibError(LibErrorKind.SHAPE, String(label, " depends on an instance of the model carrier"))


def _classes_fact(d: _DagSession, fact: DagFact, constructor: DagTypeConstructor, label: String,
                  mut budget: Budget) raises LibError:
    var checked = d.cite(fact)
    _dag_native_checked(fact, label, budget)
    _classes_no_scalar(fact.axioms(), label, budget)
    _classes_independent(checked, constructor, label, budget)


def _classes_entry(profile: _DagProfile, role: String) raises LibError -> _DagRole:
    var found = profile.roles.get(role)
    if not found:
        raise LibError(LibErrorKind.NO_MATCH, String("the model records no ", role))
    if found.value() < 0 or found.value() >= len(profile.entries):
        raise LibError(LibErrorKind.SHAPE, "the model role has no entry")
    return profile.entries[found.value()].copy()


def _classes_profile(d: _DagSession, model: _DagModelCarrier, profile: _DagProfile,
                      kinds: Dict[UInt32, DagDeclInfo], mut budget: Budget) raises LibError:
    # Check all entries, including those used only by the other 27 target statement builders. Handle ownership
    # alone does not establish that a separately supplied name will resolve to that handle.
    for entry in profile.entries:
        _charge(budget, UInt64(entry.name.byte_length()) + 1)
        if Int(Bool(entry.expr)) + Int(Bool(entry.type_)) + Int(Bool(entry.fact)) != 1:
            raise LibError(LibErrorKind.SHAPE, "a model role requires exactly one handle")
    for role in profile.roles.items():
        _charge(budget, UInt64(role.key.byte_length()) + 1)
        if role.value < 0 or role.value >= len(profile.entries):
            raise LibError(LibErrorKind.SHAPE, "the model role has no entry")
    _dag_native_profile(d, profile, budget)
    var scalar = model.subset.kind()
    _ = dag_arrow(scalar, d.prop_type())
    _ = d.refl(model.subset.abstraction())
    _ = d.refl(model.subset.representation())
    _ = d.cite(model.subset.abs_rep())
    _ = d.cite(model.subset.rep_abs())
    _ = model.subset.constructor().apply([])
    for definition in [model.fin, model.dir, model.cinf, model.indet]:
        _charge(budget)
        _ = d.refl(definition.symbol())
        _ = d.cite(definition.equation())
    var carrier = _classes_entry(profile, "carrier")
    if not carrier.type_ or not carrier.type_.value().same_as(scalar):
        raise LibError(LibErrorKind.SHAPE, "the profile has another model carrier")
    for entry in profile.entries:
        _charge(budget)
        if entry.type_:
            if not d.import_type(entry.name).same_as(entry.type_.value()):
                raise LibError(LibErrorKind.SHAPE, "a model type name resolves to another handle")
        elif entry.expr:
            var inspected = dag_view(d, entry.expr.value(), budget)
            if inspected.kind() != DagTermView.CONSTANT:
                raise LibError(LibErrorKind.SHAPE, "a model constant role is not a constant")
            ref pair = inspected.constant()
            if not d.import_symbol(entry.name, pair[1]).same_as(entry.expr.value()):
                raise LibError(LibErrorKind.SHAPE, "a model constant name resolves to another handle")
        else:
            var fact = entry.fact.value()
            var info = kinds.get(fact.declaration())
            if not info:
                raise LibError(LibErrorKind.SHAPE, "a model fact has no declaration")
            if info.value().kind == DECL_DEFINITION:
                # Locally authored definitions are not in d.fact's name table. Instantiate their declared symbol,
                # then compare the checked defining declaration. The model's only generic definition is ite.
                _charge(budget, UInt64(info.value().params))
                var args = List[DagType]()
                for _ in range(info.value().params):
                    args.append(scalar)
                var defined = dag_view(d, d.import_symbol(entry.name, args), budget)
                if defined.kind() != DagTermView.CONSTANT or defined._constant_id() != fact.declaration():
                    raise LibError(LibErrorKind.SHAPE, "a model definition name resolves to another equation")
            elif d.fact(entry.name).declaration() != fact.declaration():
                raise LibError(LibErrorKind.SHAPE, "a model fact name resolves to another handle")


def _classes_g(d: _DagSession, model_g: List[Tuple[String, DagFact]], kinds: Dict[UInt32, DagDeclInfo],
                constructor: DagTypeConstructor, mut budget: Budget) raises LibError -> List[String]:
    var roles = _classes_g_names()
    if len(model_g) != len(roles):
        raise LibError(LibErrorKind.SHAPE, "model classes require exactly eight G providers")
    var names = List[String]()
    # Authenticate every provider before target comparison: an unused/last bad provider cannot hide behind an
    # earlier target mismatch or a successful ACU branch. Monomorphic means both stored and explicit headers.
    for i in range(len(roles)):
        _charge(budget, UInt64(model_g[i][0].byte_length()) + 1)
        if model_g[i][0] != roles[i]:
            raise LibError(LibErrorKind.SHAPE, "model G providers must have the exact ordered roles")
        var fact = model_g[i][1]
        _ = d.cite(fact)
        var info = kinds.get(fact.declaration())
        var header = fact.type_params()
        _charge(budget, UInt64(len(header)))
        if not info or info.value().kind != DECL_PROVEN or info.value().params != 0 or len(header) != 0:
            raise LibError(LibErrorKind.SHAPE, "a model G provider must be a monomorphic checked theorem")
        _charge(budget, UInt64(info.value().name.byte_length()) + 1)
        var name = info.value().name
        if d.fact(name).declaration() != fact.declaration():
            raise LibError(LibErrorKind.SHAPE, "a model G name resolves to another provider")
        _classes_fact(d, fact, constructor, "the model G provider", budget)
        names.append(name)
    return names^


def _classes_classical(d: _DagSession, mut adapter: _DagProfile, constructor: DagTypeConstructor,
                        mut budget: Budget) raises LibError:
    for role in [String("choice"), String("excluded_middle")]:
        _charge(budget)
        var name = String("classical.", role)
        var fact = d.fact(name)
        _ = d.cite(fact)
        _classes_fact(d, fact, constructor, "the model class classical provider", budget)
        adapter.record(role, name, fact)


def _classes_adapter(d: _DagSession, profile: _DagProfile, model_g: List[Tuple[String, DagFact]],
                      names: List[String], constructor: DagTypeConstructor,
                      mut budget: Budget) raises LibError -> _DagProfile:
    var adapter = _DagProfile()
    var roles = _primitive_names()
    roles.append("carrier")
    roles.extend(["nat0", "integer", "ite", "re", "im", "conj", "abs2", "pi"])
    for role in roles:
        _charge(budget)
        adapter._add(role, _classes_entry(profile, role))
    for i in range(len(model_g)):
        _charge(budget)
        adapter.record(model_g[i][0], names[i], model_g[i][1])
    _classes_classical(d, adapter, constructor, budget)
    return adapter^


def _classes_step(d: _DagSession, frame: DagFrame, step: DagStep, constructor: DagTypeConstructor,
                   label: String, mut budget: Budget) raises LibError:
    _charge(budget)
    d._require_step_scope(step, frame)
    if len(step.hypotheses()) != 0:
        raise LibError(LibErrorKind.SHAPE, String(label, " is not closed"))
    for dependency in step.dependencies():
        _charge(budget)
        if dependency.cls == DependencyClass.IMPORTED_STATEMENT:
            raise LibError(LibErrorKind.SHAPE, String(label, " uses an imported statement"))
    _classes_no_scalar(step.axioms(), label, budget)
    _classes_independent(step, constructor, label, budget)


def _dag_admit_model_classes(d: _DagSession, model: _DagModelCarrier, profile: _DagProfile,
                             natives: _DagNatives, model_g: List[Tuple[String, DagFact]],
                             mut budget: Budget) raises LibError -> _DagNativeProofs:
    """Admit the two native commutative monoids from checked model G proofs, atomically.

    Returns eight retained facts, in six-law/two-membership order. The borrowed model/profile are unchanged.
    The caller must retain these facts again if it later commits an enclosing transaction. Caller allowance pays
    for assembly; ACU proof construction additionally uses the session allowance. Neither is implicit evidence.
    """
    _charge(budget)
    var tx = d.transaction()
    try:
        _charge(budget, 8)
        var reserved = List[String]()
        var outputs = _acu_law_names()
        outputs.extend(["comm_monoid_add", "comm_monoid_mult"])
        for name in outputs:
            reserved.append(String(_CLASSES_PREFIX, name))
        var kinds = Dict[UInt32, DagDeclInfo]()
        for declaration in dag_declarations(d, budget):
            _charge(budget, UInt64(declaration.name.byte_length()) + 1)
            if declaration.name in reserved:
                # Only the eight publication names must be fresh; unrelated names in this namespace are harmless.
                raise LibError(LibErrorKind.SHAPE, "a model class output name is already declared")
            kinds[declaration.decl] = declaration.copy()
        _classes_profile(d, model, profile, kinds, budget)
        var constructor = model.subset.constructor()
        var names = _classes_g(d, model_g, kinds, constructor, budget)
        var adapter = _classes_adapter(d, profile, model_g, names, constructor, budget)
        var scalar = model.subset.kind()
        var native_roles: List[String] = ["Groups.plus_class.plus", "Groups.zero_class.zero",
                                           "Groups.times_class.times", "Groups.one_class.one"]
        var bodies: List[String] = ["plus", "zero", "times", "one"]
        var formals = List[DagExpr]()
        var actual = List[DagExpr]()
        var classes = List[DagClass]()
        for i in range(4):
            _charge(budget)
            formals.append(d._import_formal_overloaded(natives.full("constant", native_roles[i])))
            actual.append(d.import_symbol(profile.name(bodies[i])))
        for role in [String("Groups.comm_monoid_add"), String("Groups.comm_monoid_mult")]:
            _charge(budget)
            var class_ = d.import_class(natives.full("class", role))
            _ = d.refl(class_.membership(scalar))
            classes.append(class_)
        var targets = _model_targets(d, profile)
        if len(targets) != 35:
            raise LibError(LibErrorKind.SHAPE, "the prepared model has another target inventory")
        for i in range(8):
            _charge(budget)
            if targets[i][0] != model_g[i][0]:
                raise LibError(LibErrorKind.SHAPE, "the model G target order changed")
            _ = _dag_native_pair(d, targets[i][1], d.cite(model_g[i][1]), targets[i][0], budget)
        # Four opaque operation definitions; no natural power, ACU registration or literal kind is introduced.
        var operations = List[Tuple[DagExpr, DagFact]]()
        for i in range(4):
            _charge(budget)
            var equation = d.instance_definition(formals[i], [scalar], actual[i])
            operations.append((d.import_symbol(natives.full("constant", native_roles[i]), [scalar]), equation))
        var law_frame = d.base()
        var proofs = _DagProofs(d, adapter, "scalar.model.classes.proof")
        var fresh = _Fresh("scalar.model.classes.target")
        var law_names = _acu_law_names()
        var law_targets = List[Tuple[String, DagExpr]]()
        var law_steps = List[DagStep]()
        for kind in range(6):
            _charge(budget)
            var variables = List[DagExpr]()
            for i in range(3 - kind % 3):
                variables.append(fresh(d, String("x", i), scalar))
            var target = _dag_acu_goal(proofs.s, kind, variables)
            for i in range(len(variables) - 1, -1, -1):
                target = dag_forall(variables[i], target)
            var step = _dag_acu_proof(d, proofs, kind)
            _classes_step(d, law_frame, step, constructor, law_names[kind], budget)
            law_targets.append((law_names[kind], target))
            law_steps.append(step)
        var laws = _dag_native_declarations(d, law_targets, law_steps, _CLASSES_PREFIX, "model class law", budget)
        for fact in laws:
            _classes_fact(d, fact, constructor, "the completed model class law", budget)
        var witness_frame = d.base()
        var witness_names: List[String] = ["comm_monoid_add", "comm_monoid_mult"]
        var witness_targets = List[Tuple[String, DagExpr]]()
        var witness_steps = List[DagStep]()
        for i in range(2):
            _charge(budget)
            var step = _dag_class_witness(d, witness_frame, scalar, classes[i], laws, operations, budget)
            _classes_step(d, witness_frame, step, constructor, witness_names[i], budget)
            witness_targets.append((witness_names[i], classes[i].membership(scalar)))
            witness_steps.append(step)
        var witnesses = _dag_native_declarations(d, witness_targets, witness_steps, _CLASSES_PREFIX,
                                                  "model class witness", budget)
        for fact in witnesses:
            _classes_fact(d, fact, constructor, "the completed model class witness", budget)
        for i in range(2):
            _charge(budget)
            d.instance(constructor, List[List[DagClass]](), classes[i], witnesses[i])
        _charge(budget, 24)
        var output_names = law_names.copy()
        output_names.extend(witness_names.copy())
        var facts = laws.copy()
        facts.extend(witnesses.copy())
        var groups: List[Tuple[String, List[String]]] = [("class-laws", law_names.copy()),
                                                       ("class-instances", witness_names.copy())]
        return _dag_native_commit(tx, output_names, facts, groups^)
    except e:
        raise _abandon(tx, e^)
