"""Checked images and atomic actual-operation return for positive_infinity only.

No ACU or literal declaration is installed. Alias/image preparation belongs to the caller's setup transaction.
Finite declaration lists bound preparation; all traversals use the caller's Budget and checked library walkers.
"""
from std.collections import Dict
from judgment_shell import (
    Expr, Fact, LibError, LibErrorKind, Session, Snapshot, Step, TermView, Transaction, TypeExpr,
    interpretation_members as dag_interpretation_members, lambda_ as dag_lambda,
    replace_definitions as dag_replace_definitions, shared_base as dag_shared_base, substitute,
    transport_fix as dag_transport_fix, view as dag_view,
)
from judgment_shell._ws_state import _rollback
from judgment_shell._ws_rows import _same
from judgment_store import TypeImage as DagTypeImage, reuse as dag_reuse
from scalar._dag_classical import _DagProfile, _abandon, _charge
from scalar._dag_native_proofs import _dag_native_checked
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR


@fieldwise_init
struct H2Images(Copyable, Movable):
    var constants: List[Tuple[Expr, Expr]]
    var proofs: List[Tuple[Fact, Fact]]
    var types: List[DagTypeImage]
    var backward: List[Tuple[Expr, Fact]]
    var alias_goal: Expr
    var actual_goal: Expr


def h2_retain_images(tx: Transaction, var images: H2Images, mut budget: Budget) raises LibError -> H2Images:
    """Commit model preparation, retaining every target handle and preserving every source slot.

    The caller owns failure cleanup. All vectors and reconstruction work are paid before commit; afterward only
    existing slots receive the checked replacements. No fact is recovered by name or manufactured from row IDs.
    """
    _charge(budget, 4)
    var exprs: List[Expr] = [images.alias_goal, images.actual_goal]
    var facts = List[Fact]()
    var types = List[TypeExpr]()
    for pair in images.constants:
        _charge(budget, 2)
        exprs.append(pair[1])
    for pair in images.proofs:
        _charge(budget, 2)
        facts.append(pair[1])
    for pair in images.backward:
        _charge(budget, 4)
        exprs.append(pair[0])
        facts.append(pair[1])
    for image in images.types:
        _charge(budget, 2)
        for parameter in image.parameters:
            _charge(budget, 2)
            types.append(parameter)
        _charge(budget, 2)
        types.append(image.body)
    var kept = tx.commit(exprs=exprs, types=types, facts=facts)
    var kept_exprs = kept.expressions()
    var kept_facts = kept.facts()
    var kept_types = kept.types()
    images.alias_goal = kept_exprs[0]
    images.actual_goal = kept_exprs[1]
    var e = 2
    var f = 0
    var t = 0
    for i in range(len(images.constants)):
        images.constants[i] = (images.constants[i][0], kept_exprs[e])
        e += 1
    for i in range(len(images.proofs)):
        images.proofs[i] = (images.proofs[i][0], kept_facts[f])
        f += 1
    for i in range(len(images.backward)):
        images.backward[i] = (kept_exprs[e], kept_facts[f])
        e += 1
        f += 1
    for i in range(len(images.types)):
        for j in range(len(images.types[i].parameters)):
            images.types[i].parameters[j] = kept_types[t]
            t += 1
        images.types[i].body = kept_types[t]
        t += 1
    return images^


def _transport(d: Session, step: Step, equations: List[Tuple[Expr, Fact]],
               mut budget: Budget) raises LibError -> Step:
    var frame = d.base()
    var equality = dag_replace_definitions(d, frame, step.statement(), equations, budget)
    var fix = dag_transport_fix(d, frame, d.prop_type(), budget)
    return substitute(d, dag_lambda(fix[1], fix[1]), equality, step)


def h2_definition_equation(d: Session, profile: _DagProfile, role: String, constant: Expr,
                           mut budget: Budget, expected: Optional[UInt32] = None) raises LibError -> Fact:
    """Read a captured definition equation, authenticating its owner/lifetime and exact constant declaration.

    Definitions are not registered by `fact(name)`. The source additionally supplies the declaration enumerated
    by the complete image walk; target definitions are checked against the actual model constant being imaged.
    No named replacement fact or new evidence is created.
    """
    _charge(budget, UInt64(role.byte_length()) + 1)
    var index = profile.roles.get(role)
    if not index:
        raise LibError(LibErrorKind.NO_MATCH, String("missing captured H-2 definition role: ", role))
    if index.value() < 0 or index.value() >= len(profile.entries):
        raise LibError(LibErrorKind.SHAPE, "the captured H-2 definition role has an invalid index")
    ref entry = profile.entries[index.value()]
    if not entry.fact:
        raise LibError(LibErrorKind.SHAPE, "the H-2 definition role does not hold an equation")
    var equation = entry.fact.value()
    _same(d._state, equation._state)
    var declaration = equation.declaration()
    var marks = d._marks()
    try:
        var inspected = dag_view(d, constant, budget)
        _charge(budget)
        if inspected._constant_id() != declaration or (expected and expected.value() != declaration):
            raise LibError(LibErrorKind.SHAPE, "the captured H-2 equation belongs to a different declaration")
    except e:
        _rollback(d._state[], marks)
        raise e^
    return equation


def h2_images(source: Session, target: Session, base: Snapshot, source_profile: _DagProfile, model: _DagProfile,
              mut budget: Budget) raises LibError -> H2Images:
    """Image the complete visible X1/domain signature, with exact checked equation-shaped definition evidence."""
    var limit = dag_shared_base(source, target, base, budget)
    var target_alpha = target.type_var("scalar.ite.a")
    var source_alpha = source.type_var("scalar.ite.a")
    var aliases = Dict[String, Expr]()
    var forward = List[Tuple[Expr, Fact]]()
    var backward = List[Tuple[Expr, Fact]]()
    for entry in model.entries:
        _charge(budget)
        if entry.type_ or not entry.name.startswith("scalar."):
            continue
        entry.check()
        var role = String(entry.name[byte=7:])
        var parameters = List[TypeExpr]()
        if role == "ite":
            parameters.append(target_alpha)
        var actual = target.import_symbol(entry.name, parameters)
        var alias = target.define(String("scalar.model.image.", role), actual, transparent=False)
        var symbol = alias.symbol(parameters)
        aliases[role] = symbol
        backward.append((symbol, alias.equation()))
        var reversed = target.eq_sym(target.cite(alias.equation(), parameters))
        forward.append((actual, target.prove_step(String("scalar.model.to_image.", role), reversed)))
    if len(aliases) != 71:
        raise LibError(LibErrorKind.SHAPE, "H-2 requires the model's 71 operation aliases")
    var constants = List[Tuple[Expr, Expr]]()
    var proofs = List[Tuple[Fact, Fact]]()
    var types = List[DagTypeImage]()
    var axioms = 0
    var definitions = 0
    for declaration in dag_interpretation_members(source, limit, False, budget):
        _charge(budget)
        if declaration.kind == DECL_PROVEN:
            continue
        if declaration.kind == DECL_TYPE_CONSTRUCTOR:
            if declaration.name != "scalar.Scalar" or len(types):
                raise LibError(LibErrorKind.SHAPE, "unexpected source type in the first H-2 slice")
            types.append(DagTypeImage(source.import_type_constructor(declaration.name), [],
                                      target.import_type("scalar.model.Scalar")))
            continue
        if not declaration.name.startswith("scalar."):
            raise LibError(LibErrorKind.SHAPE, "unexpected nonbase source declaration")
        var role = String(declaration.name[byte=7:])
        var parameters = List[TypeExpr]()
        if role == "ite":
            parameters.append(source_alpha)
        if declaration.kind == DECL_CONSTANT or declaration.kind == DECL_DEFINITION:
            var image = aliases.get(role)
            if not image:
                raise LibError(LibErrorKind.NO_MATCH, String("missing model alias for ", role))
            constants.append((source.import_symbol(declaration.name, parameters), image.value()))
        if declaration.kind == DECL_CONSTANT:
            continue
        var evidence: Fact
        var instance = List[TypeExpr]()
        if declaration.kind == DECL_AXIOM:
            axioms += 1
            evidence = target.fact(String("scalar.model.proved.", role))
        elif declaration.kind == DECL_DEFINITION:
            definitions += 1
            var choice = role == "re" or role == "im" or role == "pi"
            if role == "ite":
                instance.append(target_alpha)
            evidence = target.fact(String("scalar.model.proved.", role, "_choice")) if choice else h2_definition_equation(
                target, model, role, target.import_symbol(declaration.name, instance), budget)
        else:
            raise LibError(LibErrorKind.SHAPE, "the first H-2 slice installs no conversion declarations")
        var transported = _transport(target, target.cite(evidence, instance), forward, budget)
        var image = target.prove_step(String("scalar.model.image_proof.", role), transported)
        var original = h2_definition_equation(source, source_profile, role,
            source.import_symbol(declaration.name, parameters), budget, Optional(declaration.decl)) if (
                declaration.kind == DECL_DEFINITION) else source.fact(declaration.name)
        proofs.append((original, image))
    if axioms != 8 or len(types) != 1 or definitions == 0:
        raise LibError(LibErrorKind.SHAPE, "the first H-2 image set must cover all eight X1 axioms and its definitions")
    var one = aliases.get("one").value()
    var infinity = aliases.get("dinf").value()
    var positive = aliases.get("positive").value()
    var actual = target.import_symbol("scalar.positive")(
        target.import_symbol("scalar.dinf")(target.import_symbol("scalar.one")))
    return H2Images(constants^, proofs^, types^, backward^, positive(infinity(one)), actual)


def _actual_only(d: Session, goal: Expr, aliases: List[Tuple[Expr, Fact]],
                 mut budget: Budget) raises LibError:
    # This first result has only constant applications. Distinct checked nodes bound the iterative walk.
    var forbidden = Dict[UInt32, Bool]()
    for alias in aliases:
        _charge(budget)
        forbidden[dag_view(d, alias[0], budget)._constant_id()] = True
    var seen = Dict[UInt32, Bool]()
    var pending: List[Expr] = [goal]
    while len(pending):
        _charge(budget)
        var term = pending.pop()
        if term.node() in seen:
            continue
        seen[term.node()] = True
        var inspected = dag_view(d, term, budget)
        if inspected.kind() == TermView.CONSTANT:
            if inspected._constant_id() in forbidden:
                raise LibError(LibErrorKind.SHAPE, "an operation alias remains in the H-2 conclusion")
        elif inspected.kind() == TermView.APPLY:
            _charge(budget, UInt64(len(inspected.apply()[1])) + 1)
            pending.append(inspected.apply()[0])
            pending.extend(inspected.apply()[1].copy())
        else:
            raise LibError(LibErrorKind.SHAPE, "unexpected syntax in positive_infinity's actual conclusion")


def h2_positive(source: Session, target: Session, base: Snapshot, theorem: Fact,
                images: H2Images, name: String, mut budget: Budget) raises LibError -> Fact:
    """Replay, check the alias result, restore actual operations, then publish atomically; no new trust."""
    var tx = target.transaction()
    var stage = String("replaying H2 positive_infinity")
    var fact: Fact
    try:
        _ = target.refl(images.alias_goal)
        var moved = dag_reuse(source, target, base, theorem, String(name, ".aliases"), images.constants,
                              images.proofs, budget, images.types)
        if moved.statement_node() != images.alias_goal.node():
            raise LibError(LibErrorKind.SHAPE, "the interpreted theorem has a different alias conclusion")
        stage = "restoring H2 positive_infinity"
        var restored = _transport(target, target.cite(moved), images.backward, budget)
        restored = target.convert(restored, images.actual_goal)
        _actual_only(target, restored.statement(), images.backward, budget)
        if len(restored.hypotheses()):
            raise LibError(LibErrorKind.SHAPE, "the restored theorem has hypotheses")
        # Reserve caller work before declaring; all later provenance checks remain inside this transaction.
        _charge(budget)
        fact = target.prove_step(name, restored)
        _dag_native_checked(fact, name, budget)
        for axiom in fact.axioms():
            _charge(budget)
            if axiom.startswith("scalar."):
                raise LibError(LibErrorKind.SHAPE, "a source Scalar axiom survived interpretation")
    except e:
        var failed = _abandon(tx, e^)
        failed.message = String(stage, ": ", failed.message)
        raise failed^
    try:
        return tx.commit(facts=[fact]).facts()[0]
    except e:
        raise _abandon(tx, e^)
