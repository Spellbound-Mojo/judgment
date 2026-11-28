"""Checked folding of imported opaque class predicates from captured laws (H-8).

Only proposition heads and conjunctions expose wrappers. Quantified laws stay opaque and are matched after the
explicit operation equations rewrite their native operations. No instance lookup supplies evidence.
"""
from std.collections import Dict
from termbank import Budget
from termbank.dag import DECL_CLASS, DECL_DEFINITION, DECL_INSTANCE_DEFINITION, DECL_OVERLOADED_CONSTANT
from judgment_shell import LibError, LibErrorKind
from judgment_shell import (
    Class as DagClass, Expr as DagExpr, Fact as DagFact, Frame as DagFrame, Step as DagStep, TypeExpr as DagType, Session as _DagSession, lambda_ as dag_lambda,
)
from judgment_shell import transport_fix as dag_transport_fix
from judgment_shell import (
    Equality as DagEquality, apply_equalities, equality as dag_equality, read_equality, reflexivity,
)
from judgment_shell import decide_proposition as dag_decide_proposition
from judgment_shell import TermView as DagTermView, core_declarations as dag_core_declarations, declarations as dag_declarations, view as dag_view
from ._dag_classical import _abandon, _charge
from ._dag_native_proofs import _dag_native_checked

comptime _WORK = "class witness work: "
"""Before the bank's error when the caller's allowance runs out."""


def _class_scope(d: _DagSession, frame: DagFrame, step: DagStep) raises LibError -> DagStep:
    d._require_step_scope(step, frame)
    return step


def _class_closed(d: _DagSession, frame: DagFrame, step: DagStep, mut budget: Budget) raises LibError -> DagStep:
    # LC-21 reads a closed ND judgment as a sequent. Idempotent cut keeps the same conclusion, hypotheses and full
    # dependency/home summary; the checker refuses ND locals or assumptions. Both operands have the same site.
    # The sequent's captured scope depends on that summary, not an unrelated ambient construction rebase.
    _charge(budget, context=_WORK)
    var closed = d.prove_hyp(step, step)
    if len(closed.hypotheses()) != 0:
        raise LibError(LibErrorKind.SHAPE, "a class witness must be closed")
    return _class_scope(d, frame, closed)


@fieldwise_init
struct _ClassDeclaration(ImplicitlyCopyable):
    var kind: UInt8
    var params: Int


def _class_kinds(d: _DagSession, mut budget: Budget) raises LibError -> Dict[UInt32, _ClassDeclaration]:
    var result = Dict[UInt32, _ClassDeclaration]()
    for declaration in dag_declarations(d, budget):
        _charge(budget, context=_WORK)
        result[declaration.decl] = _ClassDeclaration(declaration.kind, declaration.params)
    return result^


def _class_inputs(d: _DagSession, frame: DagFrame, carrier: DagType, laws: List[DagFact],
                  operations: List[Tuple[DagExpr, DagFact]], kinds: Dict[UInt32, _ClassDeclaration],
                  mut budget: Budget) raises LibError -> List[DagStep]:
    var facts = List[DagStep]()
    for law in laws:
        _charge(budget, context=_WORK)
        var cited = _class_scope(d, frame, d.cite(law))
        var info = kinds.get(law.declaration())
        var header = law.type_params()
        _charge(budget, UInt64(len(header)), _WORK)
        if not info or info.value().params != 0 or len(header) != 0:
            raise LibError(LibErrorKind.SHAPE, "class laws must be monomorphic at their carrier")
        _dag_native_checked(law, "the class law", budget)
        # Keep this authenticated closed citation. A later PROVEN provider can have only captured dependencies;
        # RuleUse would require that provider in the old theory, while eagerly moving it imports ambient theory.
        # The decider's checked composition may use a later construction site; _class_closed checks its actual home.
        facts.append(cited)
    var seen = Dict[UInt32, UInt32]()
    for pair in operations:
        _charge(budget, context=_WORK)
        _ = _class_scope(d, frame, d.eq_refl(frame, pair[0]))
        var constant = dag_view(d, pair[0], budget)
        if constant.kind() != DagTermView.CONSTANT:
            raise LibError(LibErrorKind.SHAPE, "a class operation must be a constant at its carrier")
        _charge(budget, UInt64(len(constant.constant()[1])), _WORK)
        var args = constant.constant()[1].copy()
        if len(args) != 1 or not args[0].same_as(carrier):
            raise LibError(LibErrorKind.SHAPE, "a class operation requires exactly its carrier type argument")
        var key = constant._constant_id()
        var key_kind = kinds.get(key)
        var fact = pair[1]
        _ = _class_scope(d, frame, d.cite(fact))
        var declaration = fact.declaration()
        var kind = kinds.get(declaration)
        if not key_kind or key_kind.value().kind != DECL_OVERLOADED_CONSTANT or not kind or (
            kind.value().kind != DECL_INSTANCE_DEFINITION
        ):
            raise LibError(LibErrorKind.SHAPE, "class operations require checked instance-definition equations")
        _dag_native_checked(fact, "the class operation equation", budget)
        var equation = read_equality(_class_scope(d, frame, d.use(frame, fact)))
        if not equation.left.same_as(pair[0]):
            raise LibError(LibErrorKind.SHAPE, "the operation equation defines another constant or carrier")
        var earlier = seen.get(key)
        if earlier and earlier.value() != declaration:
            raise LibError(LibErrorKind.SHAPE, "conflicting class operation equations")
        seen[key] = declaration
    return facts^


def _class_unfold(d: _DagSession, frame: DagFrame, term: DagExpr, head: DagExpr, arguments: List[DagExpr],
                  kinds: Dict[UInt32, _ClassDeclaration], mut budget: Budget) raises LibError -> Optional[DagEquality]:
    var inspected = dag_view(d, head, budget)
    if inspected.kind() != DagTermView.CONSTANT:
        return None
    var declaration = inspected._constant_id()
    var kind = kinds.get(declaration)
    if not kind or (kind.value().kind != DECL_CLASS and kind.value().kind != DECL_DEFINITION):
        return None
    _charge(budget, UInt64(len(inspected.constant()[1])), _WORK)
    var types = inspected.constant()[1].copy()
    var name = inspected.constant_name(budget)
    var proof: DagStep
    if kind.value().kind == DECL_CLASS:
        if len(types) != 1:
            raise LibError(LibErrorKind.SHAPE, "a class predicate has one carrier argument")
        # definition_at rebases to today's base. Checked transport returns this closed equation to the captured
        # theory; its home (the class and type arguments) must already be visible there.
        proof = d.transport(d.import_class(name).definition_at(types[0]), frame, [], [])
    else:
        # Imported ordinary wrappers have checked equations by name. A namesake fact is not their equation.
        var definition = d.fact(name)
        if definition.declaration() != declaration:
            raise LibError(LibErrorKind.SHAPE, "the wrapper's name resolves to another declaration")
        _dag_native_checked(definition, "the class wrapper equation", budget)
        proof = d.use(frame, definition, type_args=types)
    var equation = read_equality(_class_scope(d, frame, proof))
    if not equation.left.same_as(head):
        raise LibError(LibErrorKind.SHAPE, "the wrapper equation has another head")
    var premises = List[DagEquality]()
    for argument in arguments:
        _charge(budget, context=_WORK)
        premises.append(reflexivity(d, frame, argument))
    if len(premises):
        equation = apply_equalities(d, frame, equation, premises, budget)
    equation = dag_equality(d, term, equation.right, equation.proof)
    _ = _class_scope(d, frame, equation.proof)
    return equation


def _class_fold(d: _DagSession, frame: DagFrame, target: DagExpr, facts: List[DagStep],
                operations: List[Tuple[DagExpr, DagFact]], kinds: Dict[UInt32, _ClassDeclaration],
                mut budget: Budget) raises LibError -> DagStep:
    var core = dag_core_declarations(d, budget)
    var conjunction = core.get("core.and")
    if not conjunction:
        raise LibError(LibErrorKind.KERNEL, "the core has no conjunction")
    var logical = Dict[UInt32, Bool]()
    for name in [String("core.True"), "core.False", "core.not", "core.or", "core.imp", "core.iff", "core.eq",
                 "core.forall", "core.exists"]:
        _charge(budget, context=_WORK)
        var found = core.get(name)
        if found:
            logical[found.value()] = True
    var fixed = dag_transport_fix(d, frame, d.prop_type(), budget)
    var identity = dag_lambda(fixed[1], fixed[1])
    var known = Dict[UInt32, DagStep]()
    var unfolding = Dict[UInt32, DagEquality]()
    var joining = Dict[UInt32, Tuple[DagExpr, DagExpr]]()
    _charge(budget, context=_WORK)
    var pending: List[Tuple[DagExpr, Bool]] = [(target, False)]
    # Each iteration consumes a charged pending item; every descent is charged before allocating its continuation.
    # Checked definitions are acyclic; the active tables also reject a repeated unfinished proposition.
    while len(pending):
        _charge(budget, context=_WORK)
        var item = pending.pop()
        var term = item[0]
        var node = term.node()
        if node in known:
            continue
        if item[1]:
            var reduction = unfolding.get(node)
            var proof: DagStep
            if reduction:
                var equation = reduction.value()
                proof = d.eq_subst(identity, d.eq_sym(equation.proof), known.get(equation.right.node()).value())
            else:
                var children = joining.get(node).value()
                proof = d.and_intro(known.get(children[0].node()).value(), known.get(children[1].node()).value())
            known[node] = _class_closed(d, frame, d.convert(proof, term), budget)
            continue
        if node in unfolding or node in joining:
            raise LibError(LibErrorKind.SHAPE, "cyclic class wrapper expansion")
        var decided = dag_decide_proposition(d, frame, term, facts, budget, replacements=operations,
                                             monomorphic=True)
        if decided:
            if not decided.value().positive:
                raise LibError(LibErrorKind.SHAPE, "the supplied laws refute the class obligation")
            known[node] = _class_closed(d, frame, decided.value().proof, budget)
            continue
        var shape = dag_view(d, term, budget)
        var head = term
        var arguments = List[DagExpr]()
        if shape.kind() == DagTermView.APPLY:
            head = shape.apply()[0]
            _charge(budget, UInt64(len(shape.apply()[1])), _WORK)
            arguments = shape.apply()[1].copy()
        var function = dag_view(d, head, budget)
        if function.kind() == DagTermView.CONSTANT:
            var declaration = function._constant_id()
            if declaration == conjunction.value():
                if len(arguments) != 2:
                    raise LibError(LibErrorKind.SHAPE, "a class conjunction requires two propositions")
                _charge(budget, 4, _WORK)
                joining[node] = (arguments[0], arguments[1])
                pending.append((term, True))
                pending.append((arguments[1], False))
                pending.append((arguments[0], False))
                continue
            if declaration not in logical:
                var equation = _class_unfold(d, frame, term, head, arguments, kinds, budget)
                if equation:
                    if equation.value().right.node() == node:
                        raise LibError(LibErrorKind.SHAPE, "class wrapper expansion made no progress")
                    _charge(budget, 3, _WORK)
                    unfolding[node] = equation.value()
                    pending.append((term, True))
                    pending.append((equation.value().right, False))
                    continue
        raise LibError(LibErrorKind.SHAPE, "the supplied laws do not prove the class obligation")
    return known.get(target.node()).value()


def _dag_class_witness(d: _DagSession, frame: DagFrame, carrier: DagType, class_: DagClass,
                       laws: List[DagFact], operations: List[Tuple[DagExpr, DagFact]],
                       mut budget: Budget) raises LibError -> DagStep:
    """Prove the class's explicit membership from laws and checked operation equations, atomically.

    `frame` is captured before instance admission. Every input is authenticated there, including unused laws and
    equations. Imported wrapper equations are reached through their checked proposition heads; locally authored
    definitions are not discovered by constructing private handles. The retained Step has the original membership
    statement and uses no instance lookup. A refusal discards all rows from this attempt and preserves spent work.
    """
    _charge(budget, context=_WORK)
    var tx = d.transaction()
    try:
        var target = class_.membership(carrier)
        _ = _class_scope(d, frame, d.eq_refl(frame, target))
        var kinds = _class_kinds(d, budget)
        var facts = _class_inputs(d, frame, carrier, laws, operations, kinds, budget)
        var result = _class_fold(d, frame, target, facts, operations, kinds, budget)
        _ = _class_scope(d, frame, result)
        try:
            _charge(budget, context=_WORK)
        except e:
            raise LibError(e.kind, String("retaining class witness: ", e.message), e.kernel_kind)
        var retained = tx.commit(steps=[result])
        return retained.steps()[0]
    except e:
        raise _abandon(tx, e^)
