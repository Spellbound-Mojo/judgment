"""Constructive proposition decisions and simplifications over the bank session.

`PropositionDecision`, `decide_proposition` and `simplify_proposition` work over a `Session`, its frames and
steps. Connectives are read through the session's views and recognized by the core's declarations
(`core.not`, `core.and`, `core.or`, `core.eq`, `core.True`, `core.False`); facts are moved into the requested frame
before any shortcut, so every fact is validated even when unused. A fact matches a leaf by conversion without
unfolding, which the kernel decides (a failed conversion is rolled back, G9).
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from termbank import Budget

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_handles import Definition, Expr, Fact, Frame, Step, dag_lambda
from .ws_session import Session
from ._dag_builders import _is_prop
from ._dag_derived import _fresh_var, contradiction_convertible, fresh_name, _lies_under, move_to, not_intro, _propext
from ._dag_equalities import Equality, dag_equality, substitute, symmetric
from ._dag_transport import replace_definitions, unfold_definition
from ._dag_views import TermView, core_declarations, dag_view


comptime _charge = _charge_work["proposition work: ", True]


struct PropositionDecision(ImplicitlyCopyable):
    """A proved truth value, with evidence for the proposition or its negation, as `PropositionDecision`."""

    var positive: Bool
    """True when the evidence proves the proposition; False for its negation."""
    var proof: Step
    """Evidence under the requested frame, retaining only used assumptions."""

    def __init__(out self, positive: Bool, proof: Step):
        """A decision.

        Args:
            positive: Whether the evidence proves the proposition.
            proof: The evidence.
        """
        self.positive = positive
        self.proof = proof


@fieldwise_init
struct _Core(ImplicitlyCopyable):
    var not_: UInt32
    var and_: UInt32
    var or_: UInt32
    var eq: UInt32
    var true_: UInt32
    var false_: UInt32


def _core(d: Session, mut budget: Budget) raises LibError -> _Core:
    var names = core_declarations(d, budget)
    var wanted: List[String] = ["core.not", "core.and", "core.or", "core.eq", "core.True", "core.False"]
    var ids = List[UInt32]()
    for name in wanted:
        var found = names.get(name)
        if not found:
            raise LibError(LibErrorKind.KERNEL, String("the core has no ", name))
        ids.append(found.value())
    return _Core(ids[0], ids[1], ids[2], ids[3], ids[4], ids[5])


def _prepare(d: Session, frame: Frame, proposition: Expr) raises LibError:
    # The proposition is a term under the frame (its locals on the frame's chain), of type Prop.
    _ = d.eq_refl(frame, proposition)
    _lies_under(d, frame, proposition)
    var valid: Bool
    try:
        valid = _is_prop(d, proposition)
    except e:
        raise _kernel_error("typing the proposition: ", e)
    if not valid:
        raise LibError(LibErrorKind.SHAPE, "propositional reasoning expects Prop")


def _shape(d: Session, core: _Core, term: Expr,
           mut budget: Budget) raises LibError -> Tuple[Optional[UInt32], List[Expr]]:
    # The head declaration of a constant or of an application of an unapplied constant; a connective's arguments.
    _charge(budget)
    var declaration: Optional[UInt32] = None
    var arguments = List[Expr]()
    var inspected = dag_view(d, term, budget)
    if inspected.kind() == TermView.CONSTANT:
        declaration = inspected._constant_id()
    elif inspected.kind() == TermView.APPLY:
        var head = dag_view(d, inspected.apply()[0], budget)
        if head.kind() == TermView.CONSTANT:
            declaration = head._constant_id()
    if not declaration:
        return (None, arguments^)
    var k = declaration.value()
    if k != core.not_ and k != core.and_ and k != core.or_ and k != core.eq:
        return (declaration, arguments^)
    var expected = 1 if k == core.not_ else 2
    _charge(budget, UInt64(expected))
    if inspected.kind() != TermView.APPLY or len(inspected.apply()[1]) != expected:
        raise LibError(LibErrorKind.SHAPE, "malformed propositional connective")
    arguments = inspected.apply()[1].copy()
    return (declaration, arguments^)


def _leaf(
    d: Session, core: _Core, frame: Frame, proposition: Expr, facts: Dict[UInt32, Tuple[Int, Step]],
    mut budget: Budget,
) raises LibError -> Optional[PropositionDecision]:
    _charge(budget)
    var yes = facts.get(proposition.node())
    # The caller's first applicable fact wins when contradictory evidence was supplied. The negation is authored only
    # when a fact could state it.
    var no: Optional[Tuple[Int, Step]] = None
    if len(facts) > 0 and (not yes or yes.value()[0] > 0):
        no = facts.get((~proposition).node())
    if yes and (not no or yes.value()[0] < no.value()[0]):
        return PropositionDecision(True, yes.value()[1])
    if no:
        return PropositionDecision(False, no.value()[1])
    var shape = _shape(d, core, proposition, budget)
    if not shape[0]:
        return None
    var k = shape[0].value()
    if k == core.true_:
        return PropositionDecision(True, d.truth(frame))
    if k == core.false_:
        var h = d.assume(frame, proposition)
        return PropositionDecision(False, not_intro(d, h, d.hypothesis(h)))
    if k == core.eq and shape[1][0].node() == shape[1][1].node():
        return PropositionDecision(True, d.eq_refl(frame, shape[1][0]))
    return None


def _join(d: Session, core: _Core, frame: Frame, proposition: Expr, k: UInt32, args: List[Expr],
          known: Dict[UInt32, Optional[PropositionDecision]]) raises LibError -> Optional[PropositionDecision]:
    var a = args[0]
    var left = known.get(a.node()).value()
    if k == core.not_:
        if not left:
            return None
        if not left.value().positive:
            return PropositionDecision(True, left.value().proof)
        var h = d.assume(frame, proposition)
        return PropositionDecision(False, not_intro(d, h, contradiction_convertible(d, d.hypothesis(h),
                                                                                         left.value().proof)))
    var b = args[1]
    var right = known.get(b.node()).value()
    if k == core.and_:
        if left and right and left.value().positive and right.value().positive:
            return PropositionDecision(True, d.and_intro(left.value().proof, right.value().proof))
        if (left and not left.value().positive) or (right and not right.value().positive):
            var use_left = left and not left.value().positive
            var h = d.assume(frame, proposition)
            var premise = d.hypothesis(h)
            var part = d.and_left(premise) if use_left else d.and_right(premise)
            var no = left.value().proof if use_left else right.value().proof
            return PropositionDecision(False, not_intro(d, h, contradiction_convertible(d, no, part)))
        return None
    if left and left.value().positive:
        return PropositionDecision(True, d.or_left(left.value().proof, b))
    if right and right.value().positive:
        return PropositionDecision(True, d.or_right(a, right.value().proof))
    if left and right and not left.value().positive and not right.value().positive:
        var h = d.assume(frame, proposition)
        var ha = d.assume(h, a)
        var hb = d.assume(h, b)
        var pa = contradiction_convertible(d, left.value().proof, d.hypothesis(ha))
        var pb = contradiction_convertible(d, right.value().proof, d.hypothesis(hb))
        var absurd = d.or_elim(d.hypothesis(h), d.imp_intro(ha, pa), d.imp_intro(hb, pb))
        return PropositionDecision(False, not_intro(d, h, absurd))
    return None


def _carry_decision(d: Session, equation: Equality,
                    decision: PropositionDecision) raises LibError -> PropositionDecision:
    # A decision of the equation's right side carried back to its left, through the motive λx. x (or λx. ¬x).
    var backward = symmetric(d, equation)
    var x = _fresh_var(d, "_proposition", d.prop_type())
    var motive = dag_lambda(x, x) if decision.positive else dag_lambda(x, ~x)
    return PropositionDecision(decision.positive, substitute(d, motive, backward, decision.proof))


def _convertible_fact(d: Session, term: Expr, facts: List[Step],
                      mut budget: Budget) raises LibError -> Optional[PropositionDecision]:
    var negative = ~term
    for fact in facts:
        _charge(budget)
        for positive in [True, False]:
            var target = term if positive else negative
            try:
                return PropositionDecision(positive, d.convert(fact, target))
            except e:
                if e.kind != LibErrorKind.KERNEL:
                    raise e^
    return None


def _replacement_decision(d: Session, core: _Core, frame: Frame, term: Expr,
                          equations: List[Tuple[Expr, Fact]], facts: List[Step],
                          indexed: Dict[UInt32, Tuple[Int, Step]], monomorphic: Bool,
                          mut budget: Budget) raises LibError -> Optional[PropositionDecision]:
    var equation = replace_definitions(d, frame, term, equations, budget, monomorphic=monomorphic)
    var decision = _convertible_fact(d, equation.right, facts, budget)
    if not decision:
        decision = _leaf(d, core, frame, equation.right, indexed, budget)
    if decision:
        return _carry_decision(d, equation, decision.value())
    return None


def decide_proposition(session: Session, frame: Frame, proposition: Expr, facts: List[Step], mut budget: Budget,
                       definitions: List[Definition] = List[Definition](),
                       replacements: List[Tuple[Expr, Fact]] = List[Tuple[Expr, Fact]](),
                       monomorphic: Bool = False) raises LibError -> Optional[PropositionDecision]:
    """Attempt bounded propositional decision of `proposition` from `facts`.

    Recognizes supplied facts, `True`, `False`, reflexive equality, and trees of not/and/or. Selected definitions
    unfold at proposition heads; quantified bodies stay opaque. At other leaves, replacement equations apply once
    before conversion-based fact matching. All facts are validated before any shortcut, unused and duplicate ones
    included. The first applicable fact wins; only used evidence contributes assumptions. Traversal is iterative and
    memoized per invocation, with caller-charged work; a conversion attempt is charged one unit, its own work bounded
    by the checker's scratch rather than the budget.

    Args:
        session: Owning session.
        frame: Proof frame.
        proposition: Target proposition.
        facts: Known checked steps.
        budget: Work allowance.
        definitions: Optional definitions to unfold.
        replacements: Optional equation replacements.
        monomorphic: Whether replacement equations are monomorphic.

    Returns:
        Checked `PropositionDecision` or None.

    Raises:
        LibError: `SHAPE` for a non-proposition, a fact under another frame, conflicting replacements or a cyclic
            unfolding; `LIMIT` on exhaustion; `KERNEL` for stale handles or refused rows.
    """
    _charge(budget)
    _prepare(session, frame, proposition)
    var core = _core(session, budget)
    var allowed = Dict[UInt32, Definition]()
    for definition in definitions:
        _charge(budget)
        allowed[definition.equation().declaration()] = definition
    var seen = Dict[UInt32, Fact]()
    for pair in replacements:
        _charge(budget)
        var key = dag_view(session, pair[0], budget)
        if key.kind() != TermView.CONSTANT:
            raise LibError(LibErrorKind.SHAPE, "a replacement names a constant expression")
        var k = key._constant_id()
        var fact = pair[1]
        var earlier = seen.get(k)
        if earlier and (earlier.value().declaration() != fact.declaration() or
                        earlier.value().statement_node() != fact.statement_node()):
            raise LibError(LibErrorKind.SHAPE, "conflicting proposition replacement equations")
        seen[k] = fact
    var indexed = Dict[UInt32, Tuple[Int, Step]]()
    var available = List[Step]()
    for i in range(len(facts)):
        _charge(budget)
        var proof = move_to(session, facts[i], frame)
        available.append(proof)
        var node = proof.statement().node()
        if node not in indexed:
            indexed[node] = (i, proof)
    var transport = len(definitions) > 0 or len(replacements) > 0
    var known = Dict[UInt32, Optional[PropositionDecision]]()
    var reductions = Dict[UInt32, Equality]()
    var stack: List[Tuple[Expr, Bool]] = [(proposition, False)]
    while len(stack):
        _charge(budget)
        var item = stack.pop()
        var term = item[0]
        var node = term.node()
        if node in known:
            continue
        if node in reductions:
            if not item[1]:
                raise LibError(LibErrorKind.SHAPE, "cyclic proposition unfolding")
            var equation = reductions.get(node).value()
            var decision = known.get(equation.right.node()).value()
            known[node] = Optional(_carry_decision(session, equation, decision.value())) if decision else None
            continue
        if not item[1]:
            var leaf: Optional[PropositionDecision] = None
            if transport:
                leaf = _convertible_fact(session, term, available, budget)
            if not leaf:
                leaf = _leaf(session, core, frame, term, indexed, budget)
            if leaf:
                known[node] = leaf
                continue
        var shape = _shape(session, core, term, budget)
        if not shape[0]:
            known[node] = None
            if transport:
                known[node] = _replacement_decision(session, core, frame, term, replacements, available, indexed,
                                                    monomorphic, budget)
            continue
        var k = shape[0].value()
        if k in allowed:
            var equation = unfold_definition(session, frame, term, allowed.get(k).value(), budget)
            if equation.right.node() == node:
                raise LibError(LibErrorKind.SHAPE, "proposition unfolding made no progress")
            reductions[node] = equation
            stack.append((term, True))
            stack.append((equation.right, False))
            continue
        if k != core.not_ and k != core.and_ and k != core.or_:
            known[node] = None
            if transport:
                known[node] = _replacement_decision(session, core, frame, term, replacements, available, indexed,
                                                    monomorphic, budget)
            continue
        if not item[1]:
            stack.append((term, True))
            for i in range(len(shape[1]) - 1, -1, -1):
                _charge(budget)
                stack.append((shape[1][i], False))
            continue
        known[node] = _join(session, core, frame, term, k, shape[1], known)
    return known.get(proposition.node()).value()


def _boolean_equation(d: Session, frame: Frame, proposition: Expr,
                      decision: PropositionDecision) raises LibError -> Equality:
    # proposition = True (or False) by propositional extensionality.
    var value = d.true_() if decision.positive else d.false_()
    var h = d.assume(frame, proposition)
    var premise = d.hypothesis(h)
    var forward = d.truth(h) if decision.positive else contradiction_convertible(d, decision.proof, premise)
    var q = d.assume(frame, value)
    var backward = move_to(d, decision.proof, q) if decision.positive else d.false_elim(d.hypothesis(q), proposition)
    var ext = d.use(frame, _propext(d), [proposition, value])
    var proof = d.imp_elim(d.imp_elim(ext, d.imp_intro(h, forward)), d.imp_intro(q, backward))
    return dag_equality(d, proposition, value, proof)


def _neutral(d: Session, core: _Core, frame: Frame, term: Expr,
             mut budget: Budget) raises LibError -> Optional[Equality]:
    # True ∧ P, P ∧ True, False ∨ P and P ∨ False equal P, by propositional extensionality.
    var shape = _shape(d, core, term, budget)
    if not shape[0]:
        return None
    var k = shape[0].value()
    var is_and = k == core.and_
    if not is_and and k != core.or_:
        return None
    ref args = shape[1]
    var neutral = d.true_() if is_and else d.false_()
    var side = 0 if args[0].node() == neutral.node() else 1 if args[1].node() == neutral.node() else -1
    if side < 0:
        return None
    var value = args[1 - side]
    var h = d.assume(frame, term)
    var q = d.assume(frame, value)
    var forward: Step
    var backward: Step
    if is_and:
        forward = d.and_right(d.hypothesis(h)) if side == 0 else d.and_left(d.hypothesis(h))
        backward = d.and_intro(d.truth(q), d.hypothesis(q)) if side == 0 else d.and_intro(d.hypothesis(q), d.truth(q))
    else:
        var ha = d.assume(h, args[0])
        var hb = d.assume(h, args[1])
        var pa = d.false_elim(d.hypothesis(ha), value) if side == 0 else d.hypothesis(ha)
        var pb = d.hypothesis(hb) if side == 0 else d.false_elim(d.hypothesis(hb), value)
        forward = d.or_elim(d.hypothesis(h), d.imp_intro(ha, pa), d.imp_intro(hb, pb))
        backward = d.or_right(neutral, d.hypothesis(q)) if side == 0 else d.or_left(d.hypothesis(q), neutral)
    var ext = d.use(frame, _propext(d), [term, value])
    var proof = d.imp_elim(d.imp_elim(ext, d.imp_intro(h, forward)), d.imp_intro(q, backward))
    return dag_equality(d, term, value, proof)


def simplify_proposition(session: Session, frame: Frame, proposition: Expr, facts: List[Step],
                         mut budget: Budget) raises LibError -> Optional[Equality]:
    """Simplify `proposition` relative to `facts`, returning a checked equality when simplified.

    Decides the proposition, then handles `True ∧ P`, `P ∧ True`, `False ∨ P` and `P ∨ False` when it is undecided.
    A local step: callers control descent into other expressions.

    Args:
        session: Owning session.
        frame: Proof frame.
        proposition: Proposition to simplify.
        facts: Known checked steps.
        budget: Work allowance.

    Returns:
        Checked `Equality` or None.

    Raises:
        LibError: As `decide_proposition`.
    """
    var decision = decide_proposition(session, frame, proposition, facts, budget)
    var result: Optional[Equality]
    if decision:
        result = _boolean_equation(session, frame, proposition, decision.value())
    else:
        var core = _core(session, budget)
        result = _neutral(session, core, frame, proposition, budget)
    if not result:
        return None
    return dag_equality(session, proposition, result.value().right, result.value().proof)
