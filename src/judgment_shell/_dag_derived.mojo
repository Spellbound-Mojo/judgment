"""Derived proof rules over the bank session's steps.

Each rule (`apply_theorem`, `exists_intro`, …) is built from `Session`'s checked steps. `_dag_public` exports
`cases`, `chain`, `contradiction` and `rewrite` over this module's `_cases`, `_chain`, `_contradiction` and
`_rewrite`.
"""
from std.collections import Dict
from termbank.dag import NONE, CtxId, DeclId, HeadId, LocalId, NodeId, ProofId
from termbank.dag import K_CONSTANT, K_LOCAL

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import (
    _DagState, _DagTypeSyntax, _OP_APPLY, _OP_EXISTS, _OP_FORALL, _OP_LAMBDA, _OP_NOT, _begin, _fact_key, _rollback,
    _start, _undone, _failed,
)
from ._ws_rows import TypeExpr, _refuse_reserved, _payload_local, _atom_row, _local_type, _same, _settle
from ._ws_terms import (
    _arith_form, _attach_definition_args, _build_expr, _build_expr_once, _canon_replace_positions,
    _collect_definition_args, _rebind, _deepest_free, _label_op, _mentions, _substitute,
)
from ._ws_replay import _canonical_node, _entry_frame
from ._ws_handles import (
    Expr, Fact, Frame, Step, _FRAME_ASSUME, _FRAME_BASE, dag_exists, forall, dag_iff, implies, dag_lambda,
)
from .ws_session import Session


def move_to(session: Session, step: Step, frame: Frame) raises LibError -> Step:
    """Move a checked step to an extending `frame`.

    Args:
        session: Owning session.
        step: Checked step.
        frame: Target frame extending `step`'s frame.

    Returns:
        Checked step at `frame`.

    Raises:
        LibError: `SHAPE` when the frame does not extend the step's; what the steps raise.
    """
    return session.lift_to(step, frame)


def _chain(d: Session, steps: List[Step]) raises LibError -> Step:
    """Equalities composed left to right: `a = b`, `b = c`, … gives `a = …`.

    Args:
        d: The session.
        steps: A nonempty list of steps authored as equations whose adjacent middle terms agree.

    Returns:
        The first left side equal to the last right side.

    Raises:
        LibError: `SHAPE` for an empty list or a step not authored as an equation; what `eq_trans` raises.
    """
    if len(steps) == 0:
        raise LibError(LibErrorKind.SHAPE, "an equality chain must contain a premise")
    var result = steps[0]
    if len(steps) == 1:
        # A singleton is checked to be an equation.
        d._premise(result)
        d._equation(result)
        return result
    for i in range(1, len(steps)):
        result = d.eq_trans(result, steps[i])
    return result


def conjunction(session: Session, frame: Frame, steps: List[Step]) raises LibError -> Step:
    """Build a right-associated conjunction step from `steps`.

    Args:
        session: Owning session.
        frame: Proof frame.
        steps: Checked steps to conjoin.

    Returns:
        Conjunction step (or `True` if empty).

    Raises:
        LibError: What the steps raise (frames on different chains).
    """
    var result: Step
    if len(steps) == 0:
        result = session.truth(frame)
    else:
        result = steps[len(steps) - 1]
        for i in range(len(steps) - 2, -1, -1):
            result = session.and_intro(steps[i], result)
    return session.and_left(session.and_intro(result, session.truth(frame)))


def conjunct(session: Session, step: Step, index: Int, count: Int) raises LibError -> Step:
    """Project the `index`-th conjunct from a `count`-way right-associated conjunction.

    Args:
        session: Owning session.
        step: Conjunction step.
        index: Zero-based conjunct index.
        count: Total conjunct count.

    Returns:
        Projected conjunct step.

    Raises:
        LibError: `SHAPE` for an index out of bounds or a step that is not the conjunction; what the steps raise.
    """
    if index < 0 or count <= 0 or index >= count:
        raise LibError(LibErrorKind.SHAPE, "conjunction index is out of bounds")
    var result = step
    for _ in range(index):
        result = session.and_right(result)
    return session.and_left(result) if index + 1 < count else result


# ---------------------------------------------------------------- group B: apply_theorem, ⇔, ∃


def fresh_name(session: Session, base: StaticString) raises LibError -> String:
    """Generate a fresh variable name prefixed with `base`.

    Args:
        session: Owning session.
        base: Name prefix.

    Returns:
        Fresh variable name.

    Raises:
        LibError: `SHAPE` for a reserved base (one that begins with `·`); `LIMIT` on exhaustion.
    """
    # Search the finite set of occupied names, charging each candidate before its membership check (G3). A free
    # candidate ends the search; the allowance and suffix capacity are explicit backstops.
    _refuse_reserved(String(base))
    var name = String(base)
    var i = 0
    while True:
        session._state[].fmt_charge(UInt64(name.byte_length()) + 1)
        if name not in session._state[].tables.bound_names:
            return name^
        if i == Int.MAX:
            raise LibError(LibErrorKind.LIMIT, "derived variable-name capacity exhausted")
        i += 1
        name = String(base, "_", i)


def _type_of(e: Expr) raises LibError -> TypeExpr:
    # An authored variable's type, as the session recorded it.
    e._check()
    var t = e._state[].syntax[e._row].type_id
    if t < 0:
        raise LibError(LibErrorKind.SHAPE, "not a variable of the session")
    return TypeExpr(e._state, e._generation, t)


def step_part(step: Step, k: Int) raises LibError -> Expr:
    """Read the `k`-th immediate sub-expression of a step's authored statement.

    Args:
        step: Checked step.
        k: Zero-based sub-expression index.

    Returns:
        The `k`-th sub-expression.

    Raises:
        LibError: On out-of-range index or exhaustion.
    """
    # The k-th side of a step's authored binary statement, as an expression of its session.
    step._check()
    return Expr(step._state, step._generation, step._state[].syntax[step._row].args[k])


def _authored(step: Step, label: StaticString, what: StaticString) raises LibError:
    step._check()
    ref row = step._state[].syntax[step._row]
    if row.form != 2 or row.label != label:
        raise LibError(LibErrorKind.SHAPE, String(what))


def apply_theorem(session: Session, frame: Frame, fact: Fact, terms: List[Expr], evidence: List[Step],
                  type_args: List[TypeExpr] = List[TypeExpr]()) raises LibError -> Step:
    """Instantiate `fact` at `frame` and eliminate its leading implications with `evidence`.

    Args:
        session: Owning session.
        frame: Proof frame.
        fact: Declared fact.
        terms: Term instantiations.
        evidence: Premise steps.
        type_args: Optional type instantiations.

    Returns:
        Derived conclusion step.

    Raises:
        LibError: What `use`, `and_intro` and `imp_elim` raise.
    """
    var used = session.use(frame, fact, terms, type_args)
    var premise: Step
    if len(evidence) == 0:
        ref row = used._state[].syntax[used._row]
        if row.form != 2 or row.label != "→":
            return used
        premise = session.truth(frame)
    else:
        premise = evidence[len(evidence) - 1]
        for i in range(len(evidence) - 2, -1, -1):
            premise = session.and_intro(evidence[i], premise)
    return session.imp_elim(used, premise)


def iff_intro(session: Session, forward: Step, backward: Step) raises LibError -> Step:
    """Introduce `P ↔ Q` from `P → Q` and `Q → P`.

    Args:
        session: Owning session.
        forward: Proof of `P → Q`.
        backward: Proof of `Q → P`.

    Returns:
        Checked biconditional step.

    Raises:
        LibError: `SHAPE` for a forward step not authored as an implication; what the steps raise.
    """
    _authored(forward, "→", "the forward step's statement is not authored as an implication")
    var goal = dag_iff(step_part(forward, 0), step_part(forward, 1))
    return session.convert(session.and_intro(forward, backward), goal, [goal])


def _iff_unfold(d: Session, step: Step) raises LibError -> Step:
    # `(φ → ψ) ∧ (ψ → φ)` from `φ ↔ ψ`, unfolding `core.iff`.
    _authored(step, "↔", "the step's statement is not authored as a biconditional")
    var a = step_part(step, 0)
    var b = step_part(step, 1)
    return d.convert(step, implies(a, b) & implies(b, a), [step.statement()])


def iff_left(session: Session, step: Step) raises LibError -> Step:
    """Project `P → Q` from `P ↔ Q`.

    Args:
        session: Owning session.
        step: Proof of `P ↔ Q`.

    Returns:
        Checked implication `P → Q`.

    Raises:
        LibError: `SHAPE` for a step not authored as a biconditional; what the steps raise.
    """
    return session.and_left(_iff_unfold(session, step))


def iff_right(session: Session, step: Step) raises LibError -> Step:
    """Project `Q → P` from `P ↔ Q`.

    Args:
        session: Owning session.
        step: Proof of `P ↔ Q`.

    Returns:
        Checked implication `Q → P`.

    Raises:
        LibError: `SHAPE` for a step not authored as a biconditional; what the steps raise.
    """
    return session.and_right(_iff_unfold(session, step))


def exists_intro(session: Session, frame: Frame, variable: Expr, body: Expr, witness: Expr,
                 evidence: Step) raises LibError -> Step:
    """Introduce an existential `∃variable. body` from `witness` and `evidence`.

    Args:
        session: Owning session.
        frame: Proof frame.
        variable: Bound variable.
        body: Existential body.
        witness: Witness term.
        evidence: Proof of `body[witness/variable]`.

    Returns:
        Checked existential step.

    Raises:
        LibError: On mismatch or exhaustion.
    """
    # The assumption's x is fixed under q's frame: a term's locals lie on one chain, so
    # φ at it is the closed predicate λx. φ applied (β), not φ itself, whose x is the session's variable.
    var target = dag_exists(variable, body)
    var predicate = dag_lambda(variable, body)
    var held = Dict[Int, Int]()
    var q = _fresh_fix(session, frame, "q", session.prop_type(), held)
    var x = _fresh_fix(session, q[0], "x", _type_of(variable), held)
    var h = session.assume(q[0], forall(x[1], implies(predicate(x[1]), q[1])))
    var got = session.imp_elim(session.forall_elim(session.hypothesis(h), witness), evidence)
    var general = session.forall_intro(q[0], session.imp_intro(h, got))
    return session.convert(general, target, [target])


def _fresh_fix(d: Session, frame: Frame, base: StaticString, kind: TypeExpr,
              mut held: Dict[Int, Int]) raises LibError -> Tuple[Frame, Expr]:
    # A derivation's own variable over a frame (D10): labelled `fresh_name(d, base)`, its local named `·base` with
    # `variant` over `held`, the locals the derivation's run has fixed (its `H(F)`). Two runs over one frame share it.
    return d._fix_internal(frame, fresh_name(d, base), String("·", base), kind, held)


def _fresh_var(d: Session, base: StaticString, kind: TypeExpr) raises LibError -> Expr:
    # A derivation's own syntax variable (D10): labelled `fresh_name(d, base)`, its local the engine's variable of
    # `variant_e(kind, ·base)`, a new local.
    return d._bound_var_internal(fresh_name(d, base), String("·", base), kind)


def _fix_under(d: Session, context: UInt32, base: StaticString, kind: TypeExpr,
               mut held: Dict[Int, Int]) raises LibError -> Expr:
    # A variable fixed under a frame known only by its context row (the deepest frame of a term's locals), for a
    # derivation's own variable on that chain (`_fresh_fix`). The frame handle exists only for the fix, which reads
    # its context.
    var at = Frame(d._state, d._state[].epoch, context, _FRAME_BASE, -1, True, True, "")
    return _fresh_fix(d, at, base, kind, held)[1]


def _deepest_local_except(d: Session, row: Int, bound: UInt32) raises LibError -> UInt32:
    # The deepest frame of an authored expression's free locals other than `bound` (NONE: all of them), or NONE.
    ref st = d._state[]
    try:
        return _deepest_free(st, [row], [bound])
    except e:
        raise _kernel_error("reading the bank: ", e)


def _lies_under(d: Session, frame: Frame, term: Expr) raises LibError:
    # The term's free locals lie on the frame's chain, at or above it. A
    # natural-deduction rule accepts a term whose locals lie below its frame (the step moves there), so a client that
    # needs a term usable at the frame itself checks this.
    var deepest = _deepest_local_except(d, term._row, NONE)
    if deepest == NONE:
        return
    var f = frame.context()
    var inside = True
    var steps: UInt64 = 0
    try:
        var view = d._state[].engine.w[].view()
        var depth = view.context(CtxId(deepest)).depth
        inside = depth <= view.context(CtxId(f)).depth
        if inside:
            inside = view.ancestor_at(CtxId(f), depth, steps).index == deepest
    except e:
        raise _kernel_error("reading the bank: ", e)
    d._state[].fmt_charge(steps + 1)
    if not inside:
        raise LibError(LibErrorKind.KERNEL, "SCOPE: the term mentions a variable outside the frame")


def exists_elim(session: Session, existence: Step, fixed: Frame, assumed: Frame,
                branch: Step) raises LibError -> Step:
    """Eliminate an existential `existence` using witness frame `fixed` and body assumption `assumed`.

    Args:
        session: Owning session.
        existence: Proof of `∃x. P x`.
        fixed: Fix frame introducing fresh `x`.
        assumed: Assumption frame for `P x`.
        branch: Conclusion step not mentioning `x`.

    Returns:
        Discharged conclusion step.

    Raises:
        LibError: `SHAPE` for an existence not authored as an existential; what the steps raise.
    """
    existence._check()
    # The row's fields are copied out: the rules below append to the session's syntax table, which may move its rows.
    var form = existence._state[].syntax[existence._row].form
    if form != 7:
        raise LibError(LibErrorKind.SHAPE, "the step's statement is not authored as an existential")
    var binder = existence._state[].syntax[existence._row].binder
    var variable = Expr(existence._state, existence._generation, binder)
    var body = Expr(existence._state, existence._generation, existence._state[].syntax[existence._row].args[0])
    var general = session.forall_intro(fixed, session.imp_intro(assumed, branch))
    # χ instantiates the unfolded existential's q, so it must not mention the existential's variable, which the
    # unfolding binds (a goal that binds the same session variable does): the unfolding's variable is then a fresh
    # one, the body its instance, alpha-equivalent to the existential's own.
    var chi = branch.statement()
    var local = existence._state[].syntax[binder].local
    var renames: Bool
    try:
        renames = _mentions(session._state[], chi._row, local)
    except e:
        raise _failed(session._state[], e, String("reading the step's statement: ", e))
    var held = Dict[Int, Int]()
    if renames:
        var other = _deepest_local_except(session, body._row, local)
        var fresh: Expr
        if other == NONE:
            fresh = _fresh_var(session, "v", _type_of(variable))
        else:
            fresh = _fix_under(session, other, "v", _type_of(variable), held)
        body = _instance(session, body, variable, fresh._row)
        variable = fresh
    # q lies on one chain with the body's locals, the existential's own variable included: fixed under their deepest
    # frame when there is one, else a bound variable.
    var deepest = _deepest_local_except(session, body._row, NONE)
    var q: Expr
    if deepest == NONE:
        q = _fresh_var(session, "q", session.prop_type())
    else:
        q = _fix_under(session, deepest, "q", session.prop_type(), held)
    var church = forall(q, implies(forall(variable, implies(body, q)), q))
    var unfolded = session.convert(existence, church, [existence.statement()])
    return session.imp_elim(session.forall_elim(unfolded, chi), general)


def exists_elim_closed(session: Session, existence: Step, predicate: Expr, alpha: TypeExpr,
                       branch: Step, conclusion: Expr) raises LibError -> Step:
    """Eliminate an existential using a closed universal implication `branch`.

    Only checked conversion, universal elimination and implication elimination establish the result. Fresh
    bound variables build the Church encoding of the existential; a transaction makes the whole derivation atomic.
    Its fixed number of operations and their session allowance bound the work (G3, G9).

    Args:
        session: Owning session.
        existence: Proof of `∃x. predicate x`.
        predicate: Existential predicate.
        alpha: Witness type.
        branch: Proof of `∀x. predicate x → conclusion`.
        conclusion: Target proposition.

    Returns:
        Checked step concluding `conclusion`.

    Raises:
        LibError: `WRONG_KERNEL` for foreign handles; `KERNEL` for stale handles, mismatched premises or escaping
            variables; `SHAPE` for malformed inputs; `LIMIT`. Any failure discards the derivation's rows.
    """
    _same(session._state, existence._state)
    _same(session._state, predicate._state)
    _same(session._state, alpha._state)
    _same(session._state, branch._state)
    _same(session._state, conclusion._state)
    existence._check()
    predicate._check()
    alpha._check()
    branch._check()
    conclusion._check()
    var tx = session.transaction()
    try:
        # A sequent branch may need a newly authored base frame after a later declaration; it belongs to this scope too.
        var frame = _frame_of(session, branch)
        _lies_under(session, frame, predicate)
        _lies_under(session, frame, conclusion)
        var held = Dict[Int, Int]()
        var q = _fresh_fix(session, frame, "q", session.prop_type(), held)
        var x = _fresh_fix(session, q[0], "x", alpha, held)
        var body = predicate(x[1])
        var existential = dag_exists(x[1], body)
        var church = forall(q[1], implies(forall(x[1], implies(body, q[1])), q[1]))
        var unfolded = session.convert(existence, church, [existential])
        var result = session.imp_elim(session.forall_elim(unfolded, conclusion), branch)
        var kept = tx.commit(steps=[result])
        return kept._steps[0]
    except e:
        try:
            tx.discard()
        except undo:
            e.message = String(e.message, "; discarding existential elimination failed: ", undo)
        raise e^


# ---------------------------------------------------------------- group C: cases, ¬, contradiction


def _frame_statement(frame: Frame) raises LibError -> Expr:
    # An assume frame's proposition, as an expression of its session.
    frame._check()
    return Expr(frame._state, frame._generation, frame._row)


def _cases(d: Session, disjunction: Step, left_frame: Frame, left: Step, right_frame: Frame,
           right: Step) raises LibError -> Step:
    """Both branches discharged, then the disjunction eliminated.

    Args:
        d: The session.
        disjunction: A step concluding `φ ∨ ψ`.
        left_frame: The assume frame of `φ`.
        left: `χ` under it.
        right_frame: The assume frame of `ψ`.
        right: `χ` under it.

    Returns:
        `χ`.

    Raises:
        LibError: What the steps raise (branches that conclude different propositions, frames of other assumptions).
    """
    return d.or_elim(disjunction, d.imp_intro(left_frame, left), d.imp_intro(right_frame, right))


def disjunction_elim(session: Session, disjunction: Step, propositions: List[Expr],
                     branches: List[Step]) raises LibError -> Step:
    """Eliminate an `n`-way right-associated disjunction given implication `branches`.

    Args:
        session: Owning session.
        disjunction: Proof of `P_0 ∨ ... ∨ P_{n-1}`.
        propositions: Disjunct propositions.
        branches: Proofs of `P_i → C`.

    Returns:
        Checked step concluding `C`.

    Raises:
        LibError: `SHAPE` for no alternatives or another number of branches; what the steps raise (a disjunction of
            other alternatives, branches with different conclusions).
    """
    var n = len(propositions)
    if n == 0 or n != len(branches):
        raise LibError(LibErrorKind.SHAPE, "cases require equally sized nonempty lists")
    var frame = _frame_of(session, disjunction)
    var result = branches[n - 1]
    var tail = propositions[n - 1]
    for i in range(n - 2, -1, -1):
        tail = propositions[i] | tail
        var h = session.assume(frame, tail)
        result = session.imp_intro(h, session.or_elim(session.hypothesis(h), branches[i], result))
    return session.imp_elim(result, session.convert(disjunction, tail))


def contradiction_convertible(session: Session, negative: Step, positive: Step) raises LibError -> Step:
    """Derive `False` from `¬P` and `P'` where `P` and `P'` are convertible.

    Args:
        session: Owning session.
        negative: Proof of `¬P`.
        positive: Proof of `P'`.

    Returns:
        Checked step concluding `False`.

    Raises:
        LibError: `KERNEL` for a negative step not convertible to `φ → False`; what the steps raise.
    """
    var a = positive.statement()
    return session.imp_elim(session.convert(negative, implies(a, session.false_()), [~a]), positive)


def not_intro(session: Session, frame: Frame, falsehood: Step) raises LibError -> Step:
    """Introduce `¬P` from an assumption frame `frame` for `P` deriving `False`.

    Args:
        session: Owning session.
        frame: Assumption frame for `P`.
        falsehood: Proof of `False` under `frame`.

    Returns:
        Checked step concluding `¬P`.

    Raises:
        LibError: On non-assumption frame or exhaustion.
    """
    var goal = ~_frame_statement(frame)
    return session.convert(session.imp_intro(frame, falsehood), goal, [goal])


def _contradiction(d: Session, negative: Step, positive: Step) raises LibError -> Step:
    """`False` from `¬φ` and `φ`: `¬φ` unfolded to `φ → False`, then modus ponens.

    Args:
        d: The session.
        negative: A step authored as `¬φ`.
        positive: A step concluding `φ`.

    Returns:
        `False`.

    Raises:
        LibError: `SHAPE` for a negative step not authored as a negation; what the steps raise.
    """
    negative._check()
    if negative._state[].syntax[negative._row].form != 6:
        raise LibError(LibErrorKind.SHAPE, "the negative step's statement is not authored as a negation")
    var a = Expr(negative._state, negative._generation, negative._state[].syntax[negative._row].args[0])
    var goal = implies(a, d.false_())
    return d.imp_elim(d.convert(negative, goal, [negative.statement()]), positive)


def _same_rows(d: Session, first: Int, second: Int) raises LibError -> Bool:
    # Whether two authored expressions are one term: the same node, or the same once made canonical for the current
    # signature (one authored before an operator became ACU). The rebuilt rows only answer the question: truncated.
    ref st = d._state[]
    if st.syntax[first].node == st.syntax[second].node:
        return True
    var marks = _start(st)
    var same: Bool
    try:
        same = _canonical_node(st, first) == _canonical_node(st, second)
    except e:
        raise _undone(st, marks, e, String("comparing statements: ", e))
    _rollback(st, marks)
    return same


def _excluded_middle(d: Session, excluded_middle: Fact, frame: Frame, a: Expr,
                     not_a_row: Int) raises LibError -> Step:
    # `φ ∨ ¬φ` under the frame, the excluded-middle fact's instance at `φ`, checked by term.
    var instance = d.use(frame, excluded_middle, [a])
    var ok = False
    var form = instance._state[].syntax[instance._row].form
    var label = instance._state[].syntax[instance._row].label.copy()
    if form == 2 and label == "∨":
        var left = instance._state[].syntax[instance._row].args[0]
        var right = instance._state[].syntax[instance._row].args[1]
        ok = _same_rows(d, left, a._row) and _same_rows(d, right, not_a_row)
    if not ok:
        raise LibError(LibErrorKind.SHAPE, "the excluded-middle fact's instance is not φ ∨ ¬φ")
    return instance


def classical_cases(session: Session, excluded_middle: Fact, parent: Frame, left_frame: Frame, left: Step,
                    right_frame: Frame, right: Step) raises LibError -> Step:
    """Perform classical case split using `excluded_middle`.

    Args:
        session: Owning session.
        excluded_middle: Excluded-middle fact.
        parent: Enclosing frame.
        left_frame: Assumption frame for `P`.
        left: Proof of `C` under `left_frame`.
        right_frame: Assumption frame for `¬P`.
        right: Proof of `C` under `right_frame`.

    Returns:
        Checked step concluding `C`.

    Raises:
        LibError: `SHAPE` for a right assumption that is not the left one's negation, or a fact whose instance is not
            `φ ∨ ¬φ`; what the steps raise.
    """
    left_frame._check()
    right_frame._check()
    if left_frame._kind != _FRAME_ASSUME or right_frame._kind != _FRAME_ASSUME:
        raise LibError(LibErrorKind.SHAPE, "classical cases take two assumption frames")
    var right_form = right_frame._state[].syntax[right_frame._row].form
    var right_inner = right_frame._state[].syntax[right_frame._row].args[0] if right_form == 6 else -1
    if right_form != 6 or not _same_rows(session, right_inner, left_frame._row):
        raise LibError(LibErrorKind.SHAPE, "the right assumption is not the negation of the left one")
    var a = Expr(left_frame._state, left_frame._generation, left_frame._row)
    var instance = _excluded_middle(session, excluded_middle, parent, a, right_frame._row)
    return _cases(session, instance, left_frame, left, right_frame, right)


def _propext(d: Session) raises LibError -> Fact:
    # The core's propositional extensionality, `∀P Q. (P → Q) → (Q → P) → P = Q`, with an authored statement: built
    # here, required to be the core declaration's own statement node, and recorded as its authored row, as the
    # session records a fact's (a fact it cites is checked by the kernel either way). Once per session.
    var decl: UInt32
    var stored: UInt32
    try:
        var view = d._state[].engine.w[].view()
        decl = view.core().propext
        stored = view.decl_operand(DeclId(decl), 1)
    except e:
        raise _kernel_error("reading the bank: ", e)
    if _fact_key(decl, 0) in d._state[].tables.fact_rows:
        return Fact(d._state, d._state[].epoch, decl, stored)
    var p = _fresh_var(d, "P", d.prop_type())
    var q = _fresh_var(d, "Q", d.prop_type())
    var both = implies(implies(p, q), implies(implies(q, p), p == q))
    var statement = forall(p, forall(q, both))
    ref st = d._state[]
    if stored != statement.node():
        raise LibError(LibErrorKind.KERNEL, "the core's propositional extensionality is not the expected statement")
    st.tables.fact_rows[_fact_key(decl, 0)] = statement._row
    return Fact(d._state, st.epoch, decl, stored)


def equal_of_iff(session: Session, step: Step) raises LibError -> Step:
    """Convert `P ↔ Q` into propositional equality `P = Q`.

    Args:
        session: Owning session.
        step: Proof of `P ↔ Q`.

    Returns:
        Checked step concluding `P = Q`.

    Raises:
        LibError: `SHAPE` for a step not authored as a biconditional; what the steps raise.
    """
    var both = _iff_unfold(session, step)
    var a = step_part(step, 0)
    var b = step_part(step, 1)
    # The law at the step's own frame, where `_iff_unfold`'s conversion leaves the unfolded step.
    var law = session.use(_frame_of(session, step), _propext(session), [a, b])
    return session.imp_elim(session.imp_elim(law, session.and_left(both)), session.and_right(both))


def funext_of(session: Session, extensionality: Fact, type_args: List[TypeExpr], f: Expr, g: Expr,
              fixed: Frame, pointwise: Step) raises LibError -> Step:
    """Derive `f = g` from a pointwise proof `f x = g x` under `fixed`.

    Args:
        session: Owning session.
        extensionality: Function extensionality fact.
        type_args: Domain and codomain type arguments.
        f: Left function.
        g: Right function.
        fixed: Fix frame introducing `x`.
        pointwise: Proof of `f x = g x` at `fixed`.

    Returns:
        Checked step concluding `f = g`.

    Raises:
        LibError: `SHAPE` for a fact that does not conclude `f = g`; what the steps raise.
    """
    var general = session.forall_intro(fixed, pointwise)
    var result = apply_theorem(session, _frame_of(session, general), extensionality, [f, g], [general], type_args)
    if not _same_rows(session, result._row, (f == g)._row):
        raise LibError(LibErrorKind.SHAPE, "the extensionality fact does not conclude the requested function equality")
    return result


def guarded_export(session: Session, step: Step, frames: List[Frame]) raises LibError -> Step:
    """Export `step` across assumption `frames` as a guarded implication.

    Args:
        session: Owning session.
        step: Checked step.
        frames: Assumption frames to discharge.

    Returns:
        Guarded implication step.

    Raises:
        LibError: `SHAPE` for a frame that is not an assumption; what the steps raise.
    """
    step._check()
    if len(frames) == 0:
        return step
    # The frames are a suffix of the step's chain, innermost first, each an assumption (`SHAPE` otherwise):
    # the step's frame is the first, and each one's parent entry frame the next.
    for f in frames:
        f._check()
    var at = _frame_of(session, step)._context
    var suffix = True
    try:
        var view = session._state[].engine.w[].view()
        for f in frames:
            if f._kind != _FRAME_ASSUME or _entry_frame(view, at) != f._context:
                suffix = False
                break
            at = view.context(CtxId(f._context)).parent.index
    except e:
        raise _kernel_error("reading the bank: ", e)
    if not suffix:
        raise LibError(LibErrorKind.SHAPE, "guarded export accepts only a hypothesis suffix of the step's chain")
    var guards = List[Expr]()
    for i in range(len(frames) - 1, -1, -1):
        guards.append(Expr(frames[i]._state, frames[i]._generation, frames[i]._row))
    var closed = step
    for frame in frames:
        closed = session.imp_intro(frame, closed)
    var guard = guards[len(guards) - 1]
    for i in range(len(guards) - 2, -1, -1):
        guard = guards[i] & guard
    var assumed = session.assume(_frame_of(session, closed), guard)
    var rest = session.hypothesis(assumed)
    var result = closed
    for i in range(len(guards)):
        var component = rest
        if i + 1 < len(guards):
            component = session.and_left(rest)
            rest = session.and_right(rest)
        result = session.imp_elim(result, component)
    return session.imp_intro(assumed, result)


def by_contradiction(session: Session, excluded_middle: Fact, parent: Frame, negated: Frame,
                     falsehood: Step) raises LibError -> Step:
    """Prove `P` classically from `¬P ⊢ False`.

    Args:
        session: Owning session.
        excluded_middle: Excluded-middle fact.
        parent: Enclosing frame.
        negated: Assumption frame for `¬P`.
        falsehood: Proof of `False` under `negated`.

    Returns:
        Checked step concluding `P`.

    Raises:
        LibError: `SHAPE` for an assumption that is not a negation or a fact whose instance is not `φ ∨ ¬φ`; what the
            steps raise.
    """
    negated._check()
    # Fields copied out of the syntax table before any step appends to it.
    var form = negated._state[].syntax[negated._row].form
    if form != 6:
        raise LibError(LibErrorKind.SHAPE, "the assumption is not authored as a negation")
    var inner = negated._state[].syntax[negated._row].args[0]
    var a = Expr(negated._state, negated._generation, inner)
    var instance = _excluded_middle(session, excluded_middle, parent, a, negated._row)
    var positive = session.assume(parent, a)
    return _cases(session, instance, positive, session.hypothesis(positive), negated, session.false_elim(falsehood, a))


# -------------------------------------------------------------- Positions over authored terms: congruence and rewriting

comptime _TYPE_SLOT = -2
"""A raw slot that holds a type: positions may not select it."""
comptime _LAMBDA_SLOT = -3
"""A binder's raw slot 1, the λ its authored row does not record: its own slot 1 is the body."""


def _slots(mut st: _DagState, row: Int) raises LibError -> List[Int]:
    # Internal authored routes, not user-visible canonical positions. Curried applications are flattened with an
    # explicit spine stack; the canonical-to-authored translation below validates each original raw user slot.
    var view = st.engine.w[].view()
    var pending = List[Int]()
    var current = row
    var out = List[Int]()
    while True:
        st.fmt_charge(UInt64(len(st.syntax[current].args)) + 1)
        var form = st.syntax[current].form
        if form == 3 or form == 7:
            st.fmt_charge(2)
            out = [_TYPE_SLOT, _LAMBDA_SLOT]
        elif form == 4:
            st.fmt_charge(2)
            out = [_TYPE_SLOT, st.syntax[current].args[0]]
        elif form == 1 or form == 2 or form == 5 or form == 6:
            var f = st.syntax[current].function
            if form == 1 and st.syntax[f].form == 1:
                st.fmt_charge(1)
                pending.append(current)
                current = f
                continue
            var head = view.node(NodeId(st.syntax[f].node)).head
            if view.head_class(head) == K_CONSTANT:
                var count = view.head(head).arity
                st.fmt_charge(UInt64(count))
                for _ in range(Int(count)):
                    out.append(_TYPE_SLOT)
            else:
                st.fmt_charge(1)
                out.append(f)
            for child in st.syntax[current].args:
                out.append(child)
        break
    while len(pending):
        var parent = pending.pop()
        for child in st.syntax[parent].args:
            out.append(child)
    return out^


struct _RawPositions(Movable):
    var signature: UInt32
    var locals: List[List[UInt32]]
    var nodes: List[Dict[Int, UInt32]]
    var environments: Dict[String, Int]

    def __init__(out self, signature: UInt32):
        self.signature = signature
        self.locals = [List[UInt32]()]
        self.nodes = [Dict[Int, UInt32]()]
        self.environments = Dict[String, Int]()


def _raw_environment(mut st: _DagState, mut raw: _RawPositions, at: Int, binder: Int) raises LibError -> Int:
    st.fmt_charge(64)
    var key = String(at, ":", binder)
    var known = raw.environments.get(key)
    if known:
        return known.value()
    st.fmt_charge(UInt64(len(raw.locals[at])) + 3)
    var locals = raw.locals[at].copy()
    locals.append(st.syntax[binder].local)
    raw.locals.append(locals^)
    raw.nodes.append(Dict[Int, UInt32]())
    var env = len(raw.locals) - 1
    raw.environments[key^] = env
    return env


def _raw_node(mut st: _DagState, row: Int, mut raw: _RawPositions, at: Int) raises LibError -> UInt32:
    if at == 0:
        return st.syntax[row].node
    var known = raw.nodes[at].get(row)
    if known:
        return known.value()
    st.fmt_charge(1)
    var node = st.syntax[row].node
    # Close the original binders, inner first. Peeling those checked lambdas yields precisely the original raw
    # de Bruijn subtree, before opening could re-sort an ACU spine. No handle/receipt is forged for this open node.
    for i in range(len(raw.locals[at]) - 1, -1, -1):
        st.fmt_charge(1)
        node = UInt32(st.engine.abstraction(UInt64(raw.locals[at][i]), UInt64(node), st.work, raw.signature))
    var view = st.engine.w[].view()
    for _ in raw.locals[at]:
        st.fmt_charge(3)
        var children = List[NodeId]()
        view.children(NodeId(node), children)
        if len(children) != 2 or view.node(NodeId(node)).head.index != view.core().lam:
            raise LibError(LibErrorKind.KERNEL, "a checked abstraction has no lambda body")
        node = children[1].index
    raw.nodes[at][row] = node
    return node


def _raw_head(mut st: _DagState, row: Int) raises LibError -> UInt32:
    # The authored spine's original head, even when its canonical result has collapsed to a unit or one argument.
    var at = row
    while st.syntax[at].form == 1:
        st.fmt_charge(1)
        at = st.syntax[at].function
    st.fmt_charge(1)
    return st.engine.w[].view().node(NodeId(st.syntax[at].node)).head.index


def _raw_key(mut st: _DagState, path: List[Int]) raises LibError -> String:
    st.fmt_charge(1)
    var key = String()
    for slot in path:
        st.fmt_charge(UInt64(key.byte_length()) + 22)
        key += String(slot, ":")
    return key^


@fieldwise_init
struct _RawRoute(Movable):
    var row: Int
    var path: List[Int]


def _raw_find(mut st: _DagState, row: Int, wanted: UInt32, boundaries: List[NodeId],
              mut used: Dict[String, Bool], mut raw: _RawPositions, env: Int) raises LibError -> _RawRoute:
    # Canonical children, not a head-level registration guess, determine which authored operands contribute. A whole
    # canonical child is an atomic boundary, so a non-ACU/function-carrier instance is never wrongly flattened.
    var head = _raw_head(st, row)
    var view = st.engine.w[].view()
    var constant = view.head_class(view.node(NodeId(st.syntax[row].node)).head) == K_CONSTANT
    var slots = _slots(st, row)
    var pending = List[_RawRoute]()
    st.fmt_charge(2 * UInt64(len(slots)))
    for i in range(len(slots) - 1, -1, -1):
        if slots[i] >= 0:
            pending.append(_RawRoute(slots[i], [i]))
    while len(pending):
        var item = pending.pop()
        var node = _raw_node(st, item.row, raw, env)
        var key = _raw_key(st, item.path)
        if key in used:
            continue
        if node == wanted:
            st.fmt_charge(1)
            used[key^] = True
            return item^
        var boundary = False
        for child in boundaries:
            st.fmt_charge(1)
            if child.index == node:
                boundary = True
                break
        if boundary or not constant or st.syntax[item.row].form != 1 or _raw_head(st, item.row) != head:
            continue
        # Checked ACU units are atomic (T-6). A different canonical head that was not a whole matched child cannot
        # supply an interior flattened occurrence. In particular, do not unfold a shared authored unit/erased DAG.
        st.fmt_charge(1)
        if st.engine.w[].view().node(NodeId(node)).head.index != head:
            continue
        var nested = _slots(st, item.row)
        st.fmt_charge(UInt64(len(nested)))
        for i in range(len(nested) - 1, -1, -1):
            if nested[i] >= 0:
                st.fmt_charge(UInt64(len(item.path)) + 1)
                var path = item.path.copy()
                path.append(i)
                pending.append(_RawRoute(nested[i], path^))
    raise LibError(LibErrorKind.SHAPE, "the canonical position has no matching authored occurrence")


def _raw_paths(mut st: _DagState, row: Int, positions: List[List[Int]], original: UInt32,
               signature: UInt32) raises LibError -> List[List[Int]]:
    st.fmt_charge(UInt64(len(positions)) + 3)
    var raw = _RawPositions(signature)
    var out = List[List[Int]]()
    for position in positions:
        var current = row
        var env = 0
        var depth = 0
        var path = List[Int]()
        while depth < len(position):
            st.fmt_charge(1)
            var form = st.syntax[current].form
            var slot = position[depth]
            if form == 3 or form == 4 or form == 7:
                if slot != 1:
                    raise LibError(LibErrorKind.SHAPE, "SHAPE: a position selects a binder's type or lies outside its slots")
                st.fmt_charge(1)
                path.append(1)
                depth += 1
                if form != 4:
                    if depth >= len(position) or position[depth] != 1:
                        raise LibError(LibErrorKind.SHAPE, "SHAPE: a position selects a binder's lambda or its type")
                    st.fmt_charge(1)
                    path.append(1)
                    depth += 1
                env = _raw_environment(st, raw, env, st.syntax[current].binder)
                current = st.syntax[current].args[0]
                continue
            var node = _raw_node(st, current, raw, env)
            var view = st.engine.w[].view()
            var nr = view.node(NodeId(node))
            st.fmt_charge(UInt64(nr.arity))
            var children = List[NodeId]()
            view.children(NodeId(node), children)
            if slot < 0 or slot >= len(children):
                raise LibError(LibErrorKind.SHAPE, "SHAPE: a position outside the original term's slots")
            var head = view.head(nr.head)
            var type_slots = Int(head.arity) if view.head_class(nr.head) == K_CONSTANT else 0
            if slot < type_slots:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: a position selects type syntax")
            # A collapsed ACU application can expose a compound argument's slots directly. Redirect through that
            # original contributor without consuming the user's slot; strict descendant routes guarantee progress.
            var authored_head = _raw_head(st, current)
            if form == 1 and authored_head != nr.head.index and view.head_class(HeadId(authored_head)) == K_CONSTANT:
                var unused = Dict[String, Bool]()
                var route = _raw_find(st, current, node, List[NodeId](), unused, raw, env)
                st.fmt_charge(UInt64(len(route.path)))
                current = route.row
                for part in route.path:
                    path.append(part)
                continue
            var used = Dict[String, Bool]()
            var selected = _RawRoute(-1, List[Int]())
            # Resolve the full prefix, including repeated equal canonical children, so distinct canonical slots
            # choose distinct authored occurrences. No sorting heuristic or registration scan supplies authority.
            for i in range(type_slots, slot + 1):
                var route = _raw_find(st, current, children[i].index, children, used, raw, env)
                if i == slot:
                    selected = route^
            st.fmt_charge(UInt64(len(selected.path)))
            current = selected.row
            for part in selected.path:
                path.append(part)
            depth += 1
        if _raw_node(st, current, raw, env) != original:
            raise LibError(LibErrorKind.SHAPE, "SHAPE: a selected occurrence differs from the original term")
        out.append(path^)
    return out^


struct _PositionScope(Movable):
    # A lexical alpha-renaming environment, never a change to the selected construction signature. Each environment
    # has its own memo: the same authored row may be free in one occurrence and bound in another.
    var signature: UInt32
    var frames: List[UInt32]
    var variables: List[Dict[UInt32, Int]]
    var rows: List[Dict[Int, Int]]
    var binders: Dict[String, Tuple[Int, Int]]

    def __init__(out self, signature: UInt32, context: UInt32):
        self.signature = signature
        self.frames = [context]
        self.variables = [Dict[UInt32, Int]()]
        self.rows = [Dict[Int, Int]()]
        self.binders = Dict[String, Tuple[Int, Int]]()


def _position_binder(mut st: _DagState, binder: Int, mut scope: _PositionScope,
                     at: Int) raises LibError -> Tuple[Int, Int]:
    # Sibling occurrences under one environment share the fresh binder and the resulting environment. Fixing below
    # the motive (and then each enclosing binder) keeps assumptions and all genuine free locals on the captured chain.
    st.fmt_charge(64)
    var key = String(at, ":", binder)
    var known = scope.binders.get(key)
    if known:
        return known.value()
    st.fmt_charge(2 * UInt64(st.syntax[binder].label.byte_length()) + UInt64(len(scope.variables[at])) + 5)
    var label = st.syntax[binder].label.copy()
    var local = st.syntax[binder].local
    var fresh = _rebind(st, label, _local_type(st, local), st.syntax[binder].type_id,
                        scope.frames[at], scope.signature, internal=True)
    var context = st.engine.w[].view().local_frame(LocalId(st.syntax[fresh].local)).value().index
    var variables = scope.variables[at].copy()
    variables[local] = fresh
    scope.frames.append(context)
    scope.variables.append(variables^)
    scope.rows.append(Dict[Int, Int]())
    var answer = (fresh, len(scope.frames) - 1)
    scope.binders[key^] = answer
    return answer


def _position_atom(mut st: _DagState, row: Int, scope: _PositionScope, at: Int) raises LibError -> Int:
    var local = st.syntax[row].local
    if local != NONE:
        var known = scope.variables[at].get(local)
        return known.value() if known else row
    # A checked opaque atom may contain an entire compound with free locals. Close all renamed locals before opening
    # any of them on the new chain; a sequence of one-at-a-time replacements would temporarily mix sibling chains.
    var node = st.syntax[row].node
    st.fmt_charge(1)
    var pending: List[UInt32] = [node]
    var seen = Dict[UInt32, Bool]()
    var locals = List[UInt32]()
    var values = List[Int]()
    var view = st.engine.w[].view()
    while len(pending):
        var n = pending.pop()
        if n in seen:
            continue
        st.fmt_charge(1)
        seen[n] = True
        var r = view.node(NodeId(n))
        if view.head_class(r.head) == K_LOCAL:
            var l = _payload_local(view, r.payload)
            if l:
                var replacement = scope.variables[at].get(l.value().index)
                if replacement:
                    st.fmt_charge(2)
                    locals.append(l.value().index)
                    values.append(replacement.value())
        else:
            st.fmt_charge(2 * UInt64(r.arity))
            var children = List[NodeId]()
            view.children(NodeId(n), children)
            for child in children:
                pending.append(child.index)
    if len(locals) == 0:
        return row
    for local in locals:
        node = UInt32(st.engine.abstraction(UInt64(local), UInt64(node), st.work, scope.signature))
    for i in range(len(values) - 1, -1, -1):
        node = UInt32(st.engine.application(UInt64(node), UInt64(st.syntax[values[i]].node), st.work,
                                           scope.signature))
    # Preserve authored explicit-definition metadata, rather than replacing an opaque row by an unlabelled atom.
    st.fmt_charge(UInt64(st.syntax[row].label.byte_length()) + UInt64(len(st.syntax[row].args)) + 1)
    var sources: List[Int] = [row]
    for v in values:
        sources.append(v)
    var def_args = _collect_definition_args(st, sources)
    var rebuilt = st.syntax[row].copy()
    rebuilt.node = node
    rebuilt.signature = scope.signature
    rebuilt.definition_args = None
    rebuilt.definition_dependencies = False
    st.syntax.append(rebuilt^)
    var out_row = len(st.syntax) - 1
    _attach_definition_args(st, out_row, def_args^)
    return out_row


def _position_value(scope: _PositionScope, row: Int, at: Int) raises LibError -> Int:
    return row if len(scope.variables[at]) == 0 else scope.rows[at][row]


def _arith_once(mut st: _DagState, form: Int, function: Int, args: List[Int], var label: String,
                signature: UInt32) raises LibError -> Int:
    # Arithmetic notation over an application of its function row, as `_rebuild_arith_app` rebuilds it.
    var out = _build_expr_once(st, _OP_APPLY, function, args, label.copy(), -1, signature)
    st.syntax[out].form = form
    st.syntax[out].label = label^
    return out


def _position_copy(mut st: _DagState, row: Int, mut scope: _PositionScope, at: Int) raises LibError -> Int:
    if len(scope.variables[at]) == 0:
        return row
    # Explicit postorder over (authored row, lexical environment). The graph may be deep, wide, shared, or erased
    # canonically; only distinct visits and actually staged edges cost work, never a recursive copy of its unfolding.
    st.fmt_charge(1)
    var pending: List[Tuple[Int, Int, Bool, Int, Int]] = [(row, at, False, -1, -1)]
    while len(pending):
        var item = pending.pop()
        var r = item[0]
        var env = item[1]
        if r in scope.rows[env]:
            continue
        var form = st.syntax[r].form
        if not item[2]:
            st.fmt_charge(1)
            if form == 0:
                scope.rows[env][r] = _position_atom(st, r, scope, env)
                continue
            if form == 3 or form == 4 or form == 7:
                var body = st.syntax[r].args[0]
                var binder = _position_binder(st, st.syntax[r].binder, scope, env)
                st.fmt_charge(2)
                pending.append((r, env, True, binder[0], binder[1]))
                pending.append((body, binder[1], False, -1, -1))
                continue
            if form != 1 and form != 2 and form != 5 and form != 6:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: an authored form the positional instance cannot rebuild")
            st.fmt_charge(UInt64(len(st.syntax[r].args)) + 2)
            pending.append((r, env, True, -1, -1))
            if form == 1 or _arith_form(form, st.syntax[r].label, st.syntax[r].function):
                pending.append((st.syntax[r].function, env, False, -1, -1))
            for child in st.syntax[r].args:
                pending.append((child, env, False, -1, -1))
            continue
        st.fmt_charge(UInt64(st.syntax[r].label.byte_length()) + UInt64(len(st.syntax[r].args)))
        var label = st.syntax[r].label.copy()
        var answer: Int
        if form == 3 or form == 4 or form == 7:
            var body = _position_value(scope, st.syntax[r].args[0], item[4])
            var op = _OP_LAMBDA if form == 4 else (_OP_FORALL if form == 3 else _OP_EXISTS)
            answer = _build_expr_once(st, op, body, List[Int](), label^, item[3], scope.signature)
        else:
            var args = List[Int]()
            for child in st.syntax[r].args:
                args.append(_position_value(scope, child, env))
            if form == 1:
                var function = _position_value(scope, st.syntax[r].function, env)
                answer = _build_expr_once(st, _OP_APPLY, function, args, label^, -1, scope.signature)
            elif _arith_form(form, label, st.syntax[r].function):
                var function = _position_value(scope, st.syntax[r].function, env)
                answer = _arith_once(st, form, function, args, label^, scope.signature)
            elif form == 6:
                answer = _build_expr_once(st, _OP_NOT, args[0], List[Int](), label^, -1, scope.signature)
            else:
                answer = _build_expr_once(st, _label_op(label), args[0], [args[1]], label^, -1, scope.signature)
        scope.rows[env][r] = answer
    return scope.rows[at][row]


@fieldwise_init
struct _PositionJob(Movable):
    var row: Int
    var positions: List[List[Int]]
    var depth: Int
    var environment: Int
    var arguments: List[Int]
    var function: Int
    var binder: Int


def _position_schedule(mut st: _DagState, row: Int, positions: List[List[Int]], depth: Int, environment: Int,
                       mut jobs: List[_PositionJob], mut results: List[Int], mut pending: List[Tuple[Int, Bool]]) raises LibError -> Int:
    st.fmt_charge(UInt64(len(positions)) + 3)
    var owned = List[List[Int]]()
    for path in positions:
        st.fmt_charge(UInt64(len(path)))
        owned.append(path.copy())
    var id = len(jobs)
    jobs.append(_PositionJob(row, owned^, depth, environment, List[Int](), -1, -1))
    results.append(-1)
    pending.append((id, False))
    return id


def _position_result(results: List[Int], encoded: Int) -> Int:
    # Authored rows are nonnegative. A negative operand is a child job, whose checked result is ready at postorder.
    return encoded if encoded >= 0 else results[-encoded - 1]


def _replace_at(mut st: _DagState, row: Int, positions: List[List[Int]], depth: Int, by: Int,
                original: UInt32, mut scope: _PositionScope, at: Int) raises LibError -> Int:
    # The selected paths also use an explicit postorder stack. Match raw slots before rebuilding, then compare the
    # selected canonical node after lexical alpha-renaming: a bound-open occurrence cannot match a free equation side.
    var jobs = List[_PositionJob]()
    var results = List[Int]()
    var pending = List[Tuple[Int, Bool]]()
    _ = _position_schedule(st, row, positions, depth, at, jobs, results, pending)
    while len(pending):
        var next_job = pending.pop()
        var id = next_job[0]
        var r = jobs[id].row
        var env = jobs[id].environment
        var form = st.syntax[r].form
        if next_job[1]:
            st.fmt_charge(UInt64(len(jobs[id].arguments)) + UInt64(st.syntax[r].label.byte_length()))
            var args = List[Int]()
            for encoded in jobs[id].arguments:
                args.append(_position_result(results, encoded))
            var label = st.syntax[r].label.copy()
            if form == 3 or form == 4 or form == 7:
                var op = _OP_LAMBDA if form == 4 else (_OP_FORALL if form == 3 else _OP_EXISTS)
                results[id] = _build_expr_once(st, op, args[0], List[Int](), label^, jobs[id].binder, scope.signature)
            elif _arith_form(form, label, st.syntax[r].function):
                var function = _position_result(results, jobs[id].function)
                results[id] = _arith_once(st, form, function, args, label^, scope.signature)
            elif form == 6:
                results[id] = _build_expr_once(st, _OP_NOT, args[0], List[Int](), label^, -1, scope.signature)
            elif form == 2:
                results[id] = _build_expr_once(st, _label_op(label), args[0], [args[1]], label^, -1, scope.signature)
            else:
                var function = _position_result(results, jobs[id].function)
                results[id] = _build_expr_once(st, _OP_APPLY, function, args, label^, -1, scope.signature)
            continue
        st.fmt_charge(UInt64(len(jobs[id].positions)) + 1)
        var paths = List[List[Int]]()
        for path in jobs[id].positions:
            st.fmt_charge(UInt64(len(path)))
            paths.append(path.copy())
        var d = jobs[id].depth
        if len(paths) == 0:
            results[id] = _position_copy(st, r, scope, env)
            continue
        var here = 0
        for path in paths:
            if len(path) == d:
                here += 1
        if here:
            if here != 1 or len(paths) != 1:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: duplicate or overlapping rewrite positions")
            var selected = _position_copy(st, r, scope, env)
            if st.syntax[selected].node != original:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: a selected occurrence differs from the original term")
            results[id] = by
            continue
        var slots = _slots(st, r)
        var index = Dict[Int, Int]()
        var grouped = List[List[List[Int]]]()
        for path in paths:
            st.fmt_charge(UInt64(len(path)) + 2)
            var slot = path[d]
            if slot < 0 or slot >= len(slots):
                raise LibError(LibErrorKind.SHAPE, "SHAPE: a position outside the term's slots")
            if slots[slot] == _TYPE_SLOT:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: a position selects type syntax")
            var found = index.get(slot)
            if not found:
                index[slot] = len(grouped)
                grouped.append(List[List[Int]]())
                found = len(grouped) - 1
            grouped[found.value()].append(path.copy())
        st.fmt_charge(1)
        pending.append((id, True))
        if form == 3 or form == 4 or form == 7:
            var child_depth = d + 1
            if form != 4:
                for path in grouped[index[1]]:
                    if len(path) <= child_depth or path[child_depth] != 1:
                        raise LibError(LibErrorKind.SHAPE, "SHAPE: a position selects a binder's λ or its type")
                child_depth += 1
            var binder = _position_binder(st, st.syntax[r].binder, scope, env)
            var child = _position_schedule(st, st.syntax[r].args[0], grouped[index[1]], child_depth,
                                           binder[1], jobs, results, pending)
            st.fmt_charge(1)
            jobs[id].binder = binder[0]
            jobs[id].arguments.append(-child - 1)
            continue
        if form != 1 and form != 2 and form != 5 and form != 6:
            raise LibError(LibErrorKind.SHAPE, "SHAPE: a position outside an authored term")
        st.fmt_charge(2 * UInt64(len(st.syntax[r].args)))
        var arguments = st.syntax[r].args.copy()
        var offset = len(slots) - len(arguments)
        for i in range(len(arguments)):
            var found = index.get(i + offset)
            if found:
                var child = _position_schedule(st, arguments[i], grouped[found.value()], d + 1, env,
                                               jobs, results, pending)
                arguments[i] = -child - 1
            else:
                arguments[i] = _position_copy(st, arguments[i], scope, env)
        jobs[id].arguments = arguments^
        if form == 1 or _arith_form(form, st.syntax[r].label, st.syntax[r].function):
            var function = st.syntax[r].function
            var inner = List[List[Int]]()
            for path in paths:
                if path[d] < offset:
                    st.fmt_charge(UInt64(len(path)) + 1)
                    inner.append(path.copy())
            if len(inner):
                var child_depth = d + 1 if offset == 1 and slots[0] == function else d
                var child = _position_schedule(st, function, inner, child_depth, env, jobs, results, pending)
                jobs[id].function = -child - 1
            else:
                jobs[id].function = _position_copy(st, function, scope, env)
    return results[0]


def _frame_of(d: Session, step: Step) raises LibError -> Frame:
    # The frame a step lies at: a natural-deduction step's own; the base frame for a sequent step, which a
    # natural-deduction rule reads at the root frame anyway.
    var proof = step.proof()
    var ctx: UInt32
    var rule: UInt8
    try:
        var row = d._state[].engine.w[].view().proof(ProofId(proof))
        ctx = row.context.index
        rule = row.rule
    except e:
        raise _kernel_error("reading the bank: ", e)
    if rule < 0x40:
        return d.root()
    return Frame(step._state, step._generation, ctx, _FRAME_BASE, -1, step._local, step._local, "")


def _motive_authored(mut st: _DagState, fixed_ctx: UInt32, fixed_row: Int, signature: UInt32,
                     statement: Int, side: Int, positions: List[List[Int]]) raises LibError -> Int:
    _begin(st)
    st.fmt_charge(4)
    var scope = _PositionScope(signature, fixed_ctx)
    var paths = _raw_paths(st, statement, positions, st.syntax[side].node, signature)
    var body = _replace_at(st, statement, paths, 0, fixed_row, st.syntax[side].node, scope, 0)
    _settle(st)
    return body


def _motive(d: Session, frame: Frame, statement: Int, side: Int,
            positions: List[List[Int]]) raises LibError -> Tuple[Expr, Expr]:
    # The fresh variable is beneath the checked premise's frame, never the ambient base or an authored binder's
    # numerically latest frame. Reconstruction alpha-renames bound locals onto this chain at the same signature.
    var signature = d._site_signature(frame)
    ref st = d._state[]
    var marks = d._marks()
    try:
        _begin(st)
        var type_node = UInt32(st.engine.term_type(UInt64(st.syntax[side].node), st.work, signature))
        st.fmt_charge(1)
        st.types.append(_DagTypeSyntax(type_node, String(), -1, -1, List[Int]()))
        _settle(st)
        var kind = TypeExpr(d._state, st.epoch, len(st.types) - 1)
        var held = Dict[Int, Int]()
        var fixed = _fresh_fix(d, frame, "_motive", kind, held)
        var body: Int = -1
        var fallback = st.syntax[statement].form == 0
        if not fallback:
            var inner_marks = d._marks()
            try:
                body = _motive_authored(st, fixed[0]._context, fixed[1]._row, signature, statement, side, positions)
            except e:
                if e.kind == LibErrorKind.SHAPE and e.message == "the canonical position has no matching authored occurrence":
                    _rollback(st, inner_marks)
                    fallback = True
                else:
                    raise e^
        if fallback:
            _begin(st)
            var rebuilt = _canon_replace_positions(
                st, fixed[0]._context, signature, st.syntax[statement].node, st.syntax[side].node,
                st.syntax[fixed[1]._row].node, positions)
            _settle(st)
            var def_args = _collect_definition_args(st, [statement])
            body = _atom_row(st, rebuilt, String("…"), signature=signature)
            _attach_definition_args(st, body, def_args^)
        var changed = Expr(d._state, st.epoch, body)
        return (d.lambda_at(frame, fixed[1], changed), changed)
    except e:
        _rollback(st, marks)
        if e.kind == LibErrorKind.SHAPE:
            raise e^
        raise _failed(st, e, String("rebuilding the term: ", e))


def _instance(d: Session, changed: Expr, variable: Expr, by: Int, signature: UInt32 = NONE,
              context: UInt32 = NONE) raises LibError -> Expr:
    # The authored term with the motive's variable replaced by the row `by`, as ∀-elimination substitutes.
    ref st = d._state[]
    var memo = Dict[Int, Int]()
    var marks = _start(st)
    try:
        var row: Int
        if context == NONE:
            row = _substitute(st, changed._row, st.syntax[variable._row].local, by, memo, signature)
        else:
            st.fmt_charge(5)
            var scope = _PositionScope(signature, context)
            scope.variables[0][st.syntax[variable._row].local] = by
            row = _position_copy(st, changed._row, scope, 0)
        _settle(st)
        return Expr(d._state, st.epoch, row)
    except e:
        raise _undone(st, marks, e, String("substituting: ", e))


def _rewrite(d: Session, equation: Step, step: Step, positions: List[List[Int]]) raises LibError -> Step:
    """The step's statement with the equation's left side replaced by its right side at the positions:
    both premises placed together, the motive λx. φ[x at the positions] checked, then substitution.

    Args:
        d: The session.
        equation: A step authored as `a = b`.
        step: A step concluding `φ`.
        positions: Distinct, nonoverlapping paths of raw slots in `φ`'s term (type slots excluded), each selecting
            an occurrence of `a`.

    Returns:
        `φ` with `b` at the positions, at the premises' common frame; the premise itself for no position.

    Raises:
        LibError: `SHAPE` for an equation not authored as one, or a bad, overlapping or non-matching position; what
            the steps raise.
    """
    d._premise(equation)
    d._equation(equation)
    d._premise(step)
    var marks = d._marks()
    try:
        var together = d.and_intro(equation, step)
        var eq = d.and_left(together)
        var premise = d.and_right(together)
        if d._state[].syntax[step._row].node != d._state[].syntax[premise._row].node:
            raise LibError(LibErrorKind.SHAPE, "recertify the positional premise in the common theory before rewriting")
        if len(positions) == 0:
            return premise
        var source = d._premise_row(premise)
        var frame = Frame(d._state, premise._generation, source.context.index, _FRAME_BASE, -1,
                             premise._local, premise._local, "")
        var a_row = step_part(eq, 0)._row
        var b_row = step_part(eq, 1)._row
        var motive = _motive(d, frame, premise._row, a_row, positions)
        var result = d.eq_subst(motive[0], eq, premise)
        var target = _instance(d, motive[1],
            Expr(d._state, d._state[].epoch, _variable_of(d, motive[0])), b_row,
            d._site_signature(frame), frame._context)
        return d.convert(result, target)
    except e:
        _rollback(d._state[], marks)
        raise e^


def _variable_of(d: Session, lam: Expr) raises LibError -> Int:
    # A λ row's variable row.
    return d._state[].syntax[lam._row].binder


def congruence(session: Session, equation: Step, term: Expr, position: List[Int]) raises LibError -> Step:
    """Lift an equality `equation` into `term` at canonical `position`.

    Args:
        session: Owning session.
        equation: Checked equality step.
        term: Enclosing expression.
        position: Canonical slot path.

    Returns:
        Checked equality on the enclosing expression.

    Raises:
        LibError: `SHAPE` for an equation not authored as one, or a bad or non-matching position; what the steps raise.
    """
    var source = session._premise_row(equation)
    session._equation(equation)
    session._operand(term)
    var frame = Frame(session._state, equation._generation, source.context.index, _FRAME_BASE, -1,
                         equation._local, equation._local, "")
    var marks = session._marks()
    try:
        var a_row = step_part(equation, 0)._row
        var b_row = step_part(equation, 1)._row
        var reflexive = session.eq_refl(frame, term)
        session._state[].fmt_charge(UInt64(len(position)) + 1)
        var motive = _motive(session, frame, term._row, a_row, [position.copy()])
        var x = Expr(session._state, session._state[].epoch, _variable_of(session, motive[0]))
        var predicate = session.lambda_at(frame, x, session.equal_at(frame, term, motive[1]))
        var result = session.eq_subst(predicate, equation, reflexive)
        var changed = _instance(session, motive[1], x, b_row, session._site_signature(frame), frame._context)
        return session.convert(result, session.equal_at(frame, term, changed))
    except e:
        _rollback(session._state[], marks)
        raise e^


def conditional_branch_fast(session: Session, frame: Frame, ite: Expr, choice: Fact, alpha: TypeExpr,
                            positive: Bool) raises LibError -> Step:
    """Prove `ite True x y = x` (or `ite False x y = y`) charging `session` directly.

    Under the fixed `P x y` and the guard, the choice law at the predicate `λz. (P → z = x) ∧ (¬P → z = y)` and the
    selected value (whose two cases are proved, the other by contradiction) gives the predicate at the chosen value;
    its selected conjunct at the guard is `ε(…) = x`, which unfolding `ite` restates; the guard and the variables are
    then discharged. No name lookup or new axiom is used.

    Args:
        session: Owning session.
        frame: Proof frame.
        ite: Conditional constant at `alpha`.
        choice: Choice axiom/theorem fact.
        alpha: Branch type.
        positive: True for the `True` branch, False for the `False` branch.

    Returns:
        Checked branch equation step.

    Raises:
        LibError: `KERNEL` for a conditional or a choice law of another form; what the steps raise.
    """
    var held = Dict[Int, Int]()
    var p = _fresh_fix(session, frame, "P", session.prop_type(), held)
    var x = _fresh_fix(session, p[0], "x", alpha, held)
    var y = _fresh_fix(session, x[0], "y", alpha, held)
    var pt = p[1]
    var nt = ~pt
    var outer = session.assume(y[0], pt if positive else nt)
    var z = _fresh_fix(session, outer, "z", alpha, held)
    var selected = x[1] if positive else y[1]
    var predicate = dag_lambda(z[1], implies(pt, z[1] == x[1]) & implies(nt, z[1] == y[1]))
    var branches = List[Step]()
    for k in range(2):
        var positive_branch = k == 0
        var branch = session.assume(outer, pt if positive_branch else nt)
        var proof: Step
        if positive_branch == positive:
            proof = session.eq_refl(branch, selected)
        else:
            var actual = session.hypothesis(outer, branch)
            var contrary = session.hypothesis(branch)
            var negative = contrary if positive else actual
            var affirmative = actual if positive else contrary
            var falsehood = contradiction_convertible(session, negative, affirmative)
            proof = session.false_elim(falsehood, selected == (x[1] if positive_branch else y[1]))
        branches.append(session.imp_intro(branch, proof))
    var witness = session.and_intro(branches[0], branches[1])
    # The choice law at the predicate, β-reduced by conversion: (body at the selected value) → (body at ε of it). The
    # consequent and the chosen value are read from `use`'s authored statement, an unreduced application `Q(ε Q)`
    # with Q the predicate; the conversion is checked by the kernel either way.
    var law = session.use(outer, choice, [predicate, selected], [alpha])
    ref st = session._state[]
    var consequent = st.syntax[law._row].args[1]
    var chosen_value = st.syntax[consequent].args[0]
    var body = Expr(session._state, st.epoch, st.syntax[predicate._row].args[0])
    var reduced = implies(_instance(session, body, z[1], selected._row), _instance(session, body, z[1], chosen_value))
    var chosen = session.imp_elim(session.convert(law, reduced), witness)
    chosen = session.and_left(chosen) if positive else session.and_right(chosen)
    chosen = session.imp_elim(chosen, session.hypothesis(outer))
    var target = ite(pt, x[1], y[1]) == selected
    return session.discharge(session.convert(chosen, target, [ite]), [outer, y[0], x[0], p[0]])
