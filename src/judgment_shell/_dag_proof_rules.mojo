"""The context and fact rules of an interactive proof over the bank session, as free functions over a proof's state
and its selected goal, with the focus (`Focus`) and suggestion (`Suggestion`) handles: have, rewrite, define,
cases, obtain, the lookups, use, apply, suggest, assumption, refl, rfl, truth, false_elim and contradiction; and the
rewriting and conversion steps that change a goal in place: a focus's `to`, `rw`, `change` and `unfold`, and the
proof's `change` and `unfold`.
"""
from std.collections import Dict
from std.memory import ArcPointer
from fp import `match` as _match
from fp.adt import GraphFoldHandler, dag_fold
from termbank import Budget
from termbank.dag import (
    NONE, CtxId, DeclId, HeadId, LocalId, NodeId, PoolId, ProofId, TheoryId, DECL_DEFINITION, DECL_PROVEN, T_DECL,
)
from termbank.dag import K_LOCAL

from judgment_core import ErrorKind, RefusalKind

from ._authored_format import format_syntax, format_type
from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import (
    _DagState, _DagSyntax, _OP_APPLY, _OP_EQ, _OP_NOT, _begin, _fact_key, _failure, _rollback, _DagTypeSyntax,
    _pool_string, _start, _undone, _failed,
)
from ._ws_rows import TypeExpr, _SyntaxGraphView, _atom_row, _fmt_charge_budget, _node_type, _pool, _same, _settle
from ._ws_terms import (
    _build_expr, _deepest_free, _first_tvars, _infix, _label_op, _substitute, _substitute_all, _substitute_types,
    _arith_form, _rebuild_arith_app,
)
from ._ws_replay import _Author, _author_type, _ensure_authored, _entry_frame, _head_label
from ._ws_handles import (
    Class, Definition, Expr, Fact, Frame, Step, _FRAME_FIX, _definition_type, _dag_convertible, implies, _own,
)
from .ws_session import Session
from ._dag_views import _decl_name
from ._dag_derived import (
    _cases, _contradiction, exists_elim, exists_intro, iff_intro, iff_left, iff_right, move_to, not_intro,
    _rewrite,
)
from ._dag_proof_state import (
    _ApplyArgument, _ApplyEvidence, _ApplyGoal, _ApplyUnfold,
    Goal, _BY_APPLICATION, _BY_CASES, _BY_DEFINITION, _BY_HAVE, _BY_OBTAIN, _DagApplyStep, _DagEntry, _DagGoalState,
    _DagProofState, _fix_variable, _goal_snapshot, _GOAL_SOLVED, _in_scope, _negative, _open_universal, _own_definition,
    _part, _relabel, _term_type,
)
from ._dag_proof_infer import (
    _application_diagnostic, _binder, _copy_proof, _DagInference, _endpoint_diagnostic, _has_parameters,
    _inference_issue, _rewrite_diagnostic, _Theorem, _GivenFact, _GivenStep,
)
from ._dag_function_acu import function_acu_move
from ._dag_binder_congruence import _close_binder_body, _freshen_binder_names, _open_binder_body
from ._dag_proof_capture import _captured_proof
from ._dag_proof_core import (
    _p_exact, _p_target,
)


def _p_fact(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String) raises LibError -> Step:
    proof[]._outstanding(sel)
    var found = Optional[Step]()
    for e in proof[]._chain(proof[].goals[sel].entry):
        proof[]._charge()
        var entry = proof[].entries[e].copy()
        if entry.fixed or entry.name.byte_length() == 0:
            continue
        proof[]._charge(UInt64(name.byte_length()) + UInt64(entry.name.byte_length()) + 1)
        if entry.name == name:
            if found:
                raise LibError(LibErrorKind.SHAPE, "more than one visible premise has this name")
            found = entry.hyp
    if not found:
        raise LibError(LibErrorKind.NO_MATCH, "no visible local premise has this name")
    return found.value()


def _p_variable(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String) raises LibError -> Expr:
    proof[]._outstanding(sel)
    var found = Optional[Expr]()
    for e in proof[]._chain(proof[].goals[sel].entry):
        proof[]._charge()
        var entry = proof[].entries[e].copy()
        if not entry.fixed:
            continue
        proof[]._charge(UInt64(name.byte_length()) + UInt64(entry.name.byte_length()) + 1)
        if entry.name != name:
            continue
        if found:
            raise LibError(LibErrorKind.SHAPE, "more than one visible variable has this name")
        found = entry.expr
    if not found:
        raise LibError(LibErrorKind.NO_MATCH, "no visible variable has this name")
    _in_scope(proof[].session, proof[].goals[sel].frame, found.value())
    return found.value()


def _p_truth(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> Step:
    proof[]._open(sel)
    return proof[]._session().truth(proof[].goals[sel].frame)


def _p_false_elim(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, contradiction: Step,
                  target: Expr) raises LibError -> Step:
    proof[]._open(sel)
    proof[]._proposition(target, proof[].goals[sel].frame)
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var premise = proof[]._evidence(sel, contradiction)
        return d.false_elim(premise, target)
    except e:
        _rollback(d._state[], marks)
        raise e^


def _p_contradiction(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, negative: Step,
                     positive: Step) raises LibError -> Step:
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var a = proof[]._evidence(sel, negative)
        var b = proof[]._evidence(sel, positive)
        return _contradiction(d, a, b)
    except e:
        _rollback(d._state[], marks)
        raise e^


def _p_refl(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
            expression: Expr) raises LibError -> Step:
    if proof[].finished:
        raise LibError(LibErrorKind.SHAPE, "proof is already finished")
    var state = proof[].session.copy()
    _own(state, expression)
    proof[]._rigid_scope(state[].syntax[expression._row].node)
    var frame = proof[].goals[sel].frame
    proof[]._visible(frame, expression)
    _in_scope(state, frame, expression)
    return proof[]._session().eq_refl(frame, expression)


def _p_lhs(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> Focus:
    return _p_focus(proof, sel, root, 0)


def _p_rhs(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> Focus:
    return _p_focus(proof, sel, root, 1)


def _p_focus(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> Focus:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "forward proof has no target")
    return Focus(proof.copy(), sel, List[Int](), proof[].goals[sel].revision)


def _p_focus(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, side: Int) raises LibError -> Focus:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "forward proof has no equality goal")
    var current = proof[].goals[sel].current.value()
    ref x = proof[].session[].syntax[current._row]
    if x.label != "=" or x.function < 0:
        raise LibError(LibErrorKind.SHAPE, "focus requires an equality goal")
    return Focus(proof.copy(), sel, [side], proof[].goals[sel].revision)


def _p_rfl(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError:
    var focus = _p_lhs(proof, sel, root)
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var fact = _p_refl(proof, sel, root, focus.expression())
        _p_exact(proof, sel, root, fact)
    except e:
        _rollback(d._state[], marks)
        raise e^


def _p_assumption(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError:
    proof[]._open(sel)
    var snapshot = _goal_snapshot(proof, sel, List[String]())
    var target = proof[].session[].syntax[snapshot._data[].target._row].node
    for fact in snapshot._data[].assumptions:
        proof[]._charge()
        if proof[].session[].syntax[fact._row].node == target:
            _p_exact(proof, sel, root, fact)
            return
    raise LibError(LibErrorKind.NO_MATCH, "no visible assumption matches the target")


def _p_have(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String,
            proposition: Expr) raises LibError -> Tuple[Int, Step]:
    return _p_claim_goal(proof, sel, root, name, proposition, List[Int](), None)


def _p_rewrite(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String, at: Focus,
               to: Expr) raises LibError -> Tuple[Int, Step]:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "rewrite requires a declared goal")
    var state = proof[].session.copy()
    _same(state, at._state[].session)
    if Pointer(to=proof[]) != Pointer(to=at._state[]) or sel != at._goal:
        raise LibError(LibErrorKind.SHAPE, "rewrite focus belongs to another proof or selected goal")
    var selected = at._node()
    _own(state, to)
    proof[]._rigid_scope(state[].syntax[to._row].node)
    var frame = proof[].goals[sel].frame
    _in_scope(state, frame, selected)
    _in_scope(state, frame, to)
    proof[]._visible(frame, to)
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var statement = selected == to
        return _p_claim_goal(proof, sel, root, name, statement, at._path, Optional(to))
    except e:
        _rollback(d._state[], marks)
        raise e^


def _p_claim_goal(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String, proposition: Expr,
                  path: List[Int], replacement: Optional[Expr]) raises LibError -> Tuple[Int, Step]:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "have requires an active declared goal")
    var goal = proof[].goals[sel].copy()
    proof[]._name(name, context=goal.entry)
    proof[]._proposition(proposition, goal.frame)
    var d = proof[]._session()
    var marks = d._marks()
    var assumed: Frame
    var hyp: Step
    var text: String
    var continuation: _DagGoalState
    try:
        assumed = d.assume(goal.frame, proposition, name)
        hyp = d.hypothesis(assumed)
        # The claim premise as the goal display shows it: `name: [claim]` before the hypothesis.
        var bare = Step(hyp._state, hyp._generation, hyp._proof, hyp._row, hyp._hyps[].copy(), hyp._local)
        text = String(name, ": [claim] ", bare.format())
        proof[]._charge(UInt64(name.byte_length()) * 3 + UInt64(text.byte_length()) + 14)
        continuation = _DagGoalState(assumed, len(proof[].entries), goal.current, goal.label)
        if replacement:
            var lifted = _p_lift_rewrite(proof, sel, root, d, goal.current.value(), path, replacement.value(), hyp,
                                         assumed)
            proof[]._proposition(lifted[0], assumed)
            continuation.current = lifted[0]
            continuation.transport = lifted[1]
    except e:
        _rollback(d._state[], marks)
        raise e^
    var entry = len(proof[].entries)
    proof[].entries.append(_DagEntry(goal.entry, assumed, False, proposition, name, hyp, text^))
    var first = len(proof[].goals)
    proof[].goals.append(_DagGoalState(goal.frame, goal.entry, Optional(proposition),
                                             len(proof[].goal_labels)))
    proof[].goals.append(continuation^)
    proof[].goals[sel].refine(proof[]._rule(_BY_HAVE, [first, first + 1], Optional(assumed)))
    proof[].goal_labels.append(name.copy())
    proof[].local_names.append((entry, name.copy()))
    sel = first + 1
    return (first, hyp)


def _p_lift_rewrite(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, d: Session, current: Expr,
                    path: List[Int], replacement: Expr, evidence: Step,
                    frame: Frame) raises LibError -> Tuple[Expr, Step]:
    # The occurrence's equation carried up its authored path by congruence, each level
    # rebuilt as authored and checked against the congruence's equation. One unit per level and per argument.
    var signature = d._site_signature(frame)
    ref st = proof[].session[]
    st.fmt_charge(UInt64(len(path)) + 1)
    var parents = List[Int]()
    var cursor = current._row
    for slot in path:
        parents.append(cursor)
        cursor = st.syntax[cursor].function if slot < 0 else st.syntax[cursor].args[slot]
    var changed = replacement._row
    var equality = evidence
    var g = current._generation
    for offset in range(len(parents)):
        var depth = len(parents) - offset - 1
        var parent = parents[depth]
        var slot = path[depth]
        var args = st.syntax[parent].args.copy()
        var function = st.syntax[parent].function
        st.fmt_charge(UInt64(len(args)) * 2 + 1)
        var proofs = List[Step]()
        for i in range(len(args)):
            if i == slot:
                proofs.append(equality)
            else:
                proofs.append(d.eq_refl(frame, Expr(current._state, g, args[i])))
        var head = equality if slot < 0 else d.eq_refl(frame, Expr(current._state, g, function))
        var lifted = d.congruence(head, proofs)
        if slot < 0:
            function = changed
        else:
            args[slot] = changed
        var form = st.syntax[parent].form
        var label = st.syntax[parent].label.copy()
        var check: Int
        var marks = _start(st)
        try:
            if _arith_form(form, label, function):
                changed = _rebuild_arith_app(st, form, function, args, label.copy(), signature)
            elif form == 2 and slot >= 0:
                changed = _build_expr(st, _label_op(label), args[0], [args[1]], label.copy(), -1, signature)
            elif form == 6 and slot >= 0:
                changed = _build_expr(st, _OP_NOT, args[0], List[Int](), label.copy(), -1, signature)
            else:
                changed = _build_expr(st, _OP_APPLY, function, args, label.copy(), -1, signature)
            check = _build_expr(st, _OP_EQ, parent, [changed], String("="), -1, signature)
            _settle(st)
        except e:
            raise _undone(st, marks, e, String("rebuilding the rewritten term: ", e))
        if st.syntax[check].node != st.syntax[lifted._row].node:
            raise LibError(LibErrorKind.SHAPE, "authored reconstruction differs from kernel congruence")
        equality = _relabel(lifted, check)
    return (Expr(current._state, st.epoch, changed), equality)


def _p_define(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String,
              body: Expr) raises LibError -> Expr:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "local definitions require a declared goal")
    var goal = proof[].goals[sel].copy()
    proof[]._name(name, context=goal.entry)
    var state = proof[].session.copy()
    _own(state, body)
    proof[]._rigid_scope(state[].syntax[body._row].node)
    proof[]._visible(goal.frame, body)
    _in_scope(state, goal.frame, body)
    var d = proof[]._session()
    var marks = d._marks()
    var fixed: Frame
    var symbol: Expr
    var equation: Frame
    var hyp: Step
    var text: String
    try:
        var kind = _term_type(state, state[].syntax[body._row].node)
        if kind == NONE:
            raise LibError(LibErrorKind.KERNEL, "the body has no type")
        var opened = _fix_variable(d, goal.frame, name, kind)
        fixed = opened[0]
        symbol = opened[1]
        equation = d.assume(fixed, symbol == body)
        hyp = d.hypothesis(equation)
        text = hyp.format()
        proof[]._proposition(goal.current.value(), equation)
        proof[]._charge(UInt64(name.byte_length()) + 6)
    except e:
        _rollback(d._state[], marks)
        raise e^
    var fix_entry = len(proof[].entries)
    proof[].entries.append(_DagEntry(goal.entry, fixed, True, symbol, name, None, String()))
    proof[].entries.append(_DagEntry(fix_entry, equation, False, hyp.statement(), String(), hyp, text^))
    var child = proof[]._add_goal(equation, fix_entry + 1, goal.current.value(), goal.label)
    var rule = proof[]._rule(_BY_DEFINITION, [child], Optional(fixed))
    rule.frame2 = equation
    rule.witness = body
    proof[].goals[sel].refine(rule^)
    proof[].local_names.append((fix_entry + 1, name.copy()))
    proof[].definitions[symbol._row] = hyp
    sel = child
    return symbol


def _p_defining_eq(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
                   symbol: Expr) raises LibError -> Step:
    var state = proof[].session.copy()
    _same(state, symbol._state)
    proof[]._charge()
    var known = proof[].definitions.get(symbol._row)
    if not known:
        raise LibError(LibErrorKind.SHAPE, "symbol is not a definition in this proof")
    var result = known.value()
    # The equation must reach the goal's frame; the check's rows are not kept.
    var d = proof[]._session()
    var marks = d._marks()
    try:
        _ = proof[]._evidence(sel, result)
    except e:
        _rollback(d._state[], marks)
        raise e^
    _rollback(d._state[], marks)
    proof[]._proposition(result.statement(), proof[].goals[sel].frame)
    return result


def _p_cases(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, disjunction: Step,
             left_name: String = "left",
             right_name: String = "right") raises LibError -> Tuple[List[Int], List[Step]]:
    return _p_cases(proof, sel, root, _Theorem(disjunction), left_name, right_name)


def _p_cases(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, disjunction: Fact,
             left_name: String = "left",
             right_name: String = "right") raises LibError -> Tuple[List[Int], List[Step]]:
    return _p_cases(proof, sel, root, _Theorem(disjunction), left_name, right_name)


def _p_cases(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, disjunction: _Theorem, left_name: String,
             right_name: String) raises LibError -> Tuple[List[Int], List[Step]]:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "cases requires a declared goal")
    var goal = proof[].goals[sel].copy()
    var d = proof[]._session()
    var marks = d._marks()
    var adapted: Step
    var frames = List[Frame]()
    var hyps = List[Step]()
    var texts = List[String]()
    try:
        adapted = _p_use(proof, sel, root, disjunction, List[TypeExpr](), List[Expr](), List[Step]())
        if not _infix(d._state[], adapted._row, "∨"):
            raise LibError(LibErrorKind.SHAPE, "cases requires evidence of a disjunction")
        proof[]._name(left_name, context=goal.entry)
        proof[]._name(right_name, context=goal.entry)
        for side in range(2):
            var premise = _part(adapted.statement(), side)
            proof[]._proposition(premise, goal.frame)
            var name = left_name if side == 0 else right_name
            var assumed = d.assume(goal.frame, premise, name)
            var hyp = d.hypothesis(assumed)
            var text = hyp.format()
            proof[]._charge(UInt64(name.byte_length()) * 2 + UInt64(text.byte_length()) + 8)
            proof[]._proposition(goal.current.value(), assumed)
            frames.append(assumed)
            hyps.append(hyp)
            texts.append(text^)
        proof[]._charge(UInt64(left_name.byte_length()) + UInt64(right_name.byte_length()) + 7)
    except e:
        _rollback(d._state[], marks)
        raise e^
    var first = len(proof[].goals)
    var result = List[Int]()
    var premises = List[Step]()
    for side in range(2):
        var entry = len(proof[].entries)
        var name = left_name if side == 0 else right_name
        proof[].entries.append(_DagEntry(goal.entry, frames[side], False, hyps[side].statement(), name,
                                               hyps[side], texts[side].copy()))
        _ = proof[]._add_goal(frames[side], entry, goal.current.value(), goal.label)
        proof[].local_names.append((entry, name.copy()))
        result.append(first + side)
        premises.append(hyps[side])
    var rule = proof[]._rule(_BY_CASES, [first, first + 1], Optional(frames[0]))
    rule.frame2 = frames[1]
    rule.step = adapted
    proof[].goals[sel].refine(rule^)
    return (result^, premises^)


def _p_obtain(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, existence: Step, var name: String = "w",
              var property: String = "", fresh: Bool = False) raises LibError -> Tuple[Expr, Step]:
    return _p_obtain(proof, sel, root, _Theorem(existence), name^, property^, fresh)


def _p_obtain(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, existence: Fact, var name: String = "w",
              var property: String = "", fresh: Bool = False) raises LibError -> Tuple[Expr, Step]:
    return _p_obtain(proof, sel, root, _Theorem(existence), name^, property^, fresh)


def _p_obtain(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, existence: _Theorem, var name: String,
              var property: String, fresh: Bool) raises LibError -> Tuple[Expr, Step]:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "obtain requires a declared goal whose conclusion is fixed")
    var goal = proof[].goals[sel].copy()
    if fresh:
        name = proof[]._fresh(name, goal.entry, allow_bound=True)
        if property.byte_length():
            property = proof[]._fresh(property, goal.entry, avoid=name)
    else:
        proof[]._name(name, allow_bound=True, context=goal.entry)
        if property.byte_length():
            if property == name:
                raise LibError(LibErrorKind.SHAPE, "obtain names its witness and its property differently")
            proof[]._name(property, context=goal.entry)
    var d = proof[]._session()
    var marks = d._marks()
    var adapted: Step
    var opened: Tuple[Frame, Expr, Expr]
    var body_prop: Expr
    var next_target: Expr
    var assumed: Frame
    var hyp: Step
    var text: String
    try:
        adapted = _p_use(proof, sel, root, existence, List[TypeExpr](), List[Expr](), List[Step]())
        if d._state[].syntax[adapted._row].form != 7:
            raise LibError(LibErrorKind.SHAPE, "obtain requires evidence of an existential proposition")
        opened = _open_universal(d, goal.frame, name, adapted.statement())
        body_prop = _freshen_binder_names(proof, goal.entry, opened[2], name)
        next_target = _freshen_binder_names(proof, goal.entry, goal.current.value(), name)
        proof[]._proposition(body_prop, opened[0])
        assumed = d.assume(opened[0], body_prop, property)
        hyp = d.hypothesis(assumed)
        text = hyp.format()
        proof[]._proposition(next_target, assumed)
        proof[]._charge(UInt64(name.byte_length()) + UInt64(property.byte_length()) * 3
                              + UInt64(text.byte_length()) + 6)
    except e:
        _rollback(d._state[], marks)
        raise e^
    var fix_entry = len(proof[].entries)
    proof[].entries.append(_DagEntry(goal.entry, opened[0], True, opened[1], name, None, String()))
    proof[].entries.append(_DagEntry(fix_entry, assumed, False, body_prop, property, hyp, text^))
    var child = proof[]._add_goal(assumed, fix_entry + 1, next_target, goal.label)
    var rule = proof[]._rule(_BY_OBTAIN, [child], Optional(opened[0]))
    rule.frame2 = assumed
    rule.step = adapted
    proof[].goals[sel].refine(rule^)
    proof[].local_names.append((fix_entry, name.copy()))
    if property.byte_length():
        proof[].local_names.append((fix_entry + 1, property.copy()))
    sel = child
    return (opened[1], hyp)


@fieldwise_init
struct _TheoremUseContext[po: ImmOrigin, to: ImmOrigin, fo: ImmOrigin, ro: ImmOrigin, so: ImmOrigin, do_: ImmOrigin](ImplicitlyCopyable):
    # Match callbacks borrow the caller's session, metadata and arguments, without copying vectors.
    var proof: Pointer[ArcPointer[_DagProofState], Self.po]
    var goal: Int
    var theorem: Pointer[_Theorem, Self.to]
    var frame: Pointer[Frame, Self.fo]
    var resolved: Pointer[List[TypeExpr], Self.ro]
    var state: Pointer[ArcPointer[_DagState], Self.so]
    var session: Pointer[Session, Self.do_]


def _instantiate_fact[po: ImmOrigin, to: ImmOrigin, fo: ImmOrigin, ro: ImmOrigin, so: ImmOrigin, do_: ImmOrigin](
    source: _GivenFact, context: _TheoremUseContext[po, to, fo, ro, so, do_]
) raises LibError -> Step:
    ref proof = context.proof[]
    var sel = context.goal
    ref theorem = context.theorem[]
    ref frame = context.frame[]
    ref resolved = context.resolved[]
    ref state = context.state[]
    ref d = context.session[]
    if not len(theorem.params):
        return proof[]._evidence(sel, source.fact)
    var judgment: Step
    proof[]._fact_visible(frame, source.fact)
    # Checked USE takes the full explicit declared header when recorded (including unused parameters),
    # or occurring parameters in statement order otherwise.
    proof[]._charge(UInt64(len(theorem.params)) * 3 + UInt64(len(theorem.statement_params)))
    var taus = List[Int](capacity=len(resolved))
    for t in resolved:
        taus.append(t._row)
    var fact = source.fact
    if _fact_key(fact._decl, fact._part) in state[].tables.header_params:
        judgment = d.use(frame, fact, List[Expr](), resolved)
    else:
        var ordered = List[TypeExpr](capacity=len(theorem.statement_params))
        for p in theorem.statement_params:
            var found = False
            for i in range(len(theorem.params)):
                proof[]._charge()
                if theorem.params[i] == p:
                    ordered.append(resolved[i])
                    found = True
                    break
            if not found:
                raise LibError(LibErrorKind.SHAPE, "the statement contains an undeclared type parameter")
        judgment = d.use(frame, fact, List[Expr](), ordered)
    _begin(state[])
    var row: Int
    try:
        row = _substitute_types(state[], theorem.row, theorem.params, taus)
        _settle(state[])
    except e:
        var kind = LibErrorKind.SHAPE if e.kind == LibErrorKind.SHAPE else _failure(state[], e)
        raise _failed(state[], e, String("instantiating the authored theorem header: ", e), kind)
    if state[].syntax[row].node != state[].syntax[judgment._row].node:
        var target = Expr(state, state[].epoch, row)
        var moved = function_acu_move(d, judgment, target, state[].budget, frame)
        if not moved:
            raise LibError(LibErrorKind.SHAPE, "authored statement differs from kernel evidence")
        judgment = moved.value()
    if state[].syntax[row].node != state[].syntax[judgment._row].node:
        raise LibError(LibErrorKind.SHAPE, "authored statement differs from kernel evidence")
    proof[]._authored_rigid_scope(row)
    proof[]._charge(UInt64(len(judgment._hyps[])))
    judgment = _relabel(judgment, row)
    return judgment


def _instantiate_step[po: ImmOrigin, to: ImmOrigin, fo: ImmOrigin, ro: ImmOrigin, so: ImmOrigin, do_: ImmOrigin](
    source: _GivenStep, context: _TheoremUseContext[po, to, fo, ro, so, do_]
) raises LibError -> Step:
    return context.proof[][]._evidence(context.goal, source.step)


def _instantiate_theorem(proof: ArcPointer[_DagProofState], goal: Int, theorem: _Theorem,
                         frame: Frame, resolved: List[TypeExpr], state: ArcPointer[_DagState],
                         session: Session) raises LibError -> Step:
    var context = _TheoremUseContext(Pointer(to=proof), goal, Pointer(to=theorem), Pointer(to=frame),
                                    Pointer(to=resolved), Pointer(to=state), Pointer(to=session))
    return _match(theorem.source,
        _instantiate_fact[origin_of(proof), origin_of(theorem), origin_of(frame), origin_of(resolved),
                          origin_of(state), origin_of(session)],
        _instantiate_step[origin_of(proof), origin_of(theorem), origin_of(frame), origin_of(resolved),
                          origin_of(state), origin_of(session)],
        context=context,
    )


def _p_use(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, theorem: Step,
           type_args: List[TypeExpr] = List[TypeExpr](), terms: List[Expr] = List[Expr](),
           using: List[Step] = List[Step]()) raises LibError -> Step:
    return _p_use(proof, sel, root, _Theorem(theorem), type_args, terms, using)


def _p_use(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, theorem: Fact,
           type_args: List[TypeExpr] = List[TypeExpr](), terms: List[Expr] = List[Expr](),
           using: List[Step] = List[Step]()) raises LibError -> Step:
    return _p_use(proof, sel, root, _Theorem(theorem), type_args, terms, using)


def _p_use(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, theorem: _Theorem, type_args: List[TypeExpr],
           terms: List[Expr], using: List[Step]) raises LibError -> Step:
    if proof[].finished:
        raise LibError(LibErrorKind.SHAPE, "proof is already finished")
    var state = proof[].session.copy()
    _same(state, theorem.state())
    proof[]._charge(UInt64(len(type_args)))
    var resolved = type_args.copy()
    if len(resolved) == 0 and len(theorem.params):
        var inference = _DagInference(proof, sel, theorem)
        inference.arguments(terms, using)
        resolved = inference.types()
    proof[]._charge(UInt64(len(resolved)) + UInt64(len(terms)) + UInt64(len(using)) + 1)
    if len(resolved) != len(theorem.params):
        raise LibError(LibErrorKind.SHAPE, "use requires every declared type argument, including unused parameters")
    var frame = proof[].goals[sel].frame
    for t in resolved:
        proof[]._charge()
        _own(state, t)
        proof[]._rigid_scope(state[].types[t._row].node)
        proof[]._type_visible(frame, t)
    for term in terms:
        proof[]._charge()
        _own(state, term)
        proof[]._rigid_scope(state[].syntax[term._row].node)
        proof[]._visible(frame, term)
        _in_scope(state, frame, term)
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var evidence = List[Step]()
        for fact in using:
            proof[]._charge()
            evidence.append(proof[]._evidence(sel, fact))
        var judgment = _instantiate_theorem(proof, sel, theorem, frame, resolved, state, d)
        var term_index = 0
        var premise_index = 0
        while term_index < len(terms) or premise_index < len(using):
            proof[]._charge()
            var row = judgment._row
            if d._state[].syntax[row].form == 3:
                if term_index == len(terms):
                    raise LibError(LibErrorKind.SHAPE, "supply the next universal argument before its premises")
                judgment = d.forall_elim(judgment, terms[term_index])
                term_index += 1
            elif _infix(d._state[], row, "→"):
                if premise_index == len(using):
                    raise LibError(LibErrorKind.SHAPE, "supply the next premise before later universal arguments")
                judgment = d.imp_elim(judgment, evidence[premise_index])
                premise_index += 1
            elif _negative(d._state[], row):
                if premise_index == len(using):
                    raise LibError(LibErrorKind.SHAPE, "supply evidence of the negated proposition")
                judgment = _contradiction(d, judgment, evidence[premise_index])
                premise_index += 1
            else:
                raise LibError(LibErrorKind.SHAPE, "too many theorem arguments or premise facts")
        return judgment
    except e:
        _rollback(d._state[], marks)
        raise e^


def _p_suggest(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, prefix: String = "",
               limit: Int = 20) raises LibError -> List[Suggestion]:
    proof[]._open(sel)
    if proof[].forward or limit < 0:
        raise LibError(LibErrorKind.SHAPE, "suggest requires a declared goal and nonnegative limit")
    var state = proof[].session.copy()
    var d = proof[]._session()
    var result = List[Suggestion]()
    var target = proof[].goals[sel].current.value()
    var names = List[String]()
    for item in state[].tables.names.items():
        names.append(item.key.copy())
    for name in names:
        if len(result) == limit:
            break
        proof[]._charge(UInt64(name.byte_length()) + UInt64(prefix.byte_length()) + 1)
        if not name.startswith(prefix):
            continue
        var fact = d.fact(name)
        if _own_definition(state, fact):
            # A definition this session declared is not suggested.
            continue
        var theorem = _Theorem(fact)
        proof[]._charge(UInt64(len(theorem.params)))
        var types = List[TypeExpr]()
        var terms = List[Expr]()
        var premises = List[Expr]()
        var marks = d._marks()
        try:
            if state[].syntax[theorem.row].node != state[].syntax[target._row].node or len(theorem.params):
                var inference = _DagInference(proof, sel, theorem)
                inference.match(inference.conclusion, target._row)
                types = inference.types()
                terms = inference.terms()
            var staged = _copy_proof(proof)
            var probe = sel
            var goals = _p_apply(staged, probe, False, theorem, types, terms, List[Step]())
            for i in range(len(goals)):
                proof[]._charge()
                var child = goals[i]
                premises.append(_p_target(staged, child, False))
        except error:
            _rollback(d._state[], marks)
            var scope = error.kind == LibErrorKind.KERNEL and "SCOPE" in error.message
            if error.kind == LibErrorKind.NO_MATCH or error.kind == LibErrorKind.SHAPE or scope:
                continue
            raise error^
        proof[]._charge(UInt64(name.byte_length()) + 1)
        var revision = proof[].goals[sel].revision
        result.append(Suggestion(ArcPointer(_DagSuggestionData(proof.copy(), sel, revision,
                                                                  name.copy(), fact, types^, terms^,
                                                                  premises^))))
    return result^


def _p_apply(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
             suggestion: Suggestion) raises LibError -> List[Int]:
    _same(proof[].session, suggestion._data[].proof[].session)
    if (Pointer(to=proof[]) != Pointer(to=suggestion._data[].proof[]) or sel != suggestion._data[].goal
            or proof[].goals[sel].revision != suggestion._data[].revision):
        raise LibError(LibErrorKind.SHAPE, "suggestion belongs to a different or changed goal")
    return _p_apply(proof, sel, root, _Theorem(suggestion._data[].theorem), suggestion._data[].types,
                    suggestion._data[].terms, List[Step]())


def _p_apply(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, theorem: Fact,
             type_args: List[TypeExpr] = List[TypeExpr](), terms: List[Expr] = List[Expr](),
             using: List[Step] = List[Step]()) raises LibError -> List[Int]:
    return _p_apply(proof, sel, root, _Theorem(theorem), type_args, terms, using)


def _p_apply(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, theorem: Step,
             type_args: List[TypeExpr] = List[TypeExpr](), terms: List[Expr] = List[Expr](),
             using: List[Step] = List[Step]()) raises LibError -> List[Int]:
    return _p_apply(proof, sel, root, _Theorem(theorem), type_args, terms, using)


def _p_apply(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, theorem: _Theorem, type_args: List[TypeExpr],
             terms: List[Expr], using: List[Step]) raises LibError -> List[Int]:
    var mismatch = False
    return _p_apply_checked(proof, sel, root, mismatch, theorem, type_args, terms, using)


def _p_apply_checked(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, mut target_mismatch: Bool,
                     theorem: _Theorem, type_args: List[TypeExpr], terms: List[Expr],
                     using: List[Step]) raises LibError -> List[Int]:
    # Only the checked elimination can certify a recoverable target mismatch (`target_mismatch`);
    # inference's NO_MATCH may instead mean invalid explicit premise evidence.
    target_mismatch = False
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "apply requires a declared goal")
    var state = proof[].session.copy()
    var goal = proof[].goals[sel].copy()
    var target = goal.current.value()
    _same(state, theorem.state())
    proof[]._charge(UInt64(len(type_args)) + UInt64(len(terms)))
    var resolved = type_args.copy()
    var arguments = terms.copy()
    var differs = state[].syntax[theorem.row].node != state[].syntax[target._row].node
    if ((len(resolved) == 0 and len(theorem.params))
            or (len(arguments) == 0 and _has_parameters(state, theorem.row) and differs)):
        var inference = _DagInference(proof, sel, theorem)
        try:
            inference.arguments(terms, using)
            if _negative(state[], inference.conclusion):
                var falsehood = proof[]._session().false_()
                if state[].syntax[target._row].node == state[].syntax[falsehood._row].node:
                    inference.negation()
            inference.match(inference.conclusion, target._row)
            if len(resolved) == 0:
                resolved = inference.types()
            if len(arguments) == 0:
                arguments = inference.terms()
        except error:
            if error.kind == LibErrorKind.SHAPE or error.kind == LibErrorKind.NO_MATCH:
                var explanation = Optional[String]()
                try:
                    explanation = _application_diagnostic(proof, sel, theorem, target._row,
                                                          type_args, terms, using)
                except:
                    # Optional reporting never replaces a known refusal.
                    try:
                        explanation = _inference_issue(inference, "apply")
                    except:
                        pass
                if explanation:
                    raise error._with_message(explanation.value())
            raise error^
    var d = proof[]._session()
    var marks = d._marks()
    var adapted: Step
    var judgment: Step
    var steps = List[_DagApplyStep]()
    var children = List[Expr]()
    var first = len(proof[].goals)
    var solution = Optional[Step]()
    try:
        adapted = _p_use(proof, sel, root, theorem, resolved, List[Expr](), List[Step]())
        proof[]._charge(UInt64(len(terms)) + UInt64(len(using)))
        for term in arguments:
            _own(state, term)
            _in_scope(state, goal.frame, term)
            proof[]._visible(goal.frame, term)
        var evidence = List[Step]()
        for fact in using:
            proof[]._charge()
            evidence.append(proof[]._evidence(sel, fact))
        judgment = adapted
        var staging = goal.frame
        var term_index = 0
        var premise_index = 0
        while True:
            proof[]._charge()
            var row = judgment._row
            proof[]._proposition(judgment.statement(), goal.frame)
            if (term_index == len(arguments) and premise_index == len(using)
                    and d._state[].syntax[row].node == d._state[].syntax[target._row].node):
                break
            if d._state[].syntax[row].form == 3:
                if term_index == len(arguments):
                    raise LibError(LibErrorKind.SHAPE,
                                   "apply requires an explicit argument for the next universal quantifier")
                var argument = arguments[term_index]
                judgment = d.forall_elim(judgment, argument)
                steps.append(_DagApplyStep(_ApplyArgument(argument)))
                term_index += 1
            elif _negative(d._state[], row):
                var negation = judgment.statement()
                var expanded = implies(_part(negation, 0), d.false_())
                judgment = d.convert(judgment, expanded, [negation])
                steps.append(_DagApplyStep(_ApplyUnfold(expanded, negation)))
            elif _infix(d._state[], row, "→"):
                var premise = _part(judgment.statement(), 0)
                if premise_index < len(evidence):
                    judgment = d.imp_elim(judgment, evidence[premise_index])
                    steps.append(_DagApplyStep(_ApplyEvidence(evidence[premise_index])))
                    premise_index += 1
                else:
                    proof[]._proposition(premise, goal.frame)
                    # A temporary assumption checks the whole elimination path; it never enters the proof.
                    staging = d.assume(staging, premise)
                    judgment = d.imp_elim(judgment, d.hypothesis(staging))
                    steps.append(_DagApplyStep(_ApplyGoal(first + len(children))))
                    children.append(premise)
            else:
                if term_index < len(arguments) or premise_index < len(using):
                    raise LibError(LibErrorKind.SHAPE, "too many theorem arguments or premise facts")
                target_mismatch = True
                raise LibError(LibErrorKind.NO_MATCH, "the theorem conclusion does not match the selected goal")
        if len(children) == 0:
            solution = proof[]._close(sel, judgment)
        proof[]._charge(UInt64(len(children)) + 1)
    except e:
        _rollback(d._state[], marks)
        raise e^
    var result = List[Int]()
    if solution:
        proof[].goals[sel].status = _GOAL_SOLVED
        proof[].goals[sel].solution = solution
        return result^
    for index in range(len(children)):
        _ = proof[]._add_goal(goal.frame, goal.entry, children[index], goal.label)
        result.append(first + index)
    var rule = proof[]._rule(_BY_APPLICATION, List[Int]())
    for index in range(len(children)):
        rule.children.append(first + index)
    rule.step = adapted
    rule.steps = steps^
    proof[].goals[sel].refine(rule^)
    return result^


struct _FocusSelectFold[so: ImmOrigin, bo: MutOrigin](GraphFoldHandler, Movable):
    comptime Node = Int
    comptime Result = UInt8
    comptime State = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var budget: Pointer[Budget, Self.bo]
    var want: UInt32
    var occurrence: Int
    var path: List[Int]
    var found: List[Int]
    var count: Int
    var skipped_binder: Bool
    var done: Bool

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        budget: Pointer[Budget, Self.bo],
        want: UInt32,
        occurrence: Int,
        initial_path: List[Int],
    ):
        self.syntax = syntax
        self.budget = budget
        self.want = want
        self.occurrence = occurrence
        self.path = initial_path.copy()
        self.found = List[Int]()
        self.count = 0
        self.skipped_binder = False
        self.done = False

    @always_inline
    def enter(mut self, id: Int, slot: Int) raises LibError -> Optional[UInt8]:
        if self.done:
            return UInt8(0)
        if slot != -2:
            self.path.append(slot)
        _fmt_charge_budget(self.budget[], 1)
        ref row = self.syntax[][id]
        if row.node == self.want:
            self.count += 1
            if self.occurrence == self.count or self.occurrence == 0:
                _fmt_charge_budget(self.budget[], UInt64(len(self.path)))
                self.found = self.path.copy()
            if self.occurrence == self.count:
                self.done = True
                if slot != -2:
                    _ = self.path.pop()
                return UInt8(0)
            if self.occurrence == 0 and self.count > 1:
                raise LibError(LibErrorKind.SHAPE, "ambiguous occurrence: supply a one-based occurrence")
            if _binder(row.form):
                if slot != -2:
                    _ = self.path.pop()
                return UInt8(0)
        elif _binder(row.form):
            self.skipped_binder = True
            if slot != -2:
                _ = self.path.pop()
            return UInt8(0)
        var children = len(row.args) + (1 if row.form == 1 else 0)
        if children > 0:
            _fmt_charge_budget(self.budget[], (UInt64(len(self.path)) + 1) * UInt64(children))
        return None

    @always_inline
    def child_state(self, id: Int, state: Int, index: Int, child: Int) -> Int:
        if self.syntax[][id].form == 1:
            return -1 if index == 0 else index - 1
        return index

    @always_inline
    def fold(mut self, id: Int, slot: Int, children: Span[UInt8, _]) -> UInt8:
        if slot != -2:
            _ = self.path.pop()
        return UInt8(0)


struct _FocusFoldPaths[so: ImmOrigin, bo: MutOrigin, po: MutOrigin](GraphFoldHandler, Movable):
    comptime Node = Int
    comptime Result = UInt8
    comptime State = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var budget: Pointer[Budget, Self.bo]
    var target: UInt32
    var path: List[Int]
    var paths: Pointer[List[List[Int]], Self.po]

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        budget: Pointer[Budget, Self.bo],
        target: UInt32,
        initial_path: List[Int],
        paths: Pointer[List[List[Int]], Self.po],
    ):
        self.syntax = syntax
        self.budget = budget
        self.target = target
        self.path = initial_path.copy()
        self.paths = paths

    @always_inline
    def enter(mut self, id: Int, slot: Int) raises LibError -> Optional[UInt8]:
        if slot != -2:
            self.path.append(slot)
        _fmt_charge_budget(self.budget[], 1)
        ref row = self.syntax[][id]
        if row.node == self.target:
            _fmt_charge_budget(self.budget[], UInt64(len(self.path)) + 1)
            self.paths[].append(self.path.copy())
            if slot != -2:
                _ = self.path.pop()
            return UInt8(0)
        if _binder(row.form):
            if slot != -2:
                _ = self.path.pop()
            return UInt8(0)
        var children = len(row.args) + (1 if row.form == 1 else 0)
        if children > 0:
            _fmt_charge_budget(self.budget[], (UInt64(len(self.path)) + 1) * UInt64(children))
        return None

    @always_inline
    def child_state(self, id: Int, state: Int, index: Int, child: Int) -> Int:
        if self.syntax[][id].form == 1:
            return -1 if index == 0 else index - 1
        return index

    @always_inline
    def fold(mut self, id: Int, slot: Int, children: Span[UInt8, _]) -> UInt8:
        if slot != -2:
            _ = self.path.pop()
        return UInt8(0)


struct Focus(Copyable):
    """A versioned occurrence within a `_DagProof` goal's authored syntax, as `Focus`.

    Selection counts occurrences, not shared DAG nodes. A focus records its goal's revision and is refused once the
    goal changes in place.
    """

    var _state: ArcPointer[_DagProofState]
    var _goal: Int
    var _path: List[Int]
    var _revision: UInt64

    def __init__(out self, var _state: ArcPointer[_DagProofState], _goal: Int, var _path: List[Int],
                 _revision: UInt64):
        """Internal constructor; obtain a focus through the proof's lhs, rhs or focus, or `at`.

        Args:
            _state: Owning proof state.
            _goal: Selected goal.
            _path: Authored argument positions from that goal (-1 for an application's function).
            _revision: The goal's revision at selection time.
        """
        self._state = _state^
        self._goal = _goal
        self._path = _path^
        self._revision = _revision

    def _node(self) raises LibError -> Expr:
        self._state[]._open(self._goal)
        if self._revision != self._state[].goals[self._goal].revision:
            raise LibError(LibErrorKind.SHAPE, "stale focus: select the occurrence again")
        var e = self._state[].goals[self._goal].current.value()
        var row = e._row
        ref st = self._state[].session[]
        for slot in self._path:
            st.fmt_charge(1)
            if _binder(st.syntax[row].form):
                raise LibError(LibErrorKind.UNSUPPORTED, "rewriting under a binder requires binder-aware congruence")
            row = st.syntax[row].function if slot < 0 else st.syntax[row].args[slot]
        return Expr(e._state, e._generation, row)

    def expression(self) raises LibError -> Expr:
        """Read the current focused expression.

        Returns:
            The expression at this occurrence.

        Raises:
            LibError: For a stale or inactive focus, or exhausted work.
        """
        return self._node()

    def under(self, name: String = "x") raises LibError -> BinderFocus:
        """Open one lambda or quantifier in an isolated body transformation.

        Args:
            name: A fresh local name; an existing syntax binder name may be reused.

        Returns:
            A body transformation whose finish closes the local through checked congruence.

        Raises:
            LibError: For a nonbinder, stale focus, invalid name or exhausted work. Failure preserves the parent
                and session rows. Opening neither changes the parent goal nor reserves its names.
        """
        var d = self._state[]._session()
        var marks = d._marks()
        try:
            var selected = self._node()
            if not _binder(d._state[].syntax[selected._row].form):
                raise LibError(LibErrorKind.SHAPE, "under requires a selected lambda or quantifier")
            var parent = self._state[].goals[self._goal].frame
            var entry = self._state[].goals[self._goal].entry
            self._state[]._name(name, allow_bound=True, context=entry)
            var opened = _open_binder_body(d, parent, name, selected)
            var input = _freshen_binder_names(self._state, entry, opened[2], name)
            var target = d.equal_at(opened[0], input, input)
            self._state[]._charge(UInt64(name.byte_length()) * 2 + UInt64(len(self._path)) + 3)
            var saved_parent = self.copy()
            var captured = _captured_proof(self._state, self._goal, target, self._state[].name, opened[0])
            var fixed_entry = len(captured[].entries)
            captured[].entries.append(_DagEntry(entry, opened[0], True, opened[1], name, None, String()))
            captured[].local_names.append((fixed_entry, name.copy()))
            captured[].goals[0].entry = fixed_entry
            var body = Transformation(captured^, input)
            return BinderFocus(ArcPointer(_DagBinderFocusData(saved_parent^, opened[0], opened[1], body, False)))
        except e:
            _rollback(d._state[], marks)
            raise e^

    def at(self, expression: Expr, occurrence: Int = 0) raises LibError -> Self:
        """Select a matching subexpression within this focus.

        Args:
            expression: The expression to match, by its term.
            occurrence: One-based authored preorder occurrence; zero requires uniqueness. Quantifier and lambda
                bodies are opaque.

        Returns:
            A nested occurrence focus.

        Raises:
            LibError: For no match, ambiguity, a negative occurrence, a foreign owner, a stale focus, exhausted work,
                or a search requiring binder traversal. Selection does not change the goal.
        """
        var root = self._node()
        var state = self._state[].session.copy()
        _own(state, expression)
        var frame = self._state[].goals[self._goal].frame
        self._state[]._visible(frame, expression)
        if occurrence < 0:
            raise LibError(LibErrorKind.SHAPE, "occurrence is one-based; omit it for a unique match")
        var want = state[].syntax[expression._row].node
        var graph = _SyntaxGraphView(Pointer(to=state[].syntax))
        var handler = _FocusSelectFold(
            Pointer(to=state[].syntax), Pointer(to=state[].budget), want, occurrence, self._path
        )
        _ = dag_fold(graph, root._row, handler, -2)
        if handler.count == 0 or (occurrence > 0 and handler.count < occurrence):
            if handler.skipped_binder:
                raise LibError(LibErrorKind.UNSUPPORTED, "selection inside a binder is not yet supported")
            raise LibError(LibErrorKind.NO_MATCH, "subexpression occurrence was not found")
        var found = handler.found.copy()
        _in_scope(state, frame, expression)
        return Self(self._state.copy(), self._goal, found^, self._revision)

    def to(self, replacement: Expr, using: Step,
           premises: List[Step] = List[Step]()) raises LibError -> Self:
        """Replace this occurrence using a chosen checked equality.

        Args:
            replacement: The desired expression at this occurrence.
            using: Evidence of focused expression = replacement, or a step concluding an equality whose universal
                arguments the endpoints and the premises determine.
            premises: Evidence for every implication premise, in order; none is searched or assumed.

        Returns:
            The refreshed focus, allowing fluent chains.

        Raises:
            LibError: For invalid evidence, conflicting or unresolved arguments, missing, extra or incorrect premises,
                owner or scope errors, a stale focus, or limits. Failure leaves the goal, the focus and the session's
                rows unchanged.
        """
        return _focus_to(self, replacement, _Theorem(using), premises)

    def to(self, replacement: Expr, using: Fact,
           premises: List[Step] = List[Step]()) raises LibError -> Self:
        """Replace this occurrence using a declared equality theorem.

        Args:
            replacement: The desired expression at this occurrence.
            using: A theorem concluding an equality whose type and universal arguments the endpoints and the premises
                determine.
            premises: Evidence for every implication premise, in order; none is searched or assumed.

        Returns:
            The refreshed focus, allowing fluent chains.

        Raises:
            LibError: As the other `to`. Failure leaves the goal, the focus and the session's rows unchanged.
        """
        return _focus_to(self, replacement, _Theorem(using), premises)

    def rw(self, rule: Step, reverse: Bool = False, type_args: List[TypeExpr] = List[TypeExpr](),
           terms: List[Expr] = List[Expr](), using: List[Step] = List[Step]()) raises LibError -> Self:
        """Rewrite this occurrence with an explicitly selected equality.

        Args:
            rule: Equality evidence, or a step concluding an equality.
            reverse: Swap the rule's endpoints by symmetry.
            type_args: Explicit types; none infers them.
            terms: Explicit universal arguments in order; the rest are inferred from this occurrence and the premises.
            using: Evidence for every condition of the rule; none is searched or assumed.

        Returns:
            The refreshed focus at the rule's other endpoint.

        Raises:
            LibError: For a non-equality, ambiguous or conflicting arguments, missing premises, wrong endpoints or
                scopes, a stale focus, or limits. Failure leaves the goal, the focus and the session's rows unchanged.
        """
        return _focus_rw(self, _Theorem(rule), reverse, type_args, terms, using)

    def rw(self, rule: Fact, reverse: Bool = False, type_args: List[TypeExpr] = List[TypeExpr](),
           terms: List[Expr] = List[Expr](), using: List[Step] = List[Step]()) raises LibError -> Self:
        """Rewrite this occurrence with a declared equality theorem.

        Args:
            rule: A theorem concluding an equality.
            reverse: Swap the rule's endpoints by symmetry.
            type_args: Explicit types; none infers them.
            terms: Explicit universal arguments in order; the rest are inferred from this occurrence and the premises.
            using: Evidence for every condition of the theorem; none is searched or assumed.

        Returns:
            The refreshed focus at the rule's other endpoint.

        Raises:
            LibError: As the other `rw`. Failure leaves the goal, the focus and the session's rows unchanged.
        """
        return _focus_rw(self, _Theorem(rule), reverse, type_args, terms, using)

    def change(self, replacement: Expr, unfold: List[Definition] = List[Definition]()) raises LibError -> Self:
        """Restate this occurrence by conversion.

        Args:
            replacement: The convertible replacement expression.
            unfold: Transparent definitions the conversion may unfold; none by default.

        Returns:
            A refreshed focus, its equation carried through the surroundings by congruence.

        Raises:
            LibError: For a replacement that does not convert, a stale selection, invalid types, scopes or owners, or
                exhaustion. Failure leaves the goal and the session's rows unchanged.
        """
        return _focus_change(self, replacement, unfold)

    def fold(self, symbol: Expr, all: Bool = False) raises LibError -> Self:
        """Fold a checked local definition into this selected expression or scope.

        Args:
            symbol: A visible symbol introduced by this proof's `define`.
            all: Replace every original outermost matching occurrence in this selection. Otherwise the selected
                expression itself must match. Matching uses canonical identity; binder bodies remain opaque.

        Returns:
            A refreshed focus at the same subtree. Replacements are never searched again.

        Raises:
            LibError: NO_MATCH if no eligible occurrence exists; also for invalid, stale, foreign or unavailable
                symbols or selections, revision capacity, or exhausted work. Failure preserves the proof, session
                rows and all existing selection versions. Traversal follows the finite authored tree, charging
                each visited occurrence and copied path to the shared allowance (G2).
        """
        return _focus_fold(self, symbol, all)

    def unfold(self, symbol: Expr) raises LibError -> Self:
        """Expand a local definition at this occurrence's head by its equation.

        Args:
            symbol: The visible local definition at this focus's head.

        Returns:
            A refreshed focus with the symbol replaced by its body; applications are expanded through congruence.

        Raises:
            LibError: For a different head, a stale focus, owner or scope errors, or exhaustion. Failure leaves the
                goal, the selection and the session's rows unchanged.
        """
        return _focus_unfold(self, symbol)

    def unfold(self, definition: Definition) raises LibError -> Self:
        """Expand one application of a definition at this occurrence's head by its equation.

        Args:
            definition: The transparent or opaque definition at this focus's head.

        Returns:
            A refreshed focus at the expanded body; the arguments are substituted without capture, nested calls
            stay.

        Raises:
            LibError: For a different head, a stale focus, invalid scope or owner, or exhausted work. Failure leaves
                the goal, the selection and the session's rows unchanged.
        """
        return _focus_unfold(self, definition)


struct Transformation(ImplicitlyCopyable):
    """An expression and its checked edits in an independent captured proof context."""

    var _proof: ArcPointer[_DagProofState]
    var _input: Expr

    def __init__(out self, var proof: ArcPointer[_DagProofState], input: Expr):
        """Internal constructor; use the private proof transformation factory.

        Args:
            proof: The isolated equality draft.
            input: Its original expression.
        """
        self._proof = proof^
        self._input = input

    def input(self) -> Expr:
        """Read the original expression.

        Returns:
            The immutable starting endpoint.
        """
        return self._input

    def output(self) raises LibError -> Expr:
        """Read the current endpoint.

        Returns:
            The expression after the checked edits.

        Raises:
            LibError: For an invalid captured state or exhausted work.
        """
        return self.focus().expression()

    def focus(self) raises LibError -> Focus:
        """Select the complete current output for an explicit edit.

        Returns:
            A versioned focus in this transformation's equality draft.

        Raises:
            LibError: For an invalid captured state or exhausted work.
        """
        var goal = 0
        return _p_lhs(self._proof, goal, False)

    def at(self, expression: Expr, occurrence: Int = 0) raises LibError -> Focus:
        """Select an authored occurrence in the current output.

        Args:
            expression: The subexpression to select.
            occurrence: One-based occurrence, or zero to require uniqueness.

        Returns:
            A checked versioned occurrence focus.

        Raises:
            LibError: For ambiguity, no match, invalid ownership or scope, or exhaustion.
        """
        return self.focus().at(expression, occurrence)

    def use(self, theorem: Step, type_args: List[TypeExpr] = List[TypeExpr](),
            terms: List[Expr] = List[Expr](), using: List[Step] = List[Step]()) raises LibError -> Step:
        """Specialize local evidence in the captured context without editing the expression.

        Args:
            theorem: A visible checked step.
            type_args: Explicit types; a local step has none.
            terms: Universal arguments.
            using: Checked implication premises.

        Returns:
            The specialized local step.

        Raises:
            LibError: For invalid arguments, ownership or scope, or exhausted work. Failure leaves no rows.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            var goal = 0
            d._require_step_scope(theorem, self._proof[].goals[0].frame)
            var result = _p_use(self._proof, goal, False, theorem, type_args, terms, using)
            d._require_step_scope(result, self._proof[].goals[0].frame)
            return result
        except e:
            _rollback(d._state[], marks)
            raise e^

    def use(self, theorem: Fact, type_args: List[TypeExpr] = List[TypeExpr](),
            terms: List[Expr] = List[Expr](), using: List[Step] = List[Step]()) raises LibError -> Step:
        """Specialize a declared fact in the captured context without editing the expression.

        Args:
            theorem: A visible declared fact.
            type_args: Explicit types, or omitted for unambiguous inference.
            terms: Universal arguments.
            using: Checked implication premises.

        Returns:
            The specialized local step.

        Raises:
            LibError: For invalid arguments, ownership or scope, or exhausted work. Failure leaves no rows.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            var goal = 0
            var result = _p_use(self._proof, goal, False, theorem, type_args, terms, using)
            d._require_step_scope(result, self._proof[].goals[0].frame)
            return result
        except e:
            _rollback(d._state[], marks)
            raise e^

    def evidence(self) raises LibError -> Step:
        """Reconstruct the checked equality from input to output with every used dependency.

        Returns:
            Equality evidence in the captured frame; no theorem is declared.

        Raises:
            LibError: For invalid reconstruction or exhausted work. Failure leaves no rows.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            var output = self.output()
            var target = d.equal_at(self._proof[].goals[0].frame, self._input, output)
            var result = d.eq_refl(self._proof[].goals[0].frame, self._input)
            var transport = self._proof[].goals[0].transport
            if transport:
                d._require_step_scope(transport.value(), self._proof[].goals[0].frame)
                result = _rewrite(d, transport.value(), result, [List[Int]()])
            result = d.eq_sym(result)
            result = d.convert(result, target)
            d._require_step_scope(result, self._proof[].goals[0].frame)
            return result
        except e:
            _rollback(d._state[], marks)
            raise e^

    def _apply_step(self, step: Step) raises LibError -> Step:
        var d = self._proof[]._session()
        var frame = self._proof[].goals[0].frame
        self._proof[]._proposition(self._input, frame)
        d._require_step_scope(step, frame)
        var original = step
        if original.statement().node() != self._input.node():
            # Only a checked function-type ACU restatement is permitted here, not an arbitrary new
            # proposition. The mover and the session draw from this same allowance.
            var moved = function_acu_move(d, original, self._input, self._proof[].session[].budget, frame)
            if not moved:
                raise LibError(LibErrorKind.SHAPE, "authored statement differs from kernel evidence")
            original = moved.value()
            d._require_step_scope(original, frame)
        var result = _rewrite(d, self.evidence(), original, [List[Int]()])
        result = d.convert(result, self.output())
        d._require_step_scope(result, frame)
        return result

    def apply(self, fact: Step) raises LibError -> Step:
        """Transport evidence of the original proposition to the output.

        Args:
            fact: Checked evidence of the original proposition in the captured scope.

        Returns:
            New evidence of the output, retaining the premise and rewrite dependencies.

        Raises:
            LibError: For a wrong statement, type, context or owner, or exhaustion. Failure leaves no rows.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            return self._apply_step(self._proof[]._evidence(0, fact))
        except e:
            _rollback(d._state[], marks)
            raise e^

    def apply(self, fact: Fact) raises LibError -> Step:
        """Transport a declared fact of the original proposition to the output.

        Args:
            fact: A visible monomorphic fact of the original proposition.

        Returns:
            New local evidence of the output with every checked dependency.

        Raises:
            LibError: As `apply` of a step; a generic fact needs explicit specialization with `use` first.
        """
        var d = self._proof[]._session()
        var marks = d._marks()
        try:
            return self._apply_step(self._proof[]._evidence(0, fact))
        except e:
            _rollback(d._state[], marks)
            raise e^

    def context(self) raises LibError -> Goal:
        """Inspect the captured variables and assumptions.

        Returns:
            An owned goal snapshot. Its equality target is internal, not an assumed fact.

        Raises:
            LibError: For invalid captured records or exhausted work.
        """
        return _goal_snapshot(self._proof, 0, [])


@fieldwise_init
struct _DagBinderFocusData(Movable):
    var parent: Focus
    var frame: Frame
    var variable: Expr
    var body: Transformation
    var finished: Bool


struct BinderFocus(ImplicitlyCopyable):
    """A scoped body transformation committed through checked binder congruence."""

    var _data: ArcPointer[_DagBinderFocusData]

    def __init__(out self, var data: ArcPointer[_DagBinderFocusData]):
        """Internal constructor; obtain the scope with `Focus.under`.

        Args:
            data: The original selection, fresh fix frame, and independent body edits.
        """
        self._data = data^

    def variable(self) -> Expr:
        """Read the fresh variable, valid only within the body context.

        Returns:
            The local expression that checked scope rules prevent from escaping to the parent.
        """
        return self._data[].variable

    def body(self) -> Transformation:
        """Read the independent transformation of the opened body.

        Returns:
            A transformation supporting targeted edits and captured-context theorem use.
        """
        return self._data[].body

    def finish(self) raises LibError -> Focus:
        """Close the fresh local and commit the edited binder at the original occurrence.

        Returns:
            A refreshed focus in the parent goal.

        Raises:
            LibError: For a stale parent, repeated finish, escaped conditions, invalid evidence or exhausted work.
                Failure preserves the parent and leaves the body available for retry.
        """
        if self._data[].finished:
            raise LibError(LibErrorKind.SHAPE, "binder transformation is already finished")
        var d = self._data[].parent._state[]._session()
        var marks = d._marks()
        try:
            var selected = self._data[].parent._node()
            var parent = self._data[].parent._state[].goals[self._data[].parent._goal].frame
            var evidence = self._data[].body.evidence()
            var output = self._data[].body.output()
            d._require_step_scope(evidence, self._data[].frame)
            var closed = _close_binder_body(d, parent, self._data[].frame, selected, self._data[].variable,
                                           self._data[].body.input(), output, evidence)
            var result = self._data[].parent.to(closed[0], using=closed[1])
            self._data[].finished = True
            return result^
        except e:
            _rollback(d._state[], marks)
            raise e^


# ---------------------------------------------------------------- rewriting and conversion in place


def _focus_to(focus: Focus, replacement: Expr, using: _Theorem,
              premises: List[Step]) raises LibError -> Focus:
    # An equation `selected = replacement` (the evidence itself, or a theorem instantiated at
    # both endpoints and the premises) carried up the occurrence's path by congruence, and the goal advanced.
    var selected = focus._node()
    var proof = focus._state.copy()
    var goal = focus._goal
    var state = proof[].session.copy()
    _own(state, replacement)
    proof[]._rigid_scope(state[].syntax[replacement._row].node)
    var frame = proof[].goals[goal].frame
    _in_scope(state, frame, replacement)
    proof[]._visible(frame, replacement)
    _same(state, using.state())
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var equality: Step
        if len(premises) or len(using.params) or not _infix(state[], using.row, "="):
            equality = _endpoint_equality(proof, goal, selected._row, replacement._row, using, premises, "to")
        else:
            equality = using.evidence(proof, goal)
        ref x = state[].syntax[equality._row]
        if (not _infix(state[], equality._row, "=") or len(x.args) != 2
                or state[].syntax[x.args[0]].node != state[].syntax[selected._row].node
                or state[].syntax[x.args[1]].node != state[].syntax[replacement._row].node):
            raise LibError(LibErrorKind.SHAPE, "rewrite evidence has different equality endpoints")
        if focus._revision == UInt64.MAX:
            raise LibError(LibErrorKind.LIMIT, "focus revision capacity exhausted")
        var sel = goal
        var lifted = _p_lift_rewrite(proof, sel, False, d, proof[].goals[goal].current.value(), focus._path,
                                     replacement, equality, frame)
        proof[]._charge(UInt64(len(focus._path)))
        var result = Focus(proof.copy(), goal, focus._path.copy(), focus._revision + 1)
        proof[]._advance(goal, lifted[0], lifted[1])
        return result^
    except e:
        _rollback(d._state[], marks)
        raise e^


def _endpoint_equality(proof: ArcPointer[_DagProofState], goal: Int, left: Int, right: Int, rule: _Theorem,
                       premises: List[Step], operation: String) raises LibError -> Step:
    # The theorem's arguments inferred from both endpoints and the premises, then
    # instantiated by `use`, which checks every premise.
    var state = proof[].session.copy()
    var inference = _DagInference(proof, goal, rule)
    var conclusion = inference.conclusion
    if not _infix(state[], conclusion, "=") or len(state[].syntax[conclusion].args) != 2:
        raise LibError(LibErrorKind.SHAPE, "endpoint step requires an equality or a theorem concluding equality")
    try:
        if len(inference.premises) != len(premises):
            raise LibError(LibErrorKind.SHAPE, String("endpoint step requires one checked fact for every premise; ",
                                                      "supply premises or specialize with use"))
        inference.match(state[].syntax[conclusion].args[0], left)
        inference.match(state[].syntax[conclusion].args[1], right)
        inference.arguments(List[Expr](), premises)
        var sel = goal
        return _p_use(proof, sel, False, rule, inference.types(), inference.terms(), premises)
    except error:
        if error.kind == LibErrorKind.SHAPE or error.kind == LibErrorKind.NO_MATCH:
            var explanation = Optional[String]()
            try:
                explanation = _endpoint_diagnostic(proof, goal, rule, left, right, premises, operation)
            except:
                # Diagnostic work is optional; the original refusal stays even if replay or formatting exhausts.
                try:
                    explanation = _inference_issue(inference, operation)
                except:
                    pass
            if explanation:
                raise error._with_message(explanation.value())
        raise error^


def _focus_rw(focus: Focus, rule: _Theorem, reverse: Bool, type_args: List[TypeExpr], terms: List[Expr],
              using: List[Step]) raises LibError -> Focus:
    # A plain equality is used as it stands; a theorem with parameters, conditions or explicit
    # arguments is instantiated at the occurrence first, with the inference diagnostics.
    var selected = focus._node()
    var proof = focus._state.copy()
    var goal = focus._goal
    var state = proof[].session.copy()
    _same(state, rule.state())
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var adapted: Step
        if len(rule.params) or len(type_args) or len(terms) or len(using) or not _infix(state[], rule.row, "="):
            var inference = _DagInference(proof, goal, rule)
            var conclusion = inference.conclusion
            if not _infix(state[], conclusion, "=") or len(state[].syntax[conclusion].args) != 2:
                raise LibError(LibErrorKind.SHAPE, "rw requires an equality or a theorem concluding equality")
            try:
                if len(using) != len(inference.premises):
                    raise LibError(LibErrorKind.SHAPE, "rw requires explicit evidence for every theorem premise")
                inference.explicit_types(type_args)
                inference.arguments(terms, using)
                inference.match(state[].syntax[conclusion].args[1 if reverse else 0], selected._row)
                var sel = goal
                adapted = _p_use(proof, sel, False, rule, inference.types(), inference.terms(), using)
            except error:
                if error.kind == LibErrorKind.SHAPE or error.kind == LibErrorKind.NO_MATCH:
                    var explanation = Optional[String]()
                    try:
                        explanation = _rewrite_diagnostic(proof, goal, rule, selected._row, reverse, type_args, terms,
                                                          using)
                    except:
                        # Diagnostic work is optional; never replace a known refusal with a diagnostic-time failure.
                        try:
                            explanation = _inference_issue(inference)
                        except:
                            pass
                    if explanation:
                        raise error._with_message(explanation.value())
                raise error^
        else:
            adapted = rule.evidence(proof, goal)
        ref x = state[].syntax[adapted._row]
        if x.label != "=" or x.function < 0:
            raise LibError(LibErrorKind.SHAPE, "rw requires equality evidence")
        var sides = x.args.copy()
        if reverse:
            var turned = d.eq_sym(adapted)
            return _focus_to(focus, Expr(state, state[].epoch, sides[0]), _Theorem(turned), List[Step]())
        return _focus_to(focus, Expr(state, state[].epoch, sides[1]), _Theorem(adapted), List[Step]())
    except e:
        _rollback(d._state[], marks)
        raise e^


def _focus_change(focus: Focus, replacement: Expr, unfold: List[Definition]) raises LibError -> Focus:
    # Reflexivity converted to `selected = replacement`, then `to`.
    var selected = focus._node()
    var proof = focus._state.copy()
    var state = proof[].session.copy()
    _own(state, replacement)
    var frame = proof[].goals[focus._goal].frame
    proof[]._rigid_scope(state[].syntax[replacement._row].node)
    _in_scope(state, frame, replacement)
    proof[]._visible(frame, replacement)
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var target = selected == replacement
        var evidence = d.convert(d.eq_refl(frame, selected), target, _unfolded(proof, unfold))
        return _focus_to(focus, replacement, _Theorem(evidence), List[Step]())
    except e:
        _rollback(d._state[], marks)
        raise e^


def _unfolded(proof: ArcPointer[_DagProofState], unfold: List[Definition]) raises LibError -> List[Expr]:
    # The constants a conversion may unfold, as `convert` takes them: each definition's constant at its declared
    # type (its type arguments are ignored). One unit per definition.
    var result = List[Expr]()
    for definition in unfold:
        proof[]._charge()
        _own(proof[].session, definition)
        result.append(Expr(definition._state, definition._generation, definition._atom))
    return result^


def _focus_fold(focus: Focus, symbol: Expr, all: Bool) raises LibError -> Focus:
    # LG1/LG2: reverse the checked local equation, then carry each replacement through checked congruence.
    # G9: all replacements run on one draft; only its changed goal is published after every fallible operation.
    var selected = focus._node()
    var proof = focus._state.copy()
    var state = proof[].session.copy()
    _own(state, symbol)
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var sel = focus._goal
        var equation = _p_defining_eq(proof, sel, False, symbol)
        var row = equation._row
        if not _infix(state[], row, "=") or len(state[].syntax[row].args) != 2:
            raise LibError(LibErrorKind.SHAPE, "local definition has no authored equality")
        var body = state[].syntax[row].args[1]
        var backwards = d.eq_sym(proof[]._evidence(sel, equation))
        var target = state[].syntax[body].node
        if not all:
            if state[].syntax[selected._row].node != target:
                raise LibError(LibErrorKind.NO_MATCH, "selected expression is not the local definition's body")
            return focus.to(symbol, using=backwards)

        # Deterministic preorder over original occurrences, stopping at a match or an opaque binder. The authored
        # tree is finite; shared nodes are deliberately visited per occurrence. Every visit and path copy is paid.
        proof[]._charge(UInt64(len(focus._path)) + 1)
        var paths = List[List[Int]]()
        var graph = _SyntaxGraphView(Pointer(to=state[].syntax))
        var handler = _FocusFoldPaths(
            Pointer(to=state[].syntax), Pointer(to=state[].budget), target, focus._path, Pointer(to=paths)
        )
        _ = dag_fold(graph, selected._row, handler, -2)
        if len(paths) == 0:
            raise LibError(LibErrorKind.NO_MATCH, "selected scope contains no occurrence of the local definition's body")
        if UInt64(len(paths)) > UInt64.MAX - focus._revision:
            raise LibError(LibErrorKind.LIMIT, "focus revision capacity exhausted")
        var staged = _copy_proof(proof)
        for path in paths:
            proof[]._charge(UInt64(len(path)) + 1)
            var current = Focus(staged.copy(), sel, path.copy(), staged[].goals[sel].revision)
            _ = current.to(symbol, using=backwards)
        proof[]._charge(UInt64(len(focus._path)) + 1)
        var result = Focus(proof.copy(), sel, focus._path.copy(), staged[].goals[sel].revision)
        var changed = staged[].goals[sel].copy()
        proof[].goals[sel] = changed^
        return result^
    except e:
        _rollback(d._state[], marks)
        raise e^


def _focus_unfold(focus: Focus, symbol: Expr) raises LibError -> Focus:
    # The occurrence's head, the symbol, rewritten by its defining equation.
    var selected = focus._node()
    var proof = focus._state.copy()
    var sel = focus._goal
    var equation = _p_defining_eq(proof, sel, False, symbol)
    ref st = proof[].session[]
    var head = selected._row
    var path = focus._path.copy()
    while st.syntax[head].form == 1:
        st.fmt_charge(1)
        path.append(-1)
        head = st.syntax[head].function
    if st.syntax[head].node != st.syntax[symbol._row].node:
        raise LibError(LibErrorKind.NO_MATCH, "selected expression has a different local definition as its head")
    proof[]._charge(UInt64(len(focus._path)))
    var result = Focus(proof.copy(), focus._goal, focus._path.copy(), focus._revision + 1)
    _ = Focus(proof.copy(), focus._goal, path^, focus._revision).rw(equation)
    return result^


def _defined_head(state: ArcPointer[_DagState], row: Int) raises LibError -> UInt32:
    # The definition an authored head names: an atom whose constant a
    # definition declares, not a core one; NONE otherwise.
    ref st = state[]
    if st.syntax[row].form != 0:
        return NONE
    try:
        var view = st.engine.w[].view()
        var d = view.head(view.node(NodeId(st.syntax[row].node)).head).decl
        if d == NONE or d < view.counts_at(st.core_end)[T_DECL] or view.decl_kind(DeclId(d)) != DECL_DEFINITION:
            return NONE
        return d
    except e:
        raise _kernel_error("reading the bank: ", e)


def _focus_unfold(focus: Focus, definition: Definition) raises LibError -> Focus:
    # The definition's equation at the head's type arguments, carried over the
    # application's spines by congruence; the β-reduced body is authored by substitution, its endpoints checked
    # against the congruence's.
    var selected = focus._node()
    selected._check()
    var proof = focus._state.copy()
    var goal = focus._goal
    var state = proof[].session.copy()
    _own(state, definition)
    var head = selected._row
    var spines = List[Int]()
    while state[].syntax[head].form == 1:
        state[].fmt_charge(1)
        spines.append(head)
        head = state[].syntax[head].function
    var decl = _defined_head(state, head)
    if decl == NONE:
        raise LibError(LibErrorKind.NO_MATCH, "the selected expression does not have this definition as its head")
    if decl != definition._decl:
        raise LibError(LibErrorKind.NO_MATCH, "the selected expression has a different definition as its head")
    var frame = proof[].goals[goal].frame
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var theorem = _Theorem(definition.equation())
        var types = List[TypeExpr]()
        var actual = state[].syntax[head].definition_args.copy()
        if actual:
            state[].fmt_charge(UInt64(len(actual.value()[])))
            for argument in actual.value()[]:
                types.append(_definition_type(state, argument))
        elif len(theorem.params):
            # A kernel-derived or implicitly parameterized symbol carries its visible arguments in its type.
            var inference = _DagInference(proof, goal, theorem)
            inference.match(state[].syntax[inference.conclusion].args[0], head)
            types = inference.types()
        var sel = goal
        var equality = _p_use(proof, sel, False, theorem, types, List[Expr](), List[Step]())
        var replacement = state[].syntax[equality._row].args[1]
        # The definition's syntax is instantiated even with no type arguments. Freshen this RHS before
        # inserting caller arguments: a current argument and any trailing arguments retain their authored names.
        var displayed = _freshen_binder_names(proof, proof[].goals[goal].entry,
                                               Expr(state, state[].epoch, replacement), String())
        replacement = displayed._row
        for offset in range(len(spines)):
            state[].fmt_charge(1)
            var spine = spines[len(spines) - offset - 1]
            var args = state[].syntax[spine].args.copy()
            var reflexivities = List[Step]()
            for argument in args:
                state[].fmt_charge(1)
                var e = Expr(state, state[].epoch, argument)
                _in_scope(state, frame, e)
                reflexivities.append(d.eq_refl(frame, e))
            equality = d.congruence(equality, reflexivities)
            # The β-application in authored syntax; the final endpoints are checked against the congruence's.
            var trailing = List[Int]()
            for argument in args:
                state[].fmt_charge(1)
                if state[].syntax[replacement].form == 4 and len(trailing) == 0:
                    # Instantiation visits the body before replacing this parameter. It can revisit
                    # arguments inserted by earlier betas, but returns this beta's argument without traversing it.
                    var body = _freshen_binder_names(proof, proof[].goals[goal].entry,
                        Expr(state, state[].epoch, state[].syntax[replacement].args[0]), String())
                    replacement = _beta(d, replacement, argument, body._row)
                else:
                    trailing.append(argument)
            if len(trailing):
                replacement = _applied(d, replacement, trailing)
        var statement = _equation_row(d, selected._row, replacement)
        if state[].syntax[statement].node != state[].syntax[equality._row].node:
            raise LibError(LibErrorKind.SHAPE, "authored statement differs from kernel evidence")
        var evidence = _relabel(equality, statement)
        return _focus_to(focus, Expr(state, state[].epoch, replacement), _Theorem(evidence), List[Step]())
    except e:
        _rollback(d._state[], marks)
        raise e^


def _beta(d: Session, lam: Int, argument: Int, body: Int) raises LibError -> Int:
    # The caller has freshened this λ's body in the destination proof. Substitute only now, preserving the current
    # argument's own names (no capture: the rows are rebuilt through the kernel).
    ref st = d._state[]
    _begin(st)
    var marks = d._marks()
    try:
        var memo = Dict[Int, Int]()
        var replacement = _substitute(st, body, st.syntax[st.syntax[lam].binder].local, argument, memo)
        _settle(st)
        return replacement
    except e:
        _rollback(st, marks)
        var kind = LibErrorKind.SHAPE if e.kind == LibErrorKind.SHAPE else _failure(st, e)
        raise _failed(st, e, String("instantiating the definition's body: ", e), kind)


def _applied(d: Session, function: Int, arguments: List[Int]) raises LibError -> Int:
    # An application authored over rows.
    ref st = d._state[]
    _begin(st)
    var marks = d._marks()
    try:
        var row = _build_expr(st, _OP_APPLY, function, arguments, String(), -1)
        _settle(st)
        return row
    except e:
        raise _undone(st, marks, e, String("applying the definition's body: ", e))


def _equation_row(d: Session, left: Int, right: Int) raises LibError -> Int:
    # `left = right` authored over rows.
    ref st = d._state[]
    _begin(st)
    var marks = d._marks()
    try:
        var row = _build_expr(st, _OP_EQ, left, [right], String("="), -1)
        _settle(st)
        return row
    except e:
        raise _undone(st, marks, e, String("stating the unfolded equation: ", e))


def _p_change(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, target: Expr,
              unfold: List[Definition], check: Bool) raises LibError -> Bool:
    # The target replaced by a convertible one, by reflexivity converted to `old = target`.
    # With `check`, a target that does not convert leaves the goal and reports False.
    proof[]._open(sel)
    var state = proof[].session.copy()
    _same(state, target._state)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "forward proof has no target to change")
    var frame = proof[].goals[sel].frame
    proof[]._proposition(target, frame)
    var old = proof[].goals[sel].current.value()
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var equation = old == target
        var constants = _unfolded(proof, unfold)
        if check and len(constants) == 0:
            if not _dag_convertible(d, old, target):
                _rollback(d._state[], marks)
                return False
        var evidence: Step
        if check and len(constants):
            # The conversion itself decides; a refusal that a conversion of the statement to itself repeats is the
            # unfolding set's, any other is no conversion.
            try:
                evidence = d.convert(d.eq_refl(frame, old), equation, constants)
            except error:
                if _exhausted(error):
                    raise error^
                _rollback(d._state[], marks)
                _ = d.convert(d.eq_refl(frame, old), old == old, constants)
                _rollback(d._state[], marks)
                return False
        else:
            evidence = d.convert(d.eq_refl(frame, old), equation, constants)
        proof[]._advance(sel, target, evidence)
        return True
    except e:
        _rollback(d._state[], marks)
        raise e^


def _exhausted(error: LibError) -> Bool:
    # Exhaustion: `LIMIT`, or a kernel error of kind `LIMIT`:
    # a session read that wraps an exhausted allowance reports `KERNEL` with the kernel kind `LIMIT`.
    if error.kind == LibErrorKind.LIMIT:
        return True
    if error.kind != LibErrorKind.KERNEL:
        return False
    if error.refusal:
        return error.refusal.value().kind == RefusalKind.LIMIT
    return error.kernel_kind == ErrorKind.LIMIT


def _p_unfold(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
              definition: Definition) raises LibError:
    # The target's head expanded at the whole target.
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "forward proof has no target to unfold")
    _ = Focus(proof.copy(), sel, List[Int](), proof[].goals[sel].revision).unfold(definition)


def _p_unfold(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, symbol: Expr) raises LibError:
    # Through the whole target's focus.
    _ = _p_focus(proof, sel, root).unfold(symbol)


@fieldwise_init
struct _DagSuggestionData(Movable):
    var proof: ArcPointer[_DagProofState]
    var goal: Int
    var revision: UInt64
    var name: String
    var theorem: Fact
    var types: List[TypeExpr]
    var terms: List[Expr]
    var premises: List[Expr]


struct Suggestion(ImplicitlyCopyable):
    """A read-only theorem application candidate with its remaining premises, as `Suggestion`."""

    var _data: ArcPointer[_DagSuggestionData]

    def __init__(out self, var data: ArcPointer[_DagSuggestionData]):
        """Internal constructor; obtain candidates through `_DagProof.suggest`.

        Args:
            data: The application plan and its originating goal and revision.
        """
        self._data = data^

    def name(self) raises LibError -> String:
        """Read the candidate's registered theorem name.

        Returns:
            An owned name.

        Raises:
            LibError: On exhausted work.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(self._data[].name.byte_length()))
        return self._data[].name.copy()

    def theorem(self) -> Fact:
        """Read the original theorem.

        Returns:
            The unspecialized theorem, not evidence of the current goal.
        """
        return self._data[].theorem

    def type_args(self) raises LibError -> List[TypeExpr]:
        """Read the type instantiation found by discovery.

        Returns:
            Arguments in the theorem's parameter order.

        Raises:
            LibError: On exhausted work.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(len(self._data[].types)))
        return self._data[].types.copy()

    def terms(self) raises LibError -> List[Expr]:
        """Read the term instantiation found by discovery.

        Returns:
            Arguments in universal-binder order.

        Raises:
            LibError: On exhausted work.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(len(self._data[].terms)))
        return self._data[].terms.copy()

    def premises(self) raises LibError -> List[Expr]:
        """Read the remaining obligations without adding them to the proof.

        Returns:
            Expected premise propositions in application order.

        Raises:
            LibError: On exhausted work.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(len(self._data[].premises)))
        return self._data[].premises.copy()
