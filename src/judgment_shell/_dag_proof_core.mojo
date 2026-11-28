"""The core rules of an interactive proof over the bank session, as free functions over a proof's state and its
selected goal (`sel`, updated in place when a rule moves the selection): the header, inspection, intro, intro_var,
witness, split, the disjunct choices, assume, the fact projections, exact and finish. `_DagProof` calls them; the
tactic interpreter can too.
"""
from std.collections import Dict
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import (
    NONE, CtxId, DeclId, HeadId, LocalId, NodeId, PoolId, ProofId, TheoryId, DECL_DEFINITION, DECL_PROVEN, T_DECL,
)
from termbank.dag import K_LOCAL

from ._authored_format import format_syntax, format_type
from .errors import LibError, LibErrorKind
from ._ws_state import (
    _DagState, _OP_APPLY, _OP_EQ, _OP_NOT, _begin, _fact_key, _rollback, _DagTypeSyntax, _RigidParameter, _pool_string,
    _mark, _failed,
)
from ._ws_rows import TypeExpr, _atom_row, _node_type, _pool, _same, _settle
from ._ws_terms import _build_expr, _deepest_free, _first_tvars, _infix, _substitute, _substitute_all, _substitute_types
from ._ws_replay import _Author, _author_type, _ensure_authored, _entry_frame, _head_label
from ._ws_handles import Class, Expr, Fact, Frame, Step, _FRAME_FIX, forall, implies, _own
from .ws_session import Session
from ._dag_views import _decl_name
from ._dag_derived import (
    _cases, _contradiction, exists_elim, exists_intro, iff_intro, iff_left, iff_right, move_to, not_intro,
    _rewrite,
)
from ._dag_proof_state import (
    _BY_EXISTENTIAL, _BY_IFF, _BY_INTRO, _BY_LEFT, _BY_NEGATION, _BY_RIGHT, _BY_SPLIT, _BY_UNIVERSAL, _DagEntry,
    Goal, _DagGoalState, _DagProofState, _DagRule, _fix_variable, _goal_paths, _goal_snapshot,
    _GOAL_DISCARDED, _GOAL_SOLVED, _in_scope,
    _instantiate, _negative, _open_universal, _PARAM_PREFIX, _part, _pooled, _sort_text, _term_type, _type_text,
)


def _p_type_var(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String,
                sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
    proof[]._header()
    proof[]._name(name)
    proof[]._charge(UInt64(len(sort)) + UInt64(name.byte_length()) + 40)
    # A fresh type variable of the proof's own: the next of its
    # suffixes when another proof's holds the name; displayed under the given name.
    var base = String(_PARAM_PREFIX, proof[]._scope_id(), "_", len(proof[].params))
    var internal = base.copy()
    var suffix = 0
    while _pooled(proof[].session, internal):
        proof[]._charge(UInt64(internal.byte_length()) + 1)
        suffix += 1
        internal = String(base, "_", suffix)
    # The variable and its sort text as one operation: a failure (a LIMIT reading the sort) leaves no parameter
    # behind (G9).
    var session = proof[].session.copy()
    var marks = _mark(session[])
    var t: TypeExpr
    var sort_text: String
    try:
        t = proof[]._session().type_var(internal, sort)
        sort_text = _sort_text(session, session[].types[t._row].node)
    except e:
        _rollback(session[], marks)
        raise e^
    ref st = proof[].session[]
    var node = st.types[t._row].node
    st.types.append(_DagTypeSyntax(node, name.copy(), -1, -1, List[Int]()))
    var shown = TypeExpr(t._state, st.epoch, len(st.types) - 1)
    proof[].params.append(shown)
    proof[].param_sorts.append(sort_text^)
    proof[].names[name] = True
    st.tables.rigid_scopes[Int(node)] = _RigidParameter(proof[].scope, shown._row)
    return shown


def _p_variables(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
                 names: List[String], kind: TypeExpr) raises LibError -> List[Expr]:
    # Header parameters are proof-owned fixed locals. Validate the complete finite batch before constructing any,
    # then stage every frame/record before publishing the header. Each name, copied record and fixed local is paid.
    proof[]._header()
    var state = proof[].session.copy()
    _own(state, kind)
    proof[]._rigid_scope(state[].types[kind._row].node)
    var seen = Dict[String, Bool]()
    for name in names:
        proof[]._name(name)
        if name in seen:
            raise LibError(LibErrorKind.SHAPE, "parameter batch repeats a name")
        seen[name] = True
    var d = proof[]._session()
    var marks = d._marks()
    var frame = proof[].goals[0].frame
    var parent = proof[].goals[0].entry
    var entries = List[_DagEntry]()
    var result = List[Expr]()
    try:
        for name in names:
            proof[]._charge(UInt64(name.byte_length()) * 2 + 4)
            var fixed = _fix_variable(d, frame, name, state[].types[kind._row].node)
            # The type's declarations must be visible in the captured header theory, including when the session
            # has since added a declaration. Reading the fresh local also inspects its type's declaration graph.
            proof[]._visible(frame, fixed[1])
            frame = fixed[0]
            entries.append(_DagEntry(parent, frame, True, fixed[1], name, None, String()))
            result.append(fixed[1])
            parent = len(proof[].entries) + len(entries) - 1
        proof[]._charge(UInt64(len(names)) * 3)
    except e:
        _rollback(state[], marks)
        raise e^
    for entry in entries:
        proof[].header.append(len(proof[].entries))
        proof[].entries.append(entry.copy())
    for name in names:
        proof[].names[name] = True
    proof[].goals[0].frame = frame
    proof[].goals[0].entry = parent
    return result^


def _p_vars(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
            names: String, kind: TypeExpr) raises LibError -> List[Expr]:
    # A finite whitespace split; charge input bytes before allocating the labels and one unit per label.
    proof[]._charge(UInt64(names.byte_length()) + 1)
    var labels = List[String]()
    for part in names.split():
        proof[]._charge()
        labels.append(String(part))
    if len(labels) == 0:
        raise LibError(LibErrorKind.SHAPE, "parameter batch must contain a name")
    return _p_variables(proof, sel, root, labels, kind)


def _p_format_fact(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
                   fact: Step) raises LibError -> String:
    proof[]._charge()
    _own(proof[].session, fact)
    if fact._scheme:
        return _p_format_fact(proof, sel, root, fact._scheme.value())
    for entry in proof[].entries:
        proof[]._charge()
        if entry.hyp and entry.hyp.value()._proof == fact._proof and entry.hyp.value()._row == fact._row:
            proof[]._charge(UInt64(entry.text.byte_length()))
            return entry.text.copy()
    return fact.format()


def _p_format_fact(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
                   fact: Fact) raises LibError -> String:
    proof[]._charge()
    _same(proof[].session, fact._state)
    var text = fact.format()
    proof[]._charge(UInt64(text.byte_length()))
    return text^


def _p_given(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String,
             proposition: Expr) raises LibError -> Step:
    proof[]._header()
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "given requires a named theorem header; use assume in a forward proof")
    proof[]._name(name)
    var frame = proof[].goals[0].frame
    proof[]._proposition(proposition, frame)
    var d = proof[]._session()
    var marks = d._marks()
    var assumed: Frame
    var hyp: Step
    var text: String
    try:
        assumed = d.assume(frame, proposition, name)
        hyp = d.hypothesis(assumed)
        text = hyp.format()
        proof[]._charge(UInt64(name.byte_length()) * 2 + UInt64(text.byte_length()) + 2)
    except e:
        _rollback(d._state[], marks)
        raise e^
    var entry = len(proof[].entries)
    proof[].entries.append(_DagEntry(proof[].goals[0].entry, assumed, False, proposition, name, hyp,
                                           text^))
    proof[].header.append(entry)
    proof[].names[name] = True
    proof[].goals[0].frame = assumed
    proof[].goals[0].entry = entry
    return hyp


def _p_goal(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, target: Expr) raises LibError:
    proof[]._header()
    if proof[].forward or not root:
        raise LibError(LibErrorKind.SHAPE, "goal requires a named theorem header")
    var frame = proof[].goals[0].frame
    proof[]._proposition(target, frame)
    var entry = proof[].goals[0].entry
    proof[].goals[0] = _DagGoalState(frame, entry, Optional(target))
    proof[].header_open = False


def _p_target(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> Expr:
    if proof[].forward or proof[].header_open:
        raise LibError(LibErrorKind.SHAPE, "proof has no declared target")
    return proof[].goals[sel].current.value()


def _p_obligations(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> List[Goal]:
    proof[]._charge()
    if proof[].forward or proof[].header_open:
        raise LibError(LibErrorKind.SHAPE, "obligations requires a declared proof")
    var result = List[Goal]()
    if proof[].finished:
        return result^
    var paths = _goal_paths(proof)
    for id in range(len(proof[].goals)):
        proof[]._charge()
        if proof[].goals[id].outstanding():
            result.append(_goal_snapshot(proof, id, paths.get(id).value()))
    return result^


def _p_current_goal(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> Goal:
    proof[]._outstanding(sel)
    var paths = _goal_paths(proof)
    return _goal_snapshot(proof, sel, paths.get(sel).value())


def _p_select(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String) raises LibError -> Int:
    proof[]._charge(UInt64(name.byte_length()) + 1)
    return _p_select_name(proof, sel, root, [name], True)


def _p_select(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, path: List[String]) raises LibError -> Int:
    return _p_select_name(proof, sel, root, path, False)


def _p_select_name(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, path: List[String],
                   short: Bool) raises LibError -> Int:
    proof[]._charge()
    if proof[].forward or proof[].header_open or proof[].finished:
        raise LibError(LibErrorKind.SHAPE, "named selection requires an unfinished declared proof")
    var paths = _goal_paths(proof)
    var selected = -1
    for id in range(len(proof[].goals)):
        proof[]._charge()
        var candidate = paths.get(id)
        if not candidate:
            continue
        var parts = candidate.value().copy()
        var matches = True
        if short:
            proof[]._charge(UInt64(path[0].byte_length()) + 1)
            matches = path[0] == (parts[len(parts) - 1] if len(parts) else proof[].name)
        elif len(path) != len(parts):
            matches = False
        else:
            for i in range(len(path)):
                proof[]._charge(UInt64(path[i].byte_length()) + 1)
                if path[i] != parts[i]:
                    matches = False
                    break
        if matches:
            if selected >= 0:
                raise LibError(LibErrorKind.SHAPE, "goal name is ambiguous; select its full path")
            selected = id
    if selected < 0: raise LibError(LibErrorKind.NO_MATCH, "no outstanding goal has this name or path")
    return selected


def _p_select(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, goal: Goal) raises LibError -> Int:
    proof[]._charge()
    _same(proof[].session, goal._data[].proof[].session)
    if Pointer(to=proof[]) != Pointer(to=goal._data[].proof[]):
        raise LibError(LibErrorKind.SHAPE, "goal belongs to another proof")
    var id = goal._data[].id
    if proof[].finished or id < 0 or id >= len(proof[].goals):
        raise LibError(LibErrorKind.SHAPE, "goal is no longer outstanding")
    if not proof[].goals[id].outstanding():
        raise LibError(LibErrorKind.SHAPE, "goal was solved or replaced; inspect the remaining obligations")
    return id


def _p_format(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> String:
    var goals = _p_obligations(proof, sel, root)
    proof[]._charge(UInt64(proof[].name.byte_length()) + 32)
    var text = String(proof[].name, ": ")
    if proof[].finished:
        text += "finished"
    elif len(goals) == 0:
        text += "ready to finish"
    else:
        text += String(len(goals), " obligation" if len(goals) == 1 else " obligations")
        for goal in goals:
            proof[]._charge(UInt64(goal._data[].text.byte_length()) + 2)
            text += String("\n\n", goal._data[].text)
    return text^


def _p_intro(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, var name: String = "h",
             fresh: Bool = False) raises LibError -> Step:
    proof[]._open(sel)
    if proof[].forward: raise LibError(LibErrorKind.SHAPE, "use assume in a forward proof")
    var d = proof[]._session()
    var goal = proof[].goals[sel].copy()
    var current = goal.current.value()
    var negative = _negative(d._state[], current._row)
    if negative:
        proof[]._charge()
    else:
        ref x = d._state[].syntax[current._row]
        if x.label != "→" or x.function < 0:
            raise LibError(LibErrorKind.SHAPE, "intro requires an implication or negation")
    if fresh:
        name = proof[]._fresh(name, goal.entry)
    var premise = _part(current, 0)
    var marks = d._marks()
    var assumed: Frame
    var hyp: Step
    var text: String
    var consequent: Expr
    try:
        consequent = d.false_() if negative else _part(current, 1)
        assumed = d.assume(goal.frame, premise, name)
        hyp = d.hypothesis(assumed)
        text = hyp.format()
        proof[]._charge(UInt64(name.byte_length()) * 2 + UInt64(text.byte_length()) + 2)
    except e:
        _rollback(d._state[], marks)
        raise e^
    var entry = len(proof[].entries)
    proof[].entries.append(_DagEntry(goal.entry, assumed, False, premise, name, hyp, text^))
    var child = proof[]._add_goal(assumed, entry, consequent, goal.label)
    var kind = _BY_NEGATION if negative else _BY_INTRO
    proof[].goals[sel].refine(proof[]._rule(kind, [child], Optional(assumed)))
    sel = child
    return hyp


def _p_intro_var(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, var name: String = "x",
                 fresh: Bool = False) raises LibError -> Expr:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "intro_var requires a declared universal goal")
    var d = proof[]._session()
    var goal = proof[].goals[sel].copy()
    var current = goal.current.value()
    if fresh:
        name = proof[]._fresh(name, goal.entry, allow_bound=True)
    else:
        proof[]._name(name, allow_bound=True, context=goal.entry)
    if d._state[].syntax[current._row].form != 3:
        raise LibError(LibErrorKind.SHAPE, "intro_var requires a universal goal")
    proof[]._charge(UInt64(name.byte_length()) + 3)
    var opened = _open_universal(d, goal.frame, name, current)
    var entry = len(proof[].entries)
    proof[].entries.append(_DagEntry(goal.entry, opened[0], True, opened[1], name, None, String()))
    var child = proof[]._add_goal(opened[0], entry, opened[2], goal.label)
    proof[].goals[sel].refine(proof[]._rule(_BY_UNIVERSAL, [child], Optional(opened[0])))
    proof[].local_names.append((entry, name.copy()))
    sel = child
    return opened[1]


def _p_witness(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, value: Expr) raises LibError:
    _ = _p_witness_checked(proof, sel, root, value, False)


def _p_witness_checked(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, value: Expr,
                       check: Bool) raises LibError -> Bool:
    # With `check`, a witness of another type than the binder's leaves the goal and reports False.
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "witness requires a declared existential goal")
    var d = proof[]._session()
    var goal = proof[].goals[sel].copy()
    var current = goal.current.value()
    if d._state[].syntax[current._row].form != 7:
        raise LibError(LibErrorKind.SHAPE, "witness requires an existential goal")
    _own(d._state, value)
    proof[]._charge()
    proof[]._rigid_scope(d._state[].syntax[value._row].node)
    _in_scope(d._state, goal.frame, value)
    proof[]._visible(goal.frame, value)
    var binder_type = d._state[].syntax[current._row].type_id
    if binder_type < 0:
        raise LibError(LibErrorKind.SHAPE, "an existential without its binder's type")
    var witness_type = _term_type(d._state, d._state[].syntax[value._row].node)
    if witness_type != d._state[].types[binder_type].node:
        if check:
            return False
        # As the kernel refuses the predicate's application to it.
        raise LibError(LibErrorKind.KERNEL, "argument 1 does not have the function's domain type")
    proof[]._charge(2)
    var body = _instantiate(d, current, value)
    var child = proof[]._add_goal(goal.frame, goal.entry, body, goal.label)
    var variable = Expr(current._state, current._generation, d._state[].syntax[current._row].binder)
    var rule = _DagRule(_BY_EXISTENTIAL, [child])
    rule.variable = variable
    rule.body = _part(current, 0)
    rule.witness = value
    proof[].goals[sel].refine(rule^)
    sel = child
    return True


def _p_split(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> List[Int]:
    proof[]._open(sel)
    if proof[].forward: raise LibError(LibErrorKind.SHAPE, "forward proof has no target to split")
    var d = proof[]._session()
    var goal = proof[].goals[sel].copy()
    var current = goal.current.value()
    var equivalence = _infix(d._state[], current._row, "↔")
    var first_target: Expr
    var second_target: Expr
    if equivalence:
        proof[]._charge(3)
        var a = _part(current, 0)
        var b = _part(current, 1)
        var marks = d._marks()
        try:
            first_target = implies(a, b)
            second_target = implies(b, a)
        except e:
            _rollback(d._state[], marks)
            raise e^
    else:
        ref x = d._state[].syntax[current._row]
        if x.label != "∧" or x.function < 0:
            raise LibError(LibErrorKind.SHAPE, "split requires a conjunction or equivalence")
        proof[]._charge(2)
        first_target = _part(current, 0)
        second_target = _part(current, 1)
    var first = proof[]._add_goal(goal.frame, goal.entry, first_target, goal.label)
    _ = proof[]._add_goal(goal.frame, goal.entry, second_target, goal.label)
    var kind = _BY_IFF if equivalence else _BY_SPLIT
    proof[].goals[sel].refine(proof[]._rule(kind, [first, first + 1]))
    var result = List[Int]()
    result.append(first)
    result.append(first + 1)
    return result^


def _p_choose_left(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError:
    _p_choose(proof, sel, root, 0)


def _p_choose_right(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError:
    _p_choose(proof, sel, root, 1)


def _p_choose(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, side: Int) raises LibError:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "disjunction introduction requires a declared goal")
    var d = proof[]._session()
    var goal = proof[].goals[sel].copy()
    var current = goal.current.value()
    if not _infix(d._state[], current._row, "∨") or len(d._state[].syntax[current._row].args) != 2:
        raise LibError(LibErrorKind.SHAPE, "choose_left and choose_right require a disjunction goal")
    proof[]._proposition(current, goal.frame)
    var target = _part(current, side)
    proof[]._proposition(target, goal.frame)
    proof[]._charge(2)
    var child = proof[]._add_goal(goal.frame, goal.entry, target, goal.label)
    proof[].goals[sel].refine(proof[]._rule(_BY_LEFT if side == 0 else _BY_RIGHT, [child]))
    sel = child


def _p_assume(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool,
              proposition: Expr) raises LibError -> Step:
    proof[]._open(sel)
    if not proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "use intro to discharge a goal's premise")
    var frame = proof[].goals[sel].frame
    proof[]._proposition(proposition, frame)
    var d = proof[]._session()
    var marks = d._marks()
    var assumed: Frame
    var hyp: Step
    var text: String
    try:
        assumed = d.assume(frame, proposition)
        hyp = d.hypothesis(assumed)
        text = hyp.format()
        proof[]._charge(2)
    except e:
        _rollback(d._state[], marks)
        raise e^
    var entry = len(proof[].entries)
    proof[].entries.append(_DagEntry(proof[].goals[sel].entry, assumed, False, proposition,
                                           String(), hyp, text^))
    proof[].header.append(entry)
    proof[].goals[sel].frame = assumed
    proof[].goals[sel].entry = entry
    return hyp


def _p_left(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, fact: Step) raises LibError -> Step:
    return _p_project(proof, sel, root, fact, 0)


def _p_right(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, fact: Step) raises LibError -> Step:
    return _p_project(proof, sel, root, fact, 1)


def _p_project(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, fact: Step,
               side: Int) raises LibError -> Step:
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var step = proof[]._evidence(sel, fact)
        ref x = d._state[].syntax[step._row]
        var iff = x.form == 2 and x.label == "↔"
        var conjunction = x.label == "∧" and x.function >= 0
        if iff:
            return iff_left(d, step) if side == 0 else iff_right(d, step)
        if conjunction:
            return d.and_left(step) if side == 0 else d.and_right(step)
        raise LibError(LibErrorKind.SHAPE, "projection requires a conjunction or equivalence")
    except e:
        _rollback(d._state[], marks)
        raise e^


def _p_conjoin(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, left: Step,
               right: Step) raises LibError -> Step:
    var d = proof[]._session()
    var marks = d._marks()
    try:
        var a = proof[]._evidence(sel, left)
        var b = proof[]._evidence(sel, right)
        return d.and_intro(a, b)
    except e:
        _rollback(d._state[], marks)
        raise e^


def _p_exact(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, fact: Step) raises LibError:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "finish a forward proof with its result fact")
    var d = proof[]._session()
    var marks = d._marks()
    var solution: Step
    try:
        var step = proof[]._evidence(sel, fact)
        solution = proof[]._close(sel, step)
    except e:
        _rollback(d._state[], marks)
        raise e^
    proof[].goals[sel].status = _GOAL_SOLVED
    proof[].goals[sel].solution = solution


def _p_exact(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, fact: Fact) raises LibError:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "finish a forward proof with its result fact")
    var d = proof[]._session()
    var marks = d._marks()
    var solution: Step
    try:
        var step = proof[]._evidence(sel, fact)
        solution = proof[]._close(sel, step)
    except e:
        _rollback(d._state[], marks)
        raise e^
    proof[].goals[sel].status = _GOAL_SOLVED
    proof[].goals[sel].solution = solution


def _p_refresh(proof: ArcPointer[_DagProofState]) raises LibError:
    # Stage only the construction sites. Goal identities, lexical entries, solutions and header handles stay live.
    if proof[].forward or proof[].header_open or proof[].finished:
        raise LibError(LibErrorKind.SHAPE, "refresh requires an unfinished declared proof")
    var d = proof[]._session()
    ref st = d._state[]
    _begin(st)
    var marks = d._marks()
    var root: UInt32
    var contexts = List[Tuple[Int, UInt32]]()
    var rebases = Dict[UInt32, UInt32]()
    try:
        root = d._refresh_context(proof[].root, rebases)
        for i in range(len(proof[].goals)):
            proof[]._charge()
            ref goal = proof[].goals[i]
            if goal.status == _GOAL_DISCARDED:
                continue
            if goal.revision == UInt64.MAX:
                raise LibError(LibErrorKind.LIMIT, "goal revision capacity exhausted")
            contexts.append((i, d._refresh_context(goal.frame, rebases)))
        try:
            _settle(st)
        except e:
            raise _failed(st, e, String("checking refreshed proof frames: ", e))
    except e:
        _rollback(st, marks)
        raise e^
    proof[].root._install_rebase(root)
    for item in contexts:
        ref goal = proof[].goals[item[0]]
        goal.frame._install_rebase(item[1])
        goal.revision += 1


def _p_admit(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, name: String,
             reason: String) raises LibError:
    proof[]._open(sel)
    if proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "admission requires a declared goal")
    var d = proof[]._session()
    ref st = d._state[]
    proof[]._charge(UInt64(name.byte_length()) + UInt64(reason.byte_length()) + 2)
    if name.byte_length() == 0 or reason.byte_length() == 0 or name == proof[].name or name in st.tables.names:
        raise LibError(LibErrorKind.SHAPE, "admission requires a fresh separate name and an explanation")
    if d._site_signature(proof[].goals[sel].frame) != st.engine.sig:
        raise LibError(LibErrorKind.SHAPE, "admission cannot change a proof's canonical signature")
    var chain = proof[]._chain(proof[].goals[sel].entry)
    var old_root = proof[].root
    var old_frames = List[Tuple[Int, Frame, UInt64]]()
    for i in range(len(proof[].goals)):
        old_frames.append((i, proof[].goals[i].frame, proof[].goals[i].revision))
    var marks = d._marks()
    try:
        var statement = proof[].goals[sel].current.value()
        for i in range(len(chain) - 1, -1, -1):
            proof[]._charge()
            var entry = proof[].entries[chain[i]].copy()
            if entry.fixed:
                statement = forall(entry.expr, statement)
            else:
                statement = implies(entry.expr, statement)
        var admitted = d._admit_axiom(name, statement, reason)
        _p_refresh(proof)
        var gframe = proof[].goals[sel].frame
        var step = d.use(gframe, admitted, type_args=admitted.type_params())
        for idx in chain:
            proof[]._charge()
            var entry = proof[].entries[idx].copy()
            if entry.fixed:
                step = d.forall_elim(step, entry.expr)
            else:
                step = d.imp_elim(step, d.hypothesis(entry.frame, gframe))
        _p_exact(proof, sel, root, step)
    except e:
        proof[].root = old_root
        for item in old_frames:
            proof[].goals[item[0]].frame = item[1]
            proof[].goals[item[0]].revision = item[2]
        _rollback(st, marks)
        raise e^


def _p_closed(proof: ArcPointer[_DagProofState]) raises LibError -> Step:
    # Reconstruct and discharge the header, without declaring the theorem. This
    # is shared by local finish and joined worker proof transfer.
    var d = proof[]._session()
    var closed = proof[]._reconstruct()
    for offset in range(len(proof[].header)):
        proof[]._charge()
        var entry = proof[].header[len(proof[].header) - offset - 1]
        var frame = proof[].entries[entry].frame
        if proof[].entries[entry].fixed:
            closed = d.forall_intro(frame, closed)
        else:
            closed = d.imp_intro(frame, closed)
    return closed


def _p_finish(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool) raises LibError -> Fact:
    if (not root or proof[].finished or proof[].forward or proof[].header_open):
        raise LibError(LibErrorKind.SHAPE, "finish requires the unfinished root of a declared proof")
    var d = proof[]._session()
    var marks = d._marks()
    var result: Fact
    try:
        var closed = _p_closed(proof)
        ref name = proof[].name
        if name in d._state[].tables.names:
            raise LibError(LibErrorKind.SHAPE, "theorem name is already registered")
        proof[]._charge(UInt64(name.byte_length()) * 2 + 2)
        result = d.prove_step(name, closed, keep_evidence=not len(proof[].params))
        _retain_parameters(proof, result)
    except e:
        _rollback(d._state[], marks)
        raise e^
    proof[].finished = True
    return result


def _p_finish(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, fact: Step) raises LibError -> Step:
    proof[]._open(sel)
    if not root or not proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "finish(fact) requires a forward proof")
    var d = proof[]._session()
    var marks = d._marks()
    var closed: Step
    try:
        closed = proof[]._evidence(sel, fact)
        closed = _p_forward_close(proof, sel, root, d, closed)
    except e:
        _rollback(d._state[], marks)
        raise e^
    proof[].finished = True
    return closed


def _p_finish(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, fact: Fact) raises LibError -> Step:
    proof[]._open(sel)
    if not root or not proof[].forward:
        raise LibError(LibErrorKind.SHAPE, "finish(fact) requires a forward proof")
    var d = proof[]._session()
    var marks = d._marks()
    var closed: Step
    try:
        closed = proof[]._evidence(sel, fact)
        closed = _p_forward_close(proof, sel, root, d, closed)
    except e:
        _rollback(d._state[], marks)
        raise e^
    proof[].finished = True
    return closed


def _retain_parameters(proof: ArcPointer[_DagProofState], fact: Fact) raises LibError:
    if len(proof[].params):
        # Unused parameters are retained too: charge their complete copy before allocating or publishing it.
        proof[]._charge(UInt64(len(proof[].params)) + 1)
        var nodes = List[UInt32](capacity=len(proof[].params))
        for t in proof[].params:
            nodes.append(proof[].session[].types[t._row].node)
        proof[].session[].tables.header_params.set(Int(fact._decl), nodes^)


def _p_forward_close(proof: ArcPointer[_DagProofState], mut sel: Int, root: Bool, d: Session,
                     step: Step) raises LibError -> Step:
    # Export the finite header innermost first. A fixed parameter mentioned by authored
    # syntax is retained even when canonical computation erased it. Other dependencies and unused frames follow
    # the checked `discharge` rule. One unit per entry, plus `_deepest_free`'s charged walk of authored syntax.
    var count = len(proof[].header)
    var closed = step
    for offset in range(count):
        proof[]._charge()
        var entry = proof[].entries[proof[].header[count - offset - 1]].copy()
        var authored = False
        if entry.fixed:
            try:
                authored = _deepest_free(d._state[], [closed._row], List[UInt32]()) == entry.frame._context
            except e:
                raise _failed(d._state[], e, String("reading the header parameter's occurrences: ", e))
        if authored:
            closed = d.forall_intro(entry.frame, closed)
        else:
            closed = d.discharge(closed, [entry.frame])
    if len(proof[].params):
        # A generic result, like a named proof, must qualify as a Proven declaration (including sort witnesses).
        # Its checked declaration lets use/apply follow the same specialization path for either form of theorem.
        var scope = proof[]._scope_id()
        var suffix = 0
        var name = String("_authoring_theorem_", scope, "_", suffix)
        while _pooled(proof[].session, name):
            proof[]._charge(UInt64(name.byte_length()) + 1)
            suffix += 1
            name = String("_authoring_theorem_", scope, "_", suffix)
        var fact = d.prove_step(name, closed)
        _retain_parameters(proof, fact)
        closed._scheme = fact
    return closed
