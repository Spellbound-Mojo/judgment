"""Inference and its diagnostics for an interactive proof over the bank session: the theorem a rule applies
(`_Theorem`), `_DagInference` over authored rows and bank type nodes, and the premise, rewrite, endpoint and application
diagnostics.
"""
from std.collections import Dict
from std.memory import ArcPointer
from termbank import Budget
from termbank.dag import (
    NONE, CtxId, DeclId, HeadId, LocalId, NodeId, PoolId, ProofId, TheoryId, DECL_DEFINITION, DECL_PROVEN, T_DECL,
)
from termbank.dag import K_LOCAL

from ._authored_format import format_syntax, format_type
from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import (
    _DagState, _OP_APPLY, _OP_EQ, _OP_NOT, _fact_key, _failure, _rollback, _DagTypeSyntax, _pool_string, _mark, _undone,
)
from ._ws_rows import TypeExpr, _atom_row, _node_type, _pool, _same, _settle
from ._ws_terms import _build_expr, _deepest_free, _first_tvars, _infix, _substitute, _substitute_all, _substitute_types
from ._ws_replay import _Author, _author_type, _ensure_authored, _entry_frame, _head_label
from ._ws_handles import Class, Expr, Fact, Frame, Step, _FRAME_FIX, implies, _own
from .ws_session import Session
from ._dag_views import _decl_name
from ._dag_derived import (
    _cases, _contradiction, exists_elim, exists_intro, iff_intro, iff_left, iff_right, move_to, not_intro,
    _rewrite,
)
from ._dag_proof_state import (
    _DagProofState, _in_scope, _negative, _part, _term_type, _type_row, _type_text,
)


# ---------------------------------------------------------------- theorems, inference and diagnostics


struct _Theorem(Copyable):
    # A theorem a rule applies: a declared fact (cited or used where it applies) or a proof-local step, its statement
    # as authored, and its type parameters: in its proof header's order, unused ones included, when a proof declared
    # it, else its statement's type variables in first-occurrence order (Definition S-3); a
    # forward step carries its checked scheme, and an ordinary local step has no parameters. `statement_params`
    # are the statement's, the order `Session.use` takes.
    var fact: Optional[Fact]
    var step: Optional[Step]
    var row: Int
    var params: List[UInt32]
    var statement_params: List[UInt32]

    def __init__(out self, fact: Fact) raises LibError:
        fact._check()
        _ensure_authored(fact._state, fact._decl, fact._part)
        var row = fact._state[].tables.fact_rows.get(_fact_key(fact._decl, fact._part))
        if not row:
            raise LibError(LibErrorKind.UNSUPPORTED, "using a fact with no authored statement")
        self.fact = fact
        self.step = None
        self.row = row.value()
        try:
            self.statement_params = _first_tvars(fact._state[], fact._state[].syntax[self.row].node)
        except e:
            if _failure(fact._state[], e) == LibErrorKind.LIMIT:
                raise LibError(LibErrorKind.LIMIT, String("reading the fact's statement: ", e))
            raise _kernel_error("reading the fact's statement: ", e)
        fact._state[].fmt_charge(UInt64(len(self.statement_params)) + 1)
        self.params = self.statement_params.copy()
        var key = _fact_key(fact._decl, fact._part)
        if key in fact._state[].tables.header_params:
            # Dict.get owns its value: pay for that header vector before obtaining the Optional copy.
            fact._state[].fmt_charge(UInt64(fact._state[].tables.header_params.arity(key)))
        var header = fact._state[].tables.header_params.get(key)
        if header:
            var covered = True
            for p in self.statement_params:
                fact._state[].fmt_charge(1)
                var found = False
                for q in header.value():
                    fact._state[].fmt_charge(1)
                    if q == p:
                        found = True
                covered = covered and found
            if covered:
                fact._state[].fmt_charge(UInt64(len(header.value())))
                self.params = header.value().copy()

    def __init__(out self, step: Step) raises LibError:
        step._check()
        if step._scheme:
            self = Self(step._scheme.value())
            return
        self.fact = None
        self.step = step
        self.row = step._row
        self.params = List[UInt32]()
        self.statement_params = List[UInt32]()

    def state(self) -> ArcPointer[_DagState]:
        if self.fact:
            return self.fact.value()._state.copy()
        return self.step.value()._state.copy()

    def statement(self) -> Expr:
        if self.fact:
            var f = self.fact.value()
            return Expr(f._state, f._generation, self.row)
        var s = self.step.value()
        return Expr(s._state, s._generation, self.row)


def _logical(form: Int, text: String) -> Bool:
    return form == 2 and (text == "=" or text == "∧" or text == "∨" or text == "→" or text == "↔")


def _binder(form: Int) -> Bool:
    return form == 3 or form == 4 or form == 7


def _has_parameters(state: ArcPointer[_DagState], start: Int) raises LibError -> Bool:
    # Whether a statement's leading universals and implications hold a universal. One unit per layer.
    var row = start
    while True:
        state[].fmt_charge(1)
        if state[].syntax[row].form == 3:
            return True
        if not _infix(state[], row, "→"):
            return False
        row = state[].syntax[row].args[1]


struct _DagInference(Movable):
    # Inference over authored rows and bank type nodes: a theorem's leading universals (`variables`, their
    # binder rows) and implication premises, its conclusion, and the instances matching finds for its type
    # parameters (type variable nodes) and its variables. A conflict or a missing instance records its parameter for
    # the diagnostics.
    var proof: ArcPointer[_DagProofState]
    var frame: Frame
    var theorem: _Theorem
    var variables: List[Int]
    var premises: List[Int]
    var conclusion: Int
    var type_map: Dict[Int, UInt32]
    var term_map: Dict[Int, Int]
    var parameters: Dict[Int, Bool]
    var unknowns: Dict[Int, Bool]
    var issue_term: Int
    var issue_type: Int
    var conflicting_type: Bool

    def __init__(out self, proof: ArcPointer[_DagProofState], goal: Int, theorem: _Theorem) raises LibError:
        self.proof = proof.copy()
        self.frame = proof[].goals[goal].frame
        self.theorem = theorem.copy()
        self.variables = List[Int]()
        self.premises = List[Int]()
        self.type_map = Dict[Int, UInt32]()
        self.term_map = Dict[Int, Int]()
        self.parameters = Dict[Int, Bool]()
        self.unknowns = Dict[Int, Bool]()
        self.issue_term = -1
        self.issue_type = -1
        self.conflicting_type = False
        var state = proof[].session.copy()
        _same(state, theorem.state())
        for parameter in theorem.params:
            state[].fmt_charge(1)
            self.parameters[Int(parameter)] = True
        var row = theorem.row
        while True:
            state[].fmt_charge(1)
            if state[].syntax[row].form == 3:
                var variable = state[].syntax[row].binder
                self.variables.append(variable)
                self.unknowns[variable] = True
                row = state[].syntax[row].args[0]
            elif _infix(state[], row, "→"):
                self.premises.append(state[].syntax[row].args[0])
                row = state[].syntax[row].args[1]
            else:
                break
        self.conclusion = row

    def _type_of(self, row: Int) raises LibError -> UInt32:
        return _term_type(self.proof[].session, self.proof[].session[].syntax[row].node)

    def _types(mut self, pattern: UInt32, actual: UInt32) raises LibError:
        var seen = Dict[UInt64, Bool]()
        self._types_seen(pattern, actual, seen)

    def _types_seen(mut self, pattern: UInt32, actual: UInt32, mut seen: Dict[UInt64, Bool]) raises LibError:
        # Match a type against an instance, binding the theorem's unbound parameters; a parameter already bound must
        # meet its instance again, and every other node its own. The bindings are committed only when the whole
        # type matches. Repeated canonical pairs are skipped within one match; failed calls publish nothing.
        var state = self.proof[].session.copy()
        var root_key = (UInt64(pattern) << 32) | UInt64(actual)
        if root_key in seen:
            state[].fmt_charge(1)
            return
        var updates = Dict[Int, UInt32]()
        var local_seen = Dict[UInt64, Bool]()
        var pending: List[Tuple[UInt32, UInt32]] = [(pattern, actual)]
        var failed = False
        while len(pending) and not failed:
            state[].fmt_charge(1)
            var pair = pending.pop()
            var a = pair[0]
            var b = pair[1]
            var key = (UInt64(a) << 32) | UInt64(b)
            if key in seen or key in local_seen:
                continue
            local_seen[key] = True
            if a == NONE or b == NONE:
                failed = True
                break
            if Int(a) in self.parameters:
                var bound = self.type_map.get(Int(a))
                if not bound:
                    bound = updates.get(Int(a))
                if bound:
                    if bound.value() != b:
                        self.issue_type = Int(a)
                        self.conflicting_type = True
                        failed = True
                else:
                    updates[Int(a)] = b
                continue
            var same_head: Bool
            var arity = 0
            try:
                var view = state[].engine.w[].view()
                var ra = view.node(NodeId(a))
                var rb = view.node(NodeId(b))
                same_head = ra.head == rb.head and ra.payload == rb.payload and ra.arity == rb.arity
                if same_head and (a != b or len(self.parameters) > 0):
                    arity = Int(ra.arity)
            except e:
                raise _kernel_error("reading a type: ", e)
            if not same_head:
                failed = True
                break
            if arity > 0:
                state[].fmt_charge(UInt64(arity))
                try:
                    var view = state[].engine.w[].view()
                    for i in range(arity - 1, -1, -1):
                        var ka = view.child(NodeId(a), i).index
                        var kb = view.child(NodeId(b), i).index
                        var ckey = (UInt64(ka) << 32) | UInt64(kb)
                        if ckey not in seen and ckey not in local_seen:
                            pending.append((ka, kb))
                except e:
                    raise _kernel_error("reading a type: ", e)
        if failed:
            raise LibError(LibErrorKind.NO_MATCH, "types do not match")
        state[].fmt_charge(UInt64(len(updates)) + UInt64(len(local_seen)) + 1)
        for item in updates.items():
            self.proof[]._rigid_scope(item.value)
        for item in updates.items():
            self.type_map[item.key] = item.value
        for item in local_seen.items():
            seen[item.key] = True

    def _term(mut self, variable: Int, actual: Int) raises LibError:
        var state = self.proof[].session.copy()
        var known = self.term_map.get(variable)
        if known and state[].syntax[known.value()].node != state[].syntax[actual].node:
            self.issue_term = variable
            raise LibError(LibErrorKind.NO_MATCH, "inferred term arguments conflict")
        _in_scope(state, self.frame, Expr(state, state[].epoch, actual))
        self.proof[]._visible(self.frame, Expr(state, state[].epoch, actual))
        self.proof[]._rigid_scope(state[].syntax[actual].node)
        if not known:
            self.term_map[variable] = actual

    def match(mut self, pattern: Int, actual: Int) raises LibError:
        # Matching over authored rows: a variable takes its first compatible instance (preserving deterministic
        # authored representatives under DAG memoization); equal nodes match after type checking; otherwise the
        # forms and their parts, logical connectives by label. Distinct authored pairs are visited once in
        # left-to-right pre-order.
        var state = self.proof[].session.copy()
        var seen = Dict[UInt64, Bool]()
        var seen_types = Dict[UInt64, Bool]()
        var pending: List[Tuple[Int, Int]] = [(pattern, actual)]
        while len(pending):
            state[].fmt_charge(1)
            var pair = pending.pop()
            var a = pair[0]
            var b = pair[1]
            var key = (UInt64(UInt32(a)) << 32) | UInt64(UInt32(b))
            if key in seen:
                continue
            seen[key] = True
            self._types_seen(self._type_of(a), self._type_of(b), seen_types)
            if a in self.unknowns:
                self._term(a, b)
                continue
            if state[].syntax[a].node == state[].syntax[b].node:
                continue
            var form = state[].syntax[a].form
            if _binder(form) or _binder(state[].syntax[b].form):
                raise LibError(LibErrorKind.NO_MATCH, "supply explicit arguments for a binder-shaped match")
            if form != state[].syntax[b].form or len(state[].syntax[a].args) != len(state[].syntax[b].args):
                raise LibError(LibErrorKind.NO_MATCH, "authored expression shapes do not match")
            if form == 0:
                var rigid: Bool
                try:
                    var view = state[].engine.w[].view()
                    var ha = view.node(NodeId(state[].syntax[a].node)).head
                    var hb = view.node(NodeId(state[].syntax[b].node)).head
                    rigid = ha == hb and view.head(ha).decl != NONE
                except e:
                    raise _kernel_error("reading an atom: ", e)
                if not rigid:
                    raise LibError(LibErrorKind.NO_MATCH, "rigid expression atoms do not match")
            else:
                var logical = _logical(form, state[].syntax[a].label)
                if logical and state[].syntax[a].label != state[].syntax[b].label:
                    raise LibError(LibErrorKind.NO_MATCH, "logical heads do not match")
                for i in range(len(state[].syntax[a].args) - 1, -1, -1):
                    state[].fmt_charge(1)
                    var ca = state[].syntax[a].args[i]
                    var cb = state[].syntax[b].args[i]
                    var ckey = (UInt64(UInt32(ca)) << 32) | UInt64(UInt32(cb))
                    if ckey not in seen:
                        pending.append((ca, cb))
                if not logical:
                    var fa = state[].syntax[a].function
                    var fb = state[].syntax[b].function
                    var fkey = (UInt64(UInt32(fa)) << 32) | UInt64(UInt32(fb))
                    if fkey not in seen:
                        pending.append((fa, fb))

    def arguments(mut self, terms: List[Expr], using: List[Step]) raises LibError:
        var state = self.proof[].session.copy()
        if len(using) > len(self.premises) and _negative(state[], self.conclusion):
            self.negation()
        if len(terms) > len(self.variables) or len(using) > len(self.premises):
            raise LibError(LibErrorKind.SHAPE, "too many supplied inference arguments")
        for i in range(len(terms)):
            state[].fmt_charge(1)
            _own(state, terms[i])
            var variable = self.variables[i]
            self._types(self._type_of(variable), self._type_of(terms[i]._row))
            self._term(variable, terms[i]._row)
        for i in range(len(using)):
            state[].fmt_charge(1)
            _own(state, using[i])
            self.proof[]._proposition(using[i].statement(), self.frame)
            self.match(self.premises[i], using[i]._row)

    def negation(mut self) raises LibError:
        var state = self.proof[].session.copy()
        if not _negative(state[], self.conclusion):
            raise LibError(LibErrorKind.SHAPE, "expected a negative theorem conclusion")
        state[].fmt_charge(1)
        self.premises.append(state[].syntax[self.conclusion].args[0])
        self.conclusion = self.proof[]._session().false_()._row

    def explicit_types(mut self, types: List[TypeExpr]) raises LibError:
        var state = self.proof[].session.copy()
        if len(types) and len(types) != len(self.theorem.params):
            raise LibError(LibErrorKind.SHAPE, "supply every declared type argument")
        for i in range(len(types)):
            state[].fmt_charge(1)
            _own(state, types[i])
            self._types(self.theorem.params[i], state[].types[types[i]._row].node)

    def types(mut self) raises LibError -> List[TypeExpr]:
        var result = List[TypeExpr]()
        var state = self.proof[].session.copy()
        for parameter in self.theorem.params:
            state[].fmt_charge(1)
            var bound = self.type_map.get(Int(parameter))
            if not bound:
                self.issue_type = Int(parameter)
                raise LibError(LibErrorKind.SHAPE, "type argument is ambiguous or unused; supply type_args explicitly")
            result.append(_type_row(state, bound.value()))
        return result^

    def terms(mut self) raises LibError -> List[Expr]:
        var result = List[Expr]()
        var state = self.proof[].session.copy()
        for variable in self.variables:
            state[].fmt_charge(1)
            var bound = self.term_map.get(variable)
            if not bound:
                self.issue_term = variable
                raise LibError(LibErrorKind.SHAPE, "term argument is ambiguous or unused; supply terms explicitly")
            result.append(Expr(state, state[].epoch, bound.value()))
        return result^


def _inference_issue(inference: _DagInference, operation: String = "rw") raises LibError -> String:
    var state = inference.proof[].session.copy()
    if inference.issue_term >= 0:
        var id = inference.issue_term
        state[].fmt_charge(UInt64(state[].syntax[id].label.byte_length()) * 2 + 128)
        var how = String("conflicting") if id in inference.term_map else String("unresolved")
        return String(operation, ": ", how, " term parameter ", state[].syntax[id].label)
    if inference.issue_type >= 0:
        var id = inference.issue_type
        var name = _type_text(state, UInt32(id))
        state[].fmt_charge(UInt64(name.byte_length()) * 2 + 128)
        var conflicting = inference.conflicting_type or id in inference.type_map
        var how = String("conflicting") if conflicting else String("unresolved")
        return String(operation, ": ", how, " type parameter ", name)
    raise LibError(LibErrorKind.NO_MATCH, "no additional inference diagnostic")


def _expected_premise(inference: _DagInference, premise: Int) raises LibError -> String:
    # Only determined expressions are printed; an unassigned variable or type parameter
    # is named instead. The instance is authored for the text and then truncated: diagnosing writes no row (G9).
    var state = inference.proof[].session.copy()
    var pending: List[Int] = [premise]
    var seen = Dict[Int, Bool]()
    var types = List[UInt32]()
    while len(pending):
        state[].fmt_charge(1)
        var row = pending.pop()
        if row < 0 or row in seen:
            continue
        seen[row] = True
        if row in inference.unknowns and row not in inference.term_map:
            state[].fmt_charge(UInt64(state[].syntax[row].label.byte_length()) * 2 + 64)
            return String("unresolved term parameter ", state[].syntax[row].label)
        types.append(inference._type_of(row))
        var children = state[].syntax[row].args.copy()
        state[].fmt_charge(UInt64(len(children)))
        for child in children:
            pending.append(child)
        if state[].syntax[row].function >= 0:
            pending.append(state[].syntax[row].function)
    var seen_types = Dict[Int, Bool]()
    while len(types):
        state[].fmt_charge(1)
        var node = types.pop()
        if node == NONE or Int(node) in seen_types:
            continue
        seen_types[Int(node)] = True
        if Int(node) in inference.parameters and Int(node) not in inference.type_map:
            var name = _type_text(state, node)
            state[].fmt_charge(UInt64(name.byte_length()) * 2 + 64)
            return String("unresolved type parameter ", name)
        var kids = List[NodeId]()
        try:
            state[].engine.w[].view().children(NodeId(node), kids)
        except e:
            raise _kernel_error("reading a type: ", e)
        for k in kids:
            state[].fmt_charge(1)
            types.append(k.index)
    ref st = state[]
    st.fmt_charge(UInt64(len(inference.theorem.params) + len(inference.variables)) + 1)
    var alphas = List[UInt32]()
    var bound_types = List[UInt32]()
    for parameter in inference.theorem.params:
        var bound = inference.type_map.get(Int(parameter))
        if bound:
            alphas.append(parameter)
            bound_types.append(bound.value())
    var locals = List[UInt32]()
    var bys = List[Int]()
    for variable in inference.variables:
        var bound = inference.term_map.get(variable)
        if bound:
            locals.append(st.syntax[variable].local)
            bys.append(bound.value())
    var marks = _mark(st)
    var row = premise
    try:
        var taus = List[Int]()
        for node in bound_types:
            var a = _Author(0)
            taus.append(_author_type(st, a, node))
        if len(alphas):
            row = _substitute_types(st, row, alphas, taus)
        if len(locals):
            var memo = Dict[Int, Int]()
            row = _substitute_all(st, row, locals, bys, memo)
    except e:
        raise _undone(st, marks, e, String("instantiating the premise: ", e))
    var text: String
    try:
        text = format_syntax(st, row)
    except e:
        _rollback(st, marks)
        raise e^
    _rollback(st, marks)
    st.fmt_charge(UInt64(text.byte_length()) * 2 + 16)
    return String("expected ", text)


def _premise_diagnostic(mut inference: _DagInference, using: List[Step], operation: String,
                        require_all: Bool = True) raises LibError -> String:
    # The conditions in order, after the caller anchored the inference, without
    # installing any evidence.
    var state = inference.proof[].session.copy()
    var count = len(inference.premises)
    if not require_all:
        count = min(count, len(using))
    for i in range(count):
        state[].fmt_charge(1)
        var mismatch = i >= len(using)
        if not mismatch:
            _same(state, using[i]._state)
            inference.proof[]._proposition(using[i].statement(), inference.frame)
            try:
                inference.match(inference.premises[i], using[i]._row)
            except error:
                if error.kind != LibErrorKind.NO_MATCH:
                    raise error^
                mismatch = True
        if mismatch:
            var expected = _expected_premise(inference, inference.premises[i])
            var supplied = String("missing evidence")
            if i < len(using):
                var text = format_syntax(state[], using[i]._row)
                state[].fmt_charge(UInt64(text.byte_length()) + 16)
                supplied = String("supplied ", text)
            state[].fmt_charge((UInt64(expected.byte_length()) + UInt64(supplied.byte_length())) * 2 + 128)
            return String(operation, " premise ", i + 1, ": ", expected, "; ", supplied)
    if len(using) > len(inference.premises):
        state[].fmt_charge(256)
        var how = String(" requires ") if require_all else String(" accepts at most ")
        return String(operation, how, len(inference.premises), " premise facts; supplied ", len(using))
    raise LibError(LibErrorKind.NO_MATCH, "no additional premise diagnostic")


def _rewrite_diagnostic(proof: ArcPointer[_DagProofState], goal: Int, rule: _Theorem, selected: Int, reverse: Bool,
                        type_args: List[TypeExpr], terms: List[Expr],
                        using: List[Step]) raises LibError -> String:
    # The rewriting diagnostic, for a focus's rewriting: the occurrence first, then the
    # conditions. It never installs a proof.
    var state = proof[].session.copy()
    var inference = _DagInference(proof, goal, rule)
    try:
        inference.explicit_types(type_args)
        inference.arguments(terms, List[Step]())
        inference.match(state[].syntax[inference.conclusion].args[1 if reverse else 0], selected)
    except:
        return _inference_issue(inference)
    return _premise_diagnostic(inference, using, "rw")


def _endpoint_diagnostic(proof: ArcPointer[_DagProofState], goal: Int, rule: _Theorem, left: Int, right: Int,
                         premises: List[Step], operation: String) raises LibError -> String:
    # The endpoint diagnostic, for a focus's `to` and calculations.
    var state = proof[].session.copy()
    var inference = _DagInference(proof, goal, rule)
    try:
        inference.match(state[].syntax[inference.conclusion].args[0], left)
        inference.match(state[].syntax[inference.conclusion].args[1], right)
    except:
        return _inference_issue(inference, operation)
    return _premise_diagnostic(inference, premises, operation)


def _application_diagnostic(proof: ArcPointer[_DagProofState], goal: Int, rule: _Theorem, target: Int,
                            type_args: List[TypeExpr], terms: List[Expr],
                            using: List[Step]) raises LibError -> String:
    # An omitted suffix of premises is legitimate proof work, not missing
    # evidence.
    var state = proof[].session.copy()
    var inference = _DagInference(proof, goal, rule)
    try:
        inference.explicit_types(type_args)
        inference.arguments(terms, List[Step]())
        if _negative(state[], inference.conclusion):
            var falsehood = proof[]._session().false_()
            if (len(using) > len(inference.premises)
                    or state[].syntax[target].node == state[].syntax[falsehood._row].node):
                inference.negation()
        inference.match(inference.conclusion, target)
    except:
        return _inference_issue(inference, "apply")
    return _premise_diagnostic(inference, using, "apply", require_all=False)


def _copy_proof(source: ArcPointer[_DagProofState]) raises LibError -> ArcPointer[_DagProofState]:
    # A staged copy of a draft, for a probe that must not change it; one unit per record.
    ref p = source[]
    var cost = UInt64(len(p.goals) + len(p.entries) + len(p.header) + len(p.names) + len(p.local_names)
                      + len(p.goal_labels) + len(p.definitions)) + 1
    var bound_cost = p._bound_copy_cost()
    if bound_cost > UInt64.MAX - cost:
        raise LibError(LibErrorKind.LIMIT, "proof copy capacity exhausted")
    # Checkpoint promises no debit on LIMIT. Its complete cost is known without visiting either bound map.
    p.session[].fmt_charge(cost + bound_cost)
    var result = ArcPointer(_DagProofState(p.session, p.root, None, p.name, p.forward, p.identity))
    result[].goals = p.goals.copy()
    result[].entries = p.entries.copy()
    result[].finished = p.finished
    result[].header_open = p.header_open
    result[].header = p.header.copy()
    result[].names = p.names.copy()
    result[].bound_names = p.bound_names.copy()
    result[].bound_contexts = p.bound_contexts.copy()
    result[].bound_metadata_cost = p.bound_metadata_cost
    result[].local_names = p.local_names.copy()
    result[].goal_labels = p.goal_labels.copy()
    result[].params = p.params.copy()
    result[].scope = p.scope
    result[].param_sorts = p.param_sorts.copy()
    result[].definitions = p.definitions.copy()
    return result^
