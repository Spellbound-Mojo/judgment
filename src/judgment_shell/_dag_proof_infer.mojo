"""Inference and its diagnostics for an interactive proof over the bank session: the theorem a rule applies
(`_Theorem`), `_DagInference` over authored rows and bank type nodes, and the premise, rewrite, endpoint and application
diagnostics.
"""
from std.collections import Dict
from std.memory import ArcPointer
from fp import `match` as _match
from fp.adt import Cases, Choice, Data, Value, GraphScratch, GraphView, GraphVisitor, dag_visit_memoized
from termbank import Budget
from termbank.dag import (
    NONE, CtxId, DagView, DeclId, HeadId, LocalId, NodeId, PoolId, ProofId, TheoryId, DECL_DEFINITION, DECL_PROVEN, T_DECL,
)
from termbank.dag import K_LOCAL

from ._authored_format import format_syntax, format_type
from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import (
    _DagState, _DagSyntax, _OP_APPLY, _OP_EQ, _OP_NOT, _fact_key, _failure, _rollback, _DagTypeSyntax, _pool_string,
    _mark, _undone,
)
from ._ws_rows import (
    TypeExpr, _DagNodeGraphView, _SyntaxGraphView, _atom_row, _fmt_charge_budget, _node_type, _pool, _same, _settle,
)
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


@fieldwise_init
struct _GivenStep(Copyable):
    var step: Step


@fieldwise_init
struct _GivenFact(Copyable):
    var fact: Fact


struct _EvidenceForm(Data):
    comptime Layer[R: Value] = Cases[_GivenStep, _GivenFact]


comptime _ResolvedEvidence = Choice[_EvidenceForm]


def _fact_state(source: _GivenFact) -> ArcPointer[_DagState]:
    return source.fact._state.copy()


def _step_state(source: _GivenStep) -> ArcPointer[_DagState]:
    return source.step._state.copy()


def _fact_statement(source: _GivenFact, row: Int) -> Expr:
    return Expr(source.fact._state, source.fact._generation, row)


def _step_statement(source: _GivenStep, row: Int) -> Expr:
    return Expr(source.step._state, source.step._generation, row)


@fieldwise_init
struct _EvidenceContext[o: ImmOrigin](ImplicitlyCopyable):
    var proof: Pointer[ArcPointer[_DagProofState], Self.o]
    var goal: Int


def _fact_evidence[o: ImmOrigin](source: _GivenFact, context: _EvidenceContext[o]) raises LibError -> Step:
    return context.proof[][]._evidence(context.goal, source.fact)


def _step_evidence[o: ImmOrigin](source: _GivenStep, context: _EvidenceContext[o]) raises LibError -> Step:
    return context.proof[][]._evidence(context.goal, source.step)


@fieldwise_init
struct _EvidenceValidation[po: ImmOrigin, fo: ImmOrigin](ImplicitlyCopyable):
    var proof: Pointer[ArcPointer[_DagProofState], Self.po]
    var goal: Int
    var frame: Pointer[Frame, Self.fo]
    var parameterized: Bool


def _validate_fact[po: ImmOrigin, fo: ImmOrigin](
    source: _GivenFact, context: _EvidenceValidation[po, fo]
) raises LibError -> NoneType:
    if context.parameterized:
        context.proof[][]._fact_visible(context.frame[], source.fact)
    else:
        _ = context.proof[][]._evidence(context.goal, source.fact)
    return None


def _validate_step[po: ImmOrigin, fo: ImmOrigin](
    source: _GivenStep, context: _EvidenceValidation[po, fo]
) raises LibError -> NoneType:
    _ = context.proof[][]._evidence(context.goal, source.step)
    return None


struct _Theorem(Copyable):
    # A theorem a rule applies: a declared fact (cited or used where it applies) or a proof-local step, its statement
    # as authored, and its type parameters: in its proof header's order, unused ones included, when a proof declared
    # it, else its statement's type variables in first-occurrence order (Definition S-3); a
    # forward step carries its checked scheme, and an ordinary local step has no parameters. `statement_params`
    # are the statement's, the order `Session.use` takes.
    # The choice enforces one source. Constructors establish its relationship to the header vectors;
    # inference retains an independent copy of those vectors. LG6 keeps native LibError and the existing
    # session rollback boundary; matching borrows metadata and adds no checks or work charges.
    var source: _ResolvedEvidence
    var row: Int
    var params: List[UInt32]
    var statement_params: List[UInt32]

    def __init__(out self, fact: Fact) raises LibError:
        fact._check()
        _ensure_authored(fact._state, fact._decl, fact._part)
        var row = fact._state[].tables.fact_rows.get(_fact_key(fact._decl, fact._part))
        if not row:
            raise LibError(LibErrorKind.UNSUPPORTED, "using a fact with no authored statement")
        self.source = _ResolvedEvidence(_GivenFact(fact))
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
        self.source = _ResolvedEvidence(_GivenStep(step))
        self.row = step._row
        self.params = List[UInt32]()
        self.statement_params = List[UInt32]()

    def state(self) -> ArcPointer[_DagState]:
        return _match(self.source, _fact_state, _step_state)

    def statement(self) -> Expr:
        return _match(self.source, _fact_statement, _step_statement, context=self.row)

    def evidence(self, proof: ArcPointer[_DagProofState], goal: Int) raises LibError -> Step:
        return _match(self.source, _fact_evidence[origin_of(proof)], _step_evidence[origin_of(proof)],
                      context=_EvidenceContext(Pointer(to=proof), goal))

    def validate_evidence(self, proof: ArcPointer[_DagProofState], goal: Int, frame: Frame) raises LibError:
        var context = _EvidenceValidation(Pointer(to=proof), goal, Pointer(to=frame), len(self.params) > 0)
        _match(self.source, _validate_fact[origin_of(proof), origin_of(frame)],
               _validate_step[origin_of(proof), origin_of(frame)], context=context)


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


struct _TypePairGraphView[vo: ImmOrigin](GraphView, Movable):
    comptime Node = Tuple[UInt32, UInt32]
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var has_parameters: Bool

    @always_inline
    def __init__(out self, view: Pointer[DagView, Self.vo], has_parameters: Bool):
        self.view = view
        self.has_parameters = has_parameters

    @always_inline
    def node_key(self, node: Tuple[UInt32, UInt32]) -> UInt64:
        return (UInt64(node[0]) << 32) | UInt64(node[1])

    @always_inline
    def child_count(self, node: Tuple[UInt32, UInt32]) raises LibError -> Int:
        if node[0] == node[1] and not self.has_parameters:
            return 0
        try:
            return Int(self.view[].node(NodeId(node[0])).arity)
        except e:
            raise _kernel_error("reading a type: ", e)

    @always_inline
    def child(self, node: Tuple[UInt32, UInt32], index: Int) raises LibError -> Tuple[UInt32, UInt32]:
        try:
            return (
                self.view[].child(NodeId(node[0]), index).index,
                self.view[].child(NodeId(node[1]), index).index,
            )
        except e:
            raise _kernel_error("reading a type: ", e)


struct _TypePairVisitor[
    vo: ImmOrigin, bo: MutOrigin, po: ImmOrigin, mo: ImmOrigin, uo: MutOrigin, so: ImmOrigin, lo: MutOrigin
](GraphVisitor, Movable):
    comptime Node = Tuple[UInt32, UInt32]
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var budget: Pointer[Budget, Self.bo]
    var parameters: Pointer[Dict[Int, Bool], Self.po]
    var type_map: Pointer[Dict[Int, UInt32], Self.mo]
    var updates: Pointer[Dict[Int, UInt32], Self.uo]
    var shared_seen: Pointer[Dict[UInt64, Bool], Self.so]
    var local_seen: Pointer[List[UInt64], Self.lo]
    var failed: Bool
    var issue_type: Int
    var conflicting_type: Bool

    def __init__(
        out self,
        view: Pointer[DagView, Self.vo],
        budget: Pointer[Budget, Self.bo],
        parameters: Pointer[Dict[Int, Bool], Self.po],
        type_map: Pointer[Dict[Int, UInt32], Self.mo],
        updates: Pointer[Dict[Int, UInt32], Self.uo],
        shared_seen: Pointer[Dict[UInt64, Bool], Self.so],
        local_seen: Pointer[List[UInt64], Self.lo],
    ):
        self.view = view
        self.budget = budget
        self.parameters = parameters
        self.type_map = type_map
        self.updates = updates
        self.shared_seen = shared_seen
        self.local_seen = local_seen
        self.failed = False
        self.issue_type = -1
        self.conflicting_type = False

    def visit(mut self, node: Tuple[UInt32, UInt32]) raises LibError -> Bool:
        if self.failed:
            return False
        _fmt_charge_budget(self.budget[], 1)
        var a = node[0]
        var b = node[1]
        var key = (UInt64(a) << 32) | UInt64(b)
        if key in self.shared_seen[]:
            return False
        self.local_seen[].append(key)
        if a == NONE or b == NONE:
            self.failed = True
            return False
        if Int(a) in self.parameters[]:
            var bound = self.type_map[].get(Int(a))
            if not bound:
                bound = self.updates[].get(Int(a))
            if bound:
                if bound.value() != b:
                    self.issue_type = Int(a)
                    self.conflicting_type = True
                    self.failed = True
            else:
                self.updates[][Int(a)] = b
            return False
        var same_head: Bool
        var arity = 0
        try:
            var ra = self.view[].node(NodeId(a))
            var rb = self.view[].node(NodeId(b))
            same_head = ra.head == rb.head and ra.payload == rb.payload and ra.arity == rb.arity
            if same_head and (a != b or len(self.parameters[]) > 0):
                arity = Int(ra.arity)
        except e:
            raise _kernel_error("reading a type: ", e)
        if not same_head:
            self.failed = True
            return False
        var descend = a != b or len(self.parameters[]) > 0
        if descend and arity > 0:
            _fmt_charge_budget(self.budget[], UInt64(arity))
        return descend


struct _SyntaxPairGraphView[so: ImmOrigin](GraphView, Movable):
    comptime Node = Tuple[Int, Int]
    comptime Error = Never
    var syntax: Pointer[List[_DagSyntax], Self.so]

    @always_inline
    def __init__(out self, syntax: Pointer[List[_DagSyntax], Self.so]):
        self.syntax = syntax

    @always_inline
    def node_key(self, node: Tuple[Int, Int]) -> UInt64:
        return (UInt64(UInt32(node[0])) << 32) | UInt64(UInt32(node[1]))

    @always_inline
    def child_count(self, node: Tuple[Int, Int]) -> Int:
        ref ra = self.syntax[][node[0]]
        if ra.form == 0:
            return 0
        return (0 if _logical(ra.form, ra.label) else 1) + len(ra.args)

    @always_inline
    def child(self, node: Tuple[Int, Int], index: Int) -> Tuple[Int, Int]:
        ref ra = self.syntax[][node[0]]
        ref rb = self.syntax[][node[1]]
        if _logical(ra.form, ra.label):
            return (ra.args[index], rb.args[index])
        if index == 0:
            return (ra.function, rb.function)
        return (ra.args[index - 1], rb.args[index - 1])


struct _MatchVisitor[io: MutOrigin, to: MutOrigin](GraphVisitor, Movable):
    comptime Node = Tuple[Int, Int]
    comptime Error = LibError
    var inf: Pointer[_DagInference, Self.io]
    var state: ArcPointer[_DagState]
    var seen_types: Pointer[Dict[UInt64, Bool], Self.to]

    def __init__(
        out self,
        inf: Pointer[_DagInference, Self.io],
        state: ArcPointer[_DagState],
        seen_types: Pointer[Dict[UInt64, Bool], Self.to],
    ):
        self.inf = inf
        self.state = state.copy()
        self.seen_types = seen_types

    def visit(mut self, node: Tuple[Int, Int]) raises LibError -> Bool:
        self.state[].fmt_charge(1)
        var a = node[0]
        var b = node[1]
        self.inf[]._types_seen(self.inf[]._type_of(a), self.inf[]._type_of(b), self.seen_types[])
        if a in self.inf[].unknowns:
            self.inf[]._term(a, b)
            return False
        if self.state[].syntax[a].node == self.state[].syntax[b].node:
            return False
        var form = self.state[].syntax[a].form
        if _binder(form) or _binder(self.state[].syntax[b].form):
            raise LibError(LibErrorKind.NO_MATCH, "supply explicit arguments for a binder-shaped match")
        if form != self.state[].syntax[b].form or len(self.state[].syntax[a].args) != len(self.state[].syntax[b].args):
            raise LibError(LibErrorKind.NO_MATCH, "authored expression shapes do not match")
        if form == 0:
            var rigid: Bool
            try:
                var view = self.state[].engine.w[].view()
                var ha = view.node(NodeId(self.state[].syntax[a].node)).head
                var hb = view.node(NodeId(self.state[].syntax[b].node)).head
                rigid = ha == hb and view.head(ha).decl != NONE
            except e:
                raise _kernel_error("reading an atom: ", e)
            if not rigid:
                raise LibError(LibErrorKind.NO_MATCH, "rigid expression atoms do not match")
            return False
        if _logical(form, self.state[].syntax[a].label):
            if self.state[].syntax[a].label != self.state[].syntax[b].label:
                raise LibError(LibErrorKind.NO_MATCH, "logical heads do not match")
        self.state[].fmt_charge(UInt64(len(self.state[].syntax[a].args)))
        return True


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
        var local_seen = List[UInt64]()
        var view = state[].engine.w[].view()
        var graph = _TypePairGraphView(Pointer(to=view), len(self.parameters) > 0)
        var visitor = _TypePairVisitor(
            Pointer(to=view),
            Pointer(to=state[].budget),
            Pointer(to=self.parameters),
            Pointer(to=self.type_map),
            Pointer(to=updates),
            Pointer(to=seen),
            Pointer(to=local_seen),
        )
        var scratch = GraphScratch[UInt8]()
        dag_visit_memoized(graph, (pattern, actual), visitor, scratch)
        if visitor.failed:
            if visitor.issue_type >= 0:
                self.issue_type = visitor.issue_type
            if visitor.conflicting_type:
                self.conflicting_type = True
            raise LibError(LibErrorKind.NO_MATCH, "types do not match")
        state[].fmt_charge(UInt64(len(updates)) + UInt64(len(local_seen)) + 1)
        for item in updates.items():
            self.proof[]._rigid_scope(item.value)
        for item in updates.items():
            self.type_map[item.key] = item.value
        for key in local_seen:
            seen[key] = True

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
        var seen_types = Dict[UInt64, Bool]()
        var graph = _SyntaxPairGraphView(Pointer(to=state[].syntax))
        var visitor = _MatchVisitor(Pointer(to=self), state, Pointer(to=seen_types))
        var scratch = GraphScratch[UInt8]()
        dag_visit_memoized(graph, (pattern, actual), visitor, scratch)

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


struct _PremiseSyntaxVisitor[io: ImmOrigin, to: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var state: ArcPointer[_DagState]
    var inf: Pointer[_DagInference, Self.io]
    var types: Pointer[List[UInt32], Self.to]
    var unresolved: Optional[String]

    def __init__(
        out self,
        state: ArcPointer[_DagState],
        inf: Pointer[_DagInference, Self.io],
        types: Pointer[List[UInt32], Self.to],
    ):
        self.state = state.copy()
        self.inf = inf
        self.types = types
        self.unresolved = None

    def visit(mut self, row: Int) raises LibError -> Bool:
        if self.unresolved or row < 0:
            return False
        self.state[].fmt_charge(1)
        if row in self.inf[].unknowns and row not in self.inf[].term_map:
            self.state[].fmt_charge(UInt64(self.state[].syntax[row].label.byte_length()) * 2 + 64)
            self.unresolved = String("unresolved term parameter ", self.state[].syntax[row].label)
            return False
        self.types[].append(self.inf[]._type_of(row))
        self.state[].fmt_charge(UInt64(len(self.state[].syntax[row].args)))
        return True


struct _PremiseTypeVisitor[vo: ImmOrigin, io: ImmOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var state: ArcPointer[_DagState]
    var view: Pointer[DagView, Self.vo]
    var inf: Pointer[_DagInference, Self.io]
    var unresolved: Optional[String]

    def __init__(
        out self,
        state: ArcPointer[_DagState],
        view: Pointer[DagView, Self.vo],
        inf: Pointer[_DagInference, Self.io],
    ):
        self.state = state.copy()
        self.view = view
        self.inf = inf
        self.unresolved = None

    def visit(mut self, node: UInt32) raises LibError -> Bool:
        if self.unresolved or node == NONE:
            return False
        self.state[].fmt_charge(1)
        if Int(node) in self.inf[].parameters and Int(node) not in self.inf[].type_map:
            var name = _type_text(self.state, node)
            self.state[].fmt_charge(UInt64(name.byte_length()) * 2 + 64)
            self.unresolved = String("unresolved type parameter ", name)
            return False
        var arity: Int
        try:
            arity = Int(self.view[].node(NodeId(node)).arity)
        except e:
            raise _kernel_error("reading a type: ", e)
        self.state[].fmt_charge(UInt64(arity))
        return True


def _expected_premise(inference: _DagInference, premise: Int) raises LibError -> String:
    # Only determined expressions are printed; an unassigned variable or type parameter
    # is named instead. The instance is authored for the text and then truncated: diagnosing writes no row (G9).
    var state = inference.proof[].session.copy()
    var types = List[UInt32]()
    if premise >= 0:
        var syn_graph = _SyntaxGraphView[include_all_functions=True](Pointer(to=state[].syntax))
        var syn_visitor = _PremiseSyntaxVisitor(state, Pointer(to=inference), Pointer(to=types))
        var syn_scratch = GraphScratch[UInt8]()
        dag_visit_memoized(syn_graph, premise, syn_visitor, syn_scratch)
        if syn_visitor.unresolved:
            return syn_visitor.unresolved.take()
    var view = state[].engine.w[].view()
    var type_graph = _DagNodeGraphView(Pointer(to=view))
    var type_visitor = _PremiseTypeVisitor(state, Pointer(to=view), Pointer(to=inference))
    var type_scratch = GraphScratch[UInt8]()
    for node in types:
        if type_visitor.unresolved:
            break
        if node != NONE:
            dag_visit_memoized(type_graph, node, type_visitor, type_scratch, keep_memo=True)
    if type_visitor.unresolved:
        return type_visitor.unresolved.take()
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
