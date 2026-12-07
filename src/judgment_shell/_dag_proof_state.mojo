"""The state of an interactive proof over the bank session: the goal tree, the frames a proof makes and their
display, goal paths and goal snapshots (`Goal`), and the helpers every rule shares. `_dag_proof` is the proof's
public face; `_dag_proof_core`, `_dag_proof_rules` and `_dag_proof_infer` hold its rules and inference.
"""
from std.collections import Dict
from std.memory import ArcPointer
from fp import `match` as _match
from fp.adt import Cases, Choice, Data, Value, GraphFoldHandler, GraphScratch, GraphVisitor, dag_fold, dag_visit_memoized
from termbank import Budget
from termbank.dag import (
    NONE, ANSWER_SIGNATURE, AnswerKey, AnswerRow, CtxId, DagView, DeclId, HeadId, LocalId, NodeId, PoolId, ProofId,
    TheoryId, DECL_DEFINITION, DECL_PROVEN, T_DECL,
)
from termbank.dag import K_LOCAL

from ._authored_format import format_syntax, format_type
from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import (
    _DagState, _DagSyntax, _DagTypeArgument, _OP_APPLY, _OP_EQ, _OP_NOT, _begin, _fact_key, _failure, _rollback,
    _DagTypeSyntax, _pool_string, _mark, _undone, _failed,
)
from ._ws_rows import (
    TypeExpr, _DagNodeWithLocalTypeGraphView, _SyntaxAllGraphView, _SyntaxGraphView, _TypeSyntaxGraphView,
    _fmt_charge_budget, _record, _refuse_reserved, _variant_r, _payload_local, _atom_row, _node_type, _pool, _settle,
    _free_locals,
)
from ._ws_terms import (
    _build_expr, _first_tvars, _infix, _require_definition_argument, _substitute, _substitute_all, _substitute_types,
)
from ._ws_replay import _PARAM_PREFIX, _type_row, _ensure_authored, _entry_frame, _head_label
from ._ws_handles import Class, Expr, Fact, Frame, Step, _FRAME_FIX, implies, _own
from .ws_session import Session
from ._dag_views import _decl_name
from .tactic_data import ExprData, GoalData, TypeData
from ._dag_derived import (
    _cases, _contradiction, exists_elim, exists_intro, iff_intro, iff_left, iff_right, move_to, not_intro,
    _rewrite,
)


struct _MissingDeclVisitor[vo: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var budget: Pointer[Budget, Self.bo]
    var theory: TheoryId
    var missing_head: UInt32

    def __init__(out self, view: Pointer[DagView, Self.vo], budget: Pointer[Budget, Self.bo], theory: TheoryId):
        self.view = view
        self.budget = budget
        self.theory = theory
        self.missing_head = NONE

    @always_inline
    def visit(mut self, n: UInt32) raises LibError -> Bool:
        if self.missing_head != NONE:
            return False
        _fmt_charge_budget(self.budget[], 1)
        var node = self.view[].node(NodeId(n))
        var d = self.view[].head(node.head).decl
        if d != NONE and not self.view[].visible(self.theory, DeclId(d)):
            self.missing_head = node.head.index
            return False
        self.budget[].charge(UInt64(node.arity) + 1)
        return True


struct _RigidNodesVisitor[vo: ImmOrigin, oo: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var own: Pointer[Dict[UInt32, Bool], Self.oo]
    var budget: Pointer[Budget, Self.bo]
    var tvar: UInt32

    def __init__(
        out self,
        view: Pointer[DagView, Self.vo],
        own: Pointer[Dict[UInt32, Bool], Self.oo],
        budget: Pointer[Budget, Self.bo],
        tvar: UInt32,
    ):
        self.view = view
        self.own = own
        self.budget = budget
        self.tvar = tvar

    def visit(mut self, n: UInt32) raises LibError -> Bool:
        _fmt_charge_budget(self.budget[], 1)
        var node = self.view[].node(NodeId(n))
        if node.head.index == self.tvar:
            if n not in self.own[]:
                var pool = PoolId(UInt32(node.payload))
                var bytes = self.view[].pool_length(pool)
                _fmt_charge_budget(self.budget[], UInt64(bytes) * 4 + 1)
                if _pool_string(self.view[], pool).startswith(_PARAM_PREFIX):
                    raise LibError(LibErrorKind.SHAPE, "type parameter is outside its owning proof scope")
            return False
        self.budget[].charge(UInt64(node.arity) + 1)
        return True


# A goal's status.
comptime _GOAL_OPEN = 0
comptime _GOAL_DEFERRED = 1
comptime _GOAL_SOLVED = 2
comptime _GOAL_DISCARDED = 3
comptime _GOAL_REFINED = 4

# A refined goal's rule, numbered as `_DagGoalState.code` reports it.
comptime _BY_INTRO = 1
comptime _BY_SPLIT = 2
comptime _BY_UNIVERSAL = 5
comptime _BY_EXISTENTIAL = 6
comptime _BY_OBTAIN = 7
comptime _BY_HAVE = 8
comptime _BY_APPLICATION = 9
comptime _BY_CASES = 10
comptime _BY_LEFT = 11
comptime _BY_RIGHT = 12
comptime _BY_DEFINITION = 13
comptime _BY_NEGATION = 15
comptime _BY_IFF = 16


@fieldwise_init
struct _ApplyArgument(Copyable):
    var term: Expr


@fieldwise_init
struct _ApplyEvidence(Copyable):
    var evidence: Step


@fieldwise_init
struct _ApplyGoal(ImplicitlyCopyable):
    var goal: Int


@fieldwise_init
struct _ApplyUnfold(Copyable):
    var term: Expr
    var unfold: Expr


struct _ApplicationForm(Data):
    comptime Layer[R: Value] = Cases[_ApplyArgument, _ApplyEvidence, _ApplyGoal, _ApplyUnfold]


# Exactly one application step with its required payload. Checked proof operations establish handle
# validity and goal bounds; the choice alone does not. Copyability preserves checkpoint/fork snapshots;
# matching borrows the payload.
# LG6 retains native LibError at the existing checked-rule/rollback boundaries.
comptime _DagApplyStep = Choice[_ApplicationForm]


@fieldwise_init
struct _ApplicationReplay[do_: ImmOrigin, bo: ImmOrigin, so: ImmOrigin](ImplicitlyCopyable):
    var session: Pointer[Session, Self.do_]
    var built: Pointer[Step, Self.bo]
    var solutions: Pointer[List[Optional[Step]], Self.so]


def _replay_argument[do_: ImmOrigin, bo: ImmOrigin, so: ImmOrigin](
    step: _ApplyArgument, context: _ApplicationReplay[do_, bo, so]
) raises LibError -> Step:
    return context.session[].forall_elim(context.built[], step.term)


def _replay_evidence[do_: ImmOrigin, bo: ImmOrigin, so: ImmOrigin](
    step: _ApplyEvidence, context: _ApplicationReplay[do_, bo, so]
) raises LibError -> Step:
    return context.session[].imp_elim(context.built[], step.evidence)


def _replay_goal[do_: ImmOrigin, bo: ImmOrigin, so: ImmOrigin](
    step: _ApplyGoal, context: _ApplicationReplay[do_, bo, so]
) raises LibError -> Step:
    return context.session[].imp_elim(context.built[], context.solutions[][step.goal].value())


def _replay_unfold[do_: ImmOrigin, bo: ImmOrigin, so: ImmOrigin](
    step: _ApplyUnfold, context: _ApplicationReplay[do_, bo, so]
) raises LibError -> Step:
    return context.session[].convert(context.built[], step.term, [step.unfold])


def _replay_application(step: _DagApplyStep, session: Session, built: Step,
                        solutions: List[Optional[Step]]) raises LibError -> Step:
    var context = _ApplicationReplay(Pointer(to=session), Pointer(to=built), Pointer(to=solutions))
    return _match(step,
        _replay_argument[origin_of(session), origin_of(built), origin_of(solutions)],
        _replay_evidence[origin_of(session), origin_of(built), origin_of(solutions)],
        _replay_goal[origin_of(session), origin_of(built), origin_of(solutions)],
        _replay_unfold[origin_of(session), origin_of(built), origin_of(solutions)], context=context)


def _argument_is_premise(step: _ApplyArgument) -> Bool:
    return False


def _evidence_is_premise(step: _ApplyEvidence) -> Bool:
    return True


def _goal_is_premise(step: _ApplyGoal) -> Bool:
    return True


def _unfold_is_premise(step: _ApplyUnfold) -> Bool:
    return False


def _argument_goal(step: _ApplyArgument) -> Optional[Int]:
    return None


def _evidence_goal(step: _ApplyEvidence) -> Optional[Int]:
    return None


def _pending_goal(step: _ApplyGoal) -> Optional[Int]:
    return step.goal


def _unfold_goal(step: _ApplyUnfold) -> Optional[Int]:
    return None


struct _DagRule(Copyable):
    # How a refined goal is proved from its subgoals: the rule, its subgoals in order, the frame it discharges (an
    # introduction's or a claim's assumption, an obtained witness's or a definition's variable), a second frame (the
    # right case's assumption, an obtained property's or a definition's equation), a step it eliminates (an
    # existence, a disjunction, an applied theorem's instance), an existential's variable, body and witness, a
    # definition's value, and an application's steps.
    var kind: Int
    var children: List[Int]
    var frame: Optional[Frame]
    var frame2: Optional[Frame]
    var step: Optional[Step]
    var variable: Optional[Expr]
    var body: Optional[Expr]
    var witness: Optional[Expr]
    var steps: List[_DagApplyStep]

    def __init__(out self, kind: Int, var children: List[Int], frame: Optional[Frame] = None):
        self.kind = kind
        self.children = children^
        self.frame = frame
        self.frame2 = None
        self.step = None
        self.variable = None
        self.body = None
        self.witness = None
        self.steps = List[_DagApplyStep]()


struct _DagGoalState(Copyable):
    # One goal of the tree: its frame, the innermost proof record visible there (`entry`, -1 for
    # none), its original and current statements (none while the header is open), its status, a solved goal's step
    # and a refined goal's rule.
    var frame: Frame
    var entry: Int
    var original: Optional[Expr]
    var current: Optional[Expr]
    var status: Int
    var solution: Optional[Step]
    var rule: Optional[_DagRule]
    var transport: Optional[Step]
    """A rewritten goal's equation `original = current`, under its frame."""
    var revision: UInt64
    """Bumped when the goal's statement changes in place (`_advance`, by a focus's `to`, `rw`, `change` and
    `unfold` and the proof's `change`, `unfold` and `resume`; `refresh` bumps every surviving goal, and
    `restore` invalidates prior revisions). A focus and a suggestion record it and are refused once it moves;
    `rewrite` makes new goals instead of changing one."""
    var label: Int

    def __init__(out self, frame: Frame, entry: Int, target: Optional[Expr], label: Int = -1):
        self.frame = frame
        self.entry = entry
        self.original = target.copy()
        self.current = target.copy()
        self.status = _GOAL_OPEN
        self.solution = None
        self.rule = None
        self.transport = None
        self.revision = 0
        self.label = label

    def is_open(self) -> Bool:
        return self.status == _GOAL_OPEN

    def is_deferred(self) -> Bool:
        return self.status == _GOAL_DEFERRED

    def outstanding(self) -> Bool:
        return self.is_open() or self.is_deferred()

    def refine(mut self, var rule: _DagRule):
        self.status = _GOAL_REFINED
        self.rule = rule^

    def code(self) -> Int:
        # The numeric status, for white-box tests: open=0, solved=3, deferred=4, discarded=14, else the rule's.
        if self.status == _GOAL_OPEN:
            return 0
        if self.status == _GOAL_DEFERRED:
            return 4
        if self.status == _GOAL_SOLVED:
            return 3
        if self.status == _GOAL_DISCARDED:
            return 14
        return self.rule.value().kind


@fieldwise_init
struct _DagEntry(Copyable):
    # A frame the proof made: a fixed variable (its atom) or an assumption (its proposition, hypothesis and the text
    # the goal display shows), and the record of its parent frame (-1 for the proof's root).
    var parent: Int
    var frame: Frame
    var fixed: Bool
    var expr: Expr
    var name: String
    var hyp: Optional[Step]
    var text: String


@fieldwise_init
struct _PathItem(Copyable):
    var id: Int
    var parts: List[String]


struct _DagProofState(Movable):
    # A proof's state over the session's frames: the goal tree, the frames the proof made (`entries`), the header's
    # premises (their records, outermost first) and the names the proof reserves.
    var session: ArcPointer[_DagState]
    var goals: List[_DagGoalState]
    var entries: List[_DagEntry]
    var root: Frame
    var name: String
    var forward: Bool
    var finished: Bool
    var header_open: Bool
    var header: List[Int]
    var names: Dict[String, Bool]
    var bound_names: Dict[String, Bool]
    """Syntax names reserved by this proof, independently of the session's low-level construction variables."""
    var bound_contexts: Dict[UInt32, Frame]
    """Selected base context -> last checked syntax fix frame below it, retaining the frame's generation."""
    var bound_metadata_cost: UInt64
    """Two maps, their slots and owned name bytes; syntax tip handles have empty display names. Read in O(1)."""
    var decl_names: Dict[String, List[UInt32]]
    """The session's declarations by name (each part of a `NUL`-separated name), indexed up to `scanned`."""
    var scanned: Int
    var scan_truncations: Int
    var scan_closed: Int
    var local_names: List[Tuple[Int, String]]  # a variable's record and name, visible from that record on
    var goal_labels: List[String]
    var params: List[TypeExpr]  # the header's type parameters, in declaration order
    var param_sorts: List[String]  # each one's sort as the display shows it: `{c₁, c₂}`, or empty
    var definitions: Dict[Int, Step]  # a local definition's symbol row → its equation's hypothesis
    var scope: Int  # the proof's type-parameter scope, taken at its first type_var
    var identity: Int  # the proof's number in its session, for its goals' revision tokens

    def __init__(out self, session: ArcPointer[_DagState], root: Frame, target: Optional[Expr],
                 name: String, forward: Bool, identity: Int = -1):
        # The caller charges the proof's creation before it makes the root frame. A staged copy keeps its draft's
        # identity; a new proof takes the session's next one.
        self.session = session.copy()
        if identity >= 0:
            self.identity = identity
        else:
            self.identity = session[].proofs
            session[].proofs += 1
        var open_header = not target and not forward
        self.goals = List[_DagGoalState]()
        self.goals.append(_DagGoalState(root, -1, target))
        self.entries = List[_DagEntry]()
        self.root = root
        self.name = name
        self.forward = forward
        self.finished = False
        self.header_open = open_header
        self.header = List[Int]()
        self.names = Dict[String, Bool]()
        self.bound_names = Dict[String, Bool]()
        self.bound_contexts = Dict[UInt32, Frame]()
        self.bound_metadata_cost = 2
        self.decl_names = Dict[String, List[UInt32]]()
        self.scanned = 0
        self.scan_truncations = 0
        self.scan_closed = 0
        self.local_names = List[Tuple[Int, String]]()
        self.goal_labels = List[String]()
        self.params = List[TypeExpr]()
        self.param_sorts = List[String]()
        self.definitions = Dict[Int, Step]()
        self.scope = -1

    def _charge(self, amount: UInt64 = 1) raises LibError:
        self.session[].fmt_charge(amount)

    def _session(self) -> Session:
        return Session(_state=self.session.copy())

    def _open(mut self, goal: Int) raises LibError:
        self._charge()
        if self.finished: raise LibError(LibErrorKind.SHAPE, "proof is already finished")
        if self.header_open: raise LibError(LibErrorKind.SHAPE, "declare the goal before applying a tactic")
        if not self.goals[goal].is_open(): raise LibError(LibErrorKind.SHAPE, "goal is not active")
        self.goals[goal].frame._check()

    def _defer(mut self, goal: Int) raises LibError:
        # Deferral changes no evidence or revision; resumption invalidates earlier selections.
        self._open(goal)
        if self.forward:
            raise LibError(LibErrorKind.SHAPE, "forward proof has no goal to defer")
        self.goals[goal].status = _GOAL_DEFERRED

    def _resume(mut self, goal: Int) raises LibError:
        self._charge()
        if self.finished or not self.goals[goal].is_deferred():
            raise LibError(LibErrorKind.SHAPE, "goal is not deferred")
        self.goals[goal].frame._check()
        if self.goals[goal].revision == UInt64.MAX:
            raise LibError(LibErrorKind.LIMIT, "goal revision capacity exhausted")
        self.goals[goal].status = _GOAL_OPEN
        self.goals[goal].revision += 1

    def _outstanding(self, goal: Int) raises LibError:
        self._charge()
        if self.forward or self.header_open or self.finished:
            raise LibError(LibErrorKind.SHAPE, "inspection requires an outstanding declared goal")
        if goal < 0 or goal >= len(self.goals) or not self.goals[goal].outstanding():
            raise LibError(LibErrorKind.SHAPE, "selected goal is solved or replaced; select an outstanding goal")
        self.goals[goal].frame._check()

    def _header(mut self) raises LibError:
        self._charge()
        if self.finished or (not self.forward and not self.header_open):
            raise LibError(LibErrorKind.SHAPE, "the proof header is already fixed")
        self.goals[0].frame._check()

    def _bound_var(mut self, goal: Int, name: String, kind: TypeExpr) raises LibError -> Expr:
        # Syntax construction extends its own chain below this exact goal, never the goal/header itself.
        if self.header_open:
            self._header()
        else:
            self._open(goal)
        self._name(name, context=self.goals[goal].entry)
        _own(self.session, kind)
        self._rigid_scope(self.session[].types[kind._row].node)
        var base = self.goals[goal].frame
        self._type_visible(base, kind)
        self._charge(1)
        var previous = self.bound_contexts.get(base._context)
        var frame = previous.value() if previous else base
        frame._check()
        var added_cost = UInt64(name.byte_length()) + 1 + (UInt64(0) if previous else UInt64(1))
        if added_cost > UInt64.MAX - self.bound_metadata_cost:
            raise LibError(LibErrorKind.LIMIT, "syntax metadata capacity exhausted")
        var metadata_cost = self.bound_metadata_cost + added_cost
        # Pay the name key and both map writes before constructing anything. Publication below cannot refuse.
        self._charge(UInt64(name.byte_length()) + 2)
        var d = self._session()
        var marks = d._marks()
        var fixed: Tuple[Frame, Expr]
        try:
            var signature = _syntax_signature(d, base)
            fixed = _fix_variable(d, frame, name, self.session[].types[kind._row].node,
                                  type_row=kind._row, signature=signature)
        except e:
            _rollback(self.session[], marks)
            raise e^
        self.bound_contexts[base._context] = fixed[0]
        self.bound_names[name] = True
        self.bound_metadata_cost = metadata_cost
        return fixed[1]

    def _charge_bound_copy(self) raises LibError:
        # One reservation, before any map is visited or copied; no partial debit on a refused copy.
        self._charge(self.bound_metadata_cost)

    def _bound_copy_cost(self) -> UInt64:
        # Fork's pre-admission estimate cannot scan an arbitrary number of names under one cached tip.
        return self.bound_metadata_cost

    def _reaches(self, start: Int, target: Int) raises LibError -> Bool:
        # Whether the record `target` lies on the chain from `start` to the root. One unit
        # per record walked; the parents decrease, so the walk ends.
        var at = start
        while at >= 0:
            self._charge()
            if at == target:
                return True
            at = self.entries[at].parent
        return False

    def _chain(self, start: Int) raises LibError -> List[Int]:
        # The records from the root to `start`, outermost first. One unit per record; the parents decrease.
        var inner = List[Int]()
        var at = start
        while at >= 0:
            self._charge()
            inner.append(at)
            at = self.entries[at].parent
        var out = List[Int]()
        for i in range(len(inner) - 1, -1, -1):
            out.append(inner[i])
        return out^

    def _name(mut self, name: String, allow_bound: Bool = False, context: Int = -2) raises LibError:
        # A header or variable name must be fresh among the header's names, the proof's syntax
        # variables (unless allowed), the variables visible at `context` (the root goal's by default) and the
        # visible declarations.
        self._charge(UInt64(name.byte_length()) + 1)
        if name.byte_length() == 0 or name == "Prop" or name in self.names:
            raise LibError(LibErrorKind.SHAPE, "header name is empty, reserved, or already used")
        _refuse_reserved(name)
        if not allow_bound and self._syntax_variable(name):
            raise LibError(LibErrorKind.SHAPE, "name is already used by a syntax variable")
        var selected = context if context != -2 else self.goals[0].entry
        for active in self.local_names:
            self._charge(UInt64(name.byte_length()) + 1)
            if name == active[1] and self._reaches(selected, active[0]):
                raise LibError(LibErrorKind.SHAPE, "name shadows an active proof variable")
        if self._declared(name):
            raise LibError(LibErrorKind.SHAPE, "header name shadows a visible declaration")

    def _fresh(mut self, name: String, context: Int, allow_bound: Bool = False,
               avoid: String = "") raises LibError -> String:
        # The first of name, name_1, name_2, ... that no visible name uses: header names, syntax
        # variables (unless allowed), the variables and premises visible at `context`, and declarations. The result
        # depends only on those names (LG3); every comparison is charged. The suffix grows by one per taken
        # candidate, and the names are finitely many, so the search ends.
        self._charge(UInt64(name.byte_length()) + 1)
        if name.byte_length() == 0 or name == "Prop":
            raise LibError(LibErrorKind.SHAPE, "header name is empty, reserved, or already used")
        var visible = Dict[String, Bool]()
        for active in self.local_names:
            self._charge(UInt64(name.byte_length()) + 1)
            if not active[1].startswith(name):
                continue
            if self._reaches(context, active[0]):
                self._charge(UInt64(active[1].byte_length()))
                visible[active[1]] = True
        for e in self._chain(context):
            self._charge()
            if self.entries[e].name.byte_length():
                self._charge(UInt64(self.entries[e].name.byte_length()))
                visible[self.entries[e].name] = True
        var suffix = 0
        var candidate = name.copy()
        while True:
            self._charge(UInt64(candidate.byte_length()) + 1)
            var taken = candidate in self.names or candidate in visible or candidate == avoid
            taken = taken or (not allow_bound and self._syntax_variable(candidate))
            if not taken:
                taken = self._declared(candidate)
            if not taken:
                self._name(candidate, allow_bound=allow_bound, context=context)
                return candidate^
            if suffix == Int.MAX: raise LibError(LibErrorKind.LIMIT, "fresh name capacity exhausted")
            suffix += 1
            self._charge(UInt64(name.byte_length()) + 21)
            candidate = String(name, "_", suffix)

    def _syntax_variable(self, name: String) raises LibError -> Bool:
        # A proof owns its reservations. Other proofs and later session construction cannot change them.
        self._charge()
        return name in self.bound_names

    def _declared(mut self, name: String) raises LibError -> Bool:
        # A declaration of that name in the root frame's theory. The
        # engine's constants and types answer for core names; an index of the session's declarations by name
        # answers for the rest (every part of a `NUL`-separated name: a specification's constants, a type
        # definition's type and functions). A theorem this session proved is not a name here, while a snapshot's
        # theorems and imports are declarations.
        self._sync_names()
        ref st = self.session[]
        var found = False
        var ids = self.decl_names.get(name)
        st.fmt_charge(UInt64(len(ids.value()) if ids else 0) + 1)
        try:
            var view = st.engine.w[].view()
            var theory = view.context(CtxId(self.root._context)).theory
            var budget = Budget(UInt64.MAX)
            var pooled = view.lookup_bytes(name.as_bytes(), budget)
            if pooled:
                var key = Int(pooled.value().index)
                var head = st.engine.constants.get(key)
                if not head:
                    head = st.engine.types.get(key)
                if head:
                    var d = view.head(HeadId(UInt32(head.value()))).decl
                    found = d == NONE or view.visible(theory, DeclId(d))
            if not found and ids:
                var own = view.counts_at(st.snapshot_seq)[T_DECL]
                for d in ids.value():
                    if view.decl_kind(DeclId(d)) == DECL_PROVEN and d >= own:
                        continue
                    if view.visible(theory, DeclId(d)):
                        found = True
                        break
        except e:
            raise _kernel_error("reading the session's names: ", e)
        return found

    def _sync_names(mut self) raises LibError:
        # Bring the name index up to the session's declarations: entries of declarations a rollback or a discarded
        # transaction dropped are removed first (a scope that closed since the last scan, or truncations that left
        # fewer declarations, found through the session's truncation log), then each new declaration is read. One
        # unit per declaration scanned and per entry kept or dropped; each declaration is read once per index.
        ref st = self.session[]
        var count: Int
        try:
            var view = st.engine.w[].view()
            count = Int(view.counts_at(view.top())[T_DECL])
        except e:
            raise _kernel_error("reading the session's declarations: ", e)
        var low = self.scanned
        if len(st.closed) != self.scan_closed or len(st.truncations) < self.scan_truncations:
            low = 0
        else:
            for i in range(self.scan_truncations, len(st.truncations)):
                low = min(low, Int(st.truncations[i][1][T_DECL]))
        low = min(low, count)
        if low < self.scanned:
            st.fmt_charge(UInt64(len(self.decl_names)) + 1)
            var kept = Dict[String, List[UInt32]]()
            for item in self.decl_names.items():
                var ids = List[UInt32]()
                for d in item.value:
                    if Int(d) < low:
                        ids.append(d)
                if len(ids):
                    kept[item.key] = ids^
            self.decl_names = kept^
            self.scanned = low
        self.scan_truncations = len(st.truncations)
        self.scan_closed = len(st.closed)
        # Each declaration is charged before it is read and indexed whole before `scanned` passes it, so a LIMIT
        # leaves the index consistent: what it holds is exactly the declarations below `scanned`.
        for d in range(self.scanned, count):
            st.fmt_charge(1)
            var bytes = List[UInt8]()
            var named = False
            try:
                var view = st.engine.w[].view()
                var row = view.decl(DeclId(UInt32(d)))
                if row.name.index != NONE:
                    named = True
                    view.append_bytes(row.name, bytes)
            except e:
                raise _kernel_error("reading the session's declarations: ", e)
            if named:
                st.fmt_charge(UInt64(len(bytes)) + 1)
                var piece = List[UInt8]()
                for i in range(len(bytes) + 1):
                    if i < len(bytes) and bytes[i] != 0:
                        piece.append(bytes[i])
                        continue
                    if len(piece):
                        var key = String(unsafe_from_utf8=Span(piece))
                        var known = self.decl_names.get(key)
                        var ids = known.value().copy() if known else List[UInt32]()
                        ids.append(UInt32(d))
                        self.decl_names[key] = ids^
                    piece = List[UInt8]()
            self.scanned = d + 1

    def _visible(self, frame: Frame, e: Expr) raises LibError:
        self._authored_rigid_scope(e._row)
        var missing = self._missing(frame, e._row)
        if missing.byte_length():
            raise LibError(LibErrorKind.KERNEL, String(missing, " is not visible in the theory"))

    def _type_visible(self, frame: Frame, kind: TypeExpr) raises LibError:
        # The caller has checked the type's owner, lifetime and rigid scope. Every explicit argument must be
        # available in the captured theory, even when an unused header parameter erases it from the instance.
        frame._check()
        var missing = self._missing_node(frame, self.session[].types[kind._row].node)
        if missing.byte_length():
            raise LibError(LibErrorKind.KERNEL, String(missing, " is not visible in the theory"))

    def _missing(self, frame: Frame, row: Int) raises LibError -> String:
        return self._missing_node(frame, self.session[].syntax[row].node, row)

    def _missing_node(self, frame: Frame, root: UInt32, authored: Int = -1) raises LibError -> String:
        # Every declaration the expression's term uses lies in the frame's theory, else it is refused (a declaration
        # made after the proof began). The walk reads every node of the term, its binders' types among them, and the
        # type of each local it holds. Expression callers also retain every authored operand and binder type: canonical
        # computation can erase a later declaration. Visibility is independent of lexical binding, so each
        # authored row and checked node need only one inspection (G2/G15). Edges and visits are charged before
        # staging/reading them (G3). Free when the frame's theory is the session's current one.
        ref st = self.session[]
        var theory: TheoryId
        try:
            theory = st.engine.w[].view().context(CtxId(frame._context)).theory
        except err:
            raise _kernel_error("reading the frame's theory: ", err)
        if theory.index == st.engine.theory:
            return String()
        var pending: List[UInt32] = [root]
        if authored >= 0:
            pending = _authored_roots(st, authored)
        var missing_head = UInt32(NONE)
        try:
            var view = st.engine.w[].view()
            var graph = _DagNodeWithLocalTypeGraphView(Pointer(to=view))
            var visitor = _MissingDeclVisitor(Pointer(to=view), Pointer(to=st.budget), theory)
            var scratch = GraphScratch[UInt8]()
            for n in pending:
                if visitor.missing_head != NONE:
                    break
                dag_visit_memoized(graph, n, visitor, scratch, keep_memo=True)
            missing_head = visitor.missing_head
        except err:
            raise _failed(st, err, String("reading the expression's declarations: ", err))
        if missing_head == NONE:
            return String()
        try:
            return _head_label(st.engine.w[].view(), HeadId(missing_head))
        except err:
            raise _kernel_error("reading the declaration's name: ", err)

    def _fact_visible(self, frame: Frame, fact: Fact) raises LibError:
        # A fact's context must be one the goal's extends. An axiom, or a theorem of the snapshot or an import, is
        # declared, so it must lie in the frame's theory. A theorem this session proved must lie in the root context
        # of its own proof's theory, which the goal's must include. That theory is its proof's frame's (a sequent
        # proof's signature); it may hold only this session's theorems beyond the frame's theory.
        # One unit, then one per declaration of the session compared, each charged before it is read.
        ref st = self.session[]
        st.fmt_charge(1)
        var theory: TheoryId
        var signature: TheoryId
        var compare = False
        var refused = False
        var own = 0
        try:
            var view = st.engine.w[].view()
            theory = view.context(CtxId(frame._context)).theory
            signature = theory
            var d = DeclId(fact._decl)
            if theory.index != st.engine.theory and not view.visible(theory, d):
                own = Int(view.counts_at(st.snapshot_seq)[T_DECL])
                if view.decl_kind(d) != DECL_PROVEN or Int(fact._decl) < own:
                    refused = True
                else:
                    var row = view.decl(d)
                    var cited = view.decl_operand(d, Int(row.ops_count) - 1)
                    # A natural-deduction proof's frame carries the theory it was made in; a sequent proof, its
                    # signature.
                    var proof = view.proof(ProofId(cited))
                    signature = view.proof_signature(ProofId(cited))
                    if proof.rule >= 0x40:
                        signature = view.context(proof.context).theory
                    compare = True
        except e:
            raise _kernel_error("reading the fact's declaration: ", e)
        if refused:
            raise LibError(LibErrorKind.SHAPE, "the target must extend the premise's context")
        if not compare:
            return
        for x in range(own, Int(fact._decl)):
            st.fmt_charge(1)
            try:
                var view = st.engine.w[].view()
                var other = DeclId(UInt32(x))
                refused = (view.visible(signature, other) and not view.visible(theory, other)
                           and view.decl_kind(other) != DECL_PROVEN)
            except e:
                raise _kernel_error("reading the session's declarations: ", e)
            if refused:
                raise LibError(LibErrorKind.SHAPE, "the target must extend the premise's context")

    def _scope_id(mut self) raises LibError -> Int:
        # The proof's scope number, taken at its first type parameter: the least k whose first parameter's internal
        # name no type variable of the session has yet. One unit per number tried; the session's names are
        # finitely many, so the search ends.
        if self.scope >= 0:
            return self.scope
        var k = 0
        while _pooled(self.session, String(_PARAM_PREFIX, k, "_0")):
            self._charge()
            k += 1
        self.scope = k
        return k

    def _rigid_scope(self, node: UInt32) raises LibError:
        # A proof's type parameters are its own; one of another proof's (or of an axiom's
        # header) is refused. A session type variable (`Session.type_var`) belongs to no proof.
        self._rigid_nodes([node])

    def _authored_rigid_scope(self, row: Int) raises LibError:
        # Authored rows retain rigid ownership even after beta/equality erasure. Inspect all operand and
        # binder types and explicit unused definition actuals; a canonical root alone loses that information.
        var roots = _authored_roots(self.session[], row, include_definition_args=True)
        self._rigid_nodes(roots^)

    def _rigid_nodes(self, var pending: List[UInt32]) raises LibError:
        # One memoized checked-node walk for all authored roots. Edges decrease; every visit/edge and every owned
        # header entry is paid before staging (G2/G3/G15). Type-variable sorts are not term type parameters.
        ref st = self.session[]
        st.fmt_charge(UInt64(len(self.params)) + 1)
        var own = Dict[UInt32, Bool]()
        for t in self.params:
            own[st.types[t._row].node] = True
        try:
            var view = st.engine.w[].view()
            var graph = _DagNodeWithLocalTypeGraphView(Pointer(to=view))
            var visitor = _RigidNodesVisitor(Pointer(to=view), Pointer(to=own), Pointer(to=st.budget), view.core().tvar)
            var scratch = GraphScratch[UInt8]()
            for n in pending:
                dag_visit_memoized(graph, n, visitor, scratch, keep_memo=True)
        except err:
            if err.kind == LibErrorKind.SHAPE:
                raise err^
            raise _failed(st, err, String("reading the type variables: ", err))

    def _proposition(self, e: Expr, frame: Frame) raises LibError:
        # An expression of this session, of this proof's type parameters, in scope at the
        # frame, and a proposition.
        _own(self.session, e)
        self._rigid_scope(self.session[].syntax[e._row].node)
        _in_scope(self.session, frame, e)
        self._visible(frame, e)
        var prop = self.session[].ws[][].view().core().prop
        var is_prop = _term_type(self.session, self.session[].syntax[e._row].node) == prop
        if not is_prop: raise LibError(LibErrorKind.SHAPE, "the goal or premise must be a proposition")

    def _evidence(mut self, goal: Int, step: Step, *, place: Bool = False) raises LibError -> Step:
        # A proof-local fact moved into the goal's frame.
        self._charge()
        if self.finished: raise LibError(LibErrorKind.SHAPE, "proof is already finished")
        _own(self.session, step)
        if step._scheme:
            raise LibError(LibErrorKind.UNSUPPORTED, "polymorphic theorem use requires explicit instantiation")
        self._authored_rigid_scope(step._row)
        var d = self._session()
        var frame = self.goals[goal].frame
        d.require_expression_signature(frame, step.statement())
        d._require_step_scope(step, frame)
        if place:
            return d.lift_to(step, frame)
        return _at(d, step, frame)

    def _evidence(mut self, goal: Int, fact: Fact) raises LibError -> Step:
        # A declared fact, cited and moved into the goal's frame; a generic one needs explicit instantiation.
        self._charge()
        if self.finished: raise LibError(LibErrorKind.SHAPE, "proof is already finished")
        _own(self.session, fact)
        var captured = fact._captured_step()
        if captured:
            return self._evidence(goal, captured.value(), place=True)
        var generic: Bool
        try:
            generic = len(_first_tvars(self.session[], fact._statement)) > 0
        except err:
            raise _kernel_error("reading the fact's statement: ", err)
        if generic:
            raise LibError(LibErrorKind.UNSUPPORTED, "polymorphic theorem use requires explicit instantiation")
        self._fact_visible(self.goals[goal].frame, fact)
        var d = self._session()
        var frame = self.goals[goal].frame
        var cited = d.cite(fact)
        self._authored_rigid_scope(cited._row)
        d._require_step_scope(cited, frame)
        return _at(d, cited, frame)

    def _close(mut self, goal: Int, step: Step) raises LibError -> Step:
        # The step moved into the goal's frame and restated as its current statement (by
        # conversion when the terms differ, else by the goal's authored row), which must be its original statement.
        var d = self._session()
        var frame = self.goals[goal].frame
        var current = self.goals[goal].current.value()
        var original = self.goals[goal].original.value()
        var moved = _at(d, step, frame)
        var checked: Step
        if self.session[].syntax[moved._row].node == self.session[].syntax[current._row].node:
            checked = _relabel(moved, current._row)
        else:
            checked = d.convert(moved, current)
        var transport = self.goals[goal].transport
        if transport:
            # The rewritten statement back to the original one: the equation turned around, then substituted
            # through the whole statement (`eq_subst` at the identity).
            var back = d.eq_sym(transport.value())
            checked = _rewrite(d, back, checked, [List[Int]()])
        if self.session[].syntax[checked._row].node != self.session[].syntax[original._row].node:
            raise LibError(LibErrorKind.SHAPE, "goal reconstruction changed the original statement")
        return _relabel(checked, original._row)

    def _advance(mut self, goal: Int, node: Expr, equality: Step) raises LibError:
        # The goal's statement replaced in place by `node`, `equality` (current = node, under the
        # goal's frame) joined to its transport from the original statement. The join is checked first, so a refusal
        # changes nothing here; the caller truncates its rows.
        var transport = equality
        if self.goals[goal].transport:
            transport = self._session().eq_trans(self.goals[goal].transport.value(), equality)
        self.goals[goal].current = node
        self.goals[goal].transport = transport
        self.goals[goal].revision += 1

    def _add_goal(mut self, frame: Frame, entry: Int, target: Expr, label: Int) -> Int:
        var child = len(self.goals)
        self.goals.append(_DagGoalState(frame, entry, Optional(target), label))
        return child

    def _rule(self, kind: Int, var children: List[Int], frame: Optional[Frame] = None) -> _DagRule:
        return _DagRule(kind, children^, frame)

    def _reconstruct(mut self) raises LibError -> Step:
        # Every refined goal closed from its subgoals' solutions, last goal first (a subgoal
        # follows its parent), each closed through `_close`. One unit per goal.
        self._charge(UInt64(len(self.goals)))
        var solutions = List[Optional[Step]]()
        for g in self.goals:
            solutions.append(g.solution)
        var d = self._session()
        for offset in range(len(self.goals)):
            self._charge()
            var id = len(self.goals) - offset - 1
            var status = self.goals[id].status
            if status == _GOAL_OPEN or status == _GOAL_DEFERRED:
                raise LibError(LibErrorKind.SHAPE, "proof has an open or deferred obligation")
            if status != _GOAL_REFINED:
                continue
            var rule = self.goals[id].rule.value().copy()
            var built: Step
            if rule.kind == _BY_INTRO:
                built = d.imp_intro(rule.frame.value(), solutions[rule.children[0]].value())
            elif rule.kind == _BY_NEGATION:
                built = not_intro(d, rule.frame.value(), solutions[rule.children[0]].value())
            elif rule.kind == _BY_SPLIT:
                built = d.and_intro(solutions[rule.children[0]].value(), solutions[rule.children[1]].value())
            elif rule.kind == _BY_IFF:
                built = iff_intro(d, solutions[rule.children[0]].value(), solutions[rule.children[1]].value())
            elif rule.kind == _BY_UNIVERSAL:
                built = d.forall_intro(rule.frame.value(), solutions[rule.children[0]].value())
            elif rule.kind == _BY_EXISTENTIAL:
                built = exists_intro(d, self.goals[id].frame, rule.variable.value(), rule.body.value(),
                                      rule.witness.value(), solutions[rule.children[0]].value())
            elif rule.kind == _BY_LEFT:
                var other = _part(self.goals[id].current.value(), 1)
                built = d.or_left(solutions[rule.children[0]].value(), other)
            elif rule.kind == _BY_RIGHT:
                var other = _part(self.goals[id].current.value(), 0)
                built = d.or_right(other, solutions[rule.children[0]].value())
            elif rule.kind == _BY_HAVE:
                var continued = d.imp_intro(rule.frame.value(), solutions[rule.children[1]].value())
                built = d.imp_elim(continued, solutions[rule.children[0]].value())
            elif rule.kind == _BY_OBTAIN:
                built = exists_elim(d, rule.step.value(), rule.frame.value(), rule.frame2.value(),
                                     solutions[rule.children[0]].value())
            elif rule.kind == _BY_CASES:
                built = _cases(d, rule.step.value(), rule.frame.value(), solutions[rule.children[0]].value(),
                               rule.frame2.value(), solutions[rule.children[1]].value())
            elif rule.kind == _BY_APPLICATION:
                built = rule.step.value()
                for step in rule.steps:
                    self._charge()
                    built = _replay_application(step, d, built, solutions)
            elif rule.kind == _BY_DEFINITION:
                var value = rule.witness.value()
                var general = d.forall_intro(rule.frame.value(),
                                             d.imp_intro(rule.frame2.value(), solutions[rule.children[0]].value()))
                built = d.imp_elim(d.forall_elim(general, value), d.eq_refl(self.goals[id].frame, value))
            else:
                raise LibError(LibErrorKind.UNSUPPORTED, "this goal rule is not ported to the session yet")
            solutions[id] = self._close(id, built)
        return solutions[0].value()


def _own_definition(state: ArcPointer[_DagState], fact: Fact) raises LibError -> Bool:
    # Whether a registered fact is a definition the session declared (not a snapshot's it imported).
    try:
        var view = state[].ws[][].view()
        var own = view.counts_at(state[].snapshot_seq)[T_DECL]
        return view.decl_kind(DeclId(fact._decl)) == DECL_DEFINITION and fact._decl >= own
    except e:
        raise _kernel_error("reading the fact's declaration: ", e)


def _relabel(step: Step, row: Int) -> Step:
    # The same step stated by another authored row of its conclusion's node (the caller compared the nodes).
    return Step(step._state, step._generation, step._proof, row, step._hyps[].copy(), step._local)


def _parent(mut st: _DagState, f: UInt32) raises LibError -> UInt32:
    # A frame's parent, read from the bank.
    try:
        return st.engine.w[].view().context(CtxId(f)).parent.index
    except e:
        raise _kernel_error("reading the bank: ", e)


def _term_type(state: ArcPointer[_DagState], node: UInt32) raises LibError -> UInt32:
    # A term's type, as the engine's `term_type` finds it. That interns the type it computed, so it writes a row
    # when no row holds that type yet; such a type is none of the rows a caller compares with (`Prop`, a binder's
    # type, both rows already), so the row is truncated and NONE returned. No row stays either way (G9).
    ref st = state[]
    var marks = _mark(st)
    var top = st.ws[][].view().top()
    var t: UInt32
    try:
        t = _node_type(st, node)
    except e:
        if st.ws[][].view().top() != top:
            _rollback(st, marks)
        raise _failed(st, e, String("reading the term's type: ", e))
    if st.ws[][].view().top() != top:
        _rollback(st, marks)
        return NONE
    return t


struct _AuthoredRootsVisitor[so: ImmOrigin, to: ImmOrigin, bo: MutOrigin, ro: MutOrigin, do: MutOrigin](
    GraphVisitor, Movable
):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var types: Pointer[List[_DagTypeSyntax], Self.to]
    var budget: Pointer[Budget, Self.bo]
    var roots: Pointer[List[UInt32], Self.ro]
    var def_args: Pointer[List[_DagTypeArgument], Self.do]
    var include_definition_args: Bool

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        types: Pointer[List[_DagTypeSyntax], Self.to],
        budget: Pointer[Budget, Self.bo],
        roots: Pointer[List[UInt32], Self.ro],
        def_args: Pointer[List[_DagTypeArgument], Self.do],
        include_definition_args: Bool,
    ):
        self.syntax = syntax
        self.types = types
        self.budget = budget
        self.roots = roots
        self.def_args = def_args
        self.include_definition_args = include_definition_args

    def visit(mut self, r: Int) raises LibError -> Bool:
        if r < 0:
            return False
        _fmt_charge_budget(self.budget[], 1)
        ref row = self.syntax[][r]
        _fmt_charge_budget(self.budget[], UInt64(len(row.args)) + 4)
        self.roots[].append(row.node)
        if row.type_id >= 0:
            self.roots[].append(self.types[][row.type_id].node)
        if self.include_definition_args and row.definition_args:
            var count = len(row.definition_args.value()[])
            _fmt_charge_budget(self.budget[], UInt64(count))
            for i in range(count):
                self.def_args[].append(row.definition_args.value()[][i])
        return True


def _authored_roots(mut st: _DagState, row: Int, include_definition_args: Bool = False) raises LibError -> List[UInt32]:
    # All checked nodes/types retained in authored syntax, even when its root erased them. Row edges decrease;
    # memoization bounds sharing, with visits and the complete child staging charged before allocation (G2/G3).
    # Definition actuals contribute rigid ownership, but unused ones add no declaration visibility.
    st.fmt_charge(1)
    var roots = List[UInt32]()
    var def_args = List[_DagTypeArgument]()
    var graph = _SyntaxAllGraphView(Pointer(to=st.syntax))
    var visitor = _AuthoredRootsVisitor(
        Pointer(to=st.syntax),
        Pointer(to=st.types),
        Pointer(to=st.budget),
        Pointer(to=roots),
        Pointer(to=def_args),
        include_definition_args,
    )
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, row, visitor, scratch)
    for actual in def_args:
        _require_definition_argument(st, actual)
        roots.append(st.types[actual.row].node)
    return roots^


def _in_scope(state: ArcPointer[_DagState], frame: Frame, e: Expr) raises LibError:
    # The authored free-variable check: every free local of the expression (`_free_locals`, linear in its distinct
    # rows), an opaque atom's checked subterm included, lies on the frame's chain. Canonical erasure can hide an
    # earlier sibling's local beside a later local on the destination chain, so each is checked. Frame parents
    # decrease, and each step is charged (G2/G3/G15). This walk publishes no state (G9).
    Session(_state=state.copy()).require_expression_signature(frame, e)
    ref st = state[]
    st.fmt_charge(3)
    var ancestors = Dict[Int, Bool]()
    var ancestor = frame._context
    for local in _free_locals(st, e._row):
        st.fmt_charge(1)
        var site: Optional[CtxId]
        try:
            site = st.engine.w[].view().local_frame(LocalId(local))
        except err:
            raise _kernel_error("reading the variable's frame: ", err)
        if not site:
            continue
        var context = Int(site.value().index)
        while context not in ancestors and ancestor != NONE:
            st.fmt_charge(1)
            ancestors[Int(ancestor)] = True
            ancestor = _parent(st, ancestor)
        if context not in ancestors:
            raise LibError(LibErrorKind.SHAPE, "expression is outside this goal's scope")


def _site(d: Session, step: Step) raises LibError -> UInt32:
    # The entry frame a step lies at: a natural-deduction step's own frame's; the empty frame for a sequent step.
    var proof = step.proof()
    try:
        var view = d._state[].engine.w[].view()
        var row = view.proof(ProofId(proof))
        if row.rule < 0x40:
            return 0
        return _entry_frame(view, row.context.index)
    except e:
        raise _kernel_error("reading the bank: ", e)


def _at(d: Session, step: Step, frame: Frame) raises LibError -> Step:
    # The step at the frame's entry frame: itself when it lies there, else moved there (`move_to`, which refuses a
    # frame that does not extend the step's).
    var site = _site(d, step)
    var context = frame.context()
    var target: UInt32
    try:
        target = _entry_frame(d._state[].engine.w[].view(), context)
    except e:
        raise _kernel_error("reading the bank: ", e)
    if site == target:
        return step
    return move_to(d, step, frame)


def _negative(st: _DagState, row: Int) -> Bool:
    ref x = st.syntax[row]
    return x.form == 6 and x.label == "¬" and x.function >= 0 and len(x.args) == 1


def _part(e: Expr, k: Int) -> Expr:
    # The k-th operand of an authored expression, a handle of its generation.
    return Expr(e._state, e._generation, e._state[].syntax[e._row].args[k])


def _indented(state: ArcPointer[_DagState], text: String, spaces: Int) raises LibError -> String:
    # A newline, then every line of the text prefixed.
    state[].fmt_charge((UInt64(text.byte_length()) + 1) * UInt64(spaces + 2))
    var bytes = List[UInt8]()
    bytes.append(10)
    for _ in range(spaces):
        bytes.append(32)
    for byte in text.as_bytes():
        bytes.append(byte)
        if byte == 10:
            for _ in range(spaces):
                bytes.append(32)
    return String(unsafe_from_utf8=Span(bytes))


def _copy_goal_path(state: ArcPointer[_DagState], parts: List[String]) raises LibError -> List[String]:
    state[].fmt_charge(UInt64(len(parts)))
    for part in parts:
        state[].fmt_charge(UInt64(part.byte_length()))
    return parts.copy()


def _extend_goal_path(state: ArcPointer[_DagState], parts: List[String], name: String,
                      prefix: String = "") raises LibError -> List[String]:
    var result = _copy_goal_path(state, parts)
    state[].fmt_charge(UInt64(name.byte_length()) + UInt64(prefix.byte_length()) + 2)
    if prefix.byte_length():
        result.append(prefix.copy())
    result.append(name.copy())
    return result^


def _goal_paths(proof: ArcPointer[_DagProofState]) raises LibError -> Dict[Int, List[String]]:
    # Addresses derived from the live goal tree, never from the order of its outstanding
    # leaves, so a solved or discarded sibling cannot rename other work. Each goal is visited once (a subgoal has one
    # parent), each visit charged.
    var state = proof[].session.copy()
    state[].fmt_charge(1)
    proof[].root._check()
    var result = Dict[Int, List[String]]()
    var pending: List[_PathItem] = [_PathItem(0, List[String]())]
    while len(pending):
        state[].fmt_charge(1)
        var visit = pending.pop()
        var status = proof[].goals[visit.id].status
        if status == _GOAL_OPEN or status == _GOAL_DEFERRED:
            result[visit.id] = visit.parts.copy()
            continue
        if status != _GOAL_REFINED:
            continue
        var rule = proof[].goals[visit.id].rule.value().copy()
        if rule.kind == _BY_SPLIT or rule.kind == _BY_IFF or rule.kind == _BY_CASES:
            var first = String("forward") if rule.kind == _BY_IFF else String("left")
            var second = String("backward") if rule.kind == _BY_IFF else String("right")
            var left = _extend_goal_path(state, visit.parts, first)
            var right = _extend_goal_path(state, visit.parts, second)
            pending.append(_PathItem(rule.children[1], right^))
            pending.append(_PathItem(rule.children[0], left^))
        elif (rule.kind == _BY_INTRO or rule.kind == _BY_NEGATION or rule.kind == _BY_UNIVERSAL
              or rule.kind == _BY_EXISTENTIAL or rule.kind == _BY_OBTAIN or rule.kind == _BY_LEFT
              or rule.kind == _BY_RIGHT or rule.kind == _BY_DEFINITION):
            # These continue the same named obligation.
            pending.append(_PathItem(rule.children[0], _copy_goal_path(state, visit.parts)))
        elif rule.kind == _BY_HAVE:
            # The claim under its name; the continuation keeps the obligation's path.
            var label = proof[].goals[rule.children[0]].label
            var claim = _extend_goal_path(state, visit.parts, proof[].goal_labels[label], "claim")
            pending.append(_PathItem(rule.children[1], _copy_goal_path(state, visit.parts)))
            pending.append(_PathItem(rule.children[0], claim^))
        else:
            # An application: its premise goals numbered among the premises, supplied ones counted.
            var own = proof[].goals[visit.id].label
            var number = 0
            for step in rule.steps:
                state[].fmt_charge(1)
                if _match(step, _argument_is_premise, _evidence_is_premise, _goal_is_premise, _unfold_is_premise):
                    number += 1
                var goal = _match(step, _argument_goal, _evidence_goal, _pending_goal, _unfold_goal)
                if not goal:
                    continue
                var label = proof[].goals[goal.value()].label
                var path: List[String]
                if label != own:
                    path = _extend_goal_path(state, visit.parts, proof[].goal_labels[label], "hole")
                else:
                    state[].fmt_charge(32)
                    path = _extend_goal_path(state, visit.parts, String("premise_", number))
                pending.append(_PathItem(goal.value(), path^))
    return result^


@fieldwise_init
struct _DagGoalData(Movable):
    var proof: ArcPointer[_DagProofState]
    var id: Int
    var revision: UInt64  # the goal's revision when the snapshot was taken
    var name: String
    var path: List[String]
    var deferred: Bool
    var target: Expr
    var params: List[TypeExpr]
    var variables: List[Expr]
    var assumptions: List[Step]
    var text: String
    var variable_names: List[String]  # each variable's and premise's name, as the goal displays them
    var premise_names: List[String]


struct Goal(ImplicitlyCopyable, Writable):
    """An owned snapshot of an outstanding obligation of a `_DagProof` and its context, as `Goal`.

    Snapshots do not update when the proof changes. Select one through `_DagProof.select` to work on the same goal;
    consumed goals never retarget.
    """

    var _data: ArcPointer[_DagGoalData]

    def __init__(out self, var _data: ArcPointer[_DagGoalData]):
        """Internal snapshot constructor; use the proof's inspection.

        Args:
            _data: Owned inspection data.
        """
        self._data = _data^

    def id(self) -> Int:
        """Read the stable proof-local goal identity.

        Returns:
            Its creation index, for display rather than cross-proof selection.
        """
        return self._data[].id

    def name(self) raises LibError -> String:
        """Read the enclosing claim name or the theorem name.

        Returns:
            An owned display name. Sibling goals can share this name; ids differ.

        Raises:
            LibError: If the copying allowance is exhausted.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(self._data[].name.byte_length()))
        return self._data[].name.copy()

    def path(self) raises LibError -> List[String]:
        """Read the captured structural address of this outstanding goal.

        Returns:
            Owned components for the proof's select, relative to its root and independent of sibling completion.

        Raises:
            LibError: If the copying allowance is exhausted.
        """
        return _copy_goal_path(self._data[].proof[].session, self._data[].path)

    def status(self) -> String:
        """Read the status captured when this snapshot was created.

        Returns:
            The string open or deferred.
        """
        return String("deferred") if self._data[].deferred else String("open")

    def target(self) -> Expr:
        """Read the captured target without asserting it.

        Returns:
            The authored proposition.
        """
        return self._data[].target

    def type_params(self) raises LibError -> List[TypeExpr]:
        """Read the proof's rigid type parameters in header order.

        Returns:
            An owned list of type expressions, including unused parameters.

        Raises:
            LibError: If the copying allowance is exhausted.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(len(self._data[].params)))
        return self._data[].params.copy()

    def variables(self) raises LibError -> List[Expr]:
        """Read the proof's local variables in outermost-first context order.

        Returns:
            An owned list of expressions.

        Raises:
            LibError: If the copying allowance is exhausted.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(len(self._data[].variables)))
        return self._data[].variables.copy()

    def assumptions(self) raises LibError -> List[Step]:
        """Read the local premises in outermost-first context order.

        Returns:
            An owned list of their hypotheses, steps under their own frames.

        Raises:
            LibError: If the copying allowance is exhausted.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(len(self._data[].assumptions)))
        return self._data[].assumptions.copy()

    def data(self) raises LibError -> GoalData:
        """Describe the captured goal as plain data, as `Goal.data`: what a search program reads and resolves.

        Returns:
            Its path, status, revision token, target, and visible variables and premises, with the names the goal
            displays. Names are not qualified: resolving them in the goal's context gives back the same expressions.

        Raises:
            LibError: LIMIT on exhausted work; UNSUPPORTED for a target, variable or premise holding arithmetic,
                which the session does not author yet.
        """
        ref data = self._data[]
        var state = data.proof[].session.copy()
        var target = _expr_data(state, data.target._row)
        var params = List[String]()
        for param in data.params:
            var label = format_type(state[], param._row)
            state[].fmt_charge(UInt64(label.byte_length()) + 1)
            params.append(label^)
        var names = List[String]()
        var kinds = List[TypeData]()
        for i in range(len(data.variables)):
            state[].fmt_charge(UInt64(data.variable_names[i].byte_length()) + 1)
            names.append(data.variable_names[i].copy())
            kinds.append(_type_data(state, state[].syntax[data.variables[i]._row].type_id))
        var premises = List[String]()
        var statements = List[ExprData]()
        for i in range(len(data.assumptions)):
            state[].fmt_charge(UInt64(data.premise_names[i].byte_length()) + 1)
            premises.append(data.premise_names[i].copy())
            statements.append(_expr_data(state, data.assumptions[i]._row))
        var token = _revision_token(data.proof[].identity, data.id, data.revision)
        state[].fmt_charge(UInt64(len(data.path)))
        return GoalData(data.path.copy(), String("deferred" if data.deferred else "open"), token, target, params^,
                        names^, kinds^, premises^, statements^)

    def format(self) raises LibError -> String:
        """Copy the captured goal and context display.

        Returns:
            Owned text, unchanged by subsequent tactics.

        Raises:
            LibError: If the copying allowance is exhausted.
        """
        self._data[].proof[].session[].fmt_charge(UInt64(self._data[].text.byte_length()))
        return self._data[].text.copy()

    def write_to(self, mut writer: Some[Writer]):
        """Write the already-budgeted snapshot text.

        Args:
            writer: Destination for the captured goal and local context.
        """
        writer.write(self._data[].text)


def _revision_token(identity: Int, goal: Int, revision: UInt64) -> UInt64:
    # Names one goal of one proof at one revision: the proof's identity, the goal's index and its
    # revision, 24, 20 and 20 bits each. The token only detects staleness; a candidate it accepts still runs only
    # checked steps.
    return ((UInt64(identity) & 0xFFFFFF) << 40) | ((UInt64(goal) & 0xFFFFF) << 20) | (revision & 0xFFFFF)


struct _TypeDataFold(GraphFoldHandler, Movable):
    comptime Node = Int
    comptime Result = TypeData
    comptime Error = LibError
    var state: ArcPointer[_DagState]

    def __init__(out self, state: ArcPointer[_DagState]):
        self.state = state.copy()

    def enter(mut self, node: Int, state: NoneType) raises LibError -> Optional[TypeData]:
        self.state[].fmt_charge(1)
        if len(self.state[].types[node].args):
            # Described by its display text, which does not resolve (TypeData has no applied constructors).
            return Optional(TypeData.name(format_type(self.state[], node)))
        if self.state[].types[node].domain >= 0:
            return None
        if self.state[].types[node].label == "Prop":
            return Optional(TypeData.prop())
        var label = format_type(self.state[], node)
        if label.byte_length() == 0:
            raise LibError(LibErrorKind.SHAPE, "a type has no displayed name")
        self.state[].fmt_charge(UInt64(label.byte_length()))
        return Optional(TypeData.name(label))

    def fold(mut self, node: Int, state: NoneType, children: Span[TypeData, _]) raises LibError -> TypeData:
        self.state[].fmt_charge(1)
        return TypeData.arrow(children[0], children[1])


def _type_data(state: ArcPointer[_DagState], root: Int) raises LibError -> TypeData:
    # The description of an authored type with its displayed names.
    var graph = _TypeSyntaxGraphView(Pointer(to=state[].types))
    var handler = _TypeDataFold(state)
    return dag_fold(graph, root, handler)


def _numeral_data(label: String) -> Optional[ExprData]:
    var bytes = label.as_bytes()
    var n = len(bytes)
    if n == 0:
        return None
    var i = 0
    var negative = False
    if bytes[0] == UInt8(ord("-")):
        negative = True
        i = 1
    if i >= n:
        return None
    var slash = -1
    var num = 0
    var den = 0
    while i < n:
        var b = bytes[i]
        if b == UInt8(ord("/")) and slash < 0:
            slash = i
            i += 1
            if i >= n:
                return None
            continue
        if b < UInt8(ord("0")) or b > UInt8(ord("9")):
            return None
        var digit = Int(b - UInt8(ord("0")))
        if slash < 0:
            num = num * 10 + digit
        else:
            den = den * 10 + digit
        i += 1
    if slash >= 0:
        if den == 0:
            return None
        return ExprData.rational(-num if negative else num, den)
    return ExprData.integer(-num if negative else num)


struct _ExprDataFold(GraphFoldHandler, Movable):
    comptime Node = Int
    comptime Result = ExprData
    comptime Error = LibError
    var state: ArcPointer[_DagState]

    def __init__(out self, state: ArcPointer[_DagState]):
        self.state = state.copy()

    def enter(mut self, node: Int, state: NoneType) raises LibError -> Optional[ExprData]:
        _fmt_charge_budget(self.state[].budget, 1)
        ref row = self.state[].syntax[node]
        if row.form == 0:
            _fmt_charge_budget(self.state[].budget, UInt64(row.label.byte_length()))
            if row.numeric:
                var numeral = _numeral_data(row.label)
                if numeral:
                    return Optional(numeral.value())
            return Optional(ExprData.name(row.label))
        return None

    def fold(mut self, node: Int, state: NoneType, children: Span[ExprData, _]) raises LibError -> ExprData:
        self.state[].fmt_charge(1)
        var row = self.state[].syntax[node].copy()
        var form = row.form
        if form == 1:
            var args = List[ExprData](capacity=len(children) - 1)
            for i in range(1, len(children)):
                args.append(children[i])
            return ExprData.app(children[0], args)
        if form == 2:
            return ExprData.infix(row.label, children[0], children[1])
        if form == 5:
            var exp_str = String(row.label[byte=2:]) if row.label.startswith("**") else row.label
            var exp_data = _numeral_data(exp_str)
            if not exp_data:
                raise LibError(LibErrorKind.SHAPE, "malformed power exponent in authored syntax")
            return ExprData.power(children[0], exp_data.value()._int_value())
        if form == 6:
            return ExprData.prefix(row.label, children[0])
        var binder = self.state[].syntax[row.binder].label.copy()
        var kind = _type_data(self.state, row.type_id)
        if form == 3:
            return ExprData.forall(binder, kind, children[0])
        if form == 7:
            return ExprData.exists(binder, kind, children[0])
        return ExprData.lambda_(binder, kind, children[0])


def _expr_data(state: ArcPointer[_DagState], root: Int) raises LibError -> ExprData:
    # The description of authored syntax with the names, numerals, and symbols it displays.
    var graph = _SyntaxGraphView(Pointer(to=state[].syntax))
    var handler = _ExprDataFold(state)
    return dag_fold(graph, root, handler)


def _goal_snapshot(proof: ArcPointer[_DagProofState], id: Int, path: List[String]) raises LibError -> Goal:
    # The goal's header line, its context's variables and premises outermost first, and
    # its target.
    var state = proof[].session.copy()
    var label = proof[].goals[id].label
    var name: String
    if label < 0:
        state[].fmt_charge(UInt64(proof[].name.byte_length()))
        name = proof[].name.copy()
    else:
        state[].fmt_charge(UInt64(proof[].goal_labels[label].byte_length()))
        name = proof[].goal_labels[label].copy()
    var address = _copy_goal_path(state, path)
    var deferred = proof[].goals[id].is_deferred()
    state[].fmt_charge(UInt64(name.byte_length()) + 32)
    var text = String("goal ", id, " [", String("deferred") if deferred else String("open"), "] ", name)
    if len(address):
        state[].fmt_charge(3)
        text += " ["
        for i in range(len(address)):
            state[].fmt_charge(UInt64(address[i].byte_length()) + 3)
            if i:
                text += " / "
            text += address[i]
        text += "]"
    for i in range(len(proof[].params)):
        state[].fmt_charge(1)
        var spelling = String(format_type(state[], proof[].params[i]._row), proof[].param_sorts[i])
        state[].fmt_charge(UInt64(spelling.byte_length()) + 9)
        text += String("\n  type ", spelling)
    var variables = List[Expr]()
    var assumptions = List[Step]()
    var variable_names = List[String]()
    var premise_names = List[String]()
    for e in proof[]._chain(proof[].goals[id].entry):
        state[].fmt_charge(1)
        var entry = proof[].entries[e].copy()
        entry.frame._check()
        if entry.fixed:
            entry.expr._check()
            variables.append(entry.expr)
            variable_names.append(entry.name.copy())
            var spelling = format_type(state[], state[].syntax[entry.expr._row].type_id)
            state[].fmt_charge(UInt64(entry.name.byte_length()) + UInt64(spelling.byte_length()) + 6)
            text += String("\n  ", entry.name, ": ", spelling)
        else:
            assumptions.append(entry.hyp.value())
            premise_names.append(entry.name.copy())
            text += _indented(state, entry.text, 2)
    var target = proof[].goals[id].current.value()
    proof[]._proposition(target, proof[].goals[id].frame)
    var spelling = format_syntax(state[], target._row)
    state[].fmt_charge(UInt64(spelling.byte_length()) + 6)
    text += String("\n  ⊢ ", spelling)
    var revision = proof[].goals[id].revision
    state[].fmt_charge(UInt64(len(proof[].params)))
    var params = proof[].params.copy()
    return Goal(ArcPointer(_DagGoalData(proof.copy(), id, revision, name^, address^, deferred, target,
                                           params^, variables^, assumptions^, text^, variable_names^,
                                           premise_names^)))


def _open_universal(d: Session, frame: Frame, name: String,
                    goal: Expr) raises LibError -> Tuple[Frame, Expr, Expr]:
    # A universal goal opened at a variable the proof fixes under the frame: its fix frame, the variable and the body
    # at it. The variable is the proof's own, not a session variable (`bound_var`): its label may repeat, and its key
    # is kept apart from the session's variables by `variant` (D10). Atomic.
    d.require_expression_signature(frame, goal)
    var signature = d._site_signature(frame)
    ref st = d._state[]
    st.fmt_charge(UInt64(name.byte_length()) + 1)
    var row = goal._row
    var type_row = st.syntax[row].type_id
    if type_row < 0:
        raise LibError(LibErrorKind.SHAPE, "a universal without its binder's type")
    _begin(st)
    var marks = d._marks()
    try:
        var type_node = st.types[type_row].node
        var fx = st.engine.nd_fix(frame._context, _variant_r(st, frame._context, type_node, name), UInt64(type_node),
                                  st.work)
        var node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
        var variable = _atom_row(st, node, name.copy(), type_row, fx[0], signature=signature)
        _record(st, fx[0], variable)
        var binder = st.syntax[row].binder
        var memo = Dict[Int, Int]()
        var body = _substitute(st, st.syntax[row].args[0], st.syntax[binder].local, variable, memo, signature)
        _settle(st)
        var g = st.epoch
        return (Frame(d._state, g, fx[1], _FRAME_FIX, variable, True, frame._local), Expr(d._state, g, variable),
                Expr(d._state, g, body))
    except e:
        _rollback(st, marks)
        var kind = LibErrorKind.SHAPE if e.kind == LibErrorKind.SHAPE else _failure(st, e)
        raise _failed(st, e, String("opening the universal: ", e), kind)


def _syntax_signature(d: Session, frame: Frame) raises LibError -> UInt32:
    # The published checked signature answer, not the current constructor's signature or a theory-id guess.
    # Both reads are bounded keyed lookups; no declaration/answer-table scan or new proof row is needed.
    d._state[].fmt_charge(2)
    var answer = AnswerRow(0, NONE, NONE, NONE, NONE, 0, 0)
    var found: Bool
    try:
        var view = d._state[].ws[][].verified_view()
        var theory = view.context(CtxId(frame._context)).theory.index
        found = view.answer(AnswerKey(ANSWER_SIGNATURE, theory, NONE, NONE), answer)
    except e:
        raise _kernel_error("reading the syntax variable's captured signature: ", e)
    if not found or answer.value == NONE:
        raise LibError(LibErrorKind.KERNEL, "the syntax variable's captured theory has no checked signature")
    return answer.value


def _fix_variable(d: Session, frame: Frame, name: String, kind: UInt32,
                  type_row: Int = -1, signature: UInt32 = NONE) raises LibError -> Tuple[Frame, Expr]:
    # A variable the proof fixes under the frame at a type node (a local definition's symbol), its type authored for
    # display; the proof's own, as `intro_var`'s, a recorded variable kept apart by `variant` (D10). Atomic.
    ref st = d._state[]
    st.fmt_charge(UInt64(name.byte_length()) + 1)
    var authored_type = type_row
    if authored_type < 0:
        authored_type = _type_row(d._state, kind)._row
    _begin(st)
    var marks = d._marks()
    try:
        var fx = st.engine.nd_fix(frame._context, _variant_r(st, frame._context, kind, name), UInt64(kind), st.work)
        var node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
        var variable = _atom_row(st, node, name.copy(), authored_type, fx[0], signature=signature)
        _record(st, fx[0], variable)
        _settle(st)
        var g = st.epoch
        return (Frame(d._state, g, fx[1], _FRAME_FIX, variable, True, frame._local), Expr(d._state, g, variable))
    except e:
        raise _undone(st, marks, e, String("fixing ", name, ": ", e))


def _instantiate(d: Session, goal: Expr, value: Expr) raises LibError -> Expr:
    # An existential goal's body at a witness, authored through the kernel (its type checked there). Atomic.
    ref st = d._state[]
    var row = goal._row
    _begin(st)
    var marks = d._marks()
    try:
        var binder = st.syntax[row].binder
        var memo = Dict[Int, Int]()
        var body = _substitute(st, st.syntax[row].args[0], st.syntax[binder].local, value._row, memo)
        _settle(st)
        return Expr(d._state, st.epoch, body)
    except e:
        _rollback(st, marks)
        var kind = LibErrorKind.SHAPE if e.kind == LibErrorKind.SHAPE else _failure(st, e)
        raise _failed(st, e, String("instantiating the existential: ", e), kind)



def _pooled(state: ArcPointer[_DagState], name: String) raises LibError -> Bool:
    # Whether the session's pool holds the name, read without pooling it.
    try:
        var budget = Budget(UInt64.MAX)
        return Bool(state[].engine.w[].view().lookup_bytes(name.as_bytes(), budget))
    except e:
        raise _kernel_error("reading the session's names: ", e)


def _is_param(state: ArcPointer[_DagState], tvar: UInt32) raises LibError -> Bool:
    # Whether a type variable is a proof's type parameter, by its internal name.
    var pool: UInt32
    try:
        pool = UInt32(state[].engine.w[].view().node_payload(NodeId(tvar)))
    except e:
        raise _kernel_error("reading a type variable: ", e)
    var name: String
    try:
        name = _pool_string(state[].engine.w[].view(), PoolId(pool))
    except e:
        raise _kernel_error("reading a type variable: ", e)
    return name.startswith(_PARAM_PREFIX)


def _sort_text(state: ArcPointer[_DagState], tvar: UInt32) raises LibError -> String:
    # A type parameter's sort as the header display shows it: `{c₁, c₂}`, its classes as the engine normalized
    # them (the minimal ones, in the sort's order), or empty for the empty sort. One unit per class.
    var decls = List[UInt32]()
    try:
        var view = state[].engine.w[].view()
        var kids = List[NodeId]()
        view.children(NodeId(tvar), kids)
        for k in kids:
            var d = view.head(view.node(k).head).decl
            if d != NONE:
                decls.append(d)
    except e:
        raise _kernel_error("reading a sort: ", e)
    var names = List[String]()
    for d in decls:
        try:
            names.append(_decl_name(state[].engine.w[].view(), d))
        except e:
            raise _kernel_error("reading a sort: ", e)
    if len(names) == 0:
        return String()
    var text = String("{")
    for i in range(len(names)):
        state[].fmt_charge(UInt64(names[i].byte_length()) + 2)
        if i:
            text += ", "
        text += names[i]
    text += "}"
    return text^


def _type_text(state: ArcPointer[_DagState], node: UInt32) raises LibError -> String:
    # A type node as authored (a type variable by its name; a proof's type parameter by its header's).
    return format_type(state[], _type_row(state, node)._row)
