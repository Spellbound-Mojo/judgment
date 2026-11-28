"""Replay a verified session theorem in another session over a common immutable prefix."""
from .errors import _is_limit
from std.collections import Array, Dict

from termbank import Budget
from termbank.dag import (
    ContextRow, CtxId, DECL_AXIOM, DECL_PROVEN, DagView, DeclId, DeclRow, LocalId, NodeId, ProofId, TABLES,
    T_CONTEXT, T_DECL, T_LOCAL, T_NODE, T_PROOF, TheoryId,
)
from termbank.dag import (
    RULE_AXIOM, RULE_CONVERT, RULE_DEFINE_CONST, RULE_DEFINE_CONST_LIST, RULE_DEFINE_INSTANCE, RULE_EQ_MP,
    RULE_EQ_SUBST, RULE_EQ_TRANS, RULE_FORALL_ELIM, RULE_IMP_ELIM, RULE_ND_LIFT, RULE_SUBST, RULE_TRANS,
    RULE_TRANSPORT, RULE_USE,
)

from ._dag_conv_elim import ConversionEliminator
from ._dag_derived import step_part
from ._dag_equalities import (
    Equality, abstract_equality, apply_equalities, read_equality, reflexivity, substitute, symmetric, transitive,
)
from .ws_session import Session
from ._dag_transport import replace_definitions
from ._dag_traversal import DagEqualityWalker, dag_walk_equalities
from ._dag_interpret_port import shared_base, transport_fix
from ._dag_views import K_TVAR, K_TYPE_CONSTRUCTOR, LOCAL_FLAG, TermView, _child_term, _child_type, view_at
from .errors import LibError, LibErrorKind, _charge
from ._ws_snapshots import Snapshot
from ._ws_state import _OP_EQ, _OP_IMP, _begin, _rollback, _failed
from ._ws_rows import TypeExpr, _same, _settle
from ._ws_terms import _build_expr
from ._ws_replay import (
    _author_statement_row, _canonical_node, _connective, _entry_frame, _ReplayRule, _read_rule, _recorded_proof,
    _apply_proven, _key_form,
)
from ._ws_details import _base_context_at, _context_signature, _theory_signature
from ._ws_handles import Expr, Fact, Frame, Step, _FRAME_BASE, _finish, dag_lambda
from .ws_session import Session


trait ReplaySyntax:
    """The interpretation's translation of checked syntax operands, prior to target proof construction."""

    def term(mut self, source: Session, target: Session, expr: Expr, mut work: Budget) raises LibError -> Expr:
        """Translate a closed source term into the target session.

        Args:
            source: Source session.
            target: Target session.
            expr: Source expression.
            work: Shared work allowance.

        Returns:
            Translated target expression.

        Raises:
            LibError: On untranslatable term or exhaustion.
        """
        ...

    def scoped_term(mut self, source: Session, target: Session, source_frame: Frame, target_frame: Frame,
                    expr: Expr, locals: List[Tuple[Expr, Expr]], mut work: Budget) raises LibError -> Expr:
        """Translate a scoped source term into the target session.

        Args:
            source: Source session.
            target: Target session.
            source_frame: Source frame.
            target_frame: Target frame.
            expr: Source expression.
            locals: Local variable pairs.
            work: Shared work allowance.

        Returns:
            Translated target expression.

        Raises:
            LibError: On untranslatable term or exhaustion.
        """
        ...

    def conversion(self, source: UInt32) -> Optional[UInt32]:
        """Look up the target conversion declaration for a source conversion declaration.

        Args:
            source: Source declaration id.

        Returns:
            Mapped target declaration id, or None.
        """
        ...

    def type_(mut self, source: Session, target: Session, t: TypeExpr, mut work: Budget) raises LibError -> TypeExpr:
        """Translate a source type into the target session.

        Args:
            source: Source session.
            target: Target session.
            t: Source type expression.
            work: Shared work allowance.

        Returns:
            Translated target type expression.

        Raises:
            LibError: On untranslatable type or exhaustion.
        """
        ...


def _source_type(source: Session, view: DagView, node: UInt32) raises LibError -> TypeExpr:
    ref st = source._state[]
    try:
        return TypeExpr(source._state, st.epoch, _child_type(st, view, node))
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading a source type: ", e))


def theorem_statement(source: Session, theorem: Fact, mut work: Budget) raises LibError -> Expr:
    """Read the stored closed statement of `theorem` including its authored type-variable names.

    Args:
        source: Owning session.
        theorem: Proven theorem fact.
        work: Work allowance.

    Returns:
        Closed theorem statement expression.

    Raises:
        LibError: `SHAPE` if not a proven theorem, or exhaustion.
    """
    _same(source._state, theorem._state)
    var id = DeclId(theorem.declaration())
    _charge(work, 2)
    ref st = source._state[]
    var view = st.ws[][].verified_view()
    var kind: UInt8
    var proposition: UInt32 = 0
    var decl_parent: TheoryId
    try:
        var drow = view.decl(id)
        kind = drow.kind
        decl_parent = drow.parent
        if kind == DECL_PROVEN:
            proposition = view.decl_operand(id, 1)
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading the source declaration: ", e))
    if kind != DECL_PROVEN:
        raise LibError(LibErrorKind.SHAPE, "the source fact has no recorded derivation")
    try:
        var sig = _theory_signature(st, decl_parent)
        var row = _child_term(st, view, proposition, work, sig)
        return Expr(source._state, st.epoch, row)
    except e:
        raise _failed(st, e, String("reading the source theorem's statement: ", e))


def fact_statement_frame(source: Session, fact: Fact, mut work: Budget) raises LibError -> Tuple[Frame, Expr]:
    """Read `fact`'s closed statement together with a root frame at its declaration's canonical signature.

    Args:
        source: Owning session.
        fact: Fact of `source` (proven theorem, axiom, or definition equation).
        work: Work allowance.

    Returns:
        Root frame at `fact`'s declaration theory and its closed statement expression.

    Raises:
        LibError: On foreign/stale handle, unreadable declaration, or exhaustion.
    """
    _same(source._state, fact._state)
    var id = DeclId(fact.declaration())
    _charge(work, 2)
    ref st = source._state[]
    var kind: UInt8
    var decl_parent: TheoryId
    var proposition: UInt32 = 0
    try:
        var view = st.ws[][].verified_view()
        var drow = view.decl(id)
        kind = drow.kind
        decl_parent = drow.parent
        if kind == DECL_PROVEN or kind == DECL_AXIOM:
            proposition = view.decl_operand(id, 1)
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading the source declaration: ", e))
    if kind != DECL_PROVEN and kind != DECL_AXIOM:
        proposition = source.cite(fact).statement().node()
    try:
        var sig = _theory_signature(st, decl_parent)
        var ctx = _base_context_at(st, decl_parent.index)
        var view = st.ws[][].verified_view()
        var row = _child_term(st, view, proposition, work, sig)
        var frame = Frame(source._state, st.epoch, ctx, _FRAME_BASE, -1, False, False)
        return (frame, Expr(source._state, st.epoch, row))
    except e:
        raise _failed(st, e, String("reading the source fact's statement: ", e))


struct _ReplayFrames(Movable):
    var frames: Dict[UInt32, Frame]
    var source_frames: Dict[UInt32, Frame]
    var locals: Dict[UInt32, Expr]
    var shared_contexts: UInt32

    def __init__(out self, source_base: Frame, base: Frame, shared_contexts: UInt32):
        self.frames = {UInt32(0): base}
        self.source_frames = {UInt32(0): source_base}
        self.locals = {}
        self.shared_contexts = shared_contexts

    def term[M: _ReplaySyntax](self, source: Session, target: Session, view: DagView, context: UInt32, node: UInt32,
                               mut syntax: M, mut work: Budget) raises LibError -> Expr:
        ref st = source._state[]
        var open: Bool
        try:
            open = view.node_flags(NodeId(node)) & LOCAL_FLAG != 0
        except e:
            raise LibError(LibErrorKind.KERNEL, String("reading a source term: ", e))
        var author: Int
        try:
            var sig = _context_signature(st, context)
            author = _child_term(st, view, node, work, sig)
        except e:
            raise _failed(st, e, String("reading a source term: ", e))
        var expr = Expr(source._state, st.epoch, author)
        if not open and context == 0:
            return syntax.term(Session(_state=source._state.copy()),
                               Session(_state=target._state.copy()), expr, work)
        var pairs = List[Tuple[Expr, Expr]]()
        if open:
            var cursor = context
            while cursor != 0:
                _charge(work)
                var row: ContextRow
                try:
                    row = view.context(CtxId(cursor))
                except e:
                    raise LibError(LibErrorKind.KERNEL, String("reading the local correspondence: ", e))
                if row.entry_kind == 1:
                    var original = self.source_frames.get(cursor).value()
                    pairs.append((Expr(source._state, original._generation, original._row), self.locals.get(row.entry).value()))
                cursor = row.parent.index
        return syntax.scoped_term(Session(_state=source._state.copy()),
                                  Session(_state=target._state.copy()),
                                  self.source_frames.get(context).value(), self.frames.get(context).value(),
                                  expr, pairs, work)

    @staticmethod
    def _existing_entry(target: Session, id: UInt32, row: ContextRow, parent: Frame) raises LibError -> Frame:
        # Read the actual source frame, or the same immutable frame in the target's shared prefix.
        ref st = target._state[]
        var node = row.entry
        try:
            if row.entry_kind == 1:
                _begin(st)
                node = UInt32(st.engine.variable_term(UInt64(row.entry), st.work))
                _settle(st)
            var sig = _context_signature(st, id)
            var caller = Budget(UInt64.MAX)
            var author = _child_term(st, st.ws[][].verified_view(), node, caller, sig)
            return Frame(target._state, st.epoch, id, Int(row.entry_kind), author, True, parent._local)
        except e:
            raise _failed(st, e, String("reading the lexical entry: ", e))

    def ensure[M: _ReplaySyntax](mut self, source: Session, target: Session, view: DagView, context: UInt32,
                                 mut syntax: M, mut work: Budget) raises LibError:
        # Rebuild the verified entry chain in parent order. Empty theory rebases carry no lexical entry.
        var path = List[Tuple[UInt32, ContextRow]]()
        var cursor = context
        while cursor not in self.frames:
            _charge(work)
            try:
                var row = view.context(CtxId(cursor))
                path.append((cursor, row))
                cursor = row.parent.index
            except e:
                raise LibError(LibErrorKind.KERNEL, String("reading a source frame: ", e))
        var parent = self.frames.get(cursor).value()
        var original = self.source_frames.get(cursor).value()
        while len(path):
            var entry = path.pop()
            var row = entry[1]
            if row.entry_kind != 0:
                original = Self._existing_entry(source, entry[0], row, original)
            else:
                original = Frame(source._state, source._state[].epoch, entry[0], _FRAME_BASE, -1, False, original._local)
            if entry[0] < self.shared_contexts and row.entry_kind != 0:
                parent = Self._existing_entry(target, entry[0], row, parent)
            elif row.entry_kind == 1:
                var kind: UInt32
                try:
                    kind = view.local(LocalId(row.entry)).type.index
                except e:
                    raise LibError(LibErrorKind.KERNEL, String("reading a fixed local's type: ", e))
                var translated = syntax.type_(Session(_state=source._state.copy()),
                                              Session(_state=target._state.copy()),
                                              _source_type(source, view, kind), work)
                var fixed = transport_fix(target, parent, translated, work)
                parent = fixed[0]
            elif row.entry_kind == 2:
                var prop = self.term(source, target, view, row.parent.index, row.entry, syntax, work)
                parent = target.assume(parent, prop)
            if row.entry_kind == 1:
                self.locals[row.entry] = Expr(target._state, parent._generation, parent._row)
            self.source_frames[entry[0]] = original
            self.frames[entry[0]] = parent


def _key_form_in(target: Session, premise: UInt32, frame: UInt32, mut work: Budget) raises LibError -> UInt32:
    # A replayed theorem derivation, in the target, made to conclude the theorem's statement K(s) (`_key_form`): its
    # canonical closure is read on the target's own rows, never through the source's engine, and the search is
    # charged to the replay's allowance; running out of it is LIMIT.
    ref st = target._state[]
    try:
        return _key_form(st, premise, frame, work)
    except e:
        if _is_limit(e):
            raise LibError(LibErrorKind.LIMIT, String("the canonical closure of a replayed theorem: ", e))
        raise _failed(st, e, String("the canonical closure of a replayed theorem: ", e))


def _expand_theorem(view: DagView, mut row: _ReplayRule, mut work: Budget) raises LibError -> Bool:
    # A Proven citation outside the base is justified by its recorded derivation. Recheck the conversion to the
    # translated declaration's statement since the stored derivation can be a sequent with an implicit closure. The
    # statement is K of the derivation's sequent (Theorem Q-3b), so the replay puts the replayed derivation in K's form
    # (`_key_form_in`) before the conversion. Returns whether the row was expanded.
    _charge(work)
    try:
        var d = DeclId(row.values[0])
        var decl = view.decl(d)
        if decl.kind != DECL_PROVEN or row.values[1] != 0:
            return False
        var proof = _recorded_proof(view, d)
        var claim = view.proof_conclusion_of(ProofId(row.source)).index
        row = _ReplayRule(row.source, row.context, RULE_CONVERT, [proof, claim, 0], [T_PROOF, T_NODE, -1])
        return True
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading the derivation cited at proof row ", row.source, ": ", e))


def _unfold_images(target: Session, frame: Frame, var term: Expr, equations: List[Tuple[Expr, Fact]],
                   mut work: Budget) raises LibError -> Equality:
    # A replacement visits the original occurrences. A later definition's body can introduce an earlier one.
    var result = replace_definitions(target, frame, term, equations, work)
    for _ in range(1, len(equations)):
        if result.right.node() == term.node():
            break
        term = result.right
        result = transitive(target, result, replace_definitions(target, frame, term, equations, work))
    return result


def _lift_to_step(target: Session, frame: Frame, proof_id: UInt32) raises LibError -> Step:
    ref st = target._state[]
    try:
        var lift = st.engine.nd_row(RULE_ND_LIFT, [UInt64(proof_id)], st.work, at=frame._context)
        _settle(st)
        var view = st.ws[][].verified_view()
        var claim = view.proof(ProofId(lift))
        var concl = claim.conclusion
        var op = _connective(st, view.node_head(concl).index)
        var row: Int
        if op == _OP_EQ or op == _OP_IMP:
            var kids = List[NodeId]()
            view.children(concl, kids)
            if op == _OP_EQ and len(kids) == 3:
                var l = _child_term(st, view, kids[1].index)
                var r = _child_term(st, view, kids[2].index)
                row = _build_expr(st, _OP_EQ, l, [r], String("="), -1, claim.signature.index)
            elif op == _OP_IMP and len(kids) == 2:
                var l = _child_term(st, view, kids[0].index)
                var r = _child_term(st, view, kids[1].index)
                row = _build_expr(st, _OP_IMP, l, [r], String("→"), -1, claim.signature.index)
            else:
                row = _child_term(st, view, concl.index)
        else:
            row = _child_term(st, view, concl.index)
        var hyps = List[Int]()
        for i in range(view.hset_count(claim.hyps)):
            hyps.append(_child_term(st, view, view.hset_item(claim.hyps, i).index))
        return _finish(target._state, lift, row, hyps^, _entry_frame(view, claim.context.index) != 0)
    except e:
        raise _failed(st, e, String("reading a target proof step: ", e))


struct _SharedUnfolding(DagEqualityWalker):
    var declarations: List[UInt64]

    def __init__(out self, var declarations: List[UInt64]):
        self.declarations = declarations^

    def enter(mut self, d: Session, frame: Frame, term: Expr, mut budget: Budget) raises LibError -> Optional[Equality]:
        var inspected = view_at(d, frame, term, budget)
        if inspected.kind() != TermView.CONSTANT:
            return None
        for declaration in self.declarations:
            _charge(budget)
            if declaration == UInt64(inspected._constant_id()):
                return read_equality(d.definition_equation(term))
        return reflexivity(d, frame, term)

    def application(mut self, d: Session, frame: Frame, original: Expr, function: Equality,
                    arguments: List[Equality], mut budget: Budget) raises LibError -> Equality:
        return apply_equalities(d, frame, function, arguments, budget)

    def abstraction(mut self, d: Session, frame: Frame, inner: Frame, body: Equality,
                    mut budget: Budget) raises LibError -> Equality:
        return abstract_equality(d, inner, body)


def _unfold_shared(target: Session, frame: Frame, var term: Expr, declarations: List[UInt64],
                   mut work: Budget) raises LibError -> Equality:
    # Checked definitions refer only to earlier declarations: at most |U| memoized DAG walks expand a chain
    # of selected definitions. Each walk and each declaration comparison charges the caller's budget (G2).
    var policy = _SharedUnfolding(declarations.copy())
    var result = reflexivity(target, frame, term)
    for _ in range(len(declarations)):
        result = transitive(target, result, dag_walk_equalities(target, frame, term, policy, work))
        if result.right.node() == term.node():
            break
        term = result.right
    return result


def _eliminate_convert(target: Session, frame: Frame, step: Step, expected: Expr, shared: List[UInt64],
                       mut eliminator: ConversionEliminator, mut work: Budget) raises LibError -> Step:
    # Preserve the source conversion's explicit delta set when ACU/literal elimination is also needed.
    # Expand both sides by checked equations, normalize, then restore the requested proposition.
    if not len(shared):
        return eliminator.convert_step(target, frame, step, expected, work)
    var before = _unfold_shared(target, frame, step.statement(), shared, work)
    var after = _unfold_shared(target, frame, expected, shared, work)
    var fix = transport_fix(target, frame, target.prop_type(), work)
    var identity = dag_lambda(fix[1], fix[1])
    var expanded = substitute(target, identity, before, step)
    expanded = eliminator.convert_step(target, frame, expanded, after.right, work)
    return substitute(target, identity, symmetric(target, after), expanded)


def _align_proof(target: Session, frame: Frame, proof_id: UInt32, expected: Expr,
                 mut eliminator: ConversionEliminator, mut work: Budget,
                 shared: List[UInt64] = List[UInt64]()) raises LibError -> UInt32:
    ref st = target._state[]
    var cur_concl: UInt32
    var exp_node: UInt32
    try:
        cur_concl = st.engine.w[].view().proof_conclusion_of(ProofId(proof_id)).index
    except e:
        raise _failed(st, e, String("reading target proof conclusion: ", e))
    try:
        exp_node = _canonical_node(st, expected._row)
    except e:
        raise _failed(st, e, String("reading target expected conclusion: ", e))
    if cur_concl == exp_node:
        return proof_id
    var step = _lift_to_step(target, frame, proof_id)
    var aligned = _eliminate_convert(target, frame, step, expected, shared, eliminator, work)
    _begin(st)
    return aligned.proof()


def _replay_unfold(target: Session, frame: Frame, premise: UInt32, goal: UInt32,
                   equations: List[Tuple[Expr, Fact]], shared: List[UInt64],
                   mut eliminator: ConversionEliminator, mut work: Budget) raises LibError -> UInt32:
    # Lifting gives the ND claim, including the implicit closure of a sequent premise (LC-21). Discharge each
    # nonbase unfolding by its checked image equation on both sides. The ordinary convert checks the middle
    # propositions with only the original, immutable base definitions available for delta reduction.
    ref st = target._state[]
    var step: Step
    var statement: Expr
    try:
        var lift = st.engine.nd_row(RULE_ND_LIFT, [UInt64(premise)], st.work)
        _settle(st)
        var view = st.ws[][].verified_view()
        var claim = view.proof(ProofId(lift))
        var row = _child_term(st, view, claim.conclusion.index)
        statement = Expr(target._state, st.epoch, _child_term(st, view, goal))
        step = _finish(target._state, lift, row, [], _entry_frame(view, claim.context.index) != 0)
    except e:
        raise _failed(st, e, String("reading the target conversion premise: ", e))
    var before = _unfold_images(target, frame, step.statement(), equations, work)
    var after = _unfold_images(target, frame, statement, equations, work)
    var fix = transport_fix(target, frame, target.prop_type(), work)
    var identity = dag_lambda(fix[1], fix[1])
    var expanded = substitute(target, identity, before, step)
    var proved = expanded.proof()
    _begin(st)
    var conv_marks = target._marks()
    var converted = False
    try:
        var ops: List[UInt64] = [UInt64(proved), UInt64(_canonical_node(st, after.right._row)), UInt64(len(shared))]
        ops.extend(shared.copy())
        var p = st.engine.nd_row(RULE_CONVERT, ops, st.work, at=frame._context)
        expanded = _finish(target._state, p, after.right._row, [], expanded._local)
        converted = True
    except e:
        _rollback(st, conv_marks)
        if eliminator.is_empty():
            raise _failed(st, e, String("checking the expanded target conversion: ", e))
    if not converted:
        expanded = _eliminate_convert(target, frame, expanded, after.right, shared, eliminator, work)
    return substitute(target, identity, symmetric(target, after), expanded).proof()


def _replay_rows[M: _ReplaySyntax](source: Session, target: Session, prefix: Array[UInt32, TABLES],
                                   theorem: Fact, evidence: Dict[Tuple[UInt32, UInt32], UInt32], uses: Dict[UInt32, UInt32],
                                   definitions: Dict[UInt32, Tuple[Expr, Fact]], mut syntax: M,
                                   mut eliminator: ConversionEliminator, mut work: Budget) raises LibError -> UInt32:
    # The graph is read only through a verified view. The postorder keeps a shared premise once, including when
    # two parents reach it at different depths. Every new row is reconstructed by the target kernel.
    var view = source._state[].ws[][].verified_view()
    var root: UInt32
    var d = DeclId(theorem.declaration())
    var decl: DeclRow
    try:
        decl = view.decl(d)
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading the source theorem: ", e))
    if decl.kind != DECL_PROVEN:
        raise LibError(LibErrorKind.SHAPE, "the source fact has no recorded derivation")
    try:
        root = view.decl_operand(d, Int(decl.ops_count) - 1)
    except e:
        raise LibError(LibErrorKind.SHAPE, String("reading the source theorem: ", e))
    ref st = target._state[]
    var ready = Dict[UInt32, UInt32]()
    var reading = Dict[UInt32, _ReplayRule]()
    var applications = Dict[UInt32, UInt32]()
    var expanded = Dict[UInt32, Bool]()
    var done = Dict[UInt32, Bool]()
    var order = List[_ReplayRule]()
    var pending: List[UInt32] = [root]
    while len(pending):
        var p = pending[len(pending) - 1]
        if p in ready or p in done:
            _ = pending.pop()
            continue
        if p not in reading:
            var r = _read_rule(view, p, work)
            if r.rule == RULE_AXIOM or r.rule == RULE_DEFINE_CONST or r.rule == RULE_DEFINE_CONST_LIST or (
                r.rule == RULE_DEFINE_INSTANCE
            ):
                var image = evidence.get((r.values[0], r.values[1]))
                if image and r.values[0] >= prefix[T_DECL]:
                    ready[p] = image.value()
                    continue
                if r.rule == RULE_AXIOM and r.values[0] >= prefix[T_DECL]:
                    if _expand_theorem(view, r, work):
                        expanded[p] = True
            if r.rule == RULE_USE and r.values[1] >= prefix[T_DECL] and r.values[1] not in uses:
                # Without an explicit image, use the source theorem's own checked derivation. Make the closed
                # claim a prerequisite of this application and translate its expected result with the other syntax.
                var id = DeclId(r.values[1])
                _charge(work, UInt64(r.values[2]) + 2)
                try:
                    var cited = view.decl(id)
                    if cited.kind == DECL_PROVEN:
                        var premise = _recorded_proof(view, id)
                        applications[p] = premise
                        pending.append(premise)
                        # Use takes its arguments in the parameter order of the verified declaration's key.
                        # Its recorded derivation already proves that key, including its type renaming.
                        for i in range(Int(cited.params)):
                            r.values.append(view.decl_param(id, i).index)
                            r.tables.append(T_NODE)
                        r.values.append(view.proof_conclusion_of(ProofId(p)).index)
                        r.tables.append(T_NODE)
                except e:
                    raise LibError(LibErrorKind.KERNEL, String("reading a used theorem's derivation: ", e))
            for i in range(len(r.values)):
                if r.tables[i] == T_PROOF:
                    if r.values[i] >= p:
                        raise LibError(LibErrorKind.KERNEL, "a verified premise is not earlier than its user")
                    pending.append(r.values[i])
            reading[p] = r^
            continue
        var r: _ReplayRule
        try:
            r = reading.pop(p)
        except e:
            raise LibError(LibErrorKind.KERNEL, String("reading a pending replay rule: ", e))
        order.append(r^)
        done[p] = True
        _ = pending.pop()

    # Complete all syntax transport before the first raw proof row. A translator may open and commit a session
    # transaction, so it must never interleave with a partially constructed and still unverified target row.
    var nodes = Dict[UInt32, UInt32]()
    var conclusions = Dict[UInt32, Expr]()
    var scopes = _ReplayFrames(source.root(), target.root(), prefix[T_CONTEXT])
    var has_elim = not eliminator.is_empty()
    for j in range(len(order)):
        ref r = order[j]
        scopes.ensure(source, target, view, r.context, syntax, work)
        for i in range(len(r.values)):
            if r.tables[i] == T_CONTEXT:
                scopes.ensure(source, target, view, r.values[i], syntax, work)
        for i in range(len(r.values)):
            var n = r.values[i]
            if r.tables[i] != T_NODE or n < prefix[T_NODE] or n in nodes:
                continue
            var is_type: Bool
            try:
                var kind = view.head_class(view.node(NodeId(n)).head)
                is_type = kind == K_TVAR or kind == K_TYPE_CONSTRUCTOR
            except e:
                raise LibError(LibErrorKind.KERNEL, String("reading proof syntax: ", e))
            if is_type:
                var t = syntax.type_(Session(_state=source._state.copy()),
                                     Session(_state=target._state.copy()),
                                     _source_type(source, view, n), work)
                _same(target._state, t._state)
                nodes[n] = t.node()
            else:
                var t = scopes.term(source, target, view, r.context, n, syntax, work)
                target._operand(t)
                nodes[n] = t.node()
        if has_elim:
            var c_node: UInt32
            try:
                c_node = view.proof_conclusion_of(ProofId(r.source)).index
            except e:
                raise LibError(LibErrorKind.KERNEL, String("reading source proof conclusion: ", e))
            var c_expr = scopes.term(source, target, view, r.context, c_node, syntax, work)
            target._operand(c_expr)
            conclusions[r.source] = c_expr

    _begin(st)
    for j in range(len(order)):
        ref r = order[j]
        var p = r.source
        var row_frame = scopes.frames.get(r.context).value()
        var applied = applications.get(p)
        if applied:
            var frame = scopes.frames.get(r.values[0]).value()
            var premise = ready.get(applied.value()).value()
            var nt = Int(r.values[2])
            var terms = 4 + nt
            var nm = Int(r.values[terms - 1])
            # The derivation in the form of the used theorem's statement, K of its sequent.
            premise = _key_form_in(target, premise, frame._context, work)
            var types = List[UInt64]()
            for i in range(nt):
                var alpha = r.values[terms + nm + i]
                var tau = r.values[3 + i]
                types.append(UInt64(nodes.get(alpha, alpha)))
                types.append(UInt64(nodes.get(tau, tau)))
            var args = List[UInt64]()
            for i in range(nm):
                var term = r.values[terms + i]
                args.append(UInt64(nodes.get(term, term)))
            var goal = r.values[len(r.values) - 1]
            if not has_elim:
                try:
                    ready[p] = _apply_proven(st, premise, frame._context, types, args, nodes.get(goal, goal))
                except e:
                    raise _failed(st, e, String("checking the application of a translated theorem: ", e))
            else:
                var raw_id: UInt32
                try:
                    if len(types):
                        var closed = st.engine.nd_row(RULE_ND_LIFT, [UInt64(premise)], st.work, at=frame._context)
                        var inst: List[UInt64] = [UInt64(closed), UInt64(len(types) // 2)]
                        inst.extend(types.copy())
                        inst.append(0)
                        var site = st.engine.w[].view().proof_context(ProofId(closed)).index
                        premise = st.engine.nd_row(RULE_SUBST, inst, st.work, at=site)
                    raw_id = st.engine.nd_row(RULE_TRANSPORT, [UInt64(premise), UInt64(frame._context), 0, 0], st.work, at=frame._context)
                    for arg in args:
                        raw_id = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(raw_id), arg], st.work, at=frame._context)
                except e:
                    raise _failed(st, e, String("checking the application of a translated theorem: ", e))
                ready[p] = _align_proof(target, frame, raw_id, conclusions.get(p).value(), eliminator, work)
            continue
        if r.rule == RULE_CONVERT and r.values[2] != 0:
            var equations = List[Tuple[Expr, Fact]]()
            var shared = List[UInt64]()
            for i in range(3, len(r.values)):
                _charge(work)
                var decl = r.values[i]
                if decl < prefix[T_DECL]:
                    shared.append(UInt64(decl))
                else:
                    var image = definitions.get(decl)
                    if not image:
                        raise LibError(LibErrorKind.NO_MATCH, "a conversion has no checked definition equation")
                    equations.append(image.value())
            if len(equations):
                var goal = nodes.get(r.values[1], r.values[1])
                var res_id = _replay_unfold(target, row_frame, ready.get(r.values[0]).value(),
                                            goal, equations, shared, eliminator, work)
                _begin(st)
                if has_elim:
                    res_id = _align_proof(target, row_frame, res_id, conclusions.get(p).value(), eliminator, work)
                ready[p] = res_id
                continue
        var ops = List[UInt64](capacity=len(r.values))
        for i in range(len(r.values)):
            var table = r.tables[i]
            var n = r.values[i]
            if table == T_PROOF:
                n = ready.get(n).value()
            elif table == T_NODE and n in nodes and n >= prefix[T_NODE]:
                n = nodes.get(n).value()
            elif table == T_DECL and r.rule == RULE_USE and n in uses:
                n = uses.get(n).value()
            elif table == T_CONTEXT:
                n = scopes.frames.get(n).value().context()
            elif table == T_LOCAL and n in scopes.locals:
                n = st.syntax[scopes.locals.get(n).value()._row].local
            elif table >= 0 and n >= prefix[table]:
                if table == T_DECL:
                    var translated = syntax.conversion(n)
                    if translated:
                        ops.append(UInt64(translated.value()))
                        continue
                raise LibError(LibErrorKind.UNSUPPORTED, String("proof row ", p, ", rule ", r.rule,
                               ", operand ", i, " has no translation for table ", table, ", row ", n))
            ops.append(UInt64(n))
        # An expanded theorem citation's conversion: its premise in the form of the statement first (`_expand_theorem`).
        if p in expanded:
            ops[0] = UInt64(_key_form_in(target, UInt32(ops[0]), row_frame.context(), work))
        var site = Optional[UInt32](row_frame.context())
        if r.rule == RULE_SUBST:
            if r.values[2 + 2 * Int(r.values[1])] == 0:
                try:
                    site = st.engine.w[].view().proof_context(ProofId(UInt32(ops[0]))).index
                except e:
                    raise LibError(LibErrorKind.KERNEL, String("reading the substitution premise's site: ", e))
            else:
                site = row_frame.context()
        var done_row = False
        var out_id: UInt32 = 0
        try:
            out_id = st.engine.nd_row(r.rule, ops, st.work, at=site)
            done_row = True
        except e:
            if not has_elim:
                raise _failed(st, e, String("replaying source proof row ", p, ", rule ", r.rule, ": ", e))
        if not done_row:
            if r.rule == RULE_CONVERT:
                var shared = List[UInt64]()
                for i in range(3, len(ops)):
                    shared.append(ops[i])
                out_id = _align_proof(target, row_frame, UInt32(ops[0]), conclusions.get(p).value(), eliminator, work, shared)
            elif r.rule == RULE_EQ_SUBST:
                var pred_expr: Expr
                try:
                    _settle(st)
                    pred_expr = Expr(target._state, st.epoch, _child_term(st, st.ws[][].verified_view(), UInt32(ops[0])))
                except e:
                    raise _failed(st, e, String("reading eq_subst predicate: ", e))
                var eq_step = _lift_to_step(target, row_frame, UInt32(ops[1]))
                var prem_step = _lift_to_step(target, row_frame, UInt32(ops[2]))
                var wanted_prem = target.apply_at(row_frame, pred_expr, [step_part(eq_step, 0)])
                prem_step = eliminator.convert_step(target, row_frame, prem_step, wanted_prem, work)
                var sub_step = target.eq_subst(pred_expr, eq_step, prem_step)
                out_id = sub_step.proof()
                _begin(st)
            elif r.rule == RULE_EQ_MP:
                var eq_step = _lift_to_step(target, row_frame, UInt32(ops[0]))
                var prem_step = _lift_to_step(target, row_frame, UInt32(ops[1]))
                prem_step = eliminator.convert_step(target, row_frame, prem_step, step_part(eq_step, 0), work)
                var mp_step = target.eq_mp(eq_step, prem_step)
                out_id = mp_step.proof()
                _begin(st)
            elif r.rule == RULE_IMP_ELIM:
                var imp_step = _lift_to_step(target, row_frame, UInt32(ops[0]))
                var ant_step = _lift_to_step(target, row_frame, UInt32(ops[1]))
                ant_step = eliminator.convert_step(target, row_frame, ant_step, step_part(imp_step, 0), work)
                var ie_step = target.imp_elim(imp_step, ant_step)
                out_id = ie_step.proof()
                _begin(st)
            elif r.rule == RULE_EQ_TRANS or r.rule == RULE_TRANS:
                var eq1 = _lift_to_step(target, row_frame, UInt32(ops[0]))
                var eq2 = _lift_to_step(target, row_frame, UInt32(ops[1]))
                var bridge = eliminator.prove_equiv(target, row_frame, step_part(eq1, 1), step_part(eq2, 0), work)
                var tr_step = target.eq_trans(eq1, target.eq_trans(bridge, eq2))
                out_id = tr_step.proof()
                _begin(st)
            else:
                raise LibError(LibErrorKind.KERNEL, String("conversion elimination cannot repair source proof row ", p, ", rule ", r.rule))
        if has_elim:
            out_id = _align_proof(target, row_frame, out_id, conclusions.get(p).value(), eliminator, work)
        ready[p] = out_id
    try:
        _settle(st)
    except e:
        raise _failed(st, e, String("checking the translated proof rows: ", e))
    return ready.get(root).value()


def replay_closed[M: ReplaySyntax](
    source: Session, target: Session, base: Snapshot, theorem: Fact, expected: Expr, name: String,
    images: List[Tuple[Fact, Fact, Step]], definitions: Dict[UInt32, Tuple[Expr, Fact]],
    mut syntax: M, mut work: Budget,
) raises LibError -> Fact:
    """Replay a closed theorem's proof from `source` into `target` using `syntax`.

    Parameters:
        M: Translation provider implementing `ReplaySyntax`.

    Args:
        source: Source session.
        target: Target session (with an open transaction).
        base: Common immutable snapshot.
        theorem: Source theorem to replay.
        expected: Expected translated conclusion in `target`.
        name: Publication name in `target`.
        images: Checked proof images.
        definitions: Mapped definition equations.
        syntax: Term/type/conversion translator.
        work: Work allowance.

    Returns:
        Newly checked theorem `Fact` in `target`.

    Raises:
        LibError: On translation or proof rejection, or exhaustion.
    """
    var empty = ConversionEliminator()
    return _replay_closed_eliminated(source, target, base, theorem, expected, name, images, definitions, syntax, empty, work)


def _replay_closed_eliminated[M: _ReplaySyntax](source: Session, target: Session, base: Snapshot, theorem: Fact,
                      expected: Expr, name: String, images: List[Tuple[Fact, Fact, Step]],
                      definitions: Dict[UInt32, Tuple[Expr, Fact]],
                      mut syntax: M,
                      mut eliminator: ConversionEliminator,
                      mut work: Budget) raises LibError -> Fact:
    """Check a translated proof inside the Store operation's target transaction, eliminating ACU/literal conversions."""
    _ = shared_base(source, target, base, work)
    if not len(target._state[].scopes):
        raise LibError(LibErrorKind.SHAPE, "checked replay requires a target transaction")
    _same(source._state, theorem._state)
    _ = theorem.declaration()
    target._operand(expected)
    var prefix: Array[UInt32, TABLES]
    try:
        prefix = base._view.view.counts_at(base._view.view.watermark())
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading the shared prefix: ", e))
    _charge(work, UInt64(len(images)) + 1)
    var evidence = Dict[Tuple[UInt32, UInt32], UInt32]()
    var uses = Dict[UInt32, UInt32]()
    for pair in images:
        _same(source._state, pair[0]._state)
        _same(target._state, pair[1]._state)
        target._premise(pair[2])
        if pair[2]._local or len(pair[2]._hyps[]) > 0:
            raise LibError(LibErrorKind.SHAPE, "a declaration image must be closed")
        var key = (pair[0].declaration(), pair[0]._part)
        if key[0] < prefix[T_DECL]:
            raise LibError(LibErrorKind.SHAPE, "an interpretation changes a declaration of the shared base")
        if key in evidence:
            raise LibError(LibErrorKind.SHAPE, "duplicate source proof image")
        evidence[key] = pair[2].proof()
        if pair[0]._part == 0 and pair[1]._part == 0:
            uses[key[0]] = pair[1].declaration()
    var root = _replay_rows(source, target, prefix, theorem, evidence, uses, definitions, syntax, eliminator, work)
    # The replayed theorem is a `Proven` too: its statement is K of its derivation's sequent (Theorem Q-3b).
    root = _key_form_in(target, root, target.root().context(), work)
    ref st = target._state[]
    var authored_row = _author_statement_row(target._state, expected.node(), expected._row)
    var authored_expected = Expr(target._state, st.epoch, authored_row)
    _begin(st)
    var closed: Step
    if not eliminator.is_empty():
        var step = _lift_to_step(target, target.root(), root)
        closed = eliminator.convert_step(target, target.root(), step, authored_expected, work)
        if closed._row != authored_row:
            closed = target.convert(closed, authored_expected)
        if len(closed.hypotheses()) > 0 or closed._local:
            raise LibError(LibErrorKind.KERNEL, "the translated theorem depends on a local context")
    else:
        try:
            var goal = _canonical_node(st, authored_row)
            var p = st.engine.nd_row(RULE_CONVERT, [UInt64(root), UInt64(goal), 0], st.work)
            var view = st.engine.w[].view()
            var row = view.proof(ProofId(p))
            if view.hset_count(row.hyps) != 0 or _entry_frame(view, row.context.index) != 0:
                raise LibError(LibErrorKind.KERNEL, "the translated theorem depends on a local context")
            closed = _finish(target._state, p, authored_row, List[Int](), False)
        except e:
            raise _failed(st, e, String("checking the translated theorem's conclusion: ", e))
    return target.prove_step(name, closed)


comptime _ReplaySyntax = ReplaySyntax
