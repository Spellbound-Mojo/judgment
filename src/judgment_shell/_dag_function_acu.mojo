"""Moving a step across associative-commutative rearrangement at function types over the bank session (K2.9,
Definition Y-15).

At a function type a class-level ACU declaration does not apply: the kernel keeps `(f ⊕ g)(x)` curried and does not
sort `f ⊕ g`, as Isabelle does not. A theorem stated where the declaration does apply is stored in its normal form at
the type variable, so its instance at a function type can differ from the statement a client expects by the order and
nesting of the operator's operands. `function_acu_move` closes that gap by proof: it normalizes both statements
with the operator's laws at that type, under binders, inside curried applications, and through `let`s, which it
reduces, and moves the step by the equation it proves. Nothing here is trusted; every step is a session step the
checker verifies.

Candidate groups, syntax discovery, selected operators, shared binders, proof memos and normalization frames are
in-memory lists and maps, keyed by canonical node ids and frame rows for identity only. Binders are opened at internal
fix frames (`nd_fix`, as `_dag_matching` does): the engine's top stays and no name enters the session's namespace.
The final move substitutes through the identity predicate on an internal variable, instead of `_rewrite`'s motive,
which would name a session variable.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from termbank import Budget
from termbank.dag import CtxId, DECL_ACU_OPERATOR, DeclId, NONE, NodeId, T_DECL, TheoryId

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _DagState, _begin, _rollback, _start, _undone, _failed
from ._ws_rows import TypeExpr, _atom_row, _pool, _same, _settle
from ._ws_handles import Expr, Fact, Frame, Step, _FRAME_FIX, dag_lambda
from .ws_session import Session
from ._dag_views import TermView, K_CONSTANT, K_TVAR, _child_term, let_value, open_binder, dag_view
from ._dag_matching import _admissible, _row, _type_handle, _unit_at
from ._dag_derived import _frame_of, step_part
from ._dag_store import _own_types
from ._dag_acu_proofs import AcuLaws, acu_merge, acu_right


comptime _charge = _charge_work["function ACU work: ", True]


# ------------------------------------------------------------------ internal variables


def _internal_fix(d: Session, frame: Frame, name: String, local_name: String,
                  kind: TypeExpr) raises LibError -> Tuple[Frame, Expr]:
    # A variable fixed over the frame on a chain of fix frames (nd_fix): the engine's top stays and `name` is not
    # registered in the session's namespace; it only labels the local, whose own name is the reserved `local_name`
    # (D10). One binder per frame, type and name: two calls with them share the local. Atomic, as `fix` is.
    _same(d._state, frame._state)
    _same(d._state, kind._state)
    var context = frame.context()
    var type_node = kind.node()
    ref st = d._state[]
    var marks = _start(st)
    try:
        var fx = st.engine.nd_fix(context, _pool(st, local_name), UInt64(type_node), st.work)
        var node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
        _settle(st)
        var row = _atom_row(st, node, name.copy(), kind._row, fx[0])
        var g = st.epoch
        return (Frame(d._state, g, fx[1], _FRAME_FIX, row, True, frame._local), Expr(d._state, g, row))
    except e:
        raise _undone(st, marks, e, String("fixing an internal variable: ", e))


def _open_at(d: Session, lam: Expr, local: Expr) raises LibError -> Expr:
    # A λ's body opened at an existing local (the shared binder of its context and type), without capture.
    var lam_node = lam.node()
    var local_node = local.node()
    ref st = d._state[]
    var marks = _start(st)
    try:
        var body = UInt32(st.engine.open_body(UInt64(lam_node), UInt64(local_node), st.work))
        _settle(st)
        var row = _child_term(st, st.ws[][].view(), body)
        return Expr(d._state, st.epoch, row)
    except e:
        raise _undone(st, marks, e, String("opening the binder: ", e))


# ------------------------------------------------------------------ the operators at function types


@fieldwise_init
struct _ClassAcu(Copyable):
    # A class-level ACU declaration: its carrier variable `α^S` and that variable's sort atoms.
    var decl: UInt32
    var variable: UInt32
    var sort: List[UInt32]


def _scan_class_acu(d: Session, mut budget: Budget,
                    frame: Optional[Frame]) raises LibError -> Dict[UInt32, List[_ClassAcu]]:
    # Each constant's class-level ACU declarations (one type argument, a sorted type variable), in declaration order.
    var context = Optional[UInt32]()
    if frame:
        _same(d._state, frame.value()._state)
        context = frame.value().context()
    ref st = d._state[]
    var count: Int
    try:
        var view = st.ws[][].view()
        count = Int(view.counts_at(view.top())[T_DECL])
    except e:
        raise _kernel_error("reading the declarations: ", e)
    _charge(budget, UInt64(count) + 1)
    if context:
        # One captured-context read, then at most one visibility lookup per declaration. A theory vector has a
        # UInt32 entry count, so visible's binary search takes at most 32 comparisons, plus lookup setup. Precharge
        # that bound outside the bank-read catch to preserve LIMIT; the unscoped charge stays unchanged.
        _charge(budget, UInt64(count) * 33 + 1)
    var result = Dict[UInt32, List[_ClassAcu]]()
    try:
        _scan(st, count, result, context)
    except e:
        raise _kernel_error("reading the declarations: ", e)
    return result^


def _scan(st: _DagState, count: Int, mut result: Dict[UInt32, List[_ClassAcu]], context: Optional[UInt32]) raises LibError:
    var view = st.ws[][].view()
    var theory = Optional[TheoryId]()
    if context:
        theory = view.context(CtxId(context.value())).theory
    for i in range(count):
        var a = DeclId(UInt32(i))
        if view.decl_kind(a) != DECL_ACU_OPERATOR or view.decl_operand(a, 1) != 1:
            continue
        if theory:
            if not view.visible(theory.value(), a):
                continue
        var variable = view.decl_operand(a, 2)
        var row = view.node(NodeId(variable))
        if view.head_class(row.head) != K_TVAR or row.arity == 0:
            continue
        var sort = List[UInt32]()
        for k in range(Int(row.arity)):
            sort.append(view.child(NodeId(variable), k).index)
        var c = view.decl_operand(a, 0)
        if c not in result:
            result[c] = List[_ClassAcu]()
        result[c].append(_ClassAcu(UInt32(i), variable, sort^))


def _law_ids(d: Session, decl: UInt32) raises LibError -> Tuple[UInt32, UInt32, UInt32, UInt32]:
    # An ACU declaration's unit, associativity, commutativity and unit law (`D*T;?R;DD?D;`); NONE for an absent one.
    ref st = d._state[]
    var failed = False
    var cause = Optional[LibError]()
    var out = (NONE, NONE, NONE, NONE)
    try:
        var view = st.ws[][].view()
        var a = DeclId(decl)
        var at = 2 + Int(view.decl_operand(a, 1))
        var unit = NONE
        if view.decl_operand(a, at) != 0:
            unit = view.decl_operand(a, at + 1)
            at += 1
        at += 1
        var assoc = view.decl_operand(a, at)
        var comm = view.decl_operand(a, at + 1)
        var unit_law = NONE
        if view.decl_operand(a, at + 2) != 0:
            unit_law = view.decl_operand(a, at + 3)
        out = (unit, assoc, comm, unit_law)
    except e:
        failed = True
        cause = _kernel_error("", e)
    if failed:
        raise _kernel_error("reading the ACU declaration: ", cause.value())
    return out


def _fact(d: Session, decl: UInt32) raises LibError -> Fact:
    ref st = d._state[]
    var statement: UInt32
    try:
        statement = st.engine.provided_statement(decl, st.work).index
    except e:
        raise _kernel_error("reading a law: ", e)
    return Fact(d._state, st.epoch, decl, statement)


def _laws_at(d: Session, head: UInt32, tau: UInt32, acu: _ClassAcu,
             mut budget: Budget) raises LibError -> AcuLaws:
    # The operator `c[τ]` and its laws at τ: the declaration's type variable replaced by τ in the laws' type
    # arguments (the associativity law's own parameters, in `use`'s order) and in the unit.
    var ids = _law_ids(d, acu.decl)
    var assoc = _fact(d, ids[1])
    var comm = _fact(d, ids[2])
    var unit_law = Optional[Fact]()
    if ids[3] != NONE:
        unit_law = _fact(d, ids[3])
    var tau_type = _type_handle(d, tau)
    var types = _own_types(d, assoc, budget)
    _charge(budget, UInt64(len(types)))
    for i in range(len(types)):
        if types[i].node() == acu.variable:
            types[i] = tau_type
    ref st = d._state[]
    var marks = _start(st)
    var operator_row: Int
    var unit_row = -1
    try:
        var args: List[UInt64] = [UInt64(tau)]
        var operator = UInt32(st.engine.instance(UInt64(head), Span(args), st.work))
        var unit = NONE
        if ids[0] != NONE:
            var bindings = Dict[UInt32, UInt32]()
            bindings[acu.variable] = tau
            unit = _unit_at(st, ids[0], bindings)
        _settle(st)
        var view = st.ws[][].view()
        operator_row = _child_term(st, view, operator)
        if unit != NONE:
            unit_row = _child_term(st, view, unit)
    except e:
        raise _undone(st, marks, e, String("the operator at a function type: ", e))
    var unit = Optional[Expr]()
    if unit_row >= 0:
        unit = Expr(d._state, st.epoch, unit_row)
    return AcuLaws(Expr(d._state, st.epoch, operator_row), types^, unit, assoc, comm, unit_law)


def _instance_arity(d: Session, head: UInt32) raises LibError -> Int:
    ref st = d._state[]
    _begin(st)
    try:
        return st.engine.instance_arity(UInt64(head), st.work)
    except e:
        raise _failed(st, e, String("reading a constant's type arity: ", e))


def _law_in_scope(d: Session, frame: Frame, law: Fact,
                  types: List[TypeExpr]) raises LibError -> Bool:
    # Only a checked scope refusal skips a candidate. A malformed instance, stale handle, bank failure or
    # exhausted allowance retains its typed error. The checked use path instantiates function types before
    # rebuilding at the current ACU signature (K2.9). The caller discards the temporary probe rows.
    var step = d.use(frame, law, type_args=types)
    try:
        d._require_step_scope(step, frame)
    except e:
        if e.kind != LibErrorKind.SHAPE:
            raise e^
        return False
    return True


def _laws_in_scope(d: Session, frame: Frame, laws: AcuLaws) raises LibError -> Bool:
    var marks = d._marks()
    var visible: Bool
    try:
        visible = _law_in_scope(d, frame, laws.associativity, laws.types)
        if visible:
            visible = _law_in_scope(d, frame, laws.commutativity, laws.types)
        if visible and laws.unit_law:
            visible = _law_in_scope(d, frame, laws.unit_law.value(), laws.types)
    except e:
        _rollback(d._state[], marks)
        raise e^
    _rollback(d._state[], marks)
    return visible


def _function_operators(d: Session, terms: List[Expr], mut budget: Budget,
                        frame: Optional[Frame]) raises LibError -> Dict[UInt32, AcuLaws]:
    # Every instance c[τ] in the terms whose τ is a function type in the sort of a class-level ACU declaration of c,
    # keyed by the instance's node, with the laws at τ: the first eligible declaration in declaration order.
    var declarations = _scan_class_acu(d, budget, frame)
    var found = Dict[UInt32, AcuLaws]()
    if len(declarations) == 0:
        return found^
    var arrow = d._state[].ws[][].view().core().arrow
    var members = Dict[Int, Bool]()
    var seen = Dict[UInt32, Bool]()
    # One decision per instance (constant, τ): the first eligible declaration, or none.
    var decided = Dict[Tuple[UInt32, UInt32], Bool]()
    var walk = List[UInt32]()
    for t in terms:
        _charge(budget, 2)
        walk.append(t.node())
    while len(walk):
        _charge(budget)
        var n = walk.pop()
        _charge(budget, 2)
        if n in seen:
            continue
        seen[n] = True
        var r = _row(d, n)
        _charge(budget, UInt64(r.arity) * 2)
        for child in r.children:
            walk.append(child)
        if r.cls != K_CONSTANT or r.arity < 1 or r.decl == NONE:
            continue
        var candidates = declarations.get(r.decl)
        if not candidates:
            continue
        var tau = r.children[0]
        _charge(budget)
        if (r.head, tau) in decided:
            continue
        decided[(r.head, tau)] = True
        if _row(d, tau).head != arrow or _instance_arity(d, r.head) != 1:
            continue
        for candidate in candidates.value():
            _charge(budget)
            if not _admissible(d, candidate.variable, tau, candidate.sort, members, budget):
                continue
            var marks = d._marks()
            var laws = _laws_at(d, r.head, tau, candidate, budget)
            if frame:
                if not _laws_in_scope(d, frame.value(), laws):
                    _rollback(d._state[], marks)
                    continue
            found[laws.operator.node()] = laws^
            break
    return found^


# ------------------------------------------------------------------ normalization


@fieldwise_init
struct _Frame(Copyable):
    var frame: Frame
    var term: Expr
    var phase: Int
    var children: List[Expr]
    var inner: Optional[Frame]
    var reduced: Optional[Step]


def _frame(frame: Frame, term: Expr) -> _Frame:
    return _Frame(frame, term, 0, List[Expr](), None, None)


def _key(frame: Frame, term: Expr) raises LibError -> Tuple[UInt32, UInt32]:
    return (frame.context(), term.node())


def _done(memo: Dict[Tuple[UInt32, UInt32], Step], frame: Frame,
          term: Expr) raises LibError -> Step:
    var found = memo.get(_key(frame, term))
    if not found:
        raise LibError(LibErrorKind.KERNEL, "a normalized child is missing")
    return found.value()


def _normal(d: Session, frame: Frame, term: Expr, operators: Dict[UInt32, AcuLaws], mut budget: Budget,
            mut binders: Dict[Tuple[UInt32, UInt32], Tuple[Frame, Expr]]) raises LibError -> Step:
    # ⊢ term = N(term), where N sorts and right-nests every spine of the operators, bottom up, without recursion (G2).
    var stack: List[_Frame] = [_frame(frame, term)]
    var done = Dict[Tuple[UInt32, UInt32], Step]()
    var atoms = Dict[UInt32, Bool]()
    while len(stack):
        _charge(budget)
        _charge(budget, 8)
        var item = stack.pop()
        _charge(budget)
        if _key(item.frame, item.term) in done:
            continue
        if item.phase == 0:
            var inspected: TermView = dag_view(d, item.term, budget)
            if inspected.kind() == TermView.LAMBDA:
                # One binder per frame and type for both sides: the two sides' binders are then one local, so the
                # order puts their operands alike.
                var binder_type: TypeExpr = inspected.lambda_()[0]
                var bkey = (item.frame.context(), binder_type.node())
                _charge(budget)
                var stored = binders.get(bkey)
                if not stored:
                    _charge(budget, 3)
                    var created = _internal_fix(d, item.frame, "_acu·binder", "·acu·binder", binder_type)
                    binders[bkey] = created
                    stored = created
                var binding = stored.value()
                var body = _open_at(d, item.term, binding[1])
                item.phase = 2
                item.inner = binding[0]
                item.children = [body]
                _charge(budget, 9)
                stack.append(item.copy())
                stack.append(_frame(binding[0], body))
                continue
            if inspected.kind() == TermView.APPLY:
                ref applied = inspected.apply()
                _charge(budget, UInt64(len(applied[1]) + 1))
                item.children = [applied[0]]
                for child in applied[1]:
                    item.children.append(child)
                item.phase = 1
                _charge(budget, UInt64(len(item.children)) + 8)
                stack.append(item.copy())
                for child in item.children:
                    _charge(budget, 8)
                    stack.append(_frame(item.frame, child))
                continue
            if inspected.kind() == TermView.LET:
                # ζ: the let is its body at the bound value, which conversion always takes (C1.5); the operands of
                # its body are then normalized like any others.
                var value = let_value(d, item.term, budget)
                var opened = open_binder(d, item.frame, item.term, "_acu·let", budget, internal=True)
                var reduct = dag_lambda(opened[1], opened[2])(value)
                item.phase = 3
                item.reduced = d.convert(d.eq_refl(item.frame, item.term), item.term == reduct)
                item.children = [reduct]
                _charge(budget, 9)
                stack.append(item.copy())
                stack.append(_frame(item.frame, reduct))
                continue
            _charge(budget, 2)
            done[_key(item.frame, item.term)] = d.eq_refl(item.frame, item.term)
            continue
        if item.phase == 3:
            var child = _done(done, item.frame, item.children[0])
            _charge(budget, 2)
            done[_key(item.frame, item.term)] = d.eq_trans(item.reduced.value(), child)
            continue
        if item.phase == 2:
            var inner = item.inner.value()
            var child = _done(done, inner, item.children[0])
            _charge(budget, 2)
            done[_key(item.frame, item.term)] = d.eq_abstract(inner, child)
            continue
        var function = _done(done, item.frame, item.children[0])
        var arguments = List[Step]()
        for i in range(1, len(item.children)):
            _charge(budget)
            arguments.append(_done(done, item.frame, item.children[i]))
        _charge(budget, 2)
        if len(arguments) < 2:
            done[_key(item.frame, item.term)] = d.congruence(function, arguments)
            continue
        var bare = acu_right(d, function)
        _charge(budget, 2)
        var operator = operators.get(bare.node())
        if not operator:
            done[_key(item.frame, item.term)] = d.congruence(function, arguments)
            continue
        # The operator's binary application, normalized from its laws; at a function type further arguments apply
        # its result, as the curried spine `c(a, b, x)` reads.
        var pair: List[Step] = [arguments[0], arguments[1]]
        var binary = d.congruence(function, pair)
        var merged = acu_merge(d, item.frame, operator.value(), step_part(arguments[0], 1), step_part(arguments[1], 1),
                                   budget, atoms)
        var equation = d.eq_trans(binary, merged)
        if len(arguments) > 2:
            var rest = List[Step]()
            for i in range(2, len(arguments)):
                rest.append(arguments[i])
            equation = d.congruence(equation, rest)
        done[_key(item.frame, item.term)] = equation
    return _done(done, frame, term)


def _moved(d: Session, proof: Step, statement: Expr, mut budget: Budget,
           captured: Optional[Frame]) raises LibError -> Optional[Step]:
    var before = proof.statement()
    var operators = _function_operators(d, [before, statement], budget, captured)
    if len(operators) == 0:
        return None
    var frame: Frame
    if captured:
        frame = captured.value()
    else:
        frame = _frame_of(d, proof)
    var binders = Dict[Tuple[UInt32, UInt32], Tuple[Frame, Expr]]()
    var p = _normal(d, frame, before, operators, budget, binders)
    var q = _normal(d, frame, statement, operators, budget, binders)
    if step_part(p, 1).node() != step_part(q, 1).node():
        return None
    # The step moved by `before = statement` through the identity predicate on an internal variable of `Prop`.
    var equation = d.eq_trans(p, d.eq_sym(q))
    var identity_frame: Frame
    if captured:
        identity_frame = captured.value()
    else:
        identity_frame = d.root()
    var x = _internal_fix(d, identity_frame, "_acu·statement", "·acu·statement", d.prop_type())
    var identity = dag_lambda(x[1], x[1])
    var moved = d.convert(d.eq_subst(identity, equation, proof), statement)
    if moved.statement().node() != statement.node():
        return None
    return moved


def function_acu_move(session: Session, proof: Step, statement: Expr, mut budget: Budget,
                      frame: Optional[Frame] = None) raises LibError -> Optional[Step]:
    """Move a step to an ACU-equivalent statement modulo registered ACU operators.

    A class-level ACU operator at a function type is not normalized by the kernel (Definition Y-15), so a theorem
    stored in its normal form at the type variable can, at a function type, state a reordering or renesting of what a
    client expects. Both statements are normalized with the operator's laws at that type, under binders, inside
    curried applications, and through `let`s, which conversion reduces; when the normal forms agree the step is moved
    to the statement by the equation the laws prove. A class-level ACU constant has one type parameter, its carrier,
    and an instance at a function type is in the sort syntactically wherever `use` made it, so these are all the
    instances that need it.

    Args:
        session: Owning session.
        proof: Checked step.
        statement: Target proposition.
        budget: Work allowance.
        frame: Optional proof frame.

    Returns:
        Checked step concluding `statement`, or None.

    Raises:
        LibError: `LIMIT` on exhaustion; `WRONG_KERNEL` for another session's handles; `KERNEL` for a stale handle.
            Other refusals give None, and so does a fault reading the bank inside the move: the session reports
            both as `KERNEL`, so a bank fault reads as no match. With a captured frame, all typed failures are
            propagated; only a law's checked scope refusal excludes that candidate. Atomic (G9): a failure or
            None leaves no rows.
    """
    _same(session._state, proof._state)
    _same(session._state, statement._state)
    session._premise(proof)
    session._operand(statement)
    if frame:
        session._require_step_scope(proof, frame.value())
    if proof.statement().node() == statement.node():
        return proof
    var marks = session._marks()
    var result = Optional[Step]()
    var limited = False
    var message = String()
    try:
        result = _moved(session, proof, statement, budget, frame)
        if frame and result:
            session._require_step_scope(result.value(), frame.value())
    except e:
        if frame:
            _rollback(session._state[], marks)
            raise e^
        # Resource refusals must not masquerade as a mathematical nonmatch; ordinary refusals give None.
        if e.kind == LibErrorKind.LIMIT:
            limited = True
            message = e.message
    if not result:
        _rollback(session._state[], marks)
    if limited:
        raise LibError(LibErrorKind.LIMIT, message)
    return result
