"""Terms over a `Session`'s state (ws_session.mojo): building authored syntax into workspace nodes, lifting it
between frames, substituting locals and type variables, and the canonical forms of instantiated statements.
"""
from .errors import _classified_error, _is_context_scope
from judgment_core import ErrorKind
from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import GraphScratch, GraphVisitor, dag_visit_memoized
from termbank import Budget
from termbank.dag import CtxId, DagView, DeclId, LocalId, NodeId, NONE, T_NODE
from termbank.dag import K_APPLY, K_BOUND, K_CONSTANT, K_LAMBDA, K_LET, K_LITERAL, K_LOCAL, K_TYPE_CONSTRUCTOR
from judgment_core import RefusalKind, Scratch, ScratchLimits, statement_key
from .errors import _kernel_error, LibError, LibErrorKind
from ._ws_state import (
    _alive, _DagState, _DagSyntax, _DagTypeArgument, _DagTypeSyntax, _failed, _keep_least, _mark, _OP_AND, _OP_APPLY,
    _OP_EQ, _OP_EXISTS, _OP_FORALL, _OP_IFF, _OP_IMP, _OP_LAMBDA, _OP_NOT, _OP_OR, _truncate,
)
from ._ws_rows import (
    _arrow_node, _atom_row, _binary_syntax, _core_constant, _DagNodeGraphView, _fmt_charge_budget, _local_type,
    _node_locals, _node_locals_view, _node_type, _payload_local, _pool, _predicate_row, _record, _reserved, _same,
    _SyntaxGraphView, _token_row, TypeExpr, _variant_e, _variant_r,
)


def _require_definition_argument(mut st: _DagState, argument: _DagTypeArgument) raises LibError:
    var live = False
    if argument.row >= 0 and argument.row < len(st.types):
        st.fmt_charge(UInt64(len(st.closed)) + UInt64(len(st.truncations)))
        try:
            live = st.valid(argument.generation, T_NODE, st.types[argument.row].node)
        except error:
            raise _kernel_error("reading an explicit definition type argument: ", error)
    if not live:
        raise LibError(LibErrorKind.KERNEL, "stale definition type argument (G6)")


def _membership_row(mut st: _DagState, decl: UInt32, name: String, kind: Int) raises LibError -> Int:
    # `class.c(TYPE[τ])` (Definition Y-8): the predicate (part 1) at τ applied to τ's token, authored as an
    # application: the atom `class.c`, the atom `TYPE[τ]`.
    var pred_row = _predicate_row(st, name, st.types[kind].node)
    var token_row = _token_row(st, kind)
    return _build_expr(st, _OP_APPLY, pred_row, [token_row], String(), -1)


def _argument_scope(state: ArcPointer[_DagState], types: List[TypeExpr]) raises LibError -> Int:
    ref st = state[]
    _alive(st)
    st.fmt_charge(UInt64(len(types)) + 1)
    var owner = -1
    for kind in types:
        _same(state, kind._state)
        var node = kind.node()
        if len(st.tables.rigid_scopes) == 0:
            continue
        var vars: List[UInt32]
        try:
            vars = _first_tvars(st, node)
        except e:
            raise _failed(st, e, String("reading the type arguments: ", e))
        for v in vars:
            var param = st.tables.rigid_scopes.get(Int(v))
            if param:
                if owner >= 0 and owner != param.value().scope:
                    raise LibError(LibErrorKind.SHAPE, "rigid type parameters belong to different proof scopes")
                owner = param.value().scope
    return owner


def _build_expr(mut st: _DagState, op: Int, first: Int, rest: List[Int], var label: String,
                variable: Int, signature: UInt32 = NONE) raises LibError -> Int:
    # One authored expression. Operands that mix a bound variable with fixed ones lie on two chains of frames, which
    # the engine refuses (SCOPE, DETAIL_CONTEXT): the attempt's rows are truncated, each bound variable the operands
    # hold is replaced by its copy fixed on the fixed variables' chain (`_lift`), and the expression is built once
    # more. Fixed variables of sibling frames stay refused. The common case pays nothing.
    var marks = _mark(st)
    try:
        return _build_expr_once(st, op, first, rest, label.copy(), variable, signature)
    except e:
        if not _is_context_scope(e) or (op != _OP_APPLY and op != _OP_NOT and op != _OP_EQ
                                                    and op != _OP_AND and op != _OP_OR and op != _OP_IMP
                                                    and op != _OP_IFF):
            raise e^
        _truncate(st, marks)
        var operands: List[Int] = [first]
        for r in rest:
            operands.append(r)
        var lifted = _lift(st, operands, signature)
        var changed = False
        for i in range(len(operands)):
            changed = changed or lifted[i] != operands[i]
        if not changed:
            raise e^
        var tail = List[Int]()
        for i in range(1, len(lifted)):
            tail.append(lifted[i])
        return _build_expr_once(st, op, lifted[0], tail, label^, variable, signature)


def _frame_chain(mut st: _DagState, ctx: UInt32) raises LibError -> List[Tuple[UInt32, Int, Int]]:
    # The frames from `ctx` up to the root, innermost first: each frame's context, its entry kind (0 a rebase, 1 a
    # fix, 2 an assumption) and its authored row: an assumption's proposition (`frame_rows`), a fixed variable's atom
    # (a `fix` or `bound_var`, or a bound variable's copy); -1 for a rebase or a frame the session made
    # for its own use (an authored statement's binder, a search's opening). One unit per frame and per
    # fixed name read.
    st.fmt_charge(UInt64(len(st.tables.bound_names) + len(st.tables.rebound_origin)) + 1)
    # A local recorded by several rows maps to the least (D11).
    var fixed = Dict[Int, Int]()
    for item in st.tables.bound_names.items():
        var l = st.syntax[item.value].local
        if l != NONE:
            _keep_least(fixed, Int(l), item.value)
    for item in st.tables.rebound_origin.items():
        _keep_least(fixed, Int(st.syntax[item.key].local), item.key)
    var view = st.engine.w[].view()
    var out = List[Tuple[UInt32, Int, Int]]()
    var c = ctx
    while c != NONE:
        st.fmt_charge(1)
        var row = view.context(CtxId(c))
        var kind = Int(row.entry_kind)
        var authored = -1
        if kind == 2:
            var known = st.tables.frame_rows.get(Int(c))
            if known:
                authored = known.value()
        elif kind == 1:
            var known = fixed.get(Int(row.entry))
            if known:
                authored = known.value()
        out.append((c, kind, authored))
        if c == 0 or row.parent.index == c:
            break
        c = row.parent.index
    return out^


def _index_copies(mut st: _DagState) raises LibError:
    # Translation/truncation invalidate derived indexes; rebuild only after the
    # rows have their final ids. Publish all three together, including on LIMIT.
    if st.tables.rebound_indexed:
        return
    st.fmt_charge(UInt64(len(st.tables.rebound) + len(st.tables.rebound_origin)) + 1)
    var view = st.engine.w[].view()
    var tips = Dict[UInt32, UInt32]()
    for item in st.tables.rebound.items():
        var frame = UInt32(item.key >> 32)
        var at = view.local_frame(LocalId(st.syntax[item.value].local))
        if at:
            tips[frame] = max(tips.get(frame).or_else(frame), at.value().index)
    var copies = Dict[UInt32, List[UInt32]]()
    var originals = Dict[Int, Int]()
    for item in st.tables.rebound_origin.items():
        var original = st.syntax[item.value].local
        var local = st.syntax[item.key].local
        if original not in copies:
            copies[original] = List[UInt32]()
        copies[original].append(local)
        _keep_least(originals, Int(local), item.value)
    st.tables.rebound_tip = tips^
    st.tables.rebound_copies = copies^
    st.tables.copy_original = originals^
    st.tables.rebound_indexed = True


def _copy_at(mut st: _DagState, original: Int, frame: UInt32) raises LibError -> Int:
    # The original bound variable's copy on `frame`'s chain, made once: fixed below the frame's other copies, so that
    # every copy made for one frame lies on one chain with it.
    var local = st.syntax[original].local
    var key = (Int(frame) << 32) | Int(local)
    var known = st.tables.rebound.get(key)
    if known:
        return known.value()
    _index_copies(st)
    st.fmt_charge(1)
    var tip = st.tables.rebound_tip.get(frame).or_else(frame)
    var label = st.syntax[original].label.copy()
    var type_row = st.syntax[original].type_id
    var row = _rebind(st, label, _local_type(st, local), type_row, tip)
    st.tables.rebound[key] = row
    st.tables.rebound_origin[row] = original
    var copy = st.syntax[row].local
    var at = st.engine.w[].view().local_frame(LocalId(copy))
    st.tables.rebound_tip[frame] = max(tip, at.value().index)
    if local not in st.tables.rebound_copies:
        st.tables.rebound_copies[local] = List[UInt32]()
    st.tables.rebound_copies[local].append(copy)
    _keep_least(st.tables.copy_original, Int(copy), original)
    return row


struct _LiftScanVisitor[
    so: ImmOrigin,
    vo: ImmOrigin,
    co: ImmOrigin,
    oo: ImmOrigin,
    bo: MutOrigin,
    bdo: MutOrigin,
    fo: MutOrigin,
    fxo: MutOrigin,
](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var view: Pointer[DagView, Self.vo]
    var copy_original: Pointer[Dict[Int, Int], Self.co]
    var own_chain: Pointer[Dict[Int, Bool], Self.oo]
    var budget: Pointer[Budget, Self.bo]
    var bound: Pointer[Dict[Int, Bool], Self.bdo]
    var found: Pointer[List[Tuple[UInt32, Int]], Self.fo]
    var fixed: Pointer[List[UInt32], Self.fxo]

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        view: Pointer[DagView, Self.vo],
        copy_original: Pointer[Dict[Int, Int], Self.co],
        own_chain: Pointer[Dict[Int, Bool], Self.oo],
        budget: Pointer[Budget, Self.bo],
        bound: Pointer[Dict[Int, Bool], Self.bdo],
        found: Pointer[List[Tuple[UInt32, Int]], Self.fo],
        fixed: Pointer[List[UInt32], Self.fxo],
    ):
        self.syntax = syntax
        self.view = view
        self.copy_original = copy_original
        self.own_chain = own_chain
        self.budget = budget
        self.bound = bound
        self.found = found
        self.fixed = fixed

    def visit(mut self, r: Int) raises LibError -> Bool:
        if r < 0:
            return False
        _fmt_charge_budget(self.budget[], 1)
        ref row = self.syntax[][r]
        if row.form == 0:
            var l = row.local
            if l == NONE:
                # An atom standing for a subterm: its node's locals are classified as a named row's are, except that
                # a bound variable or a copy inside it cannot be replaced (the atom has no rows to rebuild), so it is
                # skipped; an off-chain local is fixed.
                var inside = List[UInt32]()
                _node_locals_view(self.view[], self.budget[], row.node, inside)
                for x in inside:
                    if Int(x) in self.copy_original[]:
                        continue
                    var x_at = self.view[].local_frame(LocalId(x))
                    if x_at and Int(x_at.value().index) not in self.own_chain[]:
                        self.fixed[].append(x_at.value().index)
                        self.fixed[].append(x)
                return False
            var origin = self.copy_original[].get(Int(l))
            if origin:
                self.found[].append((l, origin.value()))
                return False
            var at = self.view[].local_frame(LocalId(l))
            if at and Int(at.value().index) in self.own_chain[]:
                self.found[].append((l, r))
            elif at:
                self.fixed[].append(at.value().index)
                self.fixed[].append(l)
            return False
        if row.form == 3 or row.form == 4 or row.form == 7:
            self.bound[][Int(self.syntax[][row.binder].local)] = True
        return True


def _lift(mut st: _DagState, rows: List[Int], signature: UInt32 = NONE) raises LibError -> List[Int]:
    # The operands with every bound variable they hold free, or any copy of one, replaced by its copy on the chain of
    # the deepest fixed variable among them; unchanged when they hold no fixed variable. A bound variable is a local
    # whose frame lies on the engine's own chain (`variable` extends it, ending at its top); a copy is one the table
    # records; any other local is fixed.
    var view = st.engine.w[].view()
    var own_chain = Dict[Int, Bool]()
    var f = st.engine.top
    while f != NONE:
        st.fmt_charge(1)
        own_chain[Int(f)] = True
        var parent = view.context(CtxId(f)).parent.index
        if parent == f:
            break
        f = parent
    _index_copies(st)
    # One walk of each distinct row: free atoms by kind, binders' locals not free.
    var bound = Dict[Int, Bool]()
    var found = List[Tuple[UInt32, Int]]()
    var fixed = List[UInt32]()
    var graph = _SyntaxGraphView(Pointer(to=st.syntax))
    var visitor = _LiftScanVisitor(
        Pointer(to=st.syntax),
        Pointer(to=view),
        Pointer(to=st.tables.copy_original),
        Pointer(to=own_chain),
        Pointer(to=st.budget),
        Pointer(to=bound),
        Pointer(to=found),
        Pointer(to=fixed),
    )
    var scratch = GraphScratch[UInt8]()
    for r in rows:
        if r >= 0:
            dag_visit_memoized(graph, r, visitor, scratch, keep_memo=True)
    # The deepest frame of the free fixed variables (a term's fixed locals lie on one chain).
    var deepest = UInt32(NONE)
    for i in range(0, len(fixed), 2):
        if Int(fixed[i + 1]) in bound:
            continue
        if deepest == NONE or fixed[i] > deepest:
            deepest = fixed[i]
    if deepest == NONE:
        return rows.copy()
    var replaced = List[UInt32]()
    var by_original = List[Int]()
    for item in found:
        if Int(item[0]) in bound:
            continue
        replaced.append(item[0])
        by_original.append(_copy_at(st, item[1], deepest))
    if len(replaced) == 0:
        return rows.copy()
    var out = List[Int]()
    var memo = Dict[Int, Int]()
    for r in rows:
        out.append(_substitute_all(st, r, replaced, by_original, memo, signature))
    return out^


def _build_expr_once(mut st: _DagState, op: Int, var first: Int, rest: List[Int], var label: String,
                     var variable: Int, signature: UInt32 = NONE) raises LibError -> Int:
    var sig = st.engine.sig if signature == NONE else signature
    var prop = st.engine.w[].view().core().prop
    if op == _OP_APPLY:
        var node = st.syntax[first].node
        var dependent = st.syntax[first].definition_dependencies
        for r in rest:
            dependent = dependent or st.syntax[r].definition_dependencies
            node = UInt32(st.engine.application(UInt64(node), UInt64(st.syntax[r].node), st.work, sig))
        _ = _node_type(st, node, sig)
        var form = 1
        if len(rest) == 2 and st.syntax[first].form == 0 and not st.syntax[first].definition_dependencies:
            # A walker reapplies the primitive equality function to its two operands. Preserve the
            # function and both authored operand receipts when recording that equation.
            st.budget.charge(2)
            var view = st.engine.w[].view()
            var function = NodeId(st.syntax[first].node)
            if view.node_head(function).index == view.core().eq and view.node_arity(function) == 1:
                form = 2
                label = String("=")
        st.budget.charge(UInt64(len(rest)) + UInt64(label.byte_length()) + 1)
        st.syntax.append(_DagSyntax(node, sig, label^, first, rest.copy(), form, -1, -1, NONE, None, dependent, False))
        return len(st.syntax) - 1
    if op == _OP_LAMBDA or op == _OP_FORALL or op == _OP_EXISTS:
        st.budget.charge(1)
        var local = st.syntax[variable].local
        # The variable's fixed copies (`_lift`) stand for it in the body: binding it binds them.
        var mine: List[UInt32] = [local]
        _index_copies(st)
        if local in st.tables.rebound_copies:
            st.fmt_charge(UInt64(len(st.tables.rebound_copies[local])))
            mine.extend(st.tables.rebound_copies[local][:])
        # A binder must lie on one chain with its body's other locals. A bound variable (the chain on the engine's
        # top) over a body that holds a fixed local (another chain) is made again, fixed under the body's deepest
        # frame, and substituted into the body, its copies with it; its name and the authored text are unchanged.
        var deepest = _deepest_free(st, [first], mine)
        if deepest != NONE:
            var view = st.engine.w[].view()
            var own = view.local_frame(LocalId(local))
            if not own or not _on_chain(st, own.value().index, deepest) or len(mine) > 1:
                var label_v = st.syntax[variable].label.copy()
                var fresh = _rebind(st, label_v, _local_type(st, local), st.syntax[variable].type_id, deepest, sig,
                                    internal=True)
                var bys = List[Int]()
                for _ in mine:
                    bys.append(fresh)
                var memo = Dict[Int, Int]()
                first = _substitute_all(st, first, mine, bys, memo, sig)
                variable = fresh
                local = st.syntax[variable].local
        elif len(mine) > 1:
            # No fixed variable left beside the copies: they are the variable again.
            var back = List[Int]()
            var copies = List[UInt32]()
            for i in range(1, len(mine)):
                copies.append(mine[i])
                back.append(variable)
            var memo = Dict[Int, Int]()
            first = _substitute_all(st, first, copies, back, memo, sig)
        var body = st.syntax[first].node
        var body_type = _node_type(st, body, sig)
        if op != _OP_LAMBDA and body_type != prop:
            raise LibError(LibErrorKind.KERNEL, "a quantifier's body is a proposition")
        var lam = UInt32(st.engine.abstraction(UInt64(local), UInt64(body), st.work, sig))
        var node = lam
        if op != _OP_LAMBDA:
            var tau = _node_type(st, st.syntax[variable].node, sig)
            var pred = _arrow_node(st, tau, prop)
            var name = "Data.Bool.!" if op == _OP_FORALL else "Data.Bool.?"
            var q = _core_constant(st, name, _arrow_node(st, pred, prop), sig)
            node = UInt32(st.engine.application(UInt64(q), UInt64(lam), st.work, sig))
        _ = _node_type(st, node, sig)
        var form = 4 if op == _OP_LAMBDA else (3 if op == _OP_FORALL else 7)
        st.syntax.append(_DagSyntax(node, sig, label^, -1, [first], form, variable, st.syntax[variable].type_id, local, None,
                                   st.syntax[first].definition_dependencies, False))
        return len(st.syntax) - 1
    if op == _OP_NOT:
        var a = st.syntax[first].node
        if _node_type(st, a, sig) != prop:
            raise LibError(LibErrorKind.KERNEL, "¬ takes a proposition")
        var head = _core_constant(st, "Data.Bool.~", _arrow_node(st, prop, prop), sig)
        var node = UInt32(st.engine.application(UInt64(head), UInt64(a), st.work, sig))
        # Charge the "not" atom and the unary application together before recording either row.
        st.budget.charge(4 + UInt64(label.byte_length()) + 2)
        var function = _atom_row(st, head, "not", signature=sig)
        st.syntax.append(_DagSyntax(node, sig, label^, function, [first], 6, -1, -1, NONE, None,
                                   st.syntax[first].definition_dependencies, False))
        return len(st.syntax) - 1
    # A binary connective or equality: the head atom, then the infix application.
    var a = st.syntax[first].node
    var b = st.syntax[rest[0]].node
    var ta = _node_type(st, a, sig)
    var tb = _node_type(st, b, sig)
    var head: UInt32
    if op == _OP_EQ:
        if ta != tb:
            raise LibError(LibErrorKind.KERNEL, "= takes two expressions of one type")
        head = _core_constant(st, "=", _arrow_node(st, ta, _arrow_node(st, ta, prop)), sig)
    else:
        if ta != prop or tb != prop:
            raise LibError(LibErrorKind.KERNEL, String(label, " takes two propositions"))
        var name = "Data.Bool./\\" if op == _OP_AND else ("Data.Bool.\\/" if op == _OP_OR else (
            "core.iff" if op == _OP_IFF else "Data.Bool.==>"))
        head = _core_constant(st, name, _arrow_node(st, prop, _arrow_node(st, prop, prop)), sig)
    var node = UInt32(st.engine.application(UInt64(st.engine.application(UInt64(head), UInt64(a), st.work, sig)), UInt64(b), st.work, sig))
    _ = _node_type(st, node, sig)
    return _binary_syntax(st, node, sig, head, first, rest[0], label^)


def _live_row(state: ArcPointer[_DagState], generation: UInt32, table: Int, id: UInt32) raises LibError:
    var ok: Bool
    try:
        ok = state[].valid(generation, table, id)
    except e:
        raise _kernel_error("reading the session's workspace: ", e)
    if not ok:
        raise LibError(LibErrorKind.KERNEL, "stale handle (G6): its row was truncated or is not verified")


def _infix(st: _DagState, row: Int, label: StaticString) -> Bool:
    return st.syntax[row].form == 2 and st.syntax[row].label == label


def _side(st: _DagState, row: Int, label: StaticString, k: Int) raises LibError -> Int:
    # An authored infix's k-th side; the step's premise must have been authored as that connective.
    if not _infix(st, row, label):
        raise LibError(LibErrorKind.KERNEL, String("the premise is not authored as ", label, ": ", "use a step whose statement is"))
    return st.syntax[row].args[k]


def _is_logic_infix(label: String) -> Bool:
    return label == "=" or label == "∧" or label == "∨" or label == "→" or label == "↔"


def _arith_form(form: Int, label: String, function: Int) -> Bool:
    # Whether an authored row is arithmetic notation over an application of its function row.
    return form == 5 or (form == 6 and label != "¬" and function >= 0) or (
        form == 2 and not _is_logic_infix(label) and function >= 0
    )


def _rebuild_arith_app(mut st: _DagState, form: Int, function: Int, args: List[Int], var label: String,
                       signature: UInt32) raises LibError -> Int:
    var out = _build_expr(st, _OP_APPLY, function, args, label.copy(), -1, signature)
    st.syntax[out].form = form
    st.syntax[out].label = label^
    return out


def _syntax_children(x: _DagSyntax, arguments_first: Bool = False) -> List[Int]:
    # Operand order is observable through generated binder names and budget failures.
    var out = List[Int]()
    var application = x.form == 1 or _arith_form(x.form, x.label, x.function)
    if application and not arguments_first:
        out.append(x.function)
    out.extend(Span(x.args))
    if application and arguments_first:
        out.append(x.function)
    if x.form == 3 or x.form == 4 or x.form == 7:
        out.append(x.binder)
    return out^


def _rebuild_syntax(mut st: _DagState, row: Int, children: List[Int], signature: UInt32,
                    arguments_first: Bool = False, keep_same: Bool = True) raises LibError -> Int:
    # One reconstruction dispatch for signature rebasing and both substitutions.
    var x = st.syntax[row].copy()
    if x.form < 1 or x.form > 7:
        raise LibError(LibErrorKind.SHAPE, "an authored form the session cannot rebuild")
    if keep_same and children == _syntax_children(x, arguments_first):
        return row
    if x.form == 3 or x.form == 4 or x.form == 7:
        var op = _OP_LAMBDA if x.form == 4 else (_OP_FORALL if x.form == 3 else _OP_EXISTS)
        return _build_expr(st, op, children[0], List[Int](), x.label.copy(), children[1], signature)
    if x.form == 1 or _arith_form(x.form, x.label, x.function):
        var function = children[len(children) - 1] if arguments_first else children[0]
        var args = List[Int]()
        args.extend(children[:len(children) - 1] if arguments_first else children[1:])
        if x.form == 1:
            return _build_expr(st, _OP_APPLY, function, args, x.label.copy(), -1, signature)
        return _rebuild_arith_app(st, x.form, function, args, x.label.copy(), signature)
    if x.form == 6:
        return _build_expr(st, _OP_NOT, children[0], List[Int](), x.label.copy(), -1, signature)
    if x.form == 2:
        return _build_expr(st, _label_op(x.label), children[0], [children[1]], x.label.copy(), -1, signature)
    raise LibError(LibErrorKind.SHAPE, "an authored form the session cannot rebuild")


def _label_op(label: String) raises LibError -> Int:
    if label == "=":
        return _OP_EQ
    if label == "∧":
        return _OP_AND
    if label == "∨":
        return _OP_OR
    if label == "→":
        return _OP_IMP
    if label == "↔":
        return _OP_IFF
    raise LibError(LibErrorKind.KERNEL, String("an authored ", label, " the session cannot rebuild"))


struct _MentionsVisitor[so: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var budget: Pointer[Budget, Self.bo]
    var local: UInt32
    var found: Bool

    def __init__(out self, syntax: Pointer[List[_DagSyntax], Self.so], budget: Pointer[Budget, Self.bo], local: UInt32):
        self.syntax = syntax
        self.budget = budget
        self.local = local
        self.found = False

    @always_inline
    def visit(mut self, r: Int) raises LibError -> Bool:
        if self.found or r < 0:
            return False
        _fmt_charge_budget(self.budget[], 1)
        ref row = self.syntax[][r]
        if row.form == 0:
            if row.local == self.local:
                self.found = True
            return False
        return True


def _mentions(mut st: _DagState, row: Int, local: UInt32) raises LibError -> Bool:
    # Whether an authored expression mentions a variable: each shared row visited once, each visit charged.
    var graph = _SyntaxGraphView(Pointer(to=st.syntax))
    var visitor = _MentionsVisitor(Pointer(to=st.syntax), Pointer(to=st.budget), local)
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, row, visitor, scratch)
    return visitor.found


struct _DeepestFreeVisitor[so: ImmOrigin, vo: ImmOrigin, bo: MutOrigin, oo: MutOrigin, bdo: MutOrigin](
    GraphVisitor, Movable
):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var view: Pointer[DagView, Self.vo]
    var budget: Pointer[Budget, Self.bo]
    var occurring: Pointer[List[UInt32], Self.oo]
    var bound: Pointer[Dict[Int, Bool], Self.bdo]

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        view: Pointer[DagView, Self.vo],
        budget: Pointer[Budget, Self.bo],
        occurring: Pointer[List[UInt32], Self.oo],
        bound: Pointer[Dict[Int, Bool], Self.bdo],
    ):
        self.syntax = syntax
        self.view = view
        self.budget = budget
        self.occurring = occurring
        self.bound = bound

    def visit(mut self, r: Int) raises LibError -> Bool:
        if r < 0:
            return False
        _fmt_charge_budget(self.budget[], 1)
        ref row = self.syntax[][r]
        if row.form == 0:
            if row.local != NONE:
                self.occurring[].append(row.local)
            else:
                _node_locals_view(self.view[], self.budget[], row.node, self.occurring[])
            return False
        if row.form == 3 or row.form == 4 or row.form == 7:
            self.bound[][Int(self.syntax[][row.binder].local)] = True
        return True


def _deepest_free(mut st: _DagState, rows: List[Int], exclude: List[UInt32]) raises LibError -> UInt32:
    # The deepest fix frame among the free locals of the authored expressions, other than `exclude`, or NONE: a
    # term's locals lie on one chain, so the deepest is the latest frame. Locals that a binder inside binds are not
    # free (a session's binders are distinct variables). Each shared row is visited once, each visit charged.
    var view = st.engine.w[].view()
    var occurring = List[UInt32]()
    var bound = Dict[Int, Bool]()
    for x in exclude:
        bound[Int(x)] = True
    var graph = _SyntaxGraphView(Pointer(to=st.syntax))
    var visitor = _DeepestFreeVisitor(
        Pointer(to=st.syntax),
        Pointer(to=view),
        Pointer(to=st.budget),
        Pointer(to=occurring),
        Pointer(to=bound),
    )
    var scratch = GraphScratch[UInt8]()
    for r in rows:
        if r >= 0:
            dag_visit_memoized(graph, r, visitor, scratch, keep_memo=True)
    var deepest = NONE
    for l in occurring:
        if Int(l) in bound:
            continue
        var frame = view.local_frame(LocalId(l))
        if frame and (deepest == NONE or frame.value().index > deepest):
            deepest = frame.value().index
    return deepest


def _on_chain(mut st: _DagState, a: UInt32, b: UInt32) raises LibError -> Bool:
    # Context depths include rebases; jump to the shallower depth (TD1.7).
    var view = st.engine.w[].view()
    var da = view.context(CtxId(a)).depth
    var db = view.context(CtxId(b)).depth
    var deep = a if da > db else b
    var shallow = b if da > db else a
    var steps: UInt64 = 0
    var ancestor = view.ancestor_at(CtxId(deep), min(da, db), steps)
    st.fmt_charge(steps + 1)
    return ancestor.index == shallow


def _rebind(mut st: _DagState, label: String, type_node: UInt32, type_row: Int, deepest: UInt32,
            signature: UInt32 = NONE, internal: Bool = False) raises LibError -> Int:
    # A binder made again as a variable fixed under `deepest`, with its name and type: a body whose other locals lie
    # on a fixed chain is then built on that one chain (the bound-variable chain on the engine's top is another). The
    # fix frame serves authoring only: no hypothesis, never discharged; the caller's marks truncate it on failure.
    # A copy (`_copy_at`) is a recorded variable (D10): `variant` over `R(deepest)` keeps it apart from the variables
    # the session records there. A binder made again only to be abstracted at once (`internal`: an authored binder
    # over fixed locals, a substitution's or a type instantiation's binder, matching's) is fixed under the reserved
    # name `·` and its label, unrecorded: every rebuild of one binder at one frame shares the local, and it never
    # meets a recorded variable's binding site.
    var name: UInt64
    if internal:
        name = _pool(st, label if _reserved(label) else String("·", label))
    else:
        name = _variant_r(st, deepest, type_node, label)
    var fx = st.engine.nd_fix(deepest, name, UInt64(type_node), st.work)
    var node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
    var row = _atom_row(st, node, label.copy(), type_row, fx[0], signature)
    if not internal:
        _record(st, fx[0], row)
    return row


def _substitute(mut st: _DagState, row: Int, local: UInt32, by: Int, mut memo: Dict[Int, Int],
                signature: UInt32 = NONE) raises LibError -> Int:
    # The authored expression with `by` for the variable `local`, rebuilt through `_build_expr` so that every row's
    # node is the instance's (∀-elimination's statement, Definition Q-12's substitution on terms). Authored rows are
    # shared: `memo` maps each row to its result once per call, so the work is linear in the distinct rows.
    return _substitute_all(st, row, [local], [by], memo, signature)


struct _SubstMemo(Movable):
    # The memos of one substitution (G3): per mapping, each row's result, mapping 0 being the caller's; and, keyed by
    # the enclosing mapping, the bound variable and the frame it is made again under, a re-made binder's fresh variable
    # with its mapping's index. Sibling binders of one variable at one frame then share the variable and the rows
    # rebuilt under it: a row shared under `(∀x. P x) ∧ (∀x. Q x)` is rebuilt once.
    var rows: List[Dict[Int, Int]]
    var binders: Dict[String, Tuple[Int, Int]]
    var locals: List[List[UInt32]]
    var bys: List[List[Int]]

    var signature: UInt32

    def __init__(out self, signature: UInt32):
        self.signature = signature
        self.rows = [Dict[Int, Int]()]
        self.binders = Dict[String, Tuple[Int, Int]]()
        self.locals = [List[UInt32]()]
        self.bys = [List[Int]()]


def _substitute_all(mut st: _DagState, row: Int, locals: List[UInt32], bys: List[Int],
                    mut memo: Dict[Int, Int], signature: UInt32 = NONE) raises LibError -> Int:
    # `_substitute` of several variables at once: each `locals[i]` by `bys[i]`, simultaneously. A sequence of single
    # substitutions would build intermediate terms mixing the instances' locals with the remaining variables, which a
    # term's one chain of frames forbids when they lie on different chains (a fixed term into a bound variable's
    # place, the checker's `use` of several universals). `memo` is the caller's mapping's (`_SubstMemo`).
    var m = _SubstMemo(signature)
    swap(memo, m.rows[0])
    var out: Int
    try:
        out = _substitute_at(st, row, locals, bys, m, 0)
    except e:
        swap(memo, m.rows[0])
        raise e^
    swap(memo, m.rows[0])
    return out


@fieldwise_init
struct _SubstituteJob(ImplicitlyCopyable):
    var row: Int
    var mapping: Int
    var after: Bool
    var binder: Int
    var inner: Int


def _mapping(mut st: _DagState, mut m: _SubstMemo, key: String) raises LibError -> Tuple[Int, Bool]:
    var known = m.binders.get(key)
    if known:
        return (known.value()[1], False)
    st.fmt_charge(1)
    m.rows.append(Dict[Int, Int]())
    m.locals.append(List[UInt32]())
    m.bys.append(List[Int]())
    return (len(m.rows) - 1, True)


def _substitute_at(mut st: _DagState, row: Int, locals: List[UInt32], bys: List[Int], mut m: _SubstMemo,
                   at: Int) raises LibError -> Int:
    m.locals[at] = locals.copy()
    m.bys[at] = bys.copy()
    var jobs: List[_SubstituteJob] = [_SubstituteJob(row, at, False, -1, at)]
    while len(jobs):
        var job = jobs.pop()
        var current = job.row
        var mapping = job.mapping
        if current in m.rows[mapping]:
            continue
        if job.after:
            var children = List[Int]()
            if job.binder >= 0:
                children.append(m.rows[job.inner][st.syntax[current].args[0]])
                children.append(job.binder)
                if job.inner != mapping:
                    # Finished scopes retain their memo, not copies of their substitution vectors.
                    m.locals[job.inner] = List[UInt32]()
                    m.bys[job.inner] = List[Int]()
            else:
                for child in _syntax_children(st.syntax[current]):
                    children.append(m.rows[mapping][child])
            m.rows[mapping][current] = _rebuild_syntax(st, current, children, m.signature)
            continue
        st.fmt_charge(1)
        var form = st.syntax[current].form
        if form == 0:
            var result = current
            var mine = st.syntax[current].local
            for i in range(len(m.locals[mapping]) - 1, -1, -1):
                if mine == m.locals[mapping][i]:
                    result = m.bys[mapping][i]
                    break
            m.rows[mapping][current] = result
            continue
        job.after = True
        if form == 3 or form == 4 or form == 7:
            var binder = st.syntax[current].binder
            var bound = st.syntax[binder].local
            var body = st.syntax[current].args[0]
            # Copies keep the current environment stable while a new mapping grows m's arrays (G5).
            var scope_locals = m.locals[mapping].copy()
            var scope_bys = m.bys[mapping].copy()
            var shadowed = False
            var inner_locals = List[UInt32]()
            var inner_bys = List[Int]()
            for i in range(len(scope_locals)):
                if scope_locals[i] == bound:
                    shadowed = True
                elif _mentions(st, body, scope_locals[i]):
                    inner_locals.append(scope_locals[i])
                    inner_bys.append(scope_bys[i])
            if len(inner_locals) == 0:
                m.rows[mapping][current] = current
                continue
            for by in inner_bys:
                if _mentions(st, by, bound):
                    raise LibError(LibErrorKind.SHAPE, "SHAPE: the instance mentions a variable the statement binds")
            var deepest = _deepest_free(st, inner_bys, List[UInt32]())
            job.binder = binder
            job.inner = mapping
            if deepest != NONE:
                var outside = inner_locals.copy()
                outside.append(bound)
                var rest = _deepest_free(st, [body], outside)
                if rest != NONE and rest > deepest:
                    deepest = rest
                var key = String(mapping, ":", bound, ":", deepest)
                var slot = _mapping(st, m, key)
                if slot[1]:
                    var label = st.syntax[binder].label.copy()
                    var fresh = _rebind(st, label, _local_type(st, bound), st.syntax[binder].type_id,
                                        deepest, m.signature, internal=True)
                    m.binders[key] = (fresh, slot[0])
                job.binder = m.binders[key][0]
                if shadowed or _mentions(st, body, bound):
                    job.inner = slot[0]
                    # A sibling may reuse the binder and memo after its vectors were released.
                    m.locals[job.inner] = scope_locals^
                    m.locals[job.inner].append(bound)
                    m.bys[job.inner] = scope_bys^
                    m.bys[job.inner].append(job.binder)
            elif shadowed:
                var key = String(mapping, ":shadow:", bound)
                var slot = _mapping(st, m, key)
                if slot[1]:
                    m.binders[key] = (-1, slot[0])
                job.inner = slot[0]
                for i in range(len(scope_locals)):
                    if scope_locals[i] != bound:
                        m.locals[job.inner].append(scope_locals[i])
                        m.bys[job.inner].append(scope_bys[i])
            jobs.append(job)
            jobs.append(_SubstituteJob(body, job.inner, False, -1, job.inner))
        else:
            var children = _syntax_children(st.syntax[current])
            jobs.append(job)
            for i in range(len(children) - 1, -1, -1):
                jobs.append(_SubstituteJob(children[i], mapping, False, -1, mapping))
    return m.rows[at][row]


struct _CanonPath(Movable):
    var terminal: Bool
    var edges: Dict[Int, Int]

    def __init__(out self):
        self.terminal = False
        self.edges = Dict[Int, Int]()


@fieldwise_init
struct _CanonFrame(Movable):
    var node: UInt32
    var path: Int
    var env: Int
    var raw_children: List[UInt32]
    var children: List[UInt32]
    var type_count: Int
    var next: Int
    var binder_local: UInt32
    var child_env: Int


def _collect_definition_args(mut st: _DagState, rows: List[Int]) raises LibError -> List[_DagTypeArgument]:
    var any_dep = False
    for r in rows:
        if r >= 0 and st.syntax[r].definition_dependencies:
            any_dep = True
            break
    var out = List[_DagTypeArgument]()
    if not any_dep:
        return out^
    st.fmt_charge(1)
    var todo = List[Int]()
    for r in rows:
        if r >= 0 and st.syntax[r].definition_dependencies:
            todo.append(r)
    var seen = Dict[Int, Bool]()
    var seen_args = Dict[UInt64, Bool]()
    while len(todo):
        var row = todo.pop()
        if row in seen:
            continue
        st.fmt_charge(1)
        seen[row] = True
        var actual = st.syntax[row].definition_args.copy()
        if actual:
            st.fmt_charge(UInt64(len(actual.value()[])))
            for argument in actual.value()[]:
                var key = (UInt64(argument.row) << 32) | UInt64(argument.generation)
                if key not in seen_args:
                    seen_args[key] = True
                    out.append(argument)
        st.fmt_charge(UInt64(len(st.syntax[row].args)) + 2)
        var function = st.syntax[row].function
        if function >= 0 and st.syntax[function].definition_dependencies:
            todo.append(function)
        var binder = st.syntax[row].binder
        if binder >= 0 and st.syntax[binder].definition_dependencies:
            todo.append(binder)
        for child in st.syntax[row].args:
            if st.syntax[child].definition_dependencies:
                todo.append(child)
    return out^


def _attach_definition_args(mut st: _DagState, row: Int, var args: List[_DagTypeArgument]):
    if len(args) == 0:
        return
    st.definition_arguments += UInt64(len(args))
    st.syntax[row].definition_dependencies = True
    st.syntax[row].definition_args = ArcPointer(args^)


struct _NodeUsableVisitor[vo: ImmOrigin, lo: ImmOrigin, bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var limits: Pointer[Dict[UInt32, UInt32], Self.lo]
    var budget: Pointer[Budget, Self.bo]
    var frame_ctx: UInt32
    var depth: UInt32

    def __init__(
        out self,
        view: Pointer[DagView, Self.vo],
        limits: Pointer[Dict[UInt32, UInt32], Self.lo],
        budget: Pointer[Budget, Self.bo],
        frame_ctx: UInt32,
        depth: UInt32,
    ):
        self.view = view
        self.limits = limits
        self.budget = budget
        self.frame_ctx = frame_ctx
        self.depth = depth

    def visit(mut self, n: UInt32) raises LibError -> Bool:
        _fmt_charge_budget(self.budget[], 1)
        var nr = self.view[].node(NodeId(n))
        var cls = self.view[].head_class(nr.head)
        if cls == K_LOCAL:
            var l = _payload_local(self.view[], nr.payload)
            if not l:
                raise LibError.from_kind(ErrorKind.SCOPE, "SCOPE: the term mentions an unknown local")
            var lf = self.view[].local_frame(l.value())
            if not lf:
                raise LibError.from_kind(ErrorKind.SCOPE, "SCOPE: the term mentions an unframed local")
            var ld = self.view[].context(lf.value()).depth
            var hops: UInt64 = 0
            if ld > self.depth or self.view[].ancestor_at(CtxId(self.frame_ctx), ld, hops).index != lf.value().index:
                _fmt_charge_budget(self.budget[], hops)
                raise LibError.from_kind(ErrorKind.SCOPE, "SCOPE: the term mentions a variable outside the frame")
            _fmt_charge_budget(self.budget[], hops)
            return False
        var d = self.view[].head(nr.head).decl
        if d != NONE:
            var dr = self.view[].decl(DeclId(d))
            var lim = self.limits[].get(dr.segment.index)
            if not lim or dr.position > lim.value():
                raise LibError(LibErrorKind.SHAPE, "SHAPE: authored expression mentions a declaration outside the frame")
        _fmt_charge_budget(self.budget[], UInt64(nr.arity))
        return True


def _node_usable_at_frame(mut st: _DagState, frame_ctx: UInt32, root: UInt32) raises LibError:
    var view = st.ws[][].verified_view()
    var ctx_row = view.context(CtxId(frame_ctx))
    var depth = ctx_row.depth
    var theory = ctx_row.theory
    var t_count = view.theory_count(theory)
    st.fmt_charge(UInt64(t_count) + 2)
    var limits = Dict[UInt32, UInt32]()
    for i in range(t_count):
        var entry = view.theory_entry(theory, i)
        limits[entry[0].index] = entry[1]
    var graph = _DagNodeGraphView(Pointer(to=view))
    var visitor = _NodeUsableVisitor(Pointer(to=view), Pointer(to=limits), Pointer(to=st.budget), frame_ctx, depth)
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, root, visitor, scratch)


def _rebuild_apply(mut st: _DagState, sig: UInt32, children: List[UInt32]) raises LibError -> UInt32:
    st.fmt_charge(UInt64(len(children)))
    var res = UInt64(children[0])
    for i in range(1, len(children)):
        res = st.engine.application(res, UInt64(children[i]), st.work, sig)
    return UInt32(res)


def _rebuild_constant(mut st: _DagState, sig: UInt32, head: UInt32, children: List[UInt32],
                      type_count: Int) raises LibError -> UInt32:
    var n_terms = len(children) - type_count
    st.fmt_charge(UInt64(len(children)) + 2)
    var type_args = List[UInt64](capacity=type_count)
    for i in range(type_count):
        type_args.append(UInt64(children[i]))
    var inst = st.engine.instance(UInt64(head), Span(type_args), st.work)
    if n_terms == 0:
        return UInt32(inst)
    if n_terms >= 3:
        # Distinguish an ACU spine (op : C -> C -> C applied to >=3 operands of type C) from a >=3-arg function.
        # In simply typed HOL, C != C -> R for every finite type C, so this check is exact.
        var inst_type = UInt32(st.engine.term_type(inst, st.work, sig))
        var view = st.engine.w[].view()
        var arrow = view.core().arrow
        var nr1 = view.node(NodeId(inst_type))
        if nr1.head.index == arrow and nr1.arity == 2:
            var c = view.child(NodeId(inst_type), 0).index
            var rest = view.child(NodeId(inst_type), 1).index
            var nr2 = view.node(NodeId(rest))
            if (nr2.head.index == arrow and nr2.arity == 2
                    and view.child(NodeId(rest), 0).index == c and view.child(NodeId(rest), 1).index == c):
                var arg2_type = UInt32(st.engine.term_type(UInt64(children[type_count + 2]), st.work, sig))
                if arg2_type == c:
                    var res = st.engine.application(
                        st.engine.application(inst, UInt64(children[type_count]), st.work, sig),
                        UInt64(children[type_count + 1]), st.work, sig)
                    for i in range(type_count + 2, len(children)):
                        res = st.engine.application(
                            st.engine.application(inst, res, st.work, sig),
                            UInt64(children[i]), st.work, sig)
                    return UInt32(res)
    var res = inst
    for i in range(type_count, len(children)):
        res = st.engine.application(res, UInt64(children[i]), st.work, sig)
    return UInt32(res)


def _open_raw(mut st: _DagState, sig: UInt32, root: UInt32, env: Int,
              mut env_frames: List[UInt32], mut env_locals: List[List[UInt32]],
              mut env_opened: List[Dict[UInt32, UInt32]]) raises LibError -> UInt32:
    if len(env_locals[env]) == 0:
        return root
    st.fmt_charge(1)
    if st.engine.w[].view().node(NodeId(root)).loose == 0:
        return root
    var known = env_opened[env].get(root)
    if known:
        return known.value()
    var pending: List[Tuple[UInt32, Int, Bool, UInt32, Int]] = [(root, env, False, NONE, -1)]
    while len(pending):
        var item = pending.pop()
        var n = item[0]
        var e = item[1]
        if n in env_opened[e]:
            continue
        st.fmt_charge(1)
        if not item[2]:
            var view = st.engine.w[].view()
            var nr = view.node(NodeId(n))
            if nr.loose == 0:
                env_opened[e][n] = n
                continue
            var cls = view.head_class(nr.head)
            if cls == K_BOUND:
                var idx = Int(nr.payload)
                var depth = len(env_locals[e])
                if idx >= depth:
                    raise LibError(LibErrorKind.SHAPE, "SHAPE: loose bound variable outside binder depth")
                env_opened[e][n] = env_locals[e][depth - 1 - idx]
                continue
            if cls == K_LAMBDA:
                var type_node = view.child(NodeId(n), 0).index
                var body_node = view.child(NodeId(n), 1).index
                var fx = st.engine.nd_fix(env_frames[e], _pool(st, "·pos"), UInt64(type_node), st.work)
                var l_node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
                var child_e = len(env_frames)
                st.fmt_charge(UInt64(len(env_locals[e])) + 4)
                env_frames.append(fx[1])
                var next_locals = env_locals[e].copy()
                next_locals.append(l_node)
                env_locals.append(next_locals^)
                env_opened.append(Dict[UInt32, UInt32]())
                pending.append((n, e, True, fx[0], child_e))
                pending.append((body_node, child_e, False, NONE, -1))
                continue
            if cls == K_APPLY or cls == K_CONSTANT:
                var m = 0 if cls == K_APPLY else st.engine.instance_arity(UInt64(nr.head.index), st.work)
                st.fmt_charge(UInt64(nr.arity) + 2)
                pending.append((n, e, True, NONE, m))
                var v2 = st.engine.w[].view()
                for i in range(Int(nr.arity) - 1, m - 1, -1):
                    var ch = v2.child(NodeId(n), i).index
                    if v2.node(NodeId(ch)).loose > 0:
                        pending.append((ch, e, False, NONE, -1))
                continue
            raise LibError(LibErrorKind.SHAPE, "SHAPE: positional replacement through let or non-term syntax is unsupported")
        var view = st.engine.w[].view()
        var nr = view.node(NodeId(n))
        var cls = view.head_class(nr.head)
        if cls == K_LAMBDA:
            var body_node = view.child(NodeId(n), 1).index
            var closed_body = env_opened[item[4]][body_node] if body_node in env_opened[item[4]] else body_node
            env_opened[e][n] = UInt32(st.engine.abstraction(UInt64(item[3]), UInt64(closed_body), st.work, sig))
        else:
            var m = item[4]
            st.fmt_charge(UInt64(nr.arity) + 1)
            var children = List[UInt32](capacity=Int(nr.arity))
            for i in range(Int(nr.arity)):
                var ch = view.child(NodeId(n), i).index
                if i < m:
                    children.append(ch)
                else:
                    children.append(env_opened[e][ch] if ch in env_opened[e] else ch)
            if cls == K_APPLY:
                env_opened[e][n] = _rebuild_apply(st, sig, children)
            else:
                env_opened[e][n] = _rebuild_constant(st, sig, nr.head.index, children, m)
    return env_opened[env][root]


def _canon_replace_positions(mut st: _DagState, frame_ctx: UInt32, sig: UInt32, source_node: UInt32,
                             original_node: UInt32, replacement_node: UInt32,
                             positions: List[List[Int]]) raises LibError -> UInt32:
    st.fmt_charge(UInt64(len(positions)) + 2)
    var paths = List[_CanonPath]()
    paths.append(_CanonPath())
    for path in positions:
        st.fmt_charge(1)
        var at = 0
        for slot in path:
            st.fmt_charge(1)
            if slot < 0 or paths[at].terminal:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: negative or overlapping rewrite positions")
            var next = paths[at].edges.get(slot)
            if next:
                at = next.value()
            else:
                var index = len(paths)
                paths[at].edges[slot] = index
                paths.append(_CanonPath())
                at = index
        if paths[at].terminal or len(paths[at].edges) > 0:
            raise LibError(LibErrorKind.SHAPE, "SHAPE: duplicate or overlapping rewrite positions")
        paths[at].terminal = True
    if len(positions) == 0:
        return source_node
    var env_frames: List[UInt32] = [frame_ctx]
    var env_locals: List[List[UInt32]] = [List[UInt32]()]
    var env_opened: List[Dict[UInt32, UInt32]] = [Dict[UInt32, UInt32]()]
    var stack = List[_CanonFrame]()
    stack.append(_CanonFrame(source_node, 0, 0, List[UInt32](), List[UInt32](), 0, -1, NONE, -1))
    var result = source_node
    while len(stack):
        st.fmt_charge(1)
        var top = len(stack) - 1
        var mark = stack[top].path
        var env = stack[top].env
        if stack[top].next < 0:
            if paths[mark].terminal:
                if stack[top].node != original_node:
                    raise LibError(LibErrorKind.SHAPE, "SHAPE: a selected occurrence differs from the original term")
                result = replacement_node
                _ = stack.pop()
                if len(stack):
                    var parent = len(stack) - 1
                    stack[parent].children[stack[parent].next - 1] = result
                continue
            var view = st.engine.w[].view()
            var nr = view.node(NodeId(stack[top].node))
            var cls = view.head_class(nr.head)
            var type_count: Int
            if cls == K_LAMBDA:
                type_count = 1
            elif cls == K_APPLY:
                type_count = 0
            elif cls == K_CONSTANT:
                type_count = st.engine.instance_arity(UInt64(nr.head.index), st.work)
            elif cls == K_LOCAL or cls == K_BOUND or cls == K_LITERAL:
                type_count = 0
            elif cls == K_LET:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: positional replacement through let is unsupported")
            else:
                raise LibError(LibErrorKind.SHAPE, "SHAPE: a position selects type or sort syntax")
            view = st.engine.w[].view()
            st.fmt_charge(UInt64(nr.arity) + UInt64(len(paths[mark].edges)) + 1)
            var raw_children = List[UInt32](capacity=Int(nr.arity))
            for i in range(Int(nr.arity)):
                raw_children.append(view.child(NodeId(stack[top].node), i).index)
            for item in paths[mark].edges.items():
                var slot = item.key
                if slot < 0 or slot >= len(raw_children):
                    raise LibError(LibErrorKind.SHAPE, "SHAPE: a position is outside the term arguments")
                if slot < type_count:
                    raise LibError(LibErrorKind.SHAPE, "SHAPE: a position selects type or sort syntax")
            stack[top].children = raw_children.copy()
            stack[top].raw_children = raw_children^
            stack[top].type_count = type_count
            stack[top].next = type_count
            if cls == K_LAMBDA:
                var type_node = stack[top].raw_children[0]
                var fx = st.engine.nd_fix(env_frames[env], _pool(st, "·pos"), UInt64(type_node), st.work)
                var l_node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
                var child_e = len(env_frames)
                st.fmt_charge(UInt64(len(env_locals[env])) + 4)
                env_frames.append(fx[1])
                var next_locals = env_locals[env].copy()
                next_locals.append(l_node)
                env_locals.append(next_locals^)
                env_opened.append(Dict[UInt32, UInt32]())
                stack[top].binder_local = fx[0]
                stack[top].child_env = child_e
        var slot = stack[top].next
        if slot < len(stack[top].raw_children):
            stack[top].next += 1
            var selected = paths[mark].edges.get(slot)
            if selected:
                var c_env = stack[top].child_env if stack[top].binder_local != NONE else env
                var child_node = stack[top].raw_children[slot]
                stack.append(_CanonFrame(child_node, selected.value(), c_env, List[UInt32](), List[UInt32](), 0, -1, NONE, -1))
            else:
                var raw_child = stack[top].raw_children[slot]
                stack[top].children[slot] = _open_raw(st, sig, raw_child, env, env_frames, env_locals, env_opened)
            continue
        var frame = stack.pop()
        var view = st.engine.w[].view()
        var nr = view.node(NodeId(frame.node))
        var cls = view.head_class(nr.head)
        if cls == K_LAMBDA:
            result = UInt32(st.engine.abstraction(UInt64(frame.binder_local), UInt64(frame.children[1]), st.work, sig))
        elif cls == K_APPLY:
            result = _rebuild_apply(st, sig, frame.children)
        else:
            result = _rebuild_constant(st, sig, nr.head.index, frame.children, frame.type_count)
        if len(stack):
            var parent = len(stack) - 1
            stack[parent].children[stack[parent].next - 1] = result
    return result


def _rebase_type_context(mut st: _DagState, context: UInt32, selected: UInt32) raises LibError -> UInt32:
    # Keep a lexical chain while selecting an authenticated destination theory for type substitution.
    var view = st.engine.w[].view()
    var row = view.context(CtxId(context))
    var theory = view.context(CtxId(selected)).theory
    if row.theory == theory:
        return context
    var parent = row.parent if context != 0 and row.entry_kind == 0 else CtxId(context)
    return st.engine.w[].intern_context(parent, theory, row.sorts).index


struct _TypeSubst(Movable):
    # A type substitution ᾱ ↦ τ̄ over authored syntax (`_substitute_types`): the variables as tvar nodes (matched by
    # node identity, a sort being part of the node), their values as authored type rows, and the memos of one call.
    var signature: UInt32
    var frame: UInt32
    var replacements: Dict[UInt32, Int]
    var nodes: Dict[Int, UInt32]
    var type_rows: Dict[Int, Int]
    var rows: Dict[Tuple[Int, Int], Int]
    var locals: Dict[Int, Int]
    var env: Int
    var next_env: Int

    def __init__(out self, signature: UInt32 = NONE, frame: UInt32 = NONE):
        self.signature = signature
        self.frame = frame
        self.replacements = Dict[UInt32, Int]()
        self.nodes = Dict[Int, UInt32]()
        self.type_rows = Dict[Int, Int]()
        self.rows = Dict[Tuple[Int, Int], Int]()
        self.locals = Dict[Int, Int]()
        self.env = 0
        self.next_env = 0


def _type_substitution(alphas: List[UInt32], taus: List[Int], mut budget: Budget) raises LibError -> _TypeSubst:
    if len(alphas) != len(taus):
        raise LibError(LibErrorKind.SHAPE, "SHAPE: a type substitution with another number of values than variables")
    budget.charge(UInt64(len(alphas)))
    var sub = _TypeSubst()
    for i in range(len(alphas)):
        sub.replacements[alphas[i]] = taus[i]
    return sub^


def _substitute_types(mut st: _DagState, row: Int, alphas: List[UInt32], taus: List[Int]) raises LibError -> Int:
    """The authored expression `row` with the type variables `alphas` replaced by the types `taus` (Definition Q-8).

    Rebuilt so that every row's node is the instance's (Definition Q-8's θ on terms), for a generic fact used at
    types. `alphas` are tvar nodes in the fact's parameter order: the type variables of its statement in order of
    first occurrence (Definition S-3), or, for an instance definition, of its type arguments; `taus` are authored
    type rows, one each. Rows and types are shared: one call memoizes each distinct authored row, type row and type
    node, charging the session's allowance one unit each, so the work is linear in them (G3). A type row keeps its
    labels, so `pointed_list(N)` and arrows print as authored; an untouched subtree is its own row. A bound variable
    whose type mentions some α is made again at its new type, with its name, and the body's occurrences follow it; a
    constant's instance `c[ρ̄]` is made again at `ρ̄[τ̄/ᾱ]` and typed by the engine. Typing does not check sorts: a
    τ outside a parameter's sort is refused by the row that applies θ (`inst` or `use`, which check admissibility,
    Definition Y-11), never by the authored rebuild. A free fixed local whose type mentions some α cannot be
    retyped: `SHAPE`. The caller holds the marks, settles and rolls back; nothing is settled here.

    Args:
        st: The session's state.
        row: The authored expression.
        alphas: The type variables, as nodes.
        taus: Their values, as authored type rows.

    Returns:
        The instance's authored row.

    Raises:
        Error: `SHAPE` for a free fixed local of a substituted type, another number of values than variables, or an
            authored form the session cannot instantiate; what the engine raises (`LIMIT`).
    """
    var sub = _type_substitution(alphas, taus, st.budget)
    return _subst_row(st, row, sub)


def _subst_type_node(mut st: _DagState, node: UInt32, mut sub: _TypeSubst) raises LibError -> UInt32:
    var jobs: List[Tuple[UInt32, Bool]] = [(node, False)]
    while len(jobs):
        var job = jobs.pop()
        var current = job[0]
        if Int(current) in sub.nodes:
            continue
        if not job[1]:
            st.budget.charge(1)
        var view = st.engine.w[].view()
        var r = view.node(NodeId(current))
        var children = List[NodeId]()
        if job[1]:
            view.children(NodeId(current), children)
            var args = List[UInt64]()
            var same = True
            for c in children:
                var mapped = sub.nodes[Int(c.index)]
                same = same and mapped == c.index
                args.append(UInt64(mapped))
            sub.nodes[Int(current)] = current if same else UInt32(st.engine.type_application(UInt64(r.head.index), Span(args), st.work))
            continue
        var hit = sub.replacements.get(current)
        if hit:
            sub.nodes[Int(current)] = st.types[hit.value()].node
        elif view.head_class(r.head) == K_TYPE_CONSTRUCTOR and r.arity > 0:
            view.children(NodeId(current), children)
            jobs.append((current, True))
            for i in range(len(children) - 1, -1, -1):
                jobs.append((children[i].index, False))
        else:
            sub.nodes[Int(current)] = current
    return sub.nodes[Int(node)]


def _subst_type_row(mut st: _DagState, trow: Int, mut sub: _TypeSubst) raises LibError -> Int:
    if trow < 0:
        return trow
    var jobs: List[Tuple[Int, Bool]] = [(trow, False)]
    while len(jobs):
        var job = jobs.pop()
        var current = job[0]
        if current in sub.type_rows:
            continue
        if not job[1]:
            st.budget.charge(1)
        var t = st.types[current].copy()
        if job[1]:
            var node = sub.nodes[Int(t.node)]
            if t.domain >= 0:
                st.types.append(_DagTypeSyntax(node, t.label.copy(), sub.type_rows[t.domain],
                                               sub.type_rows[t.codomain], List[Int]()))
            else:
                var args = List[Int]()
                for child in t.args:
                    args.append(sub.type_rows[child])
                st.types.append(_DagTypeSyntax(node, t.label.copy(), -1, -1, args^))
            sub.type_rows[current] = len(st.types) - 1
            continue
        var replacement = sub.replacements.get(t.node, current)
        if replacement != current:
            sub.type_rows[current] = replacement
            continue
        var node = _subst_type_node(st, t.node, sub)
        if node == t.node:
            sub.type_rows[current] = current
            continue
        jobs.append((current, True))
        if t.domain >= 0:
            jobs.append((t.codomain, False))
            jobs.append((t.domain, False))
        elif len(t.args):
            for i in range(len(t.args) - 1, -1, -1):
                jobs.append((t.args[i], False))
        else:
            raise LibError(LibErrorKind.SHAPE, "SHAPE: an authored type without its structure mentions a substituted variable")
    return sub.type_rows[trow]


def _subst_atom(mut st: _DagState, row: Int, mut sub: _TypeSubst) raises LibError -> Int:
    var x = st.syntax[row].copy()
    if x.local != NONE:
        var mapped = sub.locals.get(Int(x.local))
        if mapped:
            return mapped.value()
        var lt = _local_type(st, x.local)
        if _subst_type_node(st, lt, sub) != lt:
            raise LibError(LibErrorKind.SHAPE, "SHAPE: a fixed variable's type mentions a substituted type variable")
        return row
    # A constant's instance (a class predicate, TYPE[τ] and a parameter among them): its type children again.
    var view = st.engine.w[].view()
    var r = view.node(NodeId(x.node))
    if view.head_class(r.head) != K_CONSTANT or (r.arity == 0 and not x.definition_args):
        return row
    var children = List[NodeId]()
    var same = True
    for i in range(Int(r.arity)):
        var c = view.child(NodeId(x.node), i).index
        var c2 = _subst_type_node(st, c, sub)
        same = same and c2 == c
        children.append(NodeId(c2))
    var node = x.node
    if not same:
        node = st.engine.w[].intern_node(r.head, r.payload, Span(children), st.work).index
        _ = _node_type(st, node, sub.signature)
    var actual = x.definition_args.copy()
    if actual:
        var changed = False
        ref previous = actual.value()[]
        st.budget.charge(UInt64(len(previous)))
        var moved = List[_DagTypeArgument](capacity=len(previous))
        for argument in previous:
            _require_definition_argument(st, argument)
            var next_row = _subst_type_row(st, argument.row, sub)
            changed = changed or next_row != argument.row
            moved.append(_DagTypeArgument(next_row, st.epoch) if next_row != argument.row else argument)
        if changed:
            actual = ArcPointer(moved^)
            same = False
    if same:
        return row
    var new_row = _atom_row(st, node, x.label.copy(), _subst_type_row(st, x.type_id, sub), signature=sub.signature)
    if actual:
        st.definition_arguments += UInt64(len(actual.value()[]))
        st.syntax[new_row].definition_dependencies = True
    st.syntax[new_row].definition_args = actual^
    return new_row


@fieldwise_init
struct _TypeBinder(ImplicitlyCopyable):
    var binder: Int
    var local: Int
    var previous: Optional[Int]
    var environment: Int
    var inner: Int
    var rebound: Bool


def _prepare_type_binder(mut st: _DagState, row: Int, mut sub: _TypeSubst) raises LibError -> _TypeBinder:
    var x = st.syntax[row].copy()
    var binder = x.binder
    var b = st.syntax[binder].copy()
    var new_binder = binder
    var bt = _local_type(st, b.local)
    var nbt = _subst_type_node(st, bt, sub)
    # A binder of an unchanged type is made again too when some binder already was: every binder's variable lies
    # on a frame chain (a fix frame's, as `discharge` leaves a statement, or a bound variable's own), the ones made
    # again lie on another, and the engine refuses the two where they meet (SCOPE, DETAIL_CONTEXT): `∀x:α. ∀y:β. …`
    # at `[τ, β]` would keep `y` and make `x` again. A binder made again has the same node and text.
    var rebound = False
    var prev_env = sub.env
    var prev_local = sub.locals.get(Int(b.local))
    if nbt != bt or len(sub.locals) > 0:
        # Fixed under the deepest frame of the body's other locals when it has some (one chain, as `_rebind`),
        # else a bound variable.
        # Locals already re-made count as their replacements, not as the variables they replace.
        var exclude: List[UInt32] = [b.local]
        var replacements = List[Int]()
        for item in sub.locals.items():
            exclude.append(UInt32(item.key))
            replacements.append(item.value)
        var deepest = _deepest_free(st, [x.args[0]], exclude)
        var made = _deepest_free(st, replacements, List[UInt32]())
        if made != NONE and (deepest == NONE or made > deepest):
            deepest = made
        if sub.frame != NONE:
            deepest = sub.frame if deepest == NONE else _rebase_type_context(st, deepest, sub.frame)
        if deepest != NONE:
            new_binder = _rebind(st, b.label, nbt, _subst_type_row(st, b.type_id, sub), deepest, sub.signature,
                                 internal=True)
        else:
            # A new local of the image type through the engine's cache (D10's `variant_e`); the label stays.
            var local = UInt32(st.engine.variable(_variant_e(st, nbt, String("·r·", b.label)), UInt64(nbt),
                                                  st.work))
            var node = UInt32(st.engine.variable_term(UInt64(local), st.work))
            new_binder = _atom_row(st, node, b.label.copy(), _subst_type_row(st, b.type_id, sub), local, sub.signature)
        sub.locals[Int(b.local)] = new_binder
        sub.next_env += 1
        sub.env = sub.next_env
        rebound = True
    return _TypeBinder(new_binder, Int(b.local), prev_local, prev_env, sub.env, rebound)


def _restore_type_binder(mut sub: _TypeSubst, binding: _TypeBinder):
    if binding.rebound:
        sub.env = binding.environment
        if binding.previous:
            sub.locals[binding.local] = binding.previous.value()
        else:
            _ = sub.locals.pop(binding.local, -1)


@fieldwise_init
struct _TypeJob(ImplicitlyCopyable):
    var row: Int
    var environment: Int
    var after: Bool
    var binding: Optional[_TypeBinder]


def _subst_row(mut st: _DagState, row: Int, mut sub: _TypeSubst) raises LibError -> Int:
    var initial_env = sub.env
    var jobs: List[_TypeJob] = [_TypeJob(row, initial_env, False, None)]
    try:
        while len(jobs):
            var job = jobs.pop()
            var key = (job.row, job.environment)
            if key in sub.rows:
                continue
            if job.after:
                var children = List[Int]()
                if job.binding:
                    var binding = job.binding.value()
                    children.append(sub.rows.get((st.syntax[job.row].args[0], binding.inner)).value())
                    children.append(binding.binder)
                    _restore_type_binder(sub, binding)
                else:
                    for child in _syntax_children(st.syntax[job.row]):
                        children.append(sub.rows.get((child, job.environment)).value())
                sub.rows[key] = _rebuild_syntax(st, job.row, children, sub.signature)
                continue
            st.budget.charge(1)
            var form = st.syntax[job.row].form
            if form == 0:
                sub.rows[key] = _subst_atom(st, job.row, sub)
                continue
            job.after = True
            if form == 3 or form == 4 or form == 7:
                var binding = _prepare_type_binder(st, job.row, sub)
                job.binding = binding
                jobs.append(job)
                jobs.append(_TypeJob(st.syntax[job.row].args[0], binding.inner, False, None))
            else:
                var children = _syntax_children(st.syntax[job.row])
                jobs.append(job)
                for i in range(len(children) - 1, -1, -1):
                    jobs.append(_TypeJob(children[i], job.environment, False, None))
    except e:
        # Pending binder exits are in innermost-first order, including on a budget refusal (G9).
        while len(jobs):
            var job = jobs.pop()
            if job.after and job.binding:
                _restore_type_binder(sub, job.binding.value())
        raise e^
    return sub.rows.get((row, initial_env)).value()


def _first_tvars(mut st: _DagState, node: UInt32) raises LibError -> List[UInt32]:
    # A node's type variables in order of first occurrence (Definition S-3), as `type_params` walks it: pre-order, left
    # to right over every child, a shared node entered once, never a type variable's sort atoms; one unit each.
    var view = st.engine.w[].view()
    var tvar = view.core().tvar
    var seen = Dict[Int, Bool]()
    var out = List[UInt32]()
    var stack: List[UInt32] = [node]
    while len(stack):
        var n = stack.pop()
        if Int(n) in seen:
            continue
        seen[Int(n)] = True
        st.budget.charge(1)
        var r = view.node(NodeId(n))
        if r.head.index == tvar:
            out.append(n)
            continue
        for i in range(Int(r.arity) - 1, -1, -1):
            stack.append(view.child(NodeId(n), i).index)
    return out^


def _key_tvars(mut st: _DagState, node: UInt32) raises LibError -> List[UInt32]:
    # Public checker key order, with a bounded scratch and work paid on failure too (I-5, G3).
    var view = st.engine.producing_view()
    var scratch = Scratch(ScratchLimits(1 << 12, 1 << 24))
    scratch.steps = st.budget.remaining
    var out = List[UInt32]()
    try:
        var key = statement_key(view, scratch, st.engine.sig, UInt64(node))
        scratch.charge(UInt64(key.count))
        out.reserve(key.count)
        for i in range(key.count):
            out.append(UInt32(scratch.words[key.order_start + i]))
    except error:
        st.budget.charge(scratch.charged)
        if error.kind == RefusalKind.LIMIT:
            raise _classified_error(error, LibErrorKind.LIMIT, "reading statement key variables")
        raise _kernel_error("reading statement key variables: ", error)
    st.budget.charge(scratch.charged)
    return out^


def _citation_parameters(mut st: _DagState, stored_node: UInt32, authored_node: UInt32
                         ) raises LibError -> Tuple[List[UInt32], List[UInt32]]:
    # Pair checked and authored variables by key position (I-5). Each key/DAG walk charges its finite traversal.
    if stored_node == authored_node:
        var parameters = _first_tvars(st, stored_node)
        st.budget.charge(UInt64(len(parameters)))
        return (parameters.copy(), parameters^)
    var stored = _key_tvars(st, stored_node)
    var authored = _key_tvars(st, authored_node)
    if len(stored) != len(authored):
        raise LibError(LibErrorKind.KERNEL, "the stored and authored statements have different type headers")
    return (stored^, authored^)
