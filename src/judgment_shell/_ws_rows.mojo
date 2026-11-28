"""Row lookups and names over a `Session`'s state (ws_session.mojo): declaration and constant rows, recorded
binding-site locals and their reserved names, and the `TypeExpr` handle.
"""
from std.collections import Dict
from std.memory import ArcPointer
from termbank.dag import (
    CtxId, DagView, DECL_CONSTANT, DECL_DEFINITION, DECL_OVERLOADED_CONSTANT, DeclId, DSetId, HeadId, LocalId, NodeId,
    NONE, PoolId, ProofId, T_LOCAL, T_NODE, TheoryId,
)
from termbank.dag import K_LOCAL, RULE_DEFINE_CONST, RULE_TRANSPORT
from judgment_core import UNKNOWN
from ._authored_format import format_type
from .errors import _kernel_error, LibError, LibErrorKind
from ._ws_state import _DagTypeSyntax, _DagState, _DagSyntax, _decide_and_check_state, _fact_key, _failed


struct TypeExpr(ImplicitlyCopyable):
    """A type authored in a `Session`: its node and how its author built it; valid while its node is (G6)."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _row: Int

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, row: Int):
        """Internal; types come from session operations.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            row: Its authored-syntax row.
        """
        self._state = state.copy()
        self._generation = generation
        self._row = row

    def _check(self) raises LibError:
        _live(self._state, self._generation, self._state[].types[self._row].node)

    def node(self) raises LibError -> UInt32:
        """The type's node in the session's workspace.

        Returns:
            The node.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._state[].types[self._row].node

    def same_as(self, other: Self) raises LibError -> Bool:
        """Compare canonical type identity in its owning session.

        Args:
            other: The type to compare.

        Returns:
            True when both live handles name the same node in the same session.

        Raises:
            LibError: A stale handle on either side.
        """
        var lhs = self.node()
        var rhs = other.node()
        return Pointer(to=self._state[]) == Pointer(to=other._state[]) and lhs == rhs

    def format(self) raises LibError -> String:
        """The type as authored: arrows to the right, constructors' arguments delimited.

        Returns:
            The text.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT` when the allowance runs out.
        """
        self._check()
        return format_type(self._state[], self._row)


def _same(a: ArcPointer[_DagState], b: ArcPointer[_DagState]) raises LibError:
    # One session: one state. A fork shares the bank and the snapshot, yet its handles are foreign (as `Session.fork`).
    if Pointer(to=a[]) != Pointer(to=b[]):
        raise LibError(LibErrorKind.WRONG_KERNEL, "objects belong to different sessions")


def _live(state: ArcPointer[_DagState], generation: UInt32, node: UInt32) raises LibError:
    var ok: Bool
    try:
        ok = state[].valid(generation, T_NODE, node)
    except e:
        raise _kernel_error("reading the session's workspace: ", e)
    if not ok:
        raise LibError(LibErrorKind.KERNEL, "stale handle (G6): its row was truncated or is not verified")


def _predicate_row(mut st: _DagState, name: String, tau: UInt32) raises LibError -> Int:
    # The class predicate `class.c` at the type τ, an atom (its head is the class's part 1).
    var label = String("class.", name)
    var pred = st.engine.constant(_pool(st, label), st.work)
    if pred & UNKNOWN != 0:
        raise LibError(LibErrorKind.KERNEL, String("no predicate for the class ", name))
    var pred_at = st.engine.w[].intern_node(HeadId(UInt32(pred)), 0, Span([NodeId(tau)]), st.work).index
    return _atom_row(st, pred_at, label^)


def _class_definition_row(mut st: _DagState, decl: UInt32, name: String) raises LibError -> UInt32:
    # The class predicate's defining row, `defineConst [d, 1]` (Definition Y-8), once the engine records it as
    # `definitionThm` of the predicate does.
    var pred = st.engine.constant(_pool(st, String("class.", name)), st.work)
    if pred & UNKNOWN != 0:
        raise LibError(LibErrorKind.KERNEL, String("no predicate for the class ", name))
    _ = st.engine.definition_theorem(pred, st.work)
    return UInt32(st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(decl), 1], st.work))


def _at_base(mut st: _DagState, proof: UInt32) raises LibError -> UInt32:
    # A closed row moved to the session's base frame (`transport`, Theorem D-5) when the engine made it at another (a
    # declaration's row is made at the engine's top): steps the session derives under its base frame combine with it.
    var base = _base_context(st)
    if st.engine.w[].view().proof(ProofId(proof)).context.index == base:
        return proof
    return UInt32(st.engine.nd_row(RULE_TRANSPORT, [UInt64(proof), UInt64(base), 0, 0], st.work))


def _token_row(mut st: _DagState, kind: Int) raises LibError -> Int:
    # τ's token `TYPE[τ] : itself(τ)` (Definition Y-7), an atom.
    var tau = st.types[kind].node
    var itself_op = st.engine.type_operator(_pool(st, "core.itself"), st.work)
    var itself = st.engine.type_application(itself_op, [UInt64(tau)], st.work)
    var token = UInt32(st.engine.constant_term(st.engine.constant(_pool(st, "core.TYPE"), st.work), itself, st.work))
    return _atom_row(st, token, String("TYPE[", format_type(st, kind), "]"))


def _local_type(mut st: _DagState, local: UInt32) raises LibError -> UInt32:
    # A local's type, a node.
    return st.engine.w[].view().local(LocalId(local)).type.index


def _predicate_domain(mut st: _DagState, node: UInt32) raises LibError -> UInt32:
    # A predicate's domain σ when the node's type is σ → Prop; NONE otherwise.
    var t = _node_type(st, node)
    var view = st.engine.w[].view()
    var row = view.node(NodeId(t))
    if row.arity != 2:
        return NONE
    var domain = view.child(NodeId(t), 0).index
    var codomain = view.child(NodeId(t), 1).index
    if codomain != view.core().prop or _arrow_node(st, domain, codomain) != t:
        return NONE
    return domain


def _overloaded_shape(mut st: _DagState, node: UInt32) raises LibError -> Tuple[Bool, Int, Bool, UInt32]:
    # For an instance definition: whether the node's head is an overloaded constant's, its parameter count, whether
    # the node is the constant at its declared type (its children the declaration's parameters, operands 3 on), and
    # its head.
    var view = st.engine.w[].view()
    var row = view.node(NodeId(node))
    var d = view.head(row.head).decl
    if d == NONE or view.decl_kind(DeclId(d)) != DECL_OVERLOADED_CONSTANT:
        return (False, 0, False, row.head.index)
    var params = Int(view.decl_operand(DeclId(d), 2))
    var declared = Int(row.arity) == params
    if declared:
        for i in range(params):
            if view.child(NodeId(node), i).index != view.decl_operand(DeclId(d), 3 + i):
                declared = False
    return (True, params, declared, row.head.index)


def _constant_instance(mut st: _DagState, name: String, type_args: List[UInt32]) raises LibError -> UInt32:
    """A constant's instance `c[τ̄]` as a bank node, typed by the engine; no authored syntax, no rollback.

    The node is the constant's head over the type arguments, its leading
    children in its declaration's parameter order. Typing does not check
    sorts: a row that uses the instance does (admissibility, Definition
    Y-11). The caller takes marks
    first and truncates to them on failure, as an operation does (G9).

    Args:
        st: The session's state.
        name: The constant's name.
        type_args: Its type parameters' instances, as type nodes of the session.

    Returns:
        The instance's node.

    Raises:
        LibError: `NO_MATCH` for an unknown name; `UNSUPPORTED` for a declaration other than a plain or defined
            constant; `SHAPE` for another number of type arguments; `KERNEL` for an instance the engine refuses;
            `LIMIT`.
    """
    var failure = LibErrorKind.KERNEL
    try:
        var c = st.engine.constant(_pool(st, name), st.work)
        if c & UNKNOWN != 0:
            failure = LibErrorKind.NO_MATCH
            raise LibError(LibErrorKind.KERNEL, String("no constant named ", name))
        var view = st.engine.w[].view()
        var d = view.head(HeadId(UInt32(c))).decl
        var k = view.decl_kind(DeclId(d)) if d != NONE else UInt8(0)
        var params: UInt32
        if k == DECL_CONSTANT or k == DECL_OVERLOADED_CONSTANT:
            params = view.decl_operand(DeclId(d), 2)
        elif k == DECL_DEFINITION:
            params = view.decl_operand(DeclId(d), 4)
        else:
            failure = LibErrorKind.UNSUPPORTED
            raise LibError(LibErrorKind.KERNEL, String("the constant ", name, " is not a plain, overloaded or defined constant"))
        if Int(params) != len(type_args):
            failure = LibErrorKind.SHAPE
            raise LibError(LibErrorKind.KERNEL, String("the constant ", name, " takes ", params, " type arguments, not ", len(type_args)))
        var children = List[NodeId]()
        for t in type_args:
            children.append(NodeId(t))
        var node = st.engine.w[].intern_node(HeadId(UInt32(c)), 0, Span(children), st.work).index
        _ = _node_type(st, node)
        return node
    except e:
        raise _failed(st, e, String("the constant ", name, " at type arguments: ", e), failure)


def _declaration_header(mut st: _DagState, decl: UInt32, part: UInt32 = 0) raises LibError -> List[UInt32]:
    var key = _fact_key(decl, part)
    var size = st.tables.header_params.arity(key)
    st.fmt_charge(UInt64(size) + 1)
    var header = st.tables.header_params.get(key)
    return header.take()


def _has_local(mut st: _DagState, node: UInt32) raises LibError -> Bool:
    # Whether a node mentions a local: a walk over its distinct nodes, charged one unit each.
    var view = st.engine.w[].view()
    var local = view.core().local
    var seen = Dict[Int, Bool]()
    var stack: List[UInt32] = [node]
    while len(stack):
        var n = stack.pop()
        if Int(n) in seen:
            continue
        seen[Int(n)] = True
        st.budget.charge(1)
        var row = view.node(NodeId(n))
        if row.head.index == local:
            return True
        for i in range(Int(row.arity)):
            stack.append(view.child(NodeId(n), i).index)
    return False


def _authored_has_free_local(mut st: _DagState, root_row: Int) raises LibError -> Bool:
    # Whether an authored expression has any free local, including computationally erased operands (e.g. `local**0`).
    return len(_free_locals(st, root_row)) > 0


def _free_locals(mut st: _DagState, root_row: Int) raises LibError -> List[UInt32]:
    # The free locals of an authored expression, ascending: an atom's own local or, for an opaque atom, every local
    # of its checked term (erased operands included); a binder's body's less its variable; a compound's children's
    # together. Each distinct row is computed once from its children's, so a row shared under many binders is not
    # revisited per path: one unit per row and its edges, one per local merged (G3).
    var memo = Dict[Int, List[UInt32]]()
    var expanded = Dict[Int, Bool]()
    var stack: List[Int] = [root_row]
    while len(stack):
        var row = stack[len(stack) - 1]
        if row in memo:
            _ = stack.pop()
            continue
        var form = st.syntax[row].form
        var children = List[Int]()
        if form == 3 or form == 4 or form == 7:
            children.append(st.syntax[row].args[0])
        elif form != 0:
            if st.syntax[row].function >= 0:
                children.append(st.syntax[row].function)
            for child in st.syntax[row].args:
                children.append(child)
        if row not in expanded:
            expanded[row] = True
            st.fmt_charge(UInt64(len(children)) + 1)
            for child in children:
                if child not in memo:
                    stack.append(child)
            continue
        _ = stack.pop()
        var free = List[UInt32]()
        if form == 0:
            if st.syntax[row].local != NONE:
                free.append(st.syntax[row].local)
            else:
                var found = List[UInt32]()
                try:
                    _node_locals(st, st.syntax[row].node, found)
                except err:
                    raise _failed(st, err, String("reading the expression's variables: ", err))
                st.fmt_charge(UInt64(len(found)))
                sort(found)
                for l in found:
                    if len(free) == 0 or free[len(free) - 1] != l:
                        free.append(l)
        elif form == 3 or form == 4 or form == 7:
            var bound = st.syntax[st.syntax[row].binder].local
            var body = memo.get(children[0]).value().copy()
            st.fmt_charge(UInt64(len(body)))
            for l in body:
                if l != bound:
                    free.append(l)
        else:
            for child in children:
                var other = memo.get(child).value().copy()
                st.fmt_charge(UInt64(len(free) + len(other)))
                var merged = List[UInt32](capacity=len(free) + len(other))
                var a = 0
                var b = 0
                while a < len(free) or b < len(other):
                    if b == len(other) or (a < len(free) and free[a] < other[b]):
                        merged.append(free[a])
                        a += 1
                    elif a == len(free) or other[b] < free[a]:
                        merged.append(other[b])
                        b += 1
                    else:
                        merged.append(free[a])
                        a += 1
                        b += 1
                free = merged^
        memo[row] = free^
    return memo.get(root_row).value().copy()


def _decl_kind(mut st: _DagState, d: UInt32) raises LibError -> UInt8:
    # A declaration's kind, read through the engine's writer (rows it wrote included).
    return st.engine.w[].view().decl_kind(DeclId(d))


def _settle(mut st: _DagState) raises LibError:
    # Decide and check what the call wrote: its declarations and its nodes become verified, citable rows.
    _decide_and_check_state(st, False)


def _payload_local(view: DagView, payload: UInt64) -> Optional[LocalId]:
    # A local node's local: its payload is its `LOCAL` row id (TD1.7), none when it lies outside the view.
    if payload >= UInt64(view.count[T_LOCAL]()):
        return None
    return LocalId(UInt32(payload))


def _reserved(name: String) -> Bool:
    # D10: a name whose first character is U+00B7 (`·`) is reserved for the library's own variables.
    return name.startswith("·")


def _refuse_reserved(name: String) raises LibError:
    # `fix`, `bound_var`, the proof layer's names and `fresh_name` take no reserved name (D10, L1.6).
    if _reserved(name):
        raise LibError(LibErrorKind.SHAPE, String("the name ", name, " is reserved: it begins with ·"))


def _record_in(mut table: Dict[Int, Int], local: UInt32, row: Int):
    # A recorded variable's entry, keeping the least row that records the local (D11); none for a dropped local.
    if local == NONE:
        return
    var known = table.get(Int(local))
    if not known or row < known.value():
        table[Int(local)] = row


def _record(mut st: _DagState, local: UInt32, row: Int):
    # The session records a variable (D10): the local joins `R` of the frame it extends.
    _record_in(st.tables.recorded, local, row)


def _variant(mut st: _DagState, frame: UInt32, type: UInt32, base: String, avoid: Dict[Int, Int],
             recorded: Bool = False) raises LibError -> UInt64:
    # D10's `variant(F, τ, n, A)`: the `POOL` row of the first of `n`, `n′`, `n″`, … (`n` and `i` copies of U+2032)
    # such that no local of `A` has the binding site `(F, τ, that name)`. `A` is the session's recorded variables
    # (`recorded`, so `R(F)`) or `avoid` (a helper's `H(F)`). It reads `F`, `τ`, `n` and the keys of `A` only. Each
    # try is one index probe, charged; a taken name is a distinct local of `A`, so at most `|A| + 1` names are tried.
    var candidate = base.copy()
    while True:
        st.fmt_charge(UInt64(candidate.byte_length()) + 1)
        var pool = _pool(st, candidate)
        var found = st.engine.w[].view().lookup_local(CtxId(frame), NodeId(type), PoolId(UInt32(pool)))
        if not found:
            return pool
        var key = Int(found.value().index)
        if not ((key in st.tables.recorded) if recorded else (key in avoid)):
            return pool
        candidate += "′"


def _variant_r(mut st: _DagState, frame: UInt32, type: UInt32, base: String) raises LibError -> UInt64:
    # `variant(F, τ, n, R(F))`: the name under which the session fixes a variable it records (D10).
    return _variant(st, frame, type, base, Dict[Int, Int](), recorded=True)


def _variant_e(mut st: _DagState, type: UInt32, base: String) raises LibError -> UInt64:
    # D10's `variant_e(τ, n)`, the construction engine's: the `POOL` row of the first of `n`, `n′`, … that the engine's
    # `variable` cache does not hold for `τ` and that no local over the engine's top of type `τ` carries, so that
    # `variable` fixes a new local. The engine charges each try to the operation's allowance; the session pays for the
    # base name.
    st.fmt_charge(UInt64(base.byte_length()) + 1)
    return st.engine.variant_e(_pool(st, base), UInt64(type), st.work)


def _pool(mut st: _DagState, text: String) raises LibError -> UInt64:
    return UInt64(st.engine.w[].intern_bytes(text.as_bytes(), st.work).index)


def _arrow_node(mut st: _DagState, domain: UInt32, codomain: UInt32) raises LibError -> UInt32:
    var op = st.engine.type_operator(_pool(st, "->"), st.work)
    var args: List[UInt64] = [UInt64(domain), UInt64(codomain)]
    return UInt32(st.engine.type_application(op, Span(args), st.work))


comptime _CORE_NAMES: List[StaticString] = ["=", "Data.Bool./\\", "Data.Bool.\\/", "Data.Bool.==>", "Data.Bool.~", "Data.Bool.!",
                                             "Data.Bool.?", "core.iff"]


def _core_constant(mut st: _DagState, name: String, type: UInt32, signature: UInt32 = NONE) raises LibError -> UInt32:
    # The core's constant, by the head captured when the session opened, never by its name now.
    return UInt32(st.engine.constant_term(st.core_heads[name], UInt64(type), st.work, signature))


def _node_type(mut st: _DagState, node: UInt32, signature: UInt32 = NONE) raises LibError -> UInt32:
    return UInt32(st.engine.term_type(UInt64(node), st.work, signature))


def _atom_row(mut st: _DagState, node: UInt32, var label: String, type_id: Int = -1, local: UInt32 = NONE,
              signature: UInt32 = NONE, numeric: Bool = False) -> Int:
    var sig = st.engine.sig if signature == NONE else signature
    st.syntax.append(_DagSyntax(node, sig, label^, -1, List[Int](), 0, -1, type_id, local, None, False, numeric))
    return len(st.syntax) - 1


def _binary_syntax(mut st: _DagState, node: UInt32, signature: UInt32, head: UInt32, left: Int, right: Int,
                   var label: String) raises LibError -> Int:
    # The head atom and the two-argument application each store the label, even on a canonical bank hit.
    st.budget.charge(2 * UInt64(label.byte_length()) + 4)
    var function = _atom_row(st, head, label.copy(), signature=signature)
    st.syntax.append(_DagSyntax(node, signature, label^, function, [left, right], 2, -1, -1, NONE, None,
                               st.syntax[left].definition_dependencies or st.syntax[right].definition_dependencies,
                               False))
    return len(st.syntax) - 1


def _node_locals(mut st: _DagState, node: UInt32, mut out: List[UInt32]) raises LibError:
    # The locals inside a node, for an authored atom that stands for a whole subterm (`…`, a view's child): its row
    # names no local, yet its node may hold some, which a binder or a frame chain must see. One unit per node read.
    var view = st.engine.w[].view()
    var pending: List[UInt32] = [node]
    var seen = Dict[Int, Bool]()
    while len(pending) > 0:
        var n = pending.pop()
        if Int(n) in seen:
            continue
        seen[Int(n)] = True
        st.fmt_charge(1)
        var row = view.node(NodeId(n))
        if view.head_class(row.head) == K_LOCAL:
            var found = _payload_local(view, row.payload)
            if found:
                out.append(found.value().index)
            continue
        var kids = List[NodeId]()
        view.children(NodeId(n), kids)
        for k in kids:
            pending.append(k.index)


def _base_context(mut st: _DagState) raises LibError -> UInt32:
    # The empty frame rebased onto the current theory (an existing one is found), decided and checked; the empty
    # frame itself while the session's theory is still its own (nothing declared yet): a rebase to the frame's own
    # theory is not a frame the checker admits.
    if st.engine.w[].view().context(CtxId(0)).theory.index == st.engine.theory:
        return 0
    var c = st.engine.w[].intern_context(CtxId(0), TheoryId(st.engine.theory), DSetId(st.engine.no_sorts))
    _settle(st)
    return c.index


def _published_type(state: ArcPointer[_DagState], var syntax: _DagTypeSyntax) raises LibError -> TypeExpr:
    # Append authored metadata only after the operation's bank rows have been checked.
    state[].types.append(syntax^)
    return TypeExpr(state, state[].epoch, len(state[].types) - 1)
