"""Views of a `Session`'s terms and types: one layer each, binder opening and let values.

`TermView`, `TypeView`, `DeclInfo`, `HeadIndex`, `open_binder` and `let_value`, and the `dag_view`,
`dag_type_view` and `dag_declarations` functions that `_dag_public`'s `view`, `type_view` and `declarations` call.
The proof DAG is read here, inside judgment_shell, through termbank.dag; a
client reads a session's terms only through these views.

A view is one layer: it costs one unit of the caller's allowance and one per child it exposes, whatever the term's
size. A child is a session handle, valid as any other (G6): an atom of the session's authored syntax over the child's
node. Its `format` is the name of what it is — a constant's, a local's, a type variable's or a type constructor's —
or `…` for a composite child, which a further view reads.

A constant's spine `c[τ̄](ā)` with term arguments is an application of its instance `c[τ̄]` to them: the view
separates its function and term arguments. The instance is interned for the view, so a view may write rows. Like
every session operation it is atomic (G9): its rows are decided and checked before the view is returned, and a
failure truncates them.
"""
from .errors import _classified_error
from .errors import _is_limit
from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import Cases, GraphScratch, GraphVisitor, dag_visit_memoized

from termbank import Budget
from termbank.dag import (
    CtxId, DECL_ACU_OPERATOR, DECL_CLASS_RELATION, DECL_DEFINITION, DECL_LITERAL_KIND, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DagView, DeclId, HeadId, LocalId, NONE, NodeId, PoolId, T_DECL,
    T_HEAD, T_LOCAL, TABLES, TheoryId,
)
from termbank.dag import K_APPLY, K_CONSTANT, K_LAMBDA, K_LET, K_LITERAL, K_LOCAL, K_TVAR, K_TYPE_CONSTRUCTOR, LOCAL_FLAG
from judgment_core import LiteralValue

from .errors import LibError, LibErrorKind, _case, _kernel_error
from .errors import _charge
from ._dag_theory import DagTheory
from ._ws_state import _alive, _DagState, _DagTypeSyntax, _Marks, _pool_string, _rollback, _start, _failed
from ._ws_rows import TypeExpr, _DagNodeGraphView, _record, _refuse_reserved, _variant_r, _payload_local, _atom_row, _pool, _same, _settle
from ._ws_terms import _live_row
from ._ws_handles import Declaration, Expr, Frame, _FRAME_FIX
from .ws_session import Session


struct DagHead(ImplicitlyCopyable):
    """A checked constant or type-constructor head, retaining generated-part and owner identity."""
    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _head: UInt32
    var _decl: UInt32

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, head: UInt32, decl: UInt32):
        """Internal; inspection captures both rows at the originating generation.

        Args:
            state: Owning session state.
            generation: Original handle generation.
            head: Checked head row.
            decl: Its declaration row.
        """
        self._state = state.copy()
        self._generation = generation
        self._head = head
        self._decl = decl

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_HEAD, self._head)
        _live_row(self._state, self._generation, T_DECL, self._decl)

    def same_as(self, other: Self) raises LibError -> Bool:
        """Compare live heads, including generated parts of one declaration.

        Args:
            other: Another checked head from this session.

        Returns:
            Whether the head identities agree.

        Raises:
            LibError: WRONG_KERNEL for foreign owners or KERNEL for stale handles.
        """
        _same(self._state, other._state)
        self._check()
        other._check()
        return self._head == other._head

    def declaration(self, d: Session) raises LibError -> Declaration:
        """Read the checked declaration owning this head.

        Args:
            d: The owning session.

        Returns:
            A declaration handle retaining this head's generation.

        Raises:
            LibError: Ownership or stale-handle refusal.
        """
        _same(self._state, d._state)
        self._check()
        return Declaration(self._state, self._generation, self._decl)


struct DagLocal(ImplicitlyCopyable):
    """A checked local identity that remains generation-checked after its view is released."""
    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _local: UInt32

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, local: UInt32):
        """Internal; local identities come from term inspection.

        Args:
            state: Owning session state.
            generation: Original view generation.
            local: Checked local row.
        """
        self._state = state.copy()
        self._generation = generation
        self._local = local

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_LOCAL, self._local)

    def same_as(self, other: Self) raises LibError -> Bool:
        """Compare live local identities in one session.

        Args:
            other: The checked local to compare.

        Returns:
            Whether both handles name the same local.

        Raises:
            LibError: Ownership or stale-handle refusal.
        """
        _same(self._state, other._state)
        self._check()
        other._check()
        return self._local == other._local


comptime _Constant = Tuple[DagHead, List[TypeExpr]]
comptime _Apply = Tuple[Expr, List[Expr]]
comptime _Lambda = Tuple[TypeExpr, String]
comptime _Literal = Tuple[Declaration, Optional[LiteralValue]]
comptime _TermCases = Cases[_Constant, _Apply, _Lambda, TypeExpr, DagLocal, _Literal]
comptime _TermData = _TermCases.Subject
comptime _Variable = Tuple[String, List[Declaration]]
comptime _Arrow = Tuple[TypeExpr, TypeExpr]
comptime _TypeCases = Cases[_Variable, _Arrow, _Constant]
comptime _TypeData = _TypeCases.Subject


@fieldwise_init
struct TermView(Movable):
    """One layer of a session's term, as `TermView`: compare `kind()` with the tags before reading an accessor.

    An accessor for another variant raises `SHAPE`. Declarations are the session's `DECL` rows and locals its `LOCAL`
    rows, checked identities: the view keeps the workspace generation it was made at, and an accessor
    refuses (`KERNEL`, stale) once a row it names is gone, as a handle does (G6).
    """

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _data: _TermData
    comptime CONSTANT = UInt8(0)
    """The constant's declaration and its type arguments: an instance without term arguments."""
    comptime APPLY = UInt8(1)
    """The function and its term arguments, in canonical order; a constant's spine applies its instance."""
    comptime LAMBDA = UInt8(2)
    """The binder's type and a display hint, `x`; open the body with `open_binder`."""
    comptime LET = UInt8(3)
    """The bound value's type; read the value with `let_value` and open the body with `open_binder`."""
    comptime LOCAL = UInt8(4)
    """The local, by its row: identity, not its display name."""
    comptime LITERAL = UInt8(5)
    """The literal kind's declaration and the value read in the session's signature, if it reads one."""

    def kind(self) -> UInt8:
        """This view's variant tag.

        Returns:
            One of the named tags.
        """
        comptime assert _TermCases.count == 6 and _TermCases.Case[0] == _Constant and _TermCases.Case[5] == _Literal
        return UInt8(_TermCases.tag(self._data))

    def constant(self) raises LibError -> ref[self._data] Tuple[DagHead, List[TypeExpr]]:
        """The `CONSTANT` payload.

        Returns:
            The declaration and its type arguments.

        Raises:
            LibError: `SHAPE` for another variant; `KERNEL` once its declaration is stale.
        """
        ref k = _case[_Constant](self._data, "TermView.CONSTANT")
        k[0]._check()
        return k

    def constant_name(self, mut budget: Budget) raises LibError -> String:
        """The `CONSTANT` payload's declaration by name, as its `DECL` row names it: a constant at type arguments is
        a composite child, which `format`s as `…`, so a client names it by this instead, without reading storage.

        Args:
            budget: The caller's allowance: one unit and the name's bytes, charged before the name is read.

        Returns:
            The name; empty for an unnamed declaration (a specification's constants), as `dag_declarations` lists
            one. A declaration's later part (a type definition's abstraction or representation) answers its
            declaration's name.

        Raises:
            LibError: `SHAPE` for another variant; `KERNEL` once its declaration is stale (G6) or when the bank
                cannot be read; `LIMIT` on exhaustion.
        """
        var decl = self._constant_id()
        _charge(budget)
        var name: PoolId
        var length: Int
        try:
            var view = self._state[].ws[][].verified_view()
            name = view.decl(DeclId(decl)).name
            length = Int(view.pool_length(name)) if name.index != NONE else 0
        except err:
            raise _kernel_error("reading the declaration's name: ", err)
        if name.index == NONE:
            return String()
        var cost = UInt64(length)
        _charge(budget, cost)
        self._state[].fmt_charge(cost)
        try:
            return _pool_string(self._state[].ws[][].verified_view(), name)
        except err:
            raise _kernel_error("reading the declaration's name: ", err)

    def apply(self) raises LibError -> ref[self._data] Tuple[Expr, List[Expr]]:
        """The `APPLY` payload.

        Returns:
            The function and its term arguments.

        Raises:
            LibError: `SHAPE` for another variant.
        """
        return _case[_Apply](self._data, "TermView.APPLY")

    def lambda_(self) raises LibError -> ref[self._data] Tuple[TypeExpr, String]:
        """The `LAMBDA` payload.

        Returns:
            The binder's type and the display hint.

        Raises:
            LibError: `SHAPE` for another variant.
        """
        return _case[_Lambda](self._data, "TermView.LAMBDA")

    def let_(self) raises LibError -> TypeExpr:
        """The `LET` payload.

        Returns:
            The bound value's type.

        Raises:
            LibError: `SHAPE` for another variant.
        """
        return _case[TypeExpr](self._data, "TermView.LET")

    def local(self) raises LibError -> DagLocal:
        """The `LOCAL` payload.

        Returns:
            The checked local identity.

        Raises:
            LibError: `SHAPE` for another variant; `KERNEL` once the local is stale.
        """
        var l = _case[DagLocal](self._data, "TermView.LOCAL")
        l._check()
        return l

    def literal(self) raises LibError -> ref[self._data] Tuple[Declaration, Optional[LiteralValue]]:
        """The `LITERAL` payload.

        Returns:
            The kind's declaration and the value, if the session's signature reads one.

        Raises:
            LibError: `SHAPE` for another variant; `KERNEL` once the kind is stale.
        """
        ref k = _case[_Literal](self._data, "TermView.LITERAL")
        k[0]._check()
        return k

    def _constant_id(self) raises LibError -> UInt32:
        return self.constant()[0]._decl

    def _literal_id(self) raises LibError -> UInt32:
        return self.literal()[0]._decl

    def _local_id(self) raises LibError -> UInt32:
        return self.local()._local


@fieldwise_init
struct TypeView(Movable):
    """One layer of a session's type, as `TypeView`: compare `kind()` with the tags before reading an accessor.

    Its declaration ids are checked on every access, as `TermView`'s are (G6).
    """

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _data: _TypeData
    comptime VARIABLE = UInt8(0)
    """The name and the sort's classes, as stored: the minimal classes, in the bank's order (K2.8)."""
    comptime ARROW = UInt8(1)
    """The domain and the codomain."""
    comptime CONSTRUCTOR = UInt8(2)
    """The type constructor's declaration and its arguments."""

    def kind(self) -> UInt8:
        """This view's variant tag.

        Returns:
            One of the named tags.
        """
        comptime assert _TypeCases.count == 3 and _TypeCases.Case[0] == _Variable and _TypeCases.Case[2] == _Constant
        return UInt8(_TypeCases.tag(self._data))

    def variable(self) raises LibError -> ref[self._data] Tuple[String, List[Declaration]]:
        """The `VARIABLE` payload.

        Returns:
            The name and the sort's class declarations.

        Raises:
            LibError: `SHAPE` for another variant; `KERNEL` once a class is stale.
        """
        ref v = _case[_Variable](self._data, "TypeView.VARIABLE")
        for c in v[1]:
            c._check()
        return v

    def arrow(self) raises LibError -> ref[self._data] Tuple[TypeExpr, TypeExpr]:
        """The `ARROW` payload.

        Returns:
            The domain and the codomain.

        Raises:
            LibError: `SHAPE` for another variant.
        """
        return _case[_Arrow](self._data, "TypeView.ARROW")

    def constructor(self) raises LibError -> ref[self._data] Tuple[DagHead, List[TypeExpr]]:
        """The `CONSTRUCTOR` payload.

        Returns:
            The type constructor's declaration and its arguments.

        Raises:
            LibError: `SHAPE` for another variant; `KERNEL` once its declaration is stale.
        """
        ref k = _case[_Constant](self._data, "TypeView.CONSTRUCTOR")
        k[0]._check()
        return k

    def _constructor_id(self) raises LibError -> UInt32:
        return self.constructor()[0]._decl


struct HeadIndex(Movable):
    """Map constant and type-constructor heads back to their declarations over a `Session`."""

    var _theory: DagTheory
    var _state: ArcPointer[_DagState]

    def __init__(out self, session: Session, mut budget: Budget) raises LibError:
        """Index the heads visible in `session`.

        Args:
            session: Owning session.
            budget: Work allowance.

        Raises:
            LibError: On closed session or exhaustion.
        """
        _charge(budget)
        self._state = session._state.copy()
        self._theory = DagTheory(session)

    def declaration(self, session: Session, head: UInt64) raises LibError -> Optional[Declaration]:
        """Look up the declaration of a head id in `session`.

        Args:
            session: Owning session.
            head: Raw head id.

        Returns:
            The matching declaration handle, or None.

        Raises:
            LibError: WRONG_KERNEL for another owner or KERNEL for a stale index or reused head.
        """
        self._theory._check(session)
        var decl = self.declaration(head)
        if not decl:
            return None
        _live_row(self._state, self._theory._generation, T_HEAD, UInt32(head))
        var visible: Bool
        try:
            visible = self._state[].ws[][].verified_view().visible(TheoryId(self._theory._theory), DeclId(decl.value()))
        except e:
            raise _kernel_error("reading indexed declaration visibility: ", e)
        if not visible:
            return None
        return Declaration(self._state, self._theory._generation, decl.value())

    def _declaration_of(self, d: Session, head: DagHead) raises LibError -> Optional[Declaration]:
        """Resolve an inspected head, checking its owner before interpreting its number.

        Args:
            d: The owning session.
            head: A checked inspected head.

        Returns:
            Its declaration when visible in the index's captured theory.

        Raises:
            LibError: Ownership or stale-handle refusal.
        """
        _same(self._state, head._state)
        head._check()
        return self.declaration(d, UInt64(head._head))

    def declaration(self, head: UInt64) raises LibError -> Optional[UInt32]:
        """Look up the declaration index of a head id.

        Args:
            head: Raw head id.

        Returns:
            The matching declaration index, or None.

        Raises:
            LibError: `KERNEL` when the bank cannot be read.
        """
        try:
            var view = self._state[].ws[][].verified_view()
            var counts = view.counts_at(view.watermark())
            if head >= UInt64(counts[T_HEAD]):
                return None
            var d = view.head(HeadId(UInt32(head))).decl
            if d == NONE or d >= counts[T_DECL]:
                return None
            return d
        except e:
            raise _kernel_error("reading the session's heads: ", e)


# ------------------------------------------------------------------ children as handles


def _view_name(mut st: _DagState, view: DagView, name: PoolId, mut budget: Budget) raises LibError -> String:
    if name.index == NONE:
        return String("…")
    var size = UInt64(view.pool_length(name))
    budget.charge(size)
    st.budget.charge(size)
    return _pool_string(view, name)


def _decl_name(view: DagView, d: UInt32) raises LibError -> String:
    var name = view.decl(DeclId(d)).name
    if name.index == NONE:
        return String("…")
    return _pool_string(view, name)


def _child_type(mut st: _DagState, view: DagView, node: UInt32) raises LibError -> Int:
    # Internal consumers have only the session's allowance for this read.
    var caller = Budget(UInt64.MAX)
    return _child_type(st, view, node, caller)


def _child_type(mut st: _DagState, view: DagView, node: UInt32, mut budget: Budget) raises LibError -> Int:
    # A type child as an authored atom: a type variable's or a nullary constructor's name, else `…`.
    var row = view.node(NodeId(node))
    var c = view.head_class(row.head)
    var label = String("…")
    if c == K_TVAR:
        label = _view_name(st, view, PoolId(UInt32(row.payload)), budget)
    elif c == K_TYPE_CONSTRUCTOR and row.arity == 0:
        var d = view.head(row.head).decl
        if d != NONE:
            label = _view_name(st, view, view.decl(DeclId(d)).name, budget)
    st.types.append(_DagTypeSyntax(node, label^, -1, -1, List[Int]()))
    return len(st.types) - 1


def _child_term(mut st: _DagState, view: DagView, node: UInt32) raises LibError -> Int:
    var caller = Budget(UInt64.MAX)
    return _child_term(st, view, node, caller)


def _child_term(mut st: _DagState, view: DagView, node: UInt32, mut budget: Budget, signature: UInt32 = NONE) raises LibError -> Int:
    # A term child as an authored atom: a bare constant's or a local's name, else `…`; a local keeps its row, so it
    # can bind as `bound_var`'s variables do.
    var row = view.node(NodeId(node))
    var c = view.head_class(row.head)
    var label = String("…")
    var local = NONE
    if c == K_LOCAL:
        var found = _payload_local(view, row.payload)
        if found:
            local = found.value().index
            var name = view.local(found.value()).name
            if name.index != NONE:
                label = _view_name(st, view, name, budget)
    elif c == K_CONSTANT and row.arity == 0:
        var d = view.head(row.head).decl
        if d != NONE:
            label = _view_name(st, view, view.decl(DeclId(d)).name, budget)
    return _atom_row(st, node, label^, -1, local, signature=signature)


# ------------------------------------------------------------------ views


def _arity(st: _DagState, node: UInt32) raises LibError -> Int:
    try:
        return Int(st.ws[][].view().node(NodeId(node)).arity)
    except e:
        raise _kernel_error("reading the session's workspace: ", e)


def _class_of(st: _DagState, node: UInt32) raises LibError -> UInt8:
    var view = st.ws[][].view()
    return view.head_class(view.node(NodeId(node)).head)


def _let_child(mut st: _DagState, node: UInt32, mut budget: Budget, signature: UInt32) raises LibError -> Int:
    # A let's value as a handle's row; -1 for another form.
    var view = st.ws[][].view()
    if view.head_class(view.node(NodeId(node)).head) != K_LET:
        return -1
    return _child_term(st, view, view.child(NodeId(node), 1).index, budget, signature)


struct _FrameHoldsLocalsVisitor[vo: ImmOrigin, bo: MutOrigin, sbo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var view: Pointer[DagView, Self.vo]
    var frame: UInt32
    var depth: UInt32
    var budget: Pointer[Budget, Self.bo]
    var session_budget: Pointer[Budget, Self.sbo]
    var held: Bool

    def __init__(
        out self,
        view: Pointer[DagView, Self.vo],
        frame: UInt32,
        depth: UInt32,
        budget: Pointer[Budget, Self.bo],
        session_budget: Pointer[Budget, Self.sbo],
    ):
        self.view = view
        self.frame = frame
        self.depth = depth
        self.budget = budget
        self.session_budget = session_budget
        self.held = True

    @always_inline
    def visit(mut self, node: UInt32) raises LibError -> Bool:
        if not self.held:
            return False
        self.budget[].charge(1)
        self.session_budget[].charge(1)
        var row = self.view[].node(NodeId(node))
        if row.flags & LOCAL_FLAG == 0:
            return False
        if self.view[].head_class(row.head) == K_LOCAL:
            var l = _payload_local(self.view[], row.payload)
            if not l:
                self.held = False
                return False
            var f = self.view[].local_frame(l.value())
            if not f:
                self.held = False
                return False
            var d = self.view[].context(f.value()).depth
            if d > self.depth or self.view[].ancestor_at(CtxId(self.frame), d).index != f.value().index:
                self.held = False
            return False
        self.budget[].charge(UInt64(row.arity))
        self.session_budget[].charge(UInt64(row.arity))
        return True


def _frame_holds_locals(mut st: _DagState, node: UInt32, frame: UInt32, mut budget: Budget) raises LibError -> Bool:
    # Whether every local of the term is fixed on the frame's chain: a
    # walk of the term's distinct nodes that mention a local (their LOCAL_FLAG), one unit of the session's allowance
    # each, and one ancestor lookup per local.
    var view = st.ws[][].view()
    var depth = view.context(CtxId(frame)).depth
    budget.charge(1)
    st.budget.charge(1)
    var graph = _DagNodeGraphView(Pointer(to=view))
    var visitor = _FrameHoldsLocalsVisitor(Pointer(to=view), frame, depth, Pointer(to=budget), Pointer(to=st.budget))
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, node, visitor, scratch)
    return visitor.held


def _term_layer(state: ArcPointer[_DagState], node: UInt32, signature: UInt32, mut shape: String, mut budget: Budget) raises LibError -> Optional[_TermData]:
    # The term view's work, inside its marks: the layer, or none and why.
    ref st = state[]
    var data: Optional[_TermData] = None
    var view = st.ws[][].view()
    var row = view.node(NodeId(node))
    var c = view.head_class(row.head)
    if c == K_LOCAL:
        var found = _payload_local(view, row.payload)
        if not found:
            raise LibError(LibErrorKind.KERNEL, "a local node without its LOCAL row")
        data = _TermData(DagLocal(state, st.epoch, found.value().index))
    elif c == K_LAMBDA:
        var binder = _child_type(st, view, view.child(NodeId(node), 0).index, budget)
        var hint: _Lambda = (TypeExpr(state, st.epoch, binder), String("x"))
        data = _TermData(hint^)
    elif c == K_LET:
        data = _TermData(TypeExpr(state, st.epoch, _child_type(st, view, view.child(NodeId(node), 0).index, budget)))
    elif c == K_LITERAL:
        var kind = view.head(row.head).decl
        var value: Optional[LiteralValue] = None
        var read = st.engine.literal_read(UInt64(node), st.work)
        if read:
            value = read.value().value.copy()
        var lit: _Literal = (Declaration(state, st.epoch, kind), value^)
        data = _TermData(lit^)
    elif c == K_CONSTANT:
        var d = view.head(row.head).decl
        var n = st.engine.instance_arity(UInt64(row.head.index), st.work)
        var types = List[TypeExpr]()
        var ids = List[UInt64]()
        for i in range(n):
            var t = view.child(NodeId(node), i).index
            ids.append(UInt64(t))
            types.append(TypeExpr(state, st.epoch, _child_type(st, view, t, budget)))
        if Int(row.arity) == n:
            var k: _Constant = (DagHead(state, st.epoch, row.head.index, d), types^)
            data = _TermData(k^)
        else:
            var function = UInt32(st.engine.instance(UInt64(row.head.index), Span(ids), st.work))
            _settle(st)
            view = st.ws[][].view()
            var f_row = _child_term(st, view, function, budget, signature)
            var args = List[Expr]()
            for i in range(n, Int(row.arity)):
                args.append(Expr(state, st.epoch, _child_term(st, view, view.child(NodeId(node), i).index, budget, signature)))
            var a: _Apply = (Expr(state, st.epoch, f_row), args^)
            data = _TermData(a^)
    elif c == K_APPLY:
        var f = Expr(state, st.epoch, _child_term(st, view, view.child(NodeId(node), 0).index, budget, signature))
        var args = List[Expr]()
        for i in range(1, Int(row.arity)):
            args.append(Expr(state, st.epoch, _child_term(st, view, view.child(NodeId(node), i).index, budget, signature)))
        var a: _Apply = (f, args^)
        data = _TermData(a^)
    else:
        shape = String("a node of class ", Int(c), " is not a term this view reads")
    _settle(st)
    return data^


def _type_layer(state: ArcPointer[_DagState], node: UInt32, mut budget: Budget) raises LibError -> Optional[_TypeData]:
    # The type view's work: the layer, or none for a node that is no type.
    ref st = state[]
    var data: Optional[_TypeData] = None
    var view = st.ws[][].view()
    var row = view.node(NodeId(node))
    var c = view.head_class(row.head)
    if c == K_TVAR:
        var classes = List[Declaration]()
        for i in range(Int(row.arity)):
            var atom = view.node(view.child(NodeId(node), i))
            classes.append(Declaration(state, st.epoch, view.head(atom.head).decl))
        var v: _Variable = (_view_name(st, view, PoolId(UInt32(row.payload)), budget), classes^)
        data = _TypeData(v^)
    elif c == K_TYPE_CONSTRUCTOR and row.head.index == view.core().arrow:
        var a: _Arrow = (
            TypeExpr(state, st.epoch, _child_type(st, view, view.child(NodeId(node), 0).index, budget)),
            TypeExpr(state, st.epoch, _child_type(st, view, view.child(NodeId(node), 1).index, budget)),
        )
        data = _TypeData(a^)
    elif c == K_TYPE_CONSTRUCTOR:
        var args = List[TypeExpr]()
        for i in range(Int(row.arity)):
            args.append(TypeExpr(state, st.epoch, _child_type(st, view, view.child(NodeId(node), i).index, budget)))
        var k: _Constant = (DagHead(state, st.epoch, row.head.index, view.head(row.head).decl), args^)
        data = _TypeData(k^)
    return data^


def _open_layer(state: ArcPointer[_DagState], frame: Frame, node: UInt32, name: String, mut budget: Budget,
                internal: Bool, signature: UInt32) raises LibError -> Tuple[Frame, Expr, Expr]:
    # Opening's work, inside its marks: fix the local, instantiate the body, settle, then make the handles.
    ref st = state[]
    var view = st.ws[][].view()
    var type_node = view.child(NodeId(node), 0).index
    var type_row = _child_type(st, view, type_node, budget)
    # D10: a recorded variable takes `variant` over the frame's recorded locals; an internal one the reserved name.
    var local_name = _pool(st, String("·", name)) if internal else _variant_r(st, frame._context, type_node, name)
    var fx = st.engine.nd_fix(frame._context, local_name, UInt64(type_node), st.work)
    var local_node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
    var body = UInt32(st.engine.open_body(UInt64(node), UInt64(local_node), st.work, signature))
    _settle(st)
    var local_row = _atom_row(st, local_node, name.copy(), type_row, fx[0], signature=signature)
    view = st.ws[][].view()
    var body_row = _child_term(st, view, body, budget, signature)
    if not internal:
        st.tables.bound_names[name] = local_row
        _record(st, fx[0], local_row)
    var g = st.epoch
    return (
        Frame(state, g, fx[1], _FRAME_FIX, local_row, True, frame._local),
        Expr(state, g, local_row),
        Expr(state, g, body_row),
    )


def _discard_view_children(mut st: _DagState, types: Int, terms: Int):
    # These unpublished children belong only to the failed view. Existing handles keep their row indices.
    while len(st.types) > types:
        _ = st.types.pop()
    while len(st.syntax) > terms:
        _ = st.syntax.pop()


def _rollback_if_dirty(mut st: _DagState, marks: _Marks, types: Int, terms: Int) raises LibError:
    # A failed view that wrote nothing to the workspace needs no truncation: truncating would bump the epoch
    # and permanently append to `st.truncations` (scanned on every later handle check). Always discard any
    # unpublished child rows and reset engine caches to their mark.
    var wrote = False
    try:
        var now = st.ws[][].mark()
        for t in range(TABLES):
            if now.counts[t] != marks.ws.counts[t]:
                wrote = True
        if not wrote:
            st.engine.truncate(marks.engine)
    except e:
        _discard_view_children(st, types, terms)
        raise _kernel_error("truncating the session's workspace: ", e)
    if wrote:
        _rollback(st, marks)
    _discard_view_children(st, types, terms)


def dag_view(session: Session, e: Expr, mut budget: Budget) raises LibError -> TermView:
    """One layer of a session's term (as `view`): its form, and its children as session handles.

    Args:
        session: The session.
        e: A term of the session.
        budget: One unit per view, child exposed, encoded literal byte and byte of child names read.
            The session also pays for the literal and name bytes.

    Returns:
        Exactly one term variant. A binder's body stays hidden until opened.

    Raises:
        LibError: `WRONG_KERNEL` for a foreign handle; `KERNEL` for a stale handle, an unreadable node or a refused
            row; `SHAPE` for a bound variable or a node that is no term; `LIMIT` on exhaustion.
    """
    _same(session._state, e._state)
    var node = e.node()
    var state = e._state.copy()
    ref st = state[]
    var literal_bytes: UInt64 = 0
    var arity: UInt32
    try:
        var view = st.ws[][].verified_view()
        var row = view.node(NodeId(node))
        arity = row.arity
        if view.head_class(row.head) == K_LITERAL:
            literal_bytes = UInt64(view.pool_length(PoolId(UInt32(row.payload))))
    except err:
        raise _kernel_error("reading the term view size: ", err)
    _charge(budget, 1 + UInt64(arity) + literal_bytes)
    st.fmt_charge(literal_bytes)
    var marks = _start(st)
    var types = len(st.types)
    var terms = len(st.syntax)
    var data: Optional[_TermData]
    var shape = String()
    try:
        data = _term_layer(state, node, st.syntax[e._row].signature, shape, budget)
    except err:
        _rollback_if_dirty(st, marks, types, terms)
        raise _failed(st, err, String("viewing the term: ", err))
    if not data:
        raise LibError(LibErrorKind.SHAPE, shape)
    return TermView(state, state[].epoch, data.take())


def view_at(session: Session, frame: Frame, e: Expr, mut budget: Budget) raises LibError -> TermView:
    """Inspect `e` at `frame`'s canonical signature.

    Args:
        session: Owning session.
        frame: Proof frame.
        e: Expression to inspect.
        budget: Work allowance.

    Returns:
        Structural `TermView`.

    Raises:
        LibError: Foreign or stale handles, unavailable signature, free-local ancestry or inspection refusal.
    """
    session.require_expression_signature(frame, e)
    var node = e.node()
    var held: Bool
    try:
        held = _frame_holds_locals(session._state[], node, frame._context, budget)
    except error:
        raise _failed(session._state[], error, String("reading inspection locals: ", error))
    if not held:
        raise LibError(LibErrorKind.SHAPE, "the inspection frame does not contain the term's locals")
    return dag_view(session, e, budget)


def dag_type_view(session: Session, t: TypeExpr, mut budget: Budget) raises LibError -> TypeView:
    """One layer of a session's type (as `type_view`).

    Args:
        session: The session.
        t: A type of the session.
        budget: One unit per view, child exposed and name byte read. The session also pays for the name bytes.

    Returns:
        A variable with its sort, an arrow, or a constructor's application.

    Raises:
        LibError: `WRONG_KERNEL` for a foreign handle; `KERNEL` for a stale handle or an unreadable node; `SHAPE` for
            a node that is no type; `LIMIT` on exhaustion.
    """
    _same(session._state, t._state)
    var node = t.node()
    _charge(budget, UInt64(1 + _arity(t._state[], node)))
    var state = t._state.copy()
    ref st = state[]
    var types = len(st.types)
    var data: Optional[_TypeData]
    try:
        data = _type_layer(state, node, budget)
    except err:
        _discard_view_children(st, types, len(st.syntax))
        if _is_limit(err):
            raise _classified_error(err, LibErrorKind.LIMIT, String(err))
        raise _kernel_error("viewing the type: ", err)
    if not data:
        raise LibError(LibErrorKind.SHAPE, "the node is not a type this view reads")
    return TypeView(state, state[].epoch, data.take())


def open_binder(session: Session, frame: Frame, e: Expr, name: String, mut budget: Budget,
                internal: Bool = False) raises LibError -> Tuple[Frame, Expr, Expr]:
    """Open a lambda binder `e` into a fresh fix frame under `frame`.

    The local is fixed over `frame`, distinct from the variables the session records there: its name is
    `variant(frame, type, name)` and `name` is its label. An internal opening fixes it under the reserved name `·`
    and `name` instead, shared by every internal opening of that name, type and frame. The body is instantiated at
    the local; a let's value is not substituted (read it with `let_value`). The opened body is a new expression built now, so it is canonical for
    the current signature: a statement declared before an ACU declaration opens re-canonicalized for it, and a reader
    that needs the statement as declared reads its stored node instead. Atomic: the local and its frame are published only when the whole
    operation succeeds. The frame must contain the term's locals.

    Args:
        session: Owning session.
        frame: Enclosing frame.
        e: Lambda expression.
        name: Fresh local name.
        budget: Work allowance.
        internal: Whether to bypass user-name restrictions: the name is not recorded as the session's.

    Returns:
        Tuple `(child_frame, local_expr, body_expr)`.

    Raises:
        LibError: `WRONG_KERNEL` for foreign handles; `SHAPE` for another form, a used or reserved name (one that
            begins with `·`) or a frame without the term's locals; `KERNEL` for a stale handle or a refused row; `LIMIT` on exhaustion.
    """
    return _open_binder(session, frame, e, name, budget, internal, session._state[].engine.sig)


def open_binder_at(session: Session, frame: Frame, e: Expr, name: String, mut budget: Budget,
                   internal: Bool = False) raises LibError -> Tuple[Frame, Expr, Expr]:
    """Open a lambda binder `e` at `frame`'s canonical signature.

    Args:
        session: Owning session.
        frame: Enclosing frame.
        e: Lambda expression.
        name: Fresh local name.
        budget: Work allowance.
        internal: Whether to bypass user-name restrictions, as for `open_binder`.

    Returns:
        Tuple `(child_frame, local_expr, body_expr)`.

    Raises:
        LibError: Ownership, lifetime, signature, ancestry, name or budget refusal, as for `open_binder`. Failure is
            atomic.
    """
    session.require_expression_signature(frame, e)
    return _open_binder(session, frame, e, name, budget, internal, session._site_signature(frame))


def _open_binder_with(session: Session, frame: Frame, binder: Expr, value: Expr,
                      mut budget: Budget) raises LibError -> Expr:
    """Open a lambda or let body at an existing term `value` in `frame`'s checked signature (C1.2)."""
    session.require_expression_signature(frame, binder)
    session.require_expression_signature(frame, value)
    var bnode = binder.node()
    var vnode = value.node()
    var sig = session._site_signature(frame)
    var state = session._state.copy()
    ref st = state[]
    _charge(budget)
    var marks = _start(st)
    var types = len(st.types)
    var terms = len(st.syntax)
    try:
        var body = UInt32(st.engine.open_body(UInt64(bnode), UInt64(vnode), st.work, sig))
        _settle(st)
        var view = st.ws[][].view()
        var body_row = _child_term(st, view, body, budget, sig)
        return Expr(state, st.epoch, body_row)
    except err:
        _rollback(st, marks)
        _discard_view_children(st, types, terms)
        raise _failed(st, err, String("opening the binder with value: ", err))


def _open_binder(session: Session, frame: Frame, e: Expr, name: String,
                 mut budget: Budget, internal: Bool, signature: UInt32) raises LibError -> Tuple[Frame, Expr, Expr]:
    _same(session._state, e._state)
    _same(session._state, frame._state)
    var node = e.node()
    _ = frame.context()
    _charge(budget, UInt64(name.byte_length()) + 1)
    var state = e._state.copy()
    ref st = state[]
    if not internal:
        _refuse_reserved(name)
        if name in st.tables.bound_names:
            raise LibError(LibErrorKind.SHAPE, String("a variable named ", name, " was already created"))
    var c: UInt8
    try:
        c = _class_of(st, node)
    except err:
        raise _kernel_error("reading the session's workspace: ", err)
    if c != K_LAMBDA and c != K_LET:
        raise LibError(LibErrorKind.SHAPE, "expected a λ or a let")
    var held: Bool
    try:
        held = _frame_holds_locals(st, node, frame._context, budget)
    except err:
        raise _failed(st, err, String("reading the term's locals: ", err))
    if not held:
        raise LibError(LibErrorKind.SHAPE, "the opening frame does not contain the term's locals")
    var marks = _start(st)
    var types = len(st.types)
    var terms = len(st.syntax)
    try:
        return _open_layer(state, frame, node, name, budget, internal, signature)
    except err:
        _rollback(st, marks)
        _discard_view_children(st, types, terms)
        raise _failed(st, err, String("opening the binder: ", err))


def let_value(session: Session, e: Expr, mut budget: Budget) raises LibError -> Expr:
    """Read the bound value of a let-expression `e`.

    Args:
        session: Owning session.
        e: Let expression.
        budget: Work allowance.

    Returns:
        The bound value expression.

    Raises:
        LibError: `WRONG_KERNEL` for a foreign handle; `SHAPE` for a non-let; `KERNEL` for a stale handle or an
            unreadable node; `LIMIT` on exhaustion.
    """
    _same(session._state, e._state)
    var node = e.node()
    _charge(budget)
    var state = e._state.copy()
    ref st = state[]
    var value: Int
    try:
        value = _let_child(st, node, budget, st.syntax[e._row].signature)
    except err:
        if _is_limit(err):
            raise _classified_error(err, LibErrorKind.LIMIT, String(err))
        raise _kernel_error("reading the let: ", err)
    if value < 0:
        raise LibError(LibErrorKind.SHAPE, "expected a let term")
    return Expr(state, st.epoch, value)


def core_declarations(session: Session, mut budget: Budget) raises LibError -> Dict[String, UInt32]:
    """Return the map of core declaration names to declaration indices.

    A client keys its tables on declarations; the core's are found here by name, once, so it reads no storage.

    Args:
        session: Owning session.
        budget: Work allowance.

    Returns:
        Name-to-declaration-index map.

    Raises:
        LibError: `KERNEL` when the bank cannot be read; `LIMIT` on exhaustion.
    """
    var count: Int
    try:
        count = _core_declaration_count(session._state[])
    except err:
        raise _kernel_error("reading the core: ", err)
    _charge(budget, UInt64(count))
    var result = Dict[String, UInt32]()
    try:
        _core_names(session._state[], count, result, budget)
    except err:
        raise _failed(session._state[], err, String("reading the core: ", err))
    return result^


@fieldwise_init
struct DeclInfo(Copyable, Movable):
    """One declaration of a session beyond the core, as `dag_declarations` lists it."""

    var name: String
    """Its qualified name; empty for an unnamed one (an ACU operator, a specification, whose constants go by their
    own names)."""
    var kind: UInt8
    """Its `DeclKind` code (termbank's `DECL_*`)."""
    var params: Int
    """Its type-parameter count."""
    var arity: Int
    """A type constructor's arity, or a type definition's parameter count; -1 for any other kind."""
    var transparent: Bool
    """A definition's transparency (whether `convert` may unfold it); false for any other kind."""
    var decl: UInt32
    """The bank's declaration index, valid while the session's rows are (G6)."""


def dag_declarations(session: Session, mut budget: Budget) raises LibError -> List[DeclInfo]:
    """The session's declarations beyond the core, in declaration order: the snapshot's, then the session's own (for a
    recognizer that matches by statement).

    A client reads a declaration's statement or type through the session by its name (`fact`, `import_symbol`,
    `import_type`); this list reads only each declaration's row (its name, kind and counts), not its payload.

    Args:
        session: The session.
        budget: The caller's allowance for the declaration count and the bytes of the names returned.

    Returns:
        Each declaration's name, kind, type-parameter count, arity, transparency and index.

    Raises:
        LibError: `KERNEL` when the bank cannot be read; `LIMIT` on exhaustion.
    """
    ref st = session._state[]
    var first: Int
    var count: Int
    try:
        first = _core_declaration_count(st)
        var view = st.ws[][].view()
        count = Int(view.counts_at(view.top())[T_DECL])
    except err:
        raise LibError(LibErrorKind.KERNEL, String("reading the declarations: ", err))
    _charge(budget, UInt64(count - first) + 1)
    try:
        return _listing(st, first, count, budget)
    except err:
        raise _failed(st, err, String("reading the declarations: ", err))


def _listing(mut st: _DagState, first: Int, count: Int, mut budget: Budget, theory: Optional[TheoryId] = None,
             correspondences_only: Bool = False) raises LibError -> List[DeclInfo]:
    var result = List[DeclInfo]()
    var view = st.ws[][].view()
    for d in range(first, count):
        var id = DeclId(UInt32(d))
        if correspondences_only:
            var kind = view.decl_kind(id)
            if kind != DECL_ACU_OPERATOR and kind != DECL_LITERAL_KIND and kind != DECL_CLASS_RELATION:
                continue
        if theory and not view.visible(theory.value(), id):
            continue
        var row = view.decl(id)
        var name = _view_name(st, view, row.name, budget) if row.name.index != NONE else String()
        var arity = -1
        if row.kind == DECL_TYPE_CONSTRUCTOR:
            arity = Int(view.decl_operand(DeclId(UInt32(d)), 1))
        elif row.kind == DECL_TYPE_DEFINITION:
            arity = Int(view.decl_operand(DeclId(UInt32(d)), 3))
        var transparent = row.kind == DECL_DEFINITION and (row.flags >> 4) & 1 == 1
        result.append(DeclInfo(name^, row.kind, Int(row.params), arity, transparent, UInt32(d)))
    return result^


def _core_declaration_count(st: _DagState) raises LibError -> Int:
    var view = st.ws[][].view()
    return Int(view.counts_at(st.core_end)[T_DECL])


def _core_names(mut st: _DagState, count: Int, mut result: Dict[String, UInt32], mut budget: Budget) raises LibError:
    var view = st.ws[][].view()
    for d in range(count):
        var name = view.decl(DeclId(UInt32(d))).name
        if name.index != NONE:
            result[_view_name(st, view, name, budget)] = UInt32(d)


def dag_view(session: Session, theory: DagTheory, e: Expr, mut budget: Budget) raises LibError -> TermView:
    """Inspect a term only when visible in a checked fixed theory.

    Args:
        session: The owning session.
        theory: The construction-time query theory.
        e: The checked expression.
        budget: Shared validation and inspection allowance.

    Returns:
        One checked layer of the term.

    Raises:
        LibError: Ownership, stale capture, visibility, shape or budget refusal.
    """
    theory._expr(session, e, budget)
    return dag_view(session, e, budget)


def dag_type_view(session: Session, theory: DagTheory, t: TypeExpr,
                  mut budget: Budget) raises LibError -> TypeView:
    """Inspect a type only when visible in a checked fixed theory.

    Args:
        session: The owning session.
        theory: The construction-time query theory.
        t: The checked type.
        budget: Shared validation and inspection allowance.

    Returns:
        One checked layer of the type.

    Raises:
        LibError: Ownership, stale capture, visibility, shape or budget refusal.
    """
    theory._type(session, t, budget)
    return dag_type_view(session, t, budget)


def dag_view(session: Session, index: HeadIndex, e: Expr,
              mut budget: Budget) raises LibError -> TermView:
    """Inspect through a checked fixed-theory compatibility index.

    Args:
        session: The owning session.
        index: The immutable compatibility index.
        e: The checked input.
        budget: Shared validation and inspection allowance.

    Returns:
        One checked layer of the input.

    Raises:
        LibError: Ownership, stale capture, visibility, shape or budget refusal.
    """
    return dag_view(session, index._theory, e, budget)


def dag_type_view(session: Session, index: HeadIndex, t: TypeExpr,
              mut budget: Budget) raises LibError -> TypeView:
    """Inspect through a checked fixed-theory compatibility index.

    Args:
        session: The owning session.
        index: The immutable compatibility index.
        t: The checked input.
        budget: Shared validation and inspection allowance.

    Returns:
        One checked layer of the input.

    Raises:
        LibError: Ownership, stale capture, visibility, shape or budget refusal.
    """
    return dag_type_view(session, index._theory, t, budget)


@fieldwise_init
struct ExprView(Copyable):
    """A single-layer read-only structural view of a checked `Expr`, suitable for value transfer across the public API."""

    var kind: UInt8
    """Variant tag; compare with `CONSTANT`, `APPLY`, `LAMBDA`, `LET`, `LOCAL`, `LITERAL`."""
    var name: String
    """Constant name for `CONSTANT`, binder display hint for `LAMBDA`, local name for `LOCAL`; empty otherwise."""
    var declaration: Optional[Declaration]
    """Owning declaration for `CONSTANT`, literal-kind declaration for `LITERAL`; none otherwise."""
    var head: UInt32
    """Canonical `HEAD` row for `CONSTANT`, `LOCAL` row for `LOCAL`, or `0` otherwise."""
    var function: Optional[Expr]
    """Applied function expression for `APPLY`; none otherwise."""
    var args: List[Expr]
    """Term arguments for `APPLY`; empty otherwise."""
    var type_args: List[TypeExpr]
    """Type arguments for `CONSTANT`; empty otherwise."""
    var type_: Optional[TypeExpr]
    """Binder type for `LAMBDA` or bound value type for `LET`; none otherwise."""
    var literal: Optional[LiteralValue]
    """Decoded literal value for `LITERAL` when readable in the session's signature; none otherwise."""

    comptime CONSTANT = UInt8(0)
    """A constant occurrence with declaration, head id, name, and type arguments."""
    comptime APPLY = UInt8(1)
    """An application of `function` to `args`."""
    comptime LAMBDA = UInt8(2)
    """A lambda abstraction with binder `type_` and display hint `name`."""
    comptime LET = UInt8(3)
    """A let binding with bound value `type_`."""
    comptime LOCAL = UInt8(4)
    """A fixed local variable with `head` (local row id) and `name`."""
    comptime LITERAL = UInt8(5)
    """A literal with kind `declaration` and optional decoded `literal` value."""


@fieldwise_init
struct TypeExprView(Copyable):
    """A single-layer read-only structural view of a checked `TypeExpr`, suitable for value transfer."""

    var kind: UInt8
    """Variant tag; compare with `VARIABLE`, `ARROW`, `CONSTRUCTOR`."""
    var name: String
    """Type variable name for `VARIABLE`, constructor declaration name for `CONSTRUCTOR`; empty for `ARROW`."""
    var declaration: Optional[Declaration]
    """Type constructor declaration for `CONSTRUCTOR`; none otherwise."""
    var head: UInt32
    """Canonical `HEAD` row for `CONSTRUCTOR`, or `0` otherwise."""
    var classes: List[Declaration]
    """Minimal sort class declarations for `VARIABLE`; empty otherwise."""
    var args: List[TypeExpr]
    """`[domain, codomain]` for `ARROW`, type arguments for `CONSTRUCTOR`; empty for `VARIABLE`."""

    comptime VARIABLE = UInt8(0)
    """A type variable with `name` and sort `classes`."""
    comptime ARROW = UInt8(1)
    """A function type `args[0] → args[1]`."""
    comptime CONSTRUCTOR = UInt8(2)
    """A type constructor application with `declaration`, `head`, `name`, and `args`."""


@fieldwise_init
struct DagNode(Copyable):
    """One deduplicated postorder expression node returned by `inspect_dag`."""

    var term: Expr
    """The checked expression handle for this node."""
    var view: ExprView
    """Single-layer structural view of `term`."""
    var children: List[Int]
    """Postorder child indices into the enclosing `inspect_dag` list (`[fn, arg0, ...]` for `APPLY`, empty for leaves)."""


def _decl_name_budget(state: ArcPointer[_DagState], decl: UInt32, mut budget: Budget) raises LibError -> String:
    _charge(budget)
    ref st = state[]
    var pid: PoolId
    var length: Int
    try:
        var v = st.ws[][].verified_view()
        pid = v.decl(DeclId(decl)).name
        length = Int(v.pool_length(pid)) if pid.index != NONE else 0
    except err:
        raise _kernel_error("reading the declaration's name: ", err)
    if pid.index == NONE:
        return String()
    var cost = UInt64(length)
    _charge(budget, cost)
    st.fmt_charge(cost)
    try:
        return _pool_string(st.ws[][].verified_view(), pid)
    except err:
        raise _kernel_error("reading the declaration's name: ", err)


def _local_name_budget(state: ArcPointer[_DagState], local_id: UInt32, mut budget: Budget) raises LibError -> String:
    _charge(budget)
    ref st = state[]
    var pid: PoolId
    var length: Int
    try:
        var v = st.ws[][].verified_view()
        pid = v.local(LocalId(local_id)).name
        length = Int(v.pool_length(pid)) if pid.index != NONE else 0
    except err:
        raise _kernel_error("reading the local's name: ", err)
    if pid.index == NONE:
        return String()
    var cost = UInt64(length)
    _charge(budget, cost)
    st.fmt_charge(cost)
    try:
        return _pool_string(st.ws[][].verified_view(), pid)
    except err:
        raise _kernel_error("reading the local's name: ", err)


def inspect_expr(session: Session, e: Expr, mut budget: Budget) raises LibError -> ExprView:
    """Inspect one structural layer of `e` as a value record (`ExprView`).

    Args:
        session: Owning session.
        e: Checked expression to inspect.
        budget: Work allowance.

    Returns:
        An `ExprView` describing the top-level structure of `e`.

    Raises:
        LibError: Ownership, stale-handle, shape, or `LIMIT` refusal. Failure leaves the session unchanged.
    """
    _same(session._state, e._state)
    ref st = session._state[]
    _alive(st)
    var marks = _start(st)
    var types = len(st.types)
    var terms = len(st.syntax)
    try:
        var v = dag_view(session, e, budget)
        var k = v.kind()
        if k == TermView.CONSTANT:
            var name = v.constant_name(budget)
            var head = v.constant()[0]
            var decl = head.declaration(session)
            var targs = v.constant()[1].copy()
            return ExprView(
                ExprView.CONSTANT, name^, Optional(decl), head._head,
                None, List[Expr](), targs^, None, None,
            )
        if k == TermView.APPLY:
            var fn_expr = v.apply()[0]
            var args = v.apply()[1].copy()
            return ExprView(
                ExprView.APPLY, String(), None, UInt32(0),
                Optional(fn_expr), args^, List[TypeExpr](), None, None,
            )
        if k == TermView.LAMBDA:
            var btype = v.lambda_()[0]
            var hint = v.lambda_()[1].copy()
            return ExprView(
                ExprView.LAMBDA, hint^, None, UInt32(0),
                None, List[Expr](), List[TypeExpr](), Optional(btype), None,
            )
        if k == TermView.LET:
            var ltype = v.let_()
            return ExprView(
                ExprView.LET, String(), None, UInt32(0),
                None, List[Expr](), List[TypeExpr](), Optional(ltype), None,
            )
        if k == TermView.LOCAL:
            var loc = v.local()
            var lname = _local_name_budget(session._state, loc._local, budget)
            return ExprView(
                ExprView.LOCAL, lname^, None, loc._local,
                None, List[Expr](), List[TypeExpr](), None, None,
            )
        var lit_decl = v.literal()[0]
        var lit_val = v.literal()[1].copy()
        return ExprView(
            ExprView.LITERAL, String(), Optional(lit_decl), UInt32(0),
            None, List[Expr](), List[TypeExpr](), None, lit_val^,
        )
    except err:
        _rollback_if_dirty(st, marks, types, terms)
        raise err^


def inspect_type(session: Session, t: TypeExpr, mut budget: Budget) raises LibError -> TypeExprView:
    """Inspect one structural layer of `t` as a value record (`TypeExprView`).

    Args:
        session: Owning session.
        t: Checked type expression to inspect.
        budget: Work allowance.

    Returns:
        A `TypeExprView` describing the top-level structure of `t`.

    Raises:
        LibError: Ownership, stale-handle, shape, or `LIMIT` refusal. Failure leaves the session unchanged.
    """
    _same(session._state, t._state)
    ref st = session._state[]
    _alive(st)
    var types = len(st.types)
    var terms = len(st.syntax)
    try:
        var v = dag_type_view(session, t, budget)
        var k = v.kind()
        if k == TypeView.VARIABLE:
            var vname = v.variable()[0].copy()
            var classes = v.variable()[1].copy()
            return TypeExprView(TypeExprView.VARIABLE, vname^, None, UInt32(0), classes^, List[TypeExpr]())
        if k == TypeView.ARROW:
            var args = List[TypeExpr](capacity=2)
            args.append(v.arrow()[0])
            args.append(v.arrow()[1])
            return TypeExprView(TypeExprView.ARROW, String(), None, UInt32(0), List[Declaration](), args^)
        var head = v.constructor()[0]
        var decl = head.declaration(session)
        var cname = _decl_name_budget(session._state, head._decl, budget)
        var cargs = v.constructor()[1].copy()
        return TypeExprView(TypeExprView.CONSTRUCTOR, cname^, Optional(decl), head._head, List[Declaration](), cargs^)
    except err:
        _discard_view_children(st, types, terms)
        raise err^


@fieldwise_init
struct _DagInspectFrame(Copyable):
    var term: Expr
    var view: Optional[ExprView]


def inspect_dag(session: Session, e: Expr, mut budget: Budget, max_nodes: Int = 0) raises LibError -> List[DagNode]:
    """Iteratively inspect the reachable binder-free DAG of `e` in deterministic postorder.

    Shared subexpressions (equal `Expr.node()`) are visited and emitted once. Traversal descends through `APPLY`
    nodes (function first, then arguments in order) and stops at `CONSTANT`, `LOCAL`, `LITERAL`, `LAMBDA`, and `LET`
    as leaves. The root expression `e` is always the final element of the returned list.

    Args:
        session: Owning session.
        e: Root expression to inspect.
        budget: Work allowance charged per node and edge.
        max_nodes: Optional maximum number of unique DAG nodes to emit (`0` means bounded only by `budget`).

    Returns:
        Deduplicated postorder list of `DagNode`s ending with `e`.

    Raises:
        LibError: Ownership, stale-handle, shape, or `LIMIT` refusal. Failure leaves the session unchanged.
    """
    if max_nodes < 0:
        raise LibError(LibErrorKind.SHAPE, "max_nodes must be non-negative")
    _same(session._state, e._state)
    ref st = session._state[]
    _alive(st)
    _ = e.node()
    var marks = _start(st)
    var types = len(st.types)
    var terms = len(st.syntax)
    try:
        var nodes = List[DagNode]()
        var index_of = Dict[UInt32, Int]()
        var stack = List[_DagInspectFrame]()
        stack.append(_DagInspectFrame(e, None))
        while len(stack) > 0:
            _charge(budget)
            var frame = stack.pop()
            var nid = frame.term.node()
            if nid in index_of:
                continue
            if not frame.view:
                var v = inspect_expr(session, frame.term, budget)
                if v.kind == ExprView.APPLY:
                    var fn_expr = v.function.value()
                    var arg_count = len(v.args)
                    var args_copy = v.args.copy()
                    stack.append(_DagInspectFrame(frame.term, Optional(v^)))
                    var i = arg_count - 1
                    while i >= 0:
                        _charge(budget)
                        stack.append(_DagInspectFrame(args_copy[i], None))
                        i -= 1
                    _charge(budget)
                    stack.append(_DagInspectFrame(fn_expr, None))
                else:
                    if max_nodes > 0 and len(nodes) >= max_nodes:
                        raise LibError(LibErrorKind.LIMIT, "inspected DAG node limit exceeded")
                    var idx = len(nodes)
                    index_of[nid] = idx
                    nodes.append(DagNode(frame.term, v^, List[Int]()))
            else:
                var v = frame.view.take()
                var children = List[Int](capacity=1 + len(v.args))
                var fn_idx = index_of.get(v.function.value().node())
                if not fn_idx:
                    raise LibError(LibErrorKind.KERNEL, "missing inspected function node")
                children.append(fn_idx.value())
                for arg in v.args:
                    _charge(budget)
                    var arg_idx = index_of.get(arg.node())
                    if not arg_idx:
                        raise LibError(LibErrorKind.KERNEL, "missing inspected child node")
                    children.append(arg_idx.value())
                if max_nodes > 0 and len(nodes) >= max_nodes:
                    raise LibError(LibErrorKind.LIMIT, "inspected DAG node limit exceeded")
                var idx = len(nodes)
                index_of[nid] = idx
                nodes.append(DagNode(frame.term, v^, children^))
        return nodes^
    except err:
        _rollback_if_dirty(st, marks, types, terms)
        raise err^
