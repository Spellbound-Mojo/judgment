"""The handles a `Session` hands out: `Fact`, `Expr`, `Frame`, `Step`, `Declaration`, `Definition`,
`Class`, `TypeConstructor`, `Specification`, `Subset`, their builders, and the free term constructors.
"""
from .errors import _classified_error
from .errors import _is_context_scope
from .errors import _is_limit
from judgment_core import ErrorKind
from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import GraphScratch, GraphView, GraphVisitor, dag_visit_memoized
from termbank import Budget
from apn_mojo import Integer, Rational
from termbank.dag import (
    CtxId, DECL_ACU_OPERATOR, DECL_DEFINITION, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DagView, DeclId, HeadId,
    NodeId, NONE, PoolId, ProofId, T_CONTEXT, T_DECL, T_HEAD, T_PROOF, T_THEORY, TABLES, TheoryId,
)
from termbank.dag import DEP_HYP, DEP_LOCAL
from judgment_core import compare_refs, LiteralValue, PolyValue, Scratch, ScratchLimits, UNKNOWN
from ._authored_format import format_syntax
from ._dag_constants import Constant, dag_constant_from_formal
from .errors import _kernel_error, LibError, LibErrorKind
from .dependency_class import DependencyClass
from ._ws_state import (
    _operation, _operation_after,
    _alive, _begin, _claim_size, _DagArithmeticData, _DagState, _DagSyntax, _DagTypeArgument, _DagTypeSyntax,
    _fact_key, _failed, _mark, _OP_AND, _OP_APPLY, _OP_EQ, _OP_EXISTS, _OP_FORALL, _OP_IFF, _OP_IMP, _OP_LAMBDA,
    _OP_NOT, _OP_OR, _pool_string, _registered, _rollback, _start, _undone,
)
from ._ws_rows import (
    _published_type, _DagNodeGraphView, _SyntaxGraphView, _fmt_charge_budget,
    _arrow_node, _at_base, _atom_row, _class_definition_row, _constant_instance, _declaration_header, _has_local, _live,
    _node_type, _pool, _predicate_row, _same, _settle, _token_row, TypeExpr,
)
from ._ws_terms import (
    _argument_scope, _build_expr, _first_tvars, _infix, _live_row, _membership_row, _require_definition_argument,
)
from ._ws_replay import (
    _Author, _author_conclusion, _author_term, _canonical_node, _conclusion, _definition_equation, _ensure_authored,
    _header_types, _inst_row, _rebuilt, _statement_row, _type_row,
)
from ._ws_details import (
    _admission_names, _axiom_names, _dependencies, Dependency, _fact_details, _labels, _step_admission_names,
    _step_axiom_names, _step_details, _step_frames, _step_labels, _step_roots, _uses_instance,
)
from .ws_session import Session


struct Fact(ImplicitlyCopyable, Writable):
    """A checked fact of a session, valid while its declaration is live (G6).

    A finished monomorphic authoring proof also retains the judgment at its captured signature. Its
    statement and evidence inspection use that judgment. `as_declared` reads its published declaration.
    """

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _decl: UInt32
    var _statement: UInt32
    var _part: UInt32
    """The declaration's part that states the fact: 0, or a specification's law (k + 1), a type definition's (3, 4)."""

    var _captured: Bool

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, decl: UInt32, statement: UInt32,
                 part: UInt32 = 0):
        """Internal; facts come from session operations.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            decl: The declaration.
            statement: Its statement's node.
            part: The declaration's part that states it.
        """
        self._state = state.copy()
        self._generation = generation
        self._decl = decl
        self._statement = statement
        self._part = part
        self._captured = False

    def _check(self) raises LibError:
        var ok: Bool
        try:
            ok = self._state[].valid(self._generation, T_DECL, self._decl)
        except e:
            raise _kernel_error("reading the session's workspace: ", e)
        if not ok:
            raise LibError(LibErrorKind.KERNEL, "stale handle (G6): its row was truncated or is not verified")

    def _captured_step(self) raises LibError -> Optional[Step]:
        if not self._captured:
            return None
        self._check()
        ref st = self._state[]
        var origin = st.tables.origin.get(Int(self._decl))
        var row = st.tables.fact_rows.get(Int(self._decl))
        if not origin or origin.value().captured == NONE or not row:
            raise LibError(LibErrorKind.KERNEL, "the captured theorem has no saved judgment")
        return Step(self._state, self._generation, origin.value().captured, row.value(), [], False)

    def as_declared(self) raises LibError -> Self:
        """Read the theorem as published in its declaring theory, including that signature's witnesses.

        Returns:
            The declaration-backed fact used by session citation, theorem application and Store export.

        Raises:
            LibError: If the fact is stale.
        """
        self._check()
        var declared = self
        if self._captured:
            try:
                declared._statement = self._state[].ws[][].verified_view().decl_operand(DeclId(self._decl), 1)
            except e:
                raise _kernel_error("reading the published theorem statement: ", e)
            declared._captured = False
        return declared

    def declaration(self) raises LibError -> UInt32:
        """The declaration that states the fact.

        Returns:
            Its id in the session's workspace.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._decl

    def statement_node(self) raises LibError -> UInt32:
        """The proposition's canonical node identifier in the session's workspace.

        Returns:
            Its node in the session's workspace.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._statement

    def statement(self) raises LibError -> Expr:
        """The proposition as an authored session expression.

        Returns:
            An expression handle for this fact's proposition.

        Raises:
            LibError: `KERNEL` for a stale handle; `UNSUPPORTED` if the statement cannot be authored; `LIMIT`.
        """
        return self.statement_expr()

    def type_params(self) raises LibError -> List[TypeExpr]:
        """Read the type parameters of the fact in authored header order, or first-occurrence order when
        no explicit header was recorded.

        Returns:
            Owned type handles for the fact's type parameters.

        Raises:
            LibError: A stale fact or exhausted allowance.
        """
        self._check()
        if _fact_key(self._decl, self._part) in self._state[].tables.header_params:
            return _header_types(self._state, self._decl, self._part)
        var params: List[UInt32]
        try:
            params = _first_tvars(self._state[], self._statement)
        except e:
            raise _failed(self._state[], e, String("reading the fact's type parameters: ", e))
        var out = List[TypeExpr](capacity=len(params))
        var before = len(self._state[].types)
        try:
            for node in params:
                out.append(_type_row(self._state, node))
            return out^
        except e:
            while len(self._state[].types) > before:
                _ = self._state[].types.pop()
            raise e^

    def dependencies(self) raises LibError -> List[Dependency]:
        """The declarations supporting the captured judgment or the published declaration, with their classes
        in declaration order. The declaration view includes its publication signature and the declaration itself.

        Returns:
            The dependencies.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        var step = self._captured_step()
        if step:
            return step.value().dependencies()
        try:
            return _dependencies(st, [self._decl])
        except e:
            raise _failed(st, e, String("reading the fact's dependencies: ", e))

    def axioms(self) raises LibError -> List[String]:
        """The axioms the fact assumes, as `Fact.axioms`: distinct names in declaration order, through theorems'
        proofs, the judgment's signature and declaration witnesses. A declared axiom assumes itself.

        Returns:
            The names.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        var step = self._captured_step()
        if step:
            return step.value().axioms()
        try:
            return _axiom_names(st, [self._decl])
        except e:
            raise _failed(st, e, String("reading the fact's axioms: ", e))

    def imported(self) raises LibError -> Optional[String]:
        """The provenance of an imported statement: `library|version|identity`; none for the session's own.

        Returns:
            The source, for an `IMPORTED_STATEMENT`.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        var p = self._state[].tables.provenance.get(Int(self._decl))
        if p and p.value().cls == DependencyClass.IMPORTED_STATEMENT:
            return Optional(p.value().source.copy())
        return None

    def trusted_class_layer(self) raises LibError -> Optional[String]:
        """For a fact of an import whose class layer took the trusted pass: `library|version` it was trusted from.

        That import's instances and class relations were not checked for
        coregularity pairwise; their library's producer is trusted for it.

        Returns:
            The library and version; none otherwise.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        var p = self._state[].tables.provenance.get(Int(self._decl))
        if p and p.value().trusted_layer.byte_length() > 0:
            return Optional(p.value().trusted_layer.copy())
        return None

    def statement_expr(self) raises LibError -> Expr:
        """The proposition as an authored session expression.

        Returns:
            An expression handle for this fact's proposition.

        Raises:
            LibError: `KERNEL` for a stale handle; `UNSUPPORTED` if the statement cannot be authored; `LIMIT`.
        """
        self._check()
        var step = self._captured_step()
        if step:
            return step.value().statement()
        _ensure_authored(self._state, self._decl, self._part)
        var row = self._state[].tables.fact_rows.get(_fact_key(self._decl, self._part))
        if not row:
            raise LibError(LibErrorKind.UNSUPPORTED, "a fact with no authored statement")
        # `_ensure_authored` authors a snapshot fact's row at the session's current epoch, and may
        # intern a fresh post-snapshot node (e.g. an ACU-canonicalized statement) under the current
        # base signature. Stamping `st.epoch` keeps the newly returned `Expr` live across prior
        # truncations while invalidating it on any subsequent rollback or closed transaction (G6).
        return Expr(self._state, self._state[].epoch, row.value())

    def step(self) raises LibError -> Step:
        """The checked step backing this fact: its captured judgment if retained, else its citation.

        Returns:
            A checked step concluding this fact's statement.

        Raises:
            LibError: `KERNEL` for a stale handle or refused citation; `LIMIT`.
        """
        self._check()
        var captured = self._captured_step()
        if captured:
            return captured.value()
        var d = Session(_state=self._state.copy())
        return d.cite(self, self.type_params())

    def admissions(self) raises LibError -> List[String]:
        """Transitive explicit admissions used by this fact, as `Fact.admissions`: `"name: reason"` in
        declaration order. Ordinary mathematical axioms are returned separately by `axioms`.

        Returns:
            The admission names and explanations.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        var step = self._captured_step()
        var roots: List[UInt32]
        var sig: UInt32 = NONE
        if step:
            try:
                var pr = st.ws[][].verified_view().proof(ProofId(step.value()._proof))
                sig = pr.signature.index
            except e:
                raise _kernel_error("reading the fact's admissions: ", e)
            roots = [self._decl]
        else:
            roots = [self._decl]
        try:
            return _admission_names(st, roots, sig)
        except e:
            raise _failed(st, e, String("reading the fact's admissions: ", e))

    def format(self, details: Bool = False) raises LibError -> String:
        """The fact as `Fact.format` renders it: its labels, `⊢ φ` as authored, and the summary of the axioms it
        assumes. With `details=True`, expands all global axioms and admissions in declaration order.

        Args:
            details: Expand all original axiom statements and admission reasons.

        Returns:
            The text.

        Raises:
            LibError: `KERNEL` for a stale handle; `UNSUPPORTED` for a snapshot's or an import's statement the session
                cannot author (a let, a free local); `LIMIT`.
        """
        self._check()
        var step = self._captured_step()
        if step and not details:
            return step.value().format()
        _ensure_authored(self._state, self._decl, self._part)
        ref st = self._state[]
        var row = st.tables.fact_rows.get(_fact_key(self._decl, self._part))
        if not row:
            raise LibError(LibErrorKind.UNSUPPORTED, "a fact with no authored statement")
        var labels: Tuple[String, String]
        try:
            labels = _labels(st, [self._decl], self._decl)
        except e:
            # The label walk reads bank rows and charges the library's formatting allowance.
            if _is_limit(e):
                raise _classified_error(e, LibErrorKind.LIMIT, String(e))
            raise _kernel_error("reading the fact's assumptions: ", e)
        var header = String()
        var params = self.type_params()
        if len(params):
            header += "["
            for i in range(len(params)):
                if i:
                    header += ", "
                header += params[i].format()
            header += "] "
        var body = String(labels[0], header, "⊢ ", format_syntax(st, row.value()))
        if not details:
            return String(body, labels[1])
        try:
            return String(body, _fact_details(self._state, [self._decl]))
        except e:
            if _is_limit(e):
                raise _classified_error(e, LibErrorKind.LIMIT, String(e))
            raise _kernel_error("formatting the fact's details: ", e)

    def write_to(self, mut writer: Some[Writer]):
        """Write the checked fact's display snapshot.

        Args:
            writer: Destination for the formatted fact.
        """
        try:
            writer.write(self.format())
        except:
            writer.write("<fact>")


struct Declaration(ImplicitlyCopyable):
    """A checked declaration identity returned by session operations, including class parameters, ACU operators and
    literal kinds; valid while its row and owning scope are (G6)."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _decl: UInt32

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, decl: UInt32):
        """Internal; declarations come from session operations.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            decl: Its `DECL` row.
        """
        self._state = state.copy()
        self._generation = generation
        self._decl = decl

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_DECL, self._decl)

    def same_as(self, other: Self) raises LibError -> Bool:
        """Compare live declaration identities within one owner.

        Args:
            other: Another checked declaration handle.

        Returns:
            Whether both handles name the same declaration.

        Raises:
            LibError: WRONG_KERNEL for another owner or KERNEL for a stale handle.
        """
        _same(self._state, other._state)
        self._check()
        other._check()
        return self._decl == other._decl

    def declaration(self) raises LibError -> UInt32:
        """The `DECL` row, for immediate use.

        Returns:
            The row.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._decl

    def name(self) raises LibError -> String:
        """The declaration's name, as its `DECL` row names it; empty for an unnamed declaration.

        Returns:
            The declaration name.

        Raises:
            LibError: `KERNEL` for a stale handle or when the bank cannot be read; `LIMIT` on exhaustion.
        """
        self._check()
        ref st = self._state[]
        var pid: PoolId
        var length: Int
        try:
            var view = st.ws[][].verified_view()
            pid = view.decl(DeclId(self._decl)).name
            length = Int(view.pool_length(pid)) if pid.index != NONE else 0
        except e:
            raise _kernel_error("reading the declaration's name: ", e)
        if pid.index == NONE:
            st.fmt_charge(1)
            return String()
        st.fmt_charge(9 * UInt64(length) + 1)
        try:
            return _pool_string(st.ws[][].verified_view(), pid)
        except e:
            raise _kernel_error("reading the declaration's name: ", e)


def _definition_type(state: ArcPointer[_DagState], argument: _DagTypeArgument) raises LibError -> TypeExpr:
    _require_definition_argument(state[], argument)
    return TypeExpr(state, argument.generation, argument.row)


struct _DefDepsGraphView[so: ImmOrigin](GraphView, Movable):
    comptime Node = Int
    comptime Error = Never
    var syntax: Pointer[List[_DagSyntax], Self.so]

    @always_inline
    def __init__(out self, syntax: Pointer[List[_DagSyntax], Self.so]):
        self.syntax = syntax

    @always_inline
    def node_key(self, node: Int) -> UInt64:
        return UInt64(node)

    def child_count(self, node: Int) -> Int:
        ref row = self.syntax[][node]
        var n = 0
        if row.function >= 0 and self.syntax[][row.function].definition_dependencies:
            n += 1
        if row.binder >= 0 and self.syntax[][row.binder].definition_dependencies:
            n += 1
        for child in row.args:
            if self.syntax[][child].definition_dependencies:
                n += 1
        return n

    def child(self, node: Int, index: Int) -> Int:
        ref row = self.syntax[][node]
        var at = index
        if row.function >= 0 and self.syntax[][row.function].definition_dependencies:
            if at == 0:
                return row.function
            at -= 1
        if row.binder >= 0 and self.syntax[][row.binder].definition_dependencies:
            if at == 0:
                return row.binder
            at -= 1
        for child in row.args:
            if self.syntax[][child].definition_dependencies:
                if at == 0:
                    return child
                at -= 1
        return node


struct _DefDepsVisitor[so: ImmOrigin, bo: MutOrigin, ao: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var budget: Pointer[Budget, Self.bo]
    var collected: Pointer[List[_DagTypeArgument], Self.ao]

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        budget: Pointer[Budget, Self.bo],
        collected: Pointer[List[_DagTypeArgument], Self.ao],
    ):
        self.syntax = syntax
        self.budget = budget
        self.collected = collected

    def visit(mut self, row: Int) raises LibError -> Bool:
        _fmt_charge_budget(self.budget[], 1)
        ref entry = self.syntax[][row]
        if entry.definition_args:
            ref actual = entry.definition_args.value()[]
            _fmt_charge_budget(self.budget[], UInt64(len(actual)))
            for argument in actual:
                self.collected[].append(argument)
        _fmt_charge_budget(self.budget[], UInt64(len(entry.args)) + 2)
        return True


def _check_definition_arguments(mut st: _DagState, root: Int) raises LibError:
    """Validate erased arguments, including those below authored compounds (G6).

    A finite authored DAG with a seen set bounds traversal; charge children before enqueueing and each receipt
    before checking. Ordinary expressions return immediately, independent of the whole session's size (G2).
    """
    if not st.syntax[root].definition_dependencies:
        return
    st.fmt_charge(1)
    var collected = List[_DagTypeArgument]()
    var graph = _DefDepsGraphView(Pointer(to=st.syntax))
    var visitor = _DefDepsVisitor(Pointer(to=st.syntax), Pointer(to=st.budget), Pointer(to=collected))
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, root, visitor, scratch)
    for argument in collected:
        _require_definition_argument(st, argument)


struct Expr(ImplicitlyCopyable):
    """An expression authored in a `Session`, checked when built; its node and explicit type arguments must
    remain live, including arguments erased from the canonical term (G6)."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _row: Int

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, row: Int):
        """Internal; expressions come from session operations.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            row: Its authored-syntax row.
        """
        self._state = state.copy()
        self._generation = generation
        self._row = row

    def _check(self) raises LibError:
        _live(self._state, self._generation, self._state[].syntax[self._row].node)
        # Normalization may have reused an older node even though checkout removed its construction signature.
        if self._generation != self._state[].epoch:
            _live_row(self._state, self._generation, T_THEORY, self._state[].syntax[self._row].signature)
        _check_definition_arguments(self._state[], self._row)

    def node(self) raises LibError -> UInt32:
        """The expression's node in the session's workspace.

        Returns:
            The node.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._state[].syntax[self._row].node

    def same_as(self, other: Self) raises LibError -> Bool:
        """Compare canonical expression identity in its owning session.

        Args:
            other: The expression to compare.

        Returns:
            True when both live handles name the same node in the same session.

        Raises:
            LibError: A stale handle on either side.
        """
        var lhs = self.node()
        var rhs = other.node()
        return Pointer(to=self._state[]) == Pointer(to=other._state[]) and lhs == rhs

    def format(self) raises LibError -> String:
        """The expression as authored, parenthesized where precedence or grouping requires; as `Expr.format`.

        Returns:
            The text.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT` when the allowance runs out.
        """
        self._check()
        return format_syntax(self._state[], self._row)

    def __call__(self) raises LibError -> Self:
        """Return this expression unchanged when applied to zero arguments.

        Returns:
            This expression.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self

    def __call__(self, a0: Self) raises LibError -> Self:
        """Apply a function to one argument (`apply`).

        Args:
            a0: Argument from this session.

        Returns:
            The application.

        Raises:
            LibError: As `apply`.
        """
        return self.apply([a0])

    def __call__(self, a0: Self, a1: Self) raises LibError -> Self:
        """Apply a function to two arguments (`apply`).

        Args:
            a0: First argument from this session.
            a1: Second argument from this session.

        Returns:
            The application.

        Raises:
            LibError: As `apply`.
        """
        return self.apply([a0, a1])

    def __call__(self, a0: Self, a1: Self, a2: Self) raises LibError -> Self:
        """Apply a function to three arguments (`apply`).

        Args:
            a0: First argument from this session.
            a1: Second argument from this session.
            a2: Third argument from this session.

        Returns:
            The application.

        Raises:
            LibError: As `apply`.
        """
        return self.apply([a0, a1, a2])

    def __call__(self, a0: Self, a1: Self, a2: Self, a3: Self) raises LibError -> Self:
        """Apply a function to four arguments (`apply`).

        Args:
            a0: First argument from this session.
            a1: Second argument from this session.
            a2: Third argument from this session.
            a3: Fourth argument from this session.

        Returns:
            The application.

        Raises:
            LibError: As `apply`.
        """
        return self.apply([a0, a1, a2, a3])

    def __call__(self, a0: Self, a1: Self, a2: Self, a3: Self, a4: Self, *rest: Self) raises LibError -> Self:
        """Apply a function to five or more explicit arguments (`apply`).

        Args:
            a0: First argument from this session.
            a1: Second argument from this session.
            a2: Third argument from this session.
            a3: Fourth argument from this session.
            a4: Fifth argument from this session.
            rest: Remaining arguments from this session.

        Returns:
            The application.

        Raises:
            LibError: As `apply`.
        """
        self._check()
        var operands = List[Self](capacity=5 + len(rest))
        operands.append(a0)
        operands.append(a1)
        operands.append(a2)
        operands.append(a3)
        operands.append(a4)
        for arg in rest:
            operands.append(arg)
        return self.apply(operands)

    def apply(self, arguments: List[Self]) raises LibError -> Self:
        """Apply a function to arguments, in order.

        Each argument is copied out of the list and checked (same session, live) before its row is read.

        Args:
            arguments: The arguments, of this session.

        Returns:
            The application.

        Raises:
            LibError: `KERNEL` for an ill-typed application or a stale handle; `WRONG_KERNEL` across sessions;
                `LIMIT`.
        """
        self._check()
        if len(arguments) == 0:
            return self
        var rows = List[Int]()
        for i in range(len(arguments)):
            var operand = arguments[i]
            _own(self._state, operand)
            rows.append(operand._row)
        return _run_expr(self._state.copy(), _OP_APPLY, self._row, rows^, String(), -1)

    def _arithmetic_binary(self, other: Self, operation: Int) raises LibError -> Self:
        _live_pair(self, other)
        return _dag_arith_binary(self._state.copy(), self._row, other._row, operation)

    def _number(self, value: Int) raises LibError -> Self:
        self._check()
        return _dag_arith_number_for(self._state.copy(), self._row, value)

    def __add__(self, other: Self) raises LibError -> Self:
        """Add using the operand type's explicit arithmetic profile.

        Args:
            other: The right operand of the same type.

        Returns:
            A typed symbolic expression preserving the authored operation.

        Raises:
            LibError: For missing operations, incompatible owners/types, or limits.
        """
        return self._arithmetic_binary(other, 0)

    def __add__(self, other: Int) raises LibError -> Self:
        """Add an integer numeral using the operand type's explicit arithmetic profile.

        Args:
            other: The right integer operand.

        Returns:
            The symbolic sum.

        Raises:
            LibError: For missing arithmetic profile or limits.
        """
        return self._arithmetic_binary(self._number(other), 0)

    def __radd__(self, other: Int) raises LibError -> Self:
        """Add with an integer numeral on the left.

        Args:
            other: The left integer operand.

        Returns:
            The symbolic sum in written operand order.

        Raises:
            LibError: For missing arithmetic profile or limits.
        """
        return self._number(other)._arithmetic_binary(self, 0)

    def __mul__(self, other: Self) raises LibError -> Self:
        """Multiply using the operand type's explicit arithmetic profile.

        Args:
            other: The right operand of the same type.

        Returns:
            A typed symbolic expression preserving the authored operation.

        Raises:
            LibError: For missing operations, incompatible owners/types, or limits.
        """
        return self._arithmetic_binary(other, 1)

    def __mul__(self, other: Int) raises LibError -> Self:
        """Multiply by an integer numeral using the operand type's explicit arithmetic profile.

        Args:
            other: The right integer operand.

        Returns:
            The symbolic product.

        Raises:
            LibError: For missing arithmetic profile or limits.
        """
        return self._arithmetic_binary(self._number(other), 1)

    def __rmul__(self, other: Int) raises LibError -> Self:
        """Multiply with an integer numeral on the left.

        Args:
            other: The left integer operand.

        Returns:
            The symbolic product in written operand order.

        Raises:
            LibError: For missing arithmetic profile or limits.
        """
        return self._number(other)._arithmetic_binary(self, 1)

    def __sub__(self, other: Self) raises LibError -> Self:
        """Subtract using the operand type's explicit arithmetic profile.

        Args:
            other: The right operand of the same type.

        Returns:
            A typed symbolic expression preserving the authored operation.

        Raises:
            LibError: For missing negation, incompatible owners/types, or limits.
        """
        return self._arithmetic_binary(other, 2)

    def __sub__(self, other: Int) raises LibError -> Self:
        """Subtract an integer numeral using the operand type's explicit arithmetic profile.

        Args:
            other: The right integer operand.

        Returns:
            The symbolic difference.

        Raises:
            LibError: For missing negation or limits.
        """
        return self._arithmetic_binary(self._number(other), 2)

    def __rsub__(self, other: Int) raises LibError -> Self:
        """Subtract with an integer numeral on the left.

        Args:
            other: The left integer operand.

        Returns:
            The symbolic difference in written operand order.

        Raises:
            LibError: For missing negation or limits.
        """
        return self._number(other)._arithmetic_binary(self, 2)

    def __neg__(self) raises LibError -> Self:
        """Negate using the type's explicitly bound unary operation.

        Returns:
            A symbolic negative expression.

        Raises:
            LibError: For missing negation or limits.
        """
        self._check()
        return _dag_arith_neg(self._state.copy(), self._row)

    def __pow__(self, exponent: Int) raises LibError -> Self:
        """Construct a natural power with preserved exponent notation.

        Args:
            exponent: A nonnegative integer.

        Returns:
            An expression with one displayed base argument.

        Raises:
            LibError: For a negative exponent, missing profile, or limits.
        """
        self._check()
        return _dag_arith_pow(self._state.copy(), self._row, exponent)

    def __eq__(self, other: Int) raises LibError -> Self:
        """Construct symbolic equality with an integer numeral in this type.

        Args:
            other: The right integer operand.

        Returns:
            The equality proposition.

        Raises:
            LibError: For missing arithmetic operations or limits.
        """
        return self == self._number(other)

    def __eq__(self, other: Self) raises LibError -> Self:
        """Equality of two expressions of one type.

        Args:
            other: The right side.

        Returns:
            `self = other`.

        Raises:
            LibError: As `__call__`.
        """
        _live_pair(self, other)
        return _run_expr(self._state.copy(), _OP_EQ, self._row, [other._row], String("="), -1)

    def __and__(self, other: Self) raises LibError -> Self:
        """Conjunction.

        Args:
            other: The right proposition.

        Returns:
            `self ∧ other`.

        Raises:
            LibError: As `__call__`.
        """
        _live_pair(self, other)
        return _run_expr(self._state.copy(), _OP_AND, self._row, [other._row], String("∧"), -1)

    def __or__(self, other: Self) raises LibError -> Self:
        """Disjunction.

        Args:
            other: The right proposition.

        Returns:
            `self ∨ other`.

        Raises:
            LibError: As `__call__`.
        """
        _live_pair(self, other)
        return _run_expr(self._state.copy(), _OP_OR, self._row, [other._row], String("∨"), -1)

    def __invert__(self) raises LibError -> Self:
        """Negation.

        Returns:
            `¬self`.

        Raises:
            LibError: As `__call__`.
        """
        self._check()
        return _run_expr(self._state.copy(), _OP_NOT, self._row, List[Int](), String("¬"), -1)


def _rebase_default_frame(mut st: _DagState) raises LibError -> UInt32:
    var view = st.ws[][].verified_view()
    var current = TheoryId(st.engine.theory)
    var c = st.tables.default_frame
    var row = view.context(CtxId(c))
    if row.theory.index != current.index:
        var entry = CtxId(c)
        while entry.index != 0 and row.entry_kind == 0:
            st.fmt_charge(1)
            entry = row.parent
            row = view.context(entry)
        c = st.engine.w[].intern_context(entry, current, row.sorts).index
        _settle(st)
    return c


def _dag_arith_profile(state: ArcPointer[_DagState], row: Int) raises LibError -> _DagArithmeticData:
    ref st = state[]
    st.fmt_charge(1)
    var ty: UInt32
    try:
        ty = _node_type(st, st.syntax[row].node)
    except e:
        raise _failed(st, e, String("reading expression type for arithmetic: ", e))
    var found = st.tables.arithmetic.get(ty)
    if not found:
        raise LibError(LibErrorKind.UNSUPPORTED, "this type has no arithmetic profile; bind its operations explicitly")
    return found.value().copy()


def _dag_arith_app(state: ArcPointer[_DagState], function: Int, args: List[Int], var label: String,
                   form: Int) raises LibError -> Expr:
    var out = _run_expr(state, _OP_APPLY, function, args.copy(), label.copy(), -1)
    state[].syntax[out._row].form = form
    state[].syntax[out._row].label = label^
    return out


def _dag_arith_binary(state: ArcPointer[_DagState], left: Int, right: Int, operation: Int) raises LibError -> Expr:
    var profile = _dag_arith_profile(state, left)
    var function = profile.add if operation == 0 else (profile.mul if operation == 1 else profile.sub)
    if function < 0:
        raise LibError(LibErrorKind.UNSUPPORTED, "subtraction requires a negation operation")
    var spelling = String("+" if operation == 0 else ("*" if operation == 1 else "-"))
    return _dag_arith_app(state, function, [left, right], spelling^, 2)


def _dag_arith_number(state: ArcPointer[_DagState], profile: _DagArithmeticData, value: Int) raises LibError -> Expr:
    ref st = state[]
    if profile.literal != NONE:
        var d = Session(_state=state.copy())
        var lit_val = LiteralValue(Rational(value)) if profile.rational else (
            LiteralValue(PolyValue.constant(Rational(value))) if profile.polynomial else LiteralValue(Integer(value))
        )
        var out = d.literal(Declaration(state, st.epoch, profile.literal), lit_val)
        st.syntax[out._row].label = String(value)
        st.syntax[out._row].numeric = True
        return out
    if value < 0 and profile.neg < 0:
        raise LibError(LibErrorKind.UNSUPPORTED, "negative numerals require a bound negation operation")
    var mag = -value if value < 0 else value
    st.fmt_charge(UInt64(mag) + 2)
    var current_row: Int
    if mag == 0:
        current_row = profile.zero
    elif mag == 1:
        current_row = profile.one
    else:
        current_row = profile.one
        for _ in range(1, mag):
            current_row = _run_expr(state, _OP_APPLY, profile.add, [current_row, profile.one], String(), -1)._row
    if value < 0:
        current_row = _run_expr(state, _OP_APPLY, profile.neg, [current_row], String(), -1)._row
    var node = st.syntax[current_row].node
    var row = _atom_row(st, node, String(value), profile.kind, numeric=True)
    return Expr(state, st.epoch, row)


def _dag_arith_number_for(state: ArcPointer[_DagState], row: Int, value: Int) raises LibError -> Expr:
    var profile = _dag_arith_profile(state, row)
    return _dag_arith_number(state, profile, value)


def _dag_arith_neg(state: ArcPointer[_DagState], row: Int) raises LibError -> Expr:
    var profile = _dag_arith_profile(state, row)
    if profile.neg < 0:
        raise LibError(LibErrorKind.UNSUPPORTED, "this arithmetic profile has no negation operation")
    return _dag_arith_app(state, profile.neg, [row], String("-"), 6)


def _dag_arith_pow(state: ArcPointer[_DagState], row: Int, exponent: Int) raises LibError -> Expr:
    if exponent < 0:
        raise LibError(LibErrorKind.UNSUPPORTED, "negative powers need inverse semantics, which are not bound here")
    var profile = _dag_arith_profile(state, row)
    ref st = state[]
    st.fmt_charge(UInt64(exponent) + 4)
    var d = Session(_state=state.copy())
    var marks = d._marks()
    try:
        var carrier = TypeExpr(state, st.epoch, profile.kind)
        var held = Dict[Int, Int]()
        var fixed = d._fix_internal(d.root(), String("_power_base_", len(st.syntax)), "·power·base", carrier, held)
        var base_expr = fixed[1]
        var body = Expr(state, st.epoch, profile.one) if exponent == 0 else base_expr
        var mul_expr = Expr(state, st.epoch, profile.mul)
        for _ in range(1, exponent):
            body = mul_expr(body, base_expr)
        var fn_expr = dag_lambda(base_expr, body)
        return _dag_arith_app(state, fn_expr._row, [row], String("**", exponent), 5)
    except e:
        _rollback(st, marks)
        raise e^


def implies(left: Expr, right: Expr) raises LibError -> Expr:
    """Build the implication `left → right`.

    Args:
        left: Antecedent proposition.
        right: Consequent proposition.

    Returns:
        Checked implication proposition.

    Raises:
        LibError: On non-propositions, invalid handles, or exhaustion.
    """
    _live_pair(left, right)
    return _run_expr(left._state.copy(), _OP_IMP, left._row, [right._row], String("→"), -1)


def dag_iff(left: Expr, right: Expr) raises LibError -> Expr:
    """The biconditional, as `iff`: the core's `core.iff` applied, printed `↔`.

    Args:
        left: The left proposition.
        right: The right proposition, of the same session.

    Returns:
        `left ↔ right`.

    Raises:
        LibError: As `Expr.__call__`.
    """
    _live_pair(left, right)
    return _run_expr(left._state.copy(), _OP_IFF, left._row, [right._row], String("↔"), -1)


def dag_lambda(variable: Expr, body: Expr) raises LibError -> Expr:
    """A function binding a session variable, as `lambda_`.

    Args:
        variable: A variable of `Session.bound_var`.
        body: The body.

    Returns:
        `λvariable:τ. body`.

    Raises:
        LibError: `SHAPE` when `variable` is not a bound variable; as `Expr.__call__`.
    """
    _live_pair(variable, body)
    return _run_expr(variable._state.copy(), _OP_LAMBDA, body._row, List[Int](), String("λ"), variable._row)


def forall(variable: Expr, body: Expr) raises LibError -> Expr:
    """Build the universal quantification `∀variable. body`.

    Args:
        variable: Bound variable expression.
        body: Quantified proposition.

    Returns:
        Checked universal proposition.

    Raises:
        LibError: On invalid variable, non-proposition body, or exhaustion.
    """
    _live_pair(variable, body)
    return _run_expr(variable._state.copy(), _OP_FORALL, body._row, List[Int](), String("∀"), variable._row)


def dag_exists(variable: Expr, body: Expr) raises LibError -> Expr:
    """An existential proposition binding a session variable, as `exists`.

    Args:
        variable: A variable of `Session.bound_var`.
        body: A proposition.

    Returns:
        `∃variable:τ. body`.

    Raises:
        LibError: As `dag_lambda`.
    """
    _live_pair(variable, body)
    return _run_expr(variable._state.copy(), _OP_EXISTS, body._row, List[Int](), String("∃"), variable._row)


def dag_arrow(domain: TypeExpr, codomain: TypeExpr) raises LibError -> TypeExpr:
    """A function type, as `arrow`.

    Args:
        domain: The argument type.
        codomain: The result type, of the same session.

    Returns:
        `domain → codomain`.

    Raises:
        LibError: `SHAPE` for parameters from different proof headers, `KERNEL` for a stale handle,
            `WRONG_KERNEL` across sessions, or `LIMIT`.
    """
    var state = domain._state.copy()
    _ = _argument_scope(state, [domain, codomain])
    def build(state: ArcPointer[_DagState]) raises LibError {imm} -> _DagTypeSyntax:
        ref st = state[]
        var node = _arrow_node(st, st.types[domain._row].node, st.types[codomain._row].node)
        return _DagTypeSyntax(node, String(), domain._row, codomain._row, List[Int]())

    return _operation_after[_DagTypeSyntax, TypeExpr](state, "building the type: ", build, _published_type)


def acu_constants(session: Session, mut budget: Budget) raises LibError -> Dict[UInt32, Bool]:
    """Return the set of registered ACU operator declaration ids visible in `session`.

    A client keys its matching on declarations; this answers which are ACU without reading storage. An operator is
    declared at some instance `c[ρ̄]` (the row's operands 1.. give which); a constant made ACU at one instance is
    listed once, so a client treating every instance as ACU is conservative, its results checked.

    Args:
        session: Owning session.
        budget: Work allowance.

    Returns:
        Map of ACU operator declaration ids.

    Raises:
        LibError: `SHAPE` when the session is closed; `KERNEL` when the bank cannot be read; `LIMIT` on exhaustion.
    """
    ref st = session._state[]
    _alive(st)
    var result = Dict[UInt32, Bool]()
    var count: Int
    try:
        var view = st.ws[][].verified_view()
        count = Int(view.counts_at(view.watermark())[T_DECL])
    except e:
        raise _kernel_error("reading the declarations: ", e)
    var charge = UInt64(count) + 1
    try:
        budget.charge(charge)
    except e:
        raise LibError(LibErrorKind.LIMIT, String("ACU constants: ", e))
    st.fmt_charge(charge)
    try:
        var view = st.ws[][].verified_view()
        var theory = TheoryId(st.engine.theory)
        for d in range(count):
            var decl_id = DeclId(UInt32(d))
            if view.decl_kind(decl_id) == DECL_ACU_OPERATOR and view.visible(theory, decl_id):
                result[view.decl_operand(decl_id, 0)] = True
    except e:
        raise _kernel_error("reading the declarations: ", e)
    return result^


def acu_operators(session: Session, mut budget: Budget) raises LibError -> List[UInt32]:
    """Return the sorted list of registered ACU operator declaration ids visible in `session`.

    Each returned id matches `Declaration.declaration()` (and `ExprView.declaration.value().declaration()`).

    Args:
        session: Owning session.
        budget: Work allowance.

    Returns:
        Distinct ACU operator declaration ids in ascending order.

    Raises:
        LibError: `SHAPE` when the session is closed; `KERNEL` when the bank cannot be read; `LIMIT` on exhaustion.
    """
    var found = acu_constants(session, budget)
    var n = len(found)
    ref st = session._state[]
    var copy_charge = UInt64(n) + 1
    try:
        budget.charge(copy_charge)
    except e:
        raise LibError(LibErrorKind.LIMIT, String("ACU operators: ", e))
    st.fmt_charge(copy_charge)
    var out = List[UInt32](capacity=n)
    for entry in found.items():
        out.append(entry.key)
    if n <= 1:
        return out^
    # Iterative O(n log n) merge sort with explicit per-pass budget accounting.
    var tmp = List[UInt32](length=n, fill=UInt32(0))
    var width = 1
    while width < n:
        var pass_charge = UInt64(n)
        try:
            budget.charge(pass_charge)
        except e:
            raise LibError(LibErrorKind.LIMIT, String("ACU operators sort: ", e))
        st.fmt_charge(pass_charge)
        var left = 0
        while left < n:
            var mid = min(left + width, n)
            var right = min(left + 2 * width, n)
            var i = left
            var j = mid
            var k = left
            while i < mid and j < right:
                if out[i] <= out[j]:
                    tmp[k] = out[i]
                    i += 1
                else:
                    tmp[k] = out[j]
                    j += 1
                k += 1
            while i < mid:
                tmp[k] = out[i]
                i += 1
                k += 1
            while j < right:
                tmp[k] = out[j]
                j += 1
                k += 1
            for m in range(left, right):
                out[m] = tmp[m]
            left += 2 * width
        width *= 2
    return out^


def compare(session: Session, a: Expr, b: Expr) raises LibError -> Int:
    """Compare two expressions by alpha-invariant structural order.

    The order is T1.6's. Locals are ordered by their hash (of their binding depth, name and type), then binding
    depth, which counts rebases and the engine's anchors, then name, then `LOCAL` row for locals that tie on all of
    these on different chains; it is the same in every bank only for terms without locals.

    Args:
        session: Owning session.
        a: First expression.
        b: Second expression.

    Returns:
        `-1`, `0`, or `1`.

    Raises:
        LibError: `KERNEL` for a stale handle or an unreadable node; `LIMIT` when the session's allowance cannot
            cover the pairs visited (one unit each, as the checker charges).
    """
    _same(session._state, a._state)
    _same(session._state, b._state)
    var x = a.node()
    var y = b.node()
    ref st = session._state[]
    var view = st.engine.producing_view()
    var s = Scratch(ScratchLimits(1 << 12, 1 << 24))
    s.steps = st.budget.remaining
    var c: Int
    try:
        c = compare_refs(view, s, UInt64(x), UInt64(y))
    except e:
        var spent = min(s.charged, st.budget.remaining)
        st.budget.remaining -= spent
        var le = LibError(e)
        if le._is_limit():
            raise _classified_error(le, LibErrorKind.LIMIT, String("comparing terms: ", e))
        raise _kernel_error("comparing terms: ", e)
    st.fmt_charge(s.charged)
    return c


def _dag_convertible(session: Session, a: Expr, b: Expr) raises LibError -> Bool:
    # Whether `convert` with no unfolding accepts the one expression for the other, with
    # no definitions: their nodes canonical for the current signature are one node after D_∅ (Corollary C-8a). It
    # leaves no row (G9) and charges the session's allowance for the nodes visited.
    session._operand(a)
    session._operand(b)
    ref st = session._state[]
    _begin(st)
    var marks = session._marks()
    var work = Budget(st.budget.remaining)
    var same: Bool
    try:
        var x = _canonical_node(st, a._row)
        var y = _canonical_node(st, b._row)
        work = Budget(st.budget.remaining)
        same = st.engine.convertible(UInt64(x), UInt64(y), work)
    except e:
        # The work the check spent is paid on failure too.
        if work.remaining < st.budget.remaining:
            st.budget.remaining = work.remaining
        raise _undone(st, marks, e, String("conversion: ", e))
    var spent = st.budget.remaining - work.remaining
    # A query that wrote nothing to the workspace needs no truncation: one would bump the epoch and add a record
    # every handle check scans from then on. The engine's caches are still returned to their marks.
    var wrote = False
    try:
        var now = st.ws[][].mark()
        for t in range(TABLES):
            if now.counts[t] != marks.ws.counts[t]:
                wrote = True
        if not wrote:
            st.engine.truncate(marks.engine)
    except e:
        raise _kernel_error("truncating the session's workspace: ", e)
    if wrote:
        _rollback(st, marks)
    st.fmt_charge(spent)
    return same


def _frames_used(session: Session, step: Step, frames: List[Frame]) raises LibError -> List[Bool]:
    # Which of the frames `discharge` would turn into a binder for the step: an assume frame whose hypothesis, or a
    # fix frame whose variable, is in the step's D-set (as `discharge` reads it).
    step._check()
    ref st = session._state[]
    var used = Dict[Int, Bool]()
    try:
        var view = st.engine.w[].view()
        var row = view.proof(ProofId(step._proof))
        for i in range(view.dset_count(row.deps)):
            var item = view.dset_item(row.deps, i)
            if (item >> 32) == DEP_HYP or (item >> 32) == DEP_LOCAL:
                used[Int(item)] = True
    except e:
        raise _kernel_error("reading the bank: ", e)
    var result = List[Bool]()
    for f in frames:
        _same(session._state, f._state)
        f._check()
        var hit = False
        if f._kind == _FRAME_ASSUME:
            hit = Int((DEP_HYP << 32) | UInt64(f._context)) in used
        elif f._kind == _FRAME_FIX:
            hit = Int((DEP_LOCAL << 32) | UInt64(st.syntax[f._row].local)) in used
        result.append(hit)
    return result^


# `_own`: the handle belongs to this session (`_same`, WRONG_KERNEL) and is live (its `_check`, KERNEL), in that order.
def _own(state: ArcPointer[_DagState], handle: Fact) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: Declaration) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: TypeExpr) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: Expr) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: Frame) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: Definition) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: Class) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: TypeConstructor) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: Specification) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: Subset) raises LibError:
    _same(state, handle._state)
    handle._check()


def _own(state: ArcPointer[_DagState], handle: Step) raises LibError:
    _same(state, handle._state)
    handle._check()


def _live_pair(left: Expr, right: Expr) raises LibError:
    # Two operands of one session (WRONG_KERNEL), then each live (KERNEL), left first.
    _same(left._state, right._state)
    left._check()
    right._check()


def _run_expr(state: ArcPointer[_DagState], op: Int, var first: Int, var rest: List[Int], var label: String,
              var variable: Int, signature: UInt32 = NONE) raises LibError -> Expr:
    # One expression operation: every operand live; build into the workspace; the result's type is
    # inferred, refusing an ill-typed term; then the rows are decided and checked, and the handle made. A failure
    # truncates the workspace and the engine to their marks (G9); the authored rows of a failed call stay unreachable.
    ref st = state[]
    # The operands' handles were checked by the caller, each at its own generation (G6).
    if variable >= 0 and st.syntax[variable].local == NONE:
        raise LibError(LibErrorKind.SHAPE, "quantifiers require a variable created with bound_var")
    var marks = _start(st)
    try:
        if signature != NONE:
            var memo = Dict[Int, Int]()
            if st.syntax[first].signature != signature:
                first = _rebuilt(st, first, memo, signature)
            for i in range(len(rest)):
                if st.syntax[rest[i]].signature != signature:
                    rest[i] = _rebuilt(st, rest[i], memo, signature)
            if variable >= 0 and st.syntax[variable].signature != signature:
                variable = _rebuilt(st, variable, memo, signature)
        var row = _build_expr(st, op, first, rest, label, variable, signature)
        _settle(st)
        return Expr(state, st.epoch, row)
    except e:
        _rollback(st, marks)
        if _is_context_scope(e):
            # The term's locals lie on two chains (the checker's chain detail, DETAIL_CONTEXT): a bound variable with
            # a fixed one, or fixed variables of sibling frames. Another SCOPE keeps its own kind and message.
            raise _classified_error(e, LibErrorKind.SHAPE, String("building the expression: its variables lie on two chains of ",
                                                      "frames (a bound_var with a fixed variable, or fixed variables ",
                                                      "of sibling frames); bind a variable fixed on their common ",
                                                      "chain (", e, ")"))
        raise _failed(st, e, String("building the expression: ", e))


def _type_var(state: ArcPointer[_DagState], name: String, sort: List[Class]) raises LibError -> TypeExpr:
    # A type variable of the empty sort, or of the classes' sort (normalized by the engine, K2.8).
    _alive(state[])
    if name.byte_length() == 0:
        raise LibError(LibErrorKind.SHAPE, "a type variable needs a name")
    var classes = List[UInt64]()
    for c in sort:
        _own(state, c)
        classes.append(UInt64(c._decl))
    ref st = state[]
    st.fmt_charge(UInt64(name.byte_length()) + UInt64(len(sort)) + 1)
    def build(state: ArcPointer[_DagState]) raises LibError {imm} -> _DagTypeSyntax:
        ref st = state[]
        var pool = _pool(st, name)
        var node = UInt32(st.engine.sorted_type_variable(pool, Span(classes), st.work)) if len(classes) > 0 else UInt32(st.engine.type_variable(pool, st.work))
        return _DagTypeSyntax(node, name.copy(), -1, -1, List[Int]())

    return _operation_after[_DagTypeSyntax, TypeExpr](state, t"the type variable {name}: ", build, _published_type)


def _checked_header(state: ArcPointer[_DagState], body: Expr, params: List[TypeExpr]) raises LibError -> List[UInt32]:
    # Builders can bind a parameter their result does not use. Only authenticated, distinct type variables
    # may appear in the header, and every free variable of the declared expression must be bound.
    _ = _argument_scope(state, params)
    ref st = state[]
    var nodes = List[UInt32](capacity=len(params))
    var bound = Dict[UInt32, Bool]()
    var view = st.ws[][].verified_view()
    for kind in params:
        var node = kind.node()
        var variable: Bool
        try:
            variable = view.node_head(NodeId(node)).index == view.core().tvar
        except e:
            raise _failed(st, e, String("reading a declaration parameter: ", e))
        if not variable or node in bound:
            raise LibError(LibErrorKind.SHAPE, "a declaration header requires distinct type variables")
        nodes.append(node)
        bound[node] = True
    var free: List[UInt32]
    try:
        free = _first_tvars(st, st.syntax[body._row].node)
    except e:
        raise _failed(st, e, String("reading the declaration's free type variables: ", e))
    for node in free:
        st.fmt_charge(1)
        if node not in bound:
            raise LibError(LibErrorKind.SHAPE, "the declaration mentions an unbound type parameter")
    return nodes^


def _constant_at(state: ArcPointer[_DagState], name: String, type_args: List[TypeExpr]) raises LibError -> Expr:
    # A constant's instance c[τ̄] as an authored atom: `_constant_instance`, then decided and checked.
    _ = _argument_scope(state, type_args)
    ref st = state[]
    st.fmt_charge(UInt64(name.byte_length()) + UInt64(len(type_args)) + 1)
    var marks = _start(st)
    var nodes = List[UInt32]()
    for t in type_args:
        nodes.append(st.types[t._row].node)
    var node: UInt32
    try:
        node = _constant_instance(st, name, nodes)
    except e:
        _rollback(st, marks)
        raise e^
    try:
        _settle(st)
        var row = _atom_row(st, node, name.copy())
        return Expr(state, st.epoch, row)
    except e:
        raise _undone(st, marks, e, String("the constant ", name, " at type arguments: ", e))


comptime _FRAME_BASE = 0


comptime _FRAME_FIX = 1


comptime _FRAME_ASSUME = 2


struct Frame(ImplicitlyCopyable):
    """A frame of a `Session`'s natural-deduction derivations: the session's base, a fixed variable, or an
    assumption; valid while its row is (G6)."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _context: UInt32
    var _kind: Int
    var _row: Int
    var _local: Bool
    var _parent_local: Bool
    var _name: String

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, context: UInt32, kind: Int, row: Int,
                 local: Bool, parent_local: Bool, name: String = ""):
        """Internal; frames come from session operations.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            context: Its `CONTEXT` row.
            kind: Base 0, fix 1, assume 2.
            row: The fixed variable's or the assumption's authored-syntax row; -1 for the base.
            local: Whether steps under it print `[local]`: false for the base, true for a fix or an assumption.
            parent_local: The same for its parent, which a step that discharges it lies under.
            name: An assumption's name, which its hypothesis prints; empty for none and never checked for
                uniqueness, so two assumptions of one name print alike.
        """
        self._state = state.copy()
        self._generation = generation
        self._context = context
        self._kind = kind
        self._row = row
        self._local = local
        self._parent_local = parent_local
        self._name = name

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_CONTEXT, self._context)

    def _install_rebase(mut self, context: UInt32):
        # An unchanged lexical frame keeps its name and receipt in place.
        if context != self._context:
            self = Frame(self._state, self._state[].epoch, context, _FRAME_BASE, -1, self._local, self._local)

    def context(self) raises LibError -> UInt32:
        """The frame's `CONTEXT` row.

        Returns:
            The row.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._context


struct Definition(ImplicitlyCopyable):
    """A definition a session declared: its constant and its defining equation."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _decl: UInt32
    var _atom: Int
    var _equation: Int
    var _statement: UInt32
    var _params: Int

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, decl: UInt32, atom: Int, equation: Int,
                 statement: UInt32, params: Int):
        """Internal; definitions come from `Session.define`.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            decl: Its `DECL` row.
            atom: The constant's authored-syntax row, at its declared type.
            equation: The equation's authored-syntax row.
            statement: The equation's node.
            params: Its type-parameter count.
        """
        self._state = state.copy()
        self._generation = generation
        self._decl = decl
        self._atom = atom
        self._equation = equation
        self._statement = statement
        self._params = params

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_DECL, self._decl)

    def _symbol_occurrence(self) raises LibError -> Expr:
        ref st = self._state[]
        ref atom = st.syntax[self._atom]
        st.fmt_charge(UInt64(atom.label.byte_length()) + 1)
        var row = _atom_row(st, atom.node, atom.label.copy(), atom.type_id)
        return Expr(self._state, st.epoch, row)

    def symbol(self, type_args: List[TypeExpr] = List[TypeExpr]()) raises LibError -> Expr:
        """The defined constant, as `Definition.symbol`: at its declared type, or at type arguments.

        Args:
            type_args: Its type parameters' instances, in order; none for a monomorphic definition.

        Returns:
            The constant, or its instance.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused instance; `UNSUPPORTED` for a polymorphic definition
                without type arguments; `SHAPE` for another number of type arguments; `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        if Int(self._decl) in st.tables.header_params:
            var header = _declaration_header(st, self._decl)
            if len(header) != len(type_args):
                raise LibError(LibErrorKind.SHAPE, "a definition requires every declared type argument")
            _ = _argument_scope(self._state, type_args)
            var args = Dict[UInt32, TypeExpr]()
            for i in range(len(header)):
                args[header[i]] = type_args[i]
            var ordered = List[TypeExpr](capacity=self._params)
            var view = st.ws[][].verified_view()
            for i in range(self._params):
                st.fmt_charge(1)
                var parameter: UInt32
                try:
                    parameter = view.decl_param(DeclId(self._decl), i).index
                except e:
                    raise _failed(st, e, String("reading a definition parameter: ", e))
                var arg = args.get(parameter)
                if not arg:
                    raise LibError(LibErrorKind.SHAPE, "the definition scheme contains an undeclared parameter")
                ordered.append(arg.value())
            if not len(type_args):
                return self._symbol_occurrence()
            st.fmt_charge(UInt64(len(type_args)) + 1)
            var actual = List[_DagTypeArgument](capacity=len(type_args))
            for argument in type_args:
                actual.append(_DagTypeArgument(argument._row, argument._generation))
            var row: Int
            if len(ordered):
                row = _constant_at(self._state, st.syntax[self._atom].label, ordered)._row
            else:
                row = self._symbol_occurrence()._row
            st.definition_arguments += UInt64(len(actual))
            st.syntax[row].definition_args = ArcPointer(actual^)
            st.syntax[row].definition_dependencies = True
            return Expr(self._state, st.epoch, row)
        if len(type_args) == 0:
            if self._params != 0:
                raise LibError(LibErrorKind.UNSUPPORTED, "a polymorphic definition's symbol needs type arguments")
            return self._symbol_occurrence()
        return _constant_at(self._state, self._state[].syntax[self._atom].label, type_args)

    def __call__(self, *args: Expr) raises LibError -> Expr:
        """Apply the defined constant to term arguments at its monomorphic type.

        Args:
            args: Term arguments in application order.

        Returns:
            The application of the defined symbol.

        Raises:
            LibError: A generic definition, an invalid application, a foreign or stale handle, or exhausted work.
        """
        var symbol = self.symbol()
        self._state[].fmt_charge(UInt64(len(args)))
        var terms = List[Expr](capacity=len(args))
        for term in args:
            terms.append(term)
        return symbol.apply(terms)

    def equation(self) raises LibError -> Fact:
        """The checked defining equation `c = t`, as `Definition.equation`.

        Returns:
            The fact.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return Fact(self._state, self._generation, self._decl, self._statement)


struct Class(ImplicitlyCopyable):
    """A class of a session (Definition Y-8)."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _decl: UInt32
    var _name: String

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, decl: UInt32, name: String):
        """Internal; classes come from `ClassBuilder.finish` and `Session.import_class`.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            decl: Its `DECL` row.
            name: Its name.
        """
        self._state = state.copy()
        self._generation = generation
        self._decl = decl
        self._name = name

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_DECL, self._decl)

    def name(self) raises LibError -> String:
        """The class's name.

        Returns:
            The name.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._name

    def membership(self, kind: TypeExpr) raises LibError -> Expr:
        """The proposition that a type belongs to the class, `class.c(TYPE[τ])`, as `Class.membership`; evidence of
        nothing.

        Args:
            kind: A type of this session.

        Returns:
            The proposition.

        Raises:
            LibError: `KERNEL` for a stale handle; `WRONG_KERNEL` for another session's type; `LIMIT`.
        """
        _same(self._state, kind._state)
        self._check()
        kind._check()
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Expr:
            ref st = state[]
            var row = _membership_row(st, self._decl, self._name, kind._row)
            return Expr(state, st.epoch, row)
        return _operation[Expr](self._state, "the membership: ", build)

    def token(self, kind: TypeExpr) raises LibError -> Expr:
        """A type's token `TYPE[τ]` (Definition Y-7), the argument of `membership`'s predicate.

        Args:
            kind: A type of this session.

        Returns:
            The token.

        Raises:
            LibError: `KERNEL` for a stale handle; `WRONG_KERNEL` for another session's type; `LIMIT`.
        """
        _same(self._state, kind._state)
        self._check()
        kind._check()
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Expr:
            ref st = state[]
            var row = _token_row(st, kind._row)
            return Expr(state, st.epoch, row)
        return _operation[Expr](self._state, "the token: ", build)

    def predicate(self) raises LibError -> Expr:
        """The class predicate `class.c` as a constant, an instance at `Prop`. It is not a transparent definition:
        `Session.convert` does not unfold it; a membership is proved from `definition_at`.

        Returns:
            The predicate.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT`.
        """
        self._check()
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> Expr:
            ref st = state[]
            var row = _predicate_row(st, self._name, st.ws[][].view().core().prop)
            return Expr(state, st.epoch, row)
        return _operation[Expr](self._state, "the predicate: ", build)

    def definition(self) raises LibError -> Step:
        """The class predicate's defining equation, `⊢ class.c = λt. ⟨the class's axioms at t⟩` (Definition Y-8), as an
        article's `definitionThm` of it gives it.

        The equation is over the predicate's type variable; `definition_at(τ)` gives it at a type, from which a
        membership is proved under the base frame: `congruence` with
        `eq_refl(base, token(τ))`, β (`convert`), `eq_sym`, and `eq_subst` along `λb. b` onto evidence of the axioms at
        τ (`truth` for a class without axioms), then β.

        Returns:
            The equation, under the base frame (transported there when the engine made it at its top).

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row; `UNSUPPORTED` for an equation the session cannot
                author; `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        var marks = _start(st)
        var p: UInt32
        try:
            p = _at_base(st, _class_definition_row(st, self._decl, self._name))
        except e:
            raise _undone(st, marks, e, String("the class's definition: ", e))
        var row: Int
        try:
            row = _author_conclusion(st, p, "the class's definition: ")
        except e:
            _rollback(st, marks)
            raise e^
        try:
            return _finish(self._state, p, row, List[Int](), False)
        except e:
            raise _undone(st, marks, e, String("the class's definition: ", e))

    def definition_at(self, kind: TypeExpr) raises LibError -> Step:
        """The class predicate's defining equation at a type τ: `⊢ class.c = λt. ⟨the axioms at t⟩` with the
        predicate's type variable instantiated at τ (Definition Q-8's `inst`), so that `app_thm` with
        `refl(token(τ))` applies it to τ's token.

        Args:
            kind: The type τ.

        Returns:
            The equation at τ, under the base frame.

        Raises:
            LibError: `KERNEL` for a stale handle or a refused row; `WRONG_KERNEL` for another session's type;
                `UNSUPPORTED` for an equation the session cannot author; `LIMIT`; `KERNEL` too for a stored
                equation with other than the predicate's one type variable. The session's rows are then unchanged;
                work charged before the refusal (reading the equation's type variables) stays spent.
        """
        _same(self._state, kind._state)
        self._check()
        kind._check()
        ref st = self._state[]
        var marks = _start(st)
        var p: UInt32
        var alphas: List[UInt32]
        try:
            p = _class_definition_row(st, self._decl, self._name)
            alphas = _first_tvars(st, _conclusion(st, p))
        except e:
            raise _undone(st, marks, e, String("the class's definition at a type: ", e))
        # Definition Y-8's predicate has exactly one type variable, its class's: a stored equation with any other
        # number is not the predicate's definition (the store's, not the caller's, fault).
        if len(alphas) != 1:
            _rollback(st, marks)
            raise LibError(LibErrorKind.KERNEL, String("the class's definition at a type: its equation has ",
                                                      len(alphas), " type variables, not the predicate's one"))
        var at: UInt32
        try:
            at = _at_base(st, _inst_row(st, p, alphas, [kind._row]))
        except e:
            raise _undone(st, marks, e, String("the class's definition at a type: ", e))
        var row: Int
        try:
            row = _author_conclusion(st, at, "the class's definition at a type: ")
        except e:
            _rollback(st, marks)
            raise e^
        try:
            return _finish(self._state, at, row, List[Int](), False)
        except e:
            raise _undone(st, marks, e, String("the class's definition at a type: ", e))

    def _ensure_laws(self) raises LibError -> Tuple[Fact, Fact]:
        self._check()
        var d = Session(_state=self._state.copy())
        var intro_name = String("class.", self._name, ".intro")
        var elim_name = String("class.", self._name, ".elim")
        try:
            return (d.fact(intro_name), d.fact(elim_name))
        except e:
            if e.kind != LibErrorKind.NO_MATCH:
                raise e^
        var marks = d._marks()
        var tx = d.transaction()
        var intro_step: Step
        var elim_step: Step
        try:
            var alpha = d.type_var("a")
            var member = self.membership(alpha)
            var base = d.root()
            var def_step = self.definition_at(alpha)
            var def_row = def_step._row
            if not _infix(self._state[], def_row, "="):
                raise LibError(LibErrorKind.SHAPE, "class definition is not an equation")
            var rhs_row = self._state[].syntax[def_row].args[1]
            if self._state[].syntax[rhs_row].form != 4 or len(self._state[].syntax[rhs_row].args) < 1:
                raise LibError(LibErrorKind.SHAPE, "class definition right-hand side is not a lambda")
            var body = Expr(self._state, self._state[].epoch, self._state[].syntax[rhs_row].args[0])
            var token = self.token(alpha)
            var applied = d.congruence(def_step, [d.eq_refl(base, token)])
            var equality = d.convert(applied, member == body)
            var suffix = 0
            var var_name = String("_class_p_", suffix)
            while var_name in self._state[].tables.bound_names:
                self._state[].fmt_charge(1)
                suffix += 1
                var_name = String("_class_p_", suffix)
            var held = Dict[Int, Int]()
            var fixed = d._fix_internal(base, var_name, "·class·p", d.prop_type(), held)
            var identity = dag_lambda(fixed[1], fixed[1])
            var held_body = d.assume(base, body)
            var forward = d.lift_to(d.eq_sym(equality), held_body)
            var intro = d.imp_intro(held_body, d.eq_subst(identity, forward, d.hypothesis(held_body)))
            var held_member = d.assume(base, member)
            var backward = d.lift_to(equality, held_member)
            var elim = d.imp_intro(held_member, d.eq_subst(identity, backward, d.hypothesis(held_member)))
            intro = d.convert(intro, implies(body, member))
            elim = d.convert(elim, implies(member, body))
            var kept = tx.commit(steps=[intro, elim])
            intro_step = kept._steps[0]
            elim_step = kept._steps[1]
        except e:
            try:
                tx.discard()
            except _:
                pass
            _rollback(self._state[], marks)
            raise e^
        try:
            var intro_fact = d.prove_step(intro_name, intro_step)
            var elim_fact = d.prove_step(elim_name, elim_step)
            return (intro_fact, elim_fact)
        except e:
            _rollback(self._state[], marks)
            raise e^

    def intro(self) raises LibError -> Fact:
        """Read (deriving and publishing once if needed) the generic introduction law for this class.

        Returns:
            `[α] ⊢ class.c₁(TYPE[α]) ∧ … ∧ A(α) → class.c(TYPE[α])`.

        Raises:
            LibError: On stale class or exhaustion.
        """
        return self._ensure_laws()[0]

    def elim(self) raises LibError -> Fact:
        """Read (deriving and publishing once if needed) the generic elimination law for this class.

        Returns:
            `[α] ⊢ class.c(TYPE[α]) → class.c₁(TYPE[α]) ∧ … ∧ A(α)`.

        Raises:
            LibError: On stale class or exhaustion.
        """
        return self._ensure_laws()[1]


def _constructor_named(mut st: _DagState, name: String,
                       mut failure: LibErrorKind) raises LibError -> Tuple[UInt32, UInt32, Int, UInt32]:
    # Checked K1.3 lookup; charge the finite theory vector before its indexed segment probes.
    var view = st.ws[][].verified_view()
    var pooled = view.lookup_bytes(name.as_bytes(), st.budget)
    if not pooled:
        failure = LibErrorKind.NO_MATCH
        raise LibError(LibErrorKind.KERNEL, String("no declaration named ", name))
    var theory = TheoryId(st.engine.theory)
    st.fmt_charge(UInt64(view.theory_count(theory)) + 1)
    var found = view.lookup_name(theory, pooled.value())
    if not found:
        failure = LibErrorKind.NO_MATCH
        raise LibError(LibErrorKind.KERNEL, String("no declaration named ", name))
    var kind = view.decl_kind(found.value())
    if kind != DECL_TYPE_CONSTRUCTOR and kind != DECL_TYPE_DEFINITION:
        failure = LibErrorKind.SHAPE
        raise LibError(LibErrorKind.KERNEL, "the declaration is not a type")
    var declaration = found.value().index
    var constructor = view.head_of(found.value())
    if not constructor:
        raise LibError(LibErrorKind.KERNEL, "the checked type declaration has no constructor head")
    var generation = st.epoch
    if declaration < view.counts_at(st.snapshot_seq)[T_DECL]:
        generation = 0
    return (declaration, constructor.value().index, Int(view.head(constructor.value()).arity), generation)


def _import_constructor_label(mut st: _DagState, label: String) raises LibError:
    """Refuse ambiguous import display text under the retained authoring contract.

    Walk the finite codepoints once; the byte-length charge admits all work before traversal (G2).
    """
    st.fmt_charge(UInt64(label.byte_length()) + 1)
    if label.byte_length() == 0 or label == "True" or label == "False" or label == "Prop":
        raise LibError(LibErrorKind.UNSUPPORTED, "an imported name would display as built-in syntax")
    var first = True
    for point in label.codepoints():
        var code = Int(point)
        if first and code >= 48 and code <= 57:
            raise LibError(LibErrorKind.UNSUPPORTED, "an imported name starting with a digit would display as a numeral")
        first = False
        if code < 128:
            var word = (code >= 48 and code <= 57) or (code >= 65 and code <= 90) or (code >= 97 and code <= 122)
            if not (word or code == 95 or code == 39 or code == 46):
                raise LibError(LibErrorKind.UNSUPPORTED, "an imported name with spaces or punctuation is not displayed")
            continue
        var letterlike = code >= 0x2100 and code <= 0x214F
        var symbol = (code <= 0xBF or code == 0xD7 or code == 0xF7
                      or (code >= 0x2000 and code <= 0x2BFF and not letterlike)
                      or (code >= 0x3000 and code <= 0x303F) or (code >= 0xFE00 and code <= 0xFFFF))
        if symbol:
            raise LibError(LibErrorKind.UNSUPPORTED, "an imported name with symbols or spaces is not displayed")


struct TypeConstructor(ImplicitlyCopyable):
    """A type constructor `κ` of a session."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _decl: UInt32
    var _head: UInt64
    var _name: String
    var _arity: Int

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, decl: UInt32, head: UInt64, name: String,
                 arity: Int):
        """Internal; constructors come from `Session.type_constructor`.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            decl: Its `DECL` row.
            head: Its head.
            name: Its name.
            arity: Its number of type arguments.
        """
        self._state = state.copy()
        self._generation = generation
        self._decl = decl
        self._head = head
        self._name = name
        self._arity = arity

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_DECL, self._decl)

    def name(self) raises LibError -> String:
        """The constructor's name.

        Returns:
            The name.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._name

    def arity(self) raises LibError -> Int:
        """The constructor's number of type arguments.

        Returns:
            The arity.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._arity

    def __call__(self, *args: TypeExpr) raises LibError -> TypeExpr:
        """Apply the constructor to ordered type arguments, as `TypeConstructor.__call__`.

        Args:
            args: Exactly `arity()` types owned by this session.

        Returns:
            The checked applied type, through `apply`.

        Raises:
            LibError: `SHAPE` for wrong arity or a closed session; `WRONG_KERNEL` for a foreign type;
                `KERNEL` for a stale handle; `LIMIT` on exhausted work.
        """
        self._check()
        self._state[].fmt_charge(UInt64(len(args)))
        var types = List[TypeExpr](capacity=len(args))
        for argument in args:
            types.append(argument)
        return self.apply(types)

    def apply(self, args: List[TypeExpr]) raises LibError -> TypeExpr:
        """The type `κ(τ̄)`, as `TypeConstructor.apply`.

        Args:
            args: One type per argument, with rigid variables from at most one proof header.

        Returns:
            The type.

        Raises:
            LibError: `SHAPE` for incompatible proof headers, another number of arguments or a merged fork's constructor; `KERNEL` for a stale
                handle; `WRONG_KERNEL` for another session's type; `LIMIT`.
        """
        _alive(self._state[])
        self._check()
        _ = _argument_scope(self._state, args)
        if len(args) != self._arity:
            raise LibError(LibErrorKind.SHAPE, String("the constructor ", self._name, " takes ", self._arity,
                                                      " arguments, not ", len(args)))
        def build(state: ArcPointer[_DagState]) raises LibError {imm} -> _DagTypeSyntax:
            ref st = state[]
            var nodes = List[UInt64]()
            var rows = List[Int]()
            for a in args:
                nodes.append(UInt64(st.types[a._row].node))
                rows.append(a._row)
            var node = UInt32(st.engine.type_application(self._head, Span(nodes), st.work))
            return _DagTypeSyntax(node, self._name.copy(), -1, -1, rows^)

        return _operation_after[_DagTypeSyntax, TypeExpr](self._state, t"applying the constructor {self._name}: ", build, _published_type)


struct ClassBuilder(Movable):
    """A class being declared: its type variable, superclasses and overloaded parameters, then `finish` with its
    axiom. `parameter` returns a pinned `Constant`."""

    var _state: ArcPointer[_DagState]
    var _name: String
    var _alpha: Int
    var _alpha_type: List[TypeExpr]
    var _supers: List[Class]
    var _params: List[UInt64]
    var _param_generations: List[UInt32]
    var _finished: Bool

    def __init__(out self, state: ArcPointer[_DagState], name: String):
        """Internal; builders come from `Session.class_`.

        Args:
            state: The session's state.
            name: The class's name.
        """
        self._state = state.copy()
        self._name = name
        self._alpha = -1
        self._alpha_type = List[TypeExpr]()
        self._supers = List[Class]()
        self._params = List[UInt64]()
        self._param_generations = List[UInt32]()
        self._finished = False

    def _open(self) raises LibError:
        if self._finished:
            raise LibError(LibErrorKind.SHAPE, "the class is finished")
        # What the builder holds must still be live (G6): its type variable, superclasses and parameters, each at the
        # generation it was made. A discard, checkout or rollback below one of them makes the builder stale.
        for t in self._alpha_type:
            t._check()
        for c in self._supers:
            c._check()
        for i in range(len(self._params)):
            _live_row(self._state, self._param_generations[i], T_HEAD, UInt32(self._params[i]))

    def type_var(mut self, name: String) raises LibError -> TypeExpr:
        """Declare the class's unique unsorted type variable `α`.

        Args:
            name: Variable name.

        Returns:
            The class's type variable.

        Raises:
            LibError: `SHAPE` for a second type variable, an empty name or a finished class; `LIMIT`.
        """
        self._open()
        if self._alpha >= 0:
            raise LibError(LibErrorKind.SHAPE, "a class has one type variable")
        var t = _type_var(self._state, name, List[Class]())
        self._alpha = t._row
        self._alpha_type.append(t)
        return t

    def bound_var(self, name: String, kind: TypeExpr) raises LibError -> Expr:
        """Create a bound variable for quantifying the class axiom.

        Args:
            name: Variable name.
            kind: Variable type.

        Returns:
            The bound variable expression.

        Raises:
            LibError: `SHAPE` for a finished class or duplicate variable name; `KERNEL` for stale handles; `LIMIT`.
        """
        self._open()
        var d = Session(_state=self._state.copy())
        return d.bound_var(name, kind)

    def superclass(mut self, class_: Class) raises LibError:
        """Add a direct superclass (deduplicated in first-occurrence order).

        Args:
            class_: Superclass of this session.

        Raises:
            LibError: `SHAPE` for a finished class; `KERNEL` for a stale class or builder; `WRONG_KERNEL` for another
                session's.
        """
        self._open()
        _own(self._state, class_)
        for existing in self._supers:
            self._state[].fmt_charge(1)
            if existing._decl == class_._decl:
                return
        self._supers.append(class_)

    def parameter(mut self, name: String, kind: TypeExpr) raises LibError -> Constant:
        """Declare an overloaded parameter of the class and return it as a `Constant`.

        Args:
            name: Fresh parameter name.
            kind: Type mentioning the class's type variable and no other.

        Returns:
            The overloaded constant handle supporting `.symbol([τ])`.

        Raises:
            LibError: On missing `type_var`, invalid name/type, or exhaustion.
        """
        var formal = self._parameter(name, kind)
        return dag_constant_from_formal(Session(_state=self._state.copy()), formal, self._alpha_type)

    def _parameter(mut self, name: String, kind: TypeExpr) raises LibError -> Expr:
        # The overloaded parameter at its declared type, as a formal expression.
        self._open()
        if self._alpha < 0:
            raise LibError(LibErrorKind.SHAPE, "declare the class's type variable before its parameters")
        _own(self._state, kind)
        if name.byte_length() == 0 or name == "Prop" or name == self._name or name == String("class.", self._name):
            raise LibError(LibErrorKind.SHAPE, "a class parameter needs a name other than the class's")
        ref st = self._state[]
        st.fmt_charge(UInt64(name.byte_length()) + 2)
        var marks = _start(st)
        var failure = LibErrorKind.KERNEL
        try:
            var pool = _pool(st, name)
            if st.engine.constant(pool, st.work) & UNKNOWN == 0:
                raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a constant named ", name, " is already declared"))
            var type = st.types[kind._row].node
            var head = st.engine.overloaded_constant(pool, UInt64(type), st.work)
            var view = st.engine.w[].view()
            var d = view.head(HeadId(UInt32(head))).decl
            var alpha = st.types[self._alpha].node
            if view.decl_operand(DeclId(d), 2) != 1 or view.decl_operand(DeclId(d), 3) != alpha:
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "a class parameter's type must mention the class's type variable and no other")
            var node = st.engine.w[].intern_node(HeadId(UInt32(head)), 0, Span([NodeId(alpha)]), st.work).index
            _ = _node_type(st, node)
            _settle(st)
            self._params.append(head)
            self._param_generations.append(st.epoch)
            var row = _atom_row(st, node, name.copy(), kind._row)
            return Expr(self._state, st.epoch, row)
        except e:
            _rollback(st, marks)
            raise _failed(st, e, String("the class parameter ", name, ": ", e), failure)

    def finish(mut self, axiom: Expr) raises LibError -> Class:
        """Declare the class with its axiom, publish its generic intro/elim laws, and return its `Class` handle.

        Args:
            axiom: Closed class axiom over the class's type variable.

        Returns:
            The declared class handle (with published `intro()` and `elim()` laws).

        Raises:
            LibError: `SHAPE` before `type_var`, for an open axiom or a finished class; `KERNEL` for another type
                variable, a superclass that is not visible, a used name, a stale handle or a refused row;
                `WRONG_KERNEL` for another session's axiom; `LIMIT`. Failure leaves the session as it was, its
                parameters declared.
        """
        var cls = self._declare(axiom)
        _ = cls.intro()
        return cls

    def _declare(mut self, axiom: Expr) raises LibError -> Class:
        # The class declared with its axiom.
        self._open()
        if self._alpha < 0:
            raise LibError(LibErrorKind.SHAPE, "declare the class's type variable before finishing it")
        _own(self._state, axiom)
        ref st = self._state[]
        st.fmt_charge(UInt64(self._name.byte_length()) + UInt64(len(self._supers) + len(self._params)) + 1)
        var marks = _start(st)
        var failure = LibErrorKind.KERNEL
        try:
            var node = st.syntax[axiom._row].node
            if _has_local(st, node):
                failure = LibErrorKind.SHAPE
                raise LibError(LibErrorKind.KERNEL, "the class axiom is not closed")
            if st.engine.constant(_pool(st, String("class.", self._name)), st.work) & UNKNOWN == 0:
                raise LibError.from_kind(ErrorKind.NAME_CLASH, String("a class named ", self._name, " is already declared"))
            var supers = List[UInt64]()
            for c in self._supers:
                supers.append(UInt64(c._decl))
            var d = st.engine.declare_class(_pool(st, self._name), Span(supers), Span(self._params), UInt64(node),
                                            st.work).index
            _settle(st)
            self._finished = True
            return Class(self._state, st.epoch, d, self._name)
        except e:
            _rollback(st, marks)
            raise _failed(st, e, String("the class ", self._name, ": ", e), failure)


struct Specification(Copyable, Movable):
    """A specification of a session (Definition Y-2): its constants and its law."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _decl: UInt32
    var _constants: List[Int]
    var _law: Fact

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, decl: UInt32, var constants: List[Int],
                 law: Fact):
        """Internal; specifications come from `Session.specification`.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            decl: Its `DECL` row.
            constants: The constants' authored rows, in order.
            law: Its law.
        """
        self._state = state.copy()
        self._generation = generation
        self._decl = decl
        self._constants = constants^
        self._law = law

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_DECL, self._decl)

    def constants(self) raises LibError -> List[Expr]:
        """The specified constants, one per name, each at its own type parameters, as `Specification.constants`.

        Returns:
            The constants.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT` before allocating the result.
        """
        self._check()
        self._state[].fmt_charge(UInt64(len(self._constants)) + 1)
        var out = List[Expr](capacity=len(self._constants))
        for r in self._constants:
            out.append(Expr(self._state, self._generation, r))
        return out^

    def symbol_type_params(self, index: Int) raises LibError -> List[TypeExpr]:
        """Read a specified symbol's header in the witness's declared order (Definition Y-2).

        Args:
            index: Zero-based position in `constants()`.

        Returns:
            An independent list, filtered to the variables of this symbol's type.

        Raises:
            LibError: `SHAPE` for an invalid index; `KERNEL` for a stale specification; `LIMIT`.
        """
        self._check()
        if index < 0 or index >= len(self._constants):
            raise LibError(LibErrorKind.SHAPE, "the specified symbol index is out of range")
        return _header_types(self._state, self._decl, UInt32(index + 1))

    def law(self) raises LibError -> Fact:
        """The law `φ[c̄/v̄]`, as `Specification.law`; `cite` takes it.

        Returns:
            The fact.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._law


struct Subset(ImplicitlyCopyable):
    """A subset type of a session (Definition Y-1): its type, its functions and its two laws."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _decl: UInt32
    var _kind: Int
    var _abs: Int
    var _rep: Int
    var _abs_rep: Fact
    var _rep_abs: Fact
    var _head: UInt64
    var _name: String
    var _arity: Int
    var _has_symbol_adapters: Bool

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, decl: UInt32, kind: Int, abs: Int,
                 rep: Int, abs_rep: Fact, rep_abs: Fact, head: UInt64, name: String, arity: Int,
                 retained: Bool = False):
        """Internal; subsets come from `Session.subset`.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            decl: Its `DECL` row.
            kind: The type's authored row.
            abs: The abstraction's authored row.
            rep: The representation's authored row.
            abs_rep: `∀value. abs(rep(value)) = value`.
            rep_abs: `∀value. P(value) = (rep(abs(value)) = value)`.
            head: The type constructor's head.
            name: The type's name.
            arity: Its number of type parameters.
            retained: Whether a transaction reissued this handle in its parent.
        """
        self._state = state.copy()
        self._generation = generation
        self._decl = decl
        self._kind = kind
        self._abs = abs
        self._rep = rep
        self._abs_rep = abs_rep
        self._rep_abs = rep_abs
        self._head = head
        self._name = name
        self._arity = arity
        self._has_symbol_adapters = arity > 0 and not retained

    def has_symbol_adapters(self) raises LibError -> Bool:
        """Whether the public Subset can expose its generic constructor and Constant handles.

        Returns:
            True for a parameterized subset returned directly by its builder.

        Raises:
            LibError: `KERNEL` for a stale subset.
        """
        self._check()
        return self._has_symbol_adapters

    def constructor(self) raises LibError -> TypeConstructor:
        """The type constructor `κ`, as `Subset.constructor`: a generic subset's type at other arguments.

        Returns:
            The constructor.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return TypeConstructor(self._state, self._generation, self._decl, self._head, self._name, self._arity)

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_DECL, self._decl)

    def kind(self) raises LibError -> TypeExpr:
        """The new type, as `Subset.kind`.

        Returns:
            The type.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return TypeExpr(self._state, self._generation, self._kind)

    def abstraction(self) raises LibError -> Expr:
        """`abs : σ → κ`, as `Subset.abstraction`.

        Returns:
            The constant.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return Expr(self._state, self._generation, self._abs)

    def representation(self) raises LibError -> Expr:
        """`rep : κ → σ`, as `Subset.representation`.

        Returns:
            The constant.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return Expr(self._state, self._generation, self._rep)

    def abs_rep(self) raises LibError -> Fact:
        """The law `∀value. abs(rep(value)) = value`, the type definition's part 3, as `Subset.abs_rep`.

        Returns:
            The fact; `cite` gives it closed.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._abs_rep

    def rep_abs(self) raises LibError -> Fact:
        """The law `∀value. P(value) = (rep(abs(value)) = value)`, part 4, as `Subset.rep_abs`.

        Returns:
            The fact; `cite` gives it closed.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._rep_abs

    def abstract(self, value: Expr) raises LibError -> Expr:
        """Apply this subset's abstraction function to a value of its carrier type, as `Subset.abstract`.

        Args:
            value: Expression of the subset's carrier type.

        Returns:
            `abs(value)` of this subset type.

        Raises:
            LibError: On stale/foreign handles, type mismatch, or exhaustion.
        """
        _same(self._state, value._state)
        self._check()
        var marks = _mark(self._state[])
        try:
            return self.abstraction()(value)
        except e:
            _rollback(self._state[], marks)
            raise e^

    def represent(self, value: Expr) raises LibError -> Expr:
        """Apply this subset's representation function to a value of this subset type, as `Subset.represent`.

        Args:
            value: Expression of this subset type.

        Returns:
            `rep(value)` of the subset's carrier type.

        Raises:
            LibError: On stale/foreign handles, type mismatch, or exhaustion.
        """
        _same(self._state, value._state)
        self._check()
        var marks = _mark(self._state[])
        try:
            return self.representation()(value)
        except e:
            _rollback(self._state[], marks)
            raise e^


@fieldwise_init
struct ClaimAttachment(Copyable, Movable):
    """An external claim a step rests on: the assume frame whose hypothesis carries it (`CONTEXT`), its position
    among the step's hypotheses, its proposition and the untrusted external metadata."""

    var frame: UInt32
    """The assume frame (the DAG's hypothesis identity, a `CONTEXT` row)."""
    var _frame_generation: UInt32
    var position: Int
    """Its index among the step's hypotheses, in frame order."""
    var proposition: Expr
    """The assumption as authored."""
    var query: String
    """The query sent to the external procedure."""
    var decider: String
    """The procedure's name."""
    var version: String
    """The procedure's version."""

    def _check(self) raises LibError:
        _live_row(self.proposition._state, self._frame_generation, T_CONTEXT, self.frame)
        self.proposition._check()

    def frame_context(self) raises LibError -> UInt32:
        """The assume frame's context row (`CONTEXT`).

        Returns:
            The assume frame context id.

        Raises:
            LibError: `KERNEL` if the claimed frame or proposition is stale.
        """
        self._check()
        return self.frame

    def hypothesis_position(self) raises LibError -> Int:
        """This claim's index among the step's hypotheses or exported guard prefix.

        Returns:
            Zero-based position.

        Raises:
            LibError: `KERNEL` if the claimed frame or proposition is stale.
        """
        self._check()
        return self.position

    def claimed_proposition(self) raises LibError -> Expr:
        """The claimed assumption as authored.

        Returns:
            The proposition expression.

        Raises:
            LibError: `KERNEL` if the claimed frame or proposition is stale.
        """
        self._check()
        return self.proposition

    def query_text(self) raises LibError -> String:
        """The query text sent to the external procedure.

        Returns:
            The query string.

        Raises:
            LibError: `KERNEL` if the claimed frame or proposition is stale.
        """
        self._check()
        return self.query.copy()

    def decider_name(self) raises LibError -> String:
        """The external decider's identifier.

        Returns:
            The decider name.

        Raises:
            LibError: `KERNEL` if the claimed frame or proposition is stale.
        """
        self._check()
        return self.decider.copy()

    def decider_version(self) raises LibError -> String:
        """The external decider's version string.

        Returns:
            The decider version.

        Raises:
            LibError: `KERNEL` if the claimed frame or proposition is stale.
        """
        self._check()
        return self.version.copy()


struct SubsetBuilder(Movable):
    """A generic subset type being defined in a session: its type parameters, then `finish` with the predicate and the
    nonemptiness witness."""

    var _state: ArcPointer[_DagState]
    var _name: String
    var _params: List[TypeExpr]

    def __init__(out self, state: ArcPointer[_DagState], name: String):
        """Internal; builders come from `Session.subset(name)`.

        Args:
            state: The session's state.
            name: The type's name.
        """
        self._state = state.copy()
        self._name = name
        self._params = List[TypeExpr]()

    def type_var(mut self, name: String, sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
        """Declare a type parameter of the subset, as `SubsetBuilder.type_var`.

        Args:
            name: A name no other parameter of this subset uses.
            sort: Its classes; empty by default.

        Returns:
            The parameter, for the predicate.

        Raises:
            LibError: `SHAPE` for a repeated or empty name; as `Session.type_var`.
        """
        for p in self._params:
            if self._state[].types[p._row].label == name:
                raise LibError(LibErrorKind.SHAPE, String("the parameter ", name, " repeats"))
        var t = _type_var(self._state, name, sort)
        self._params.append(t)
        return t

    def bound_var(self, name: String, kind: TypeExpr) raises LibError -> Expr:
        """A variable for the predicate's binders, as `SubsetBuilder.bound_var`.

        Args:
            name: A fresh name.
            kind: Its type.

        Returns:
            The variable.

        Raises:
            LibError: As `Session.bound_var`.
        """
        return Session(_state=self._state.copy()).bound_var(name, kind)

    def finish(mut self, predicate: Expr, inhabited: Fact, abs_name: Optional[String] = None,
               rep_name: Optional[String] = None) raises LibError -> Subset:
        """Define the generic subset `κ(ᾱ)`, as `SubsetBuilder.finish`.

        Args:
            predicate: A closed λ of type `σ → Prop` whose type variables are exactly the parameters.
            inhabited: A theorem (or an axiom) stating `∃x:σ. predicate(x)`, over type variables of its own: its key
                form is compared (Proposition I-5).
            abs_name: The abstraction function's name; `<name>_abs` by default.
            rep_name: The representation function's name; `<name>_rep` by default.

        Returns:
            The subset; `kind()` is `κ(ᾱ)` and `constructor()` gives it at other arguments.

        Raises:
            LibError: `SHAPE` without parameters (use `Session.subset(name, predicate, inhabited)`); as
                `Session.subset`, the kernel refusing a predicate with another type variable or a witness of
                another statement.
        """
        if len(self._params) == 0:
            raise LibError(LibErrorKind.SHAPE,
                           "a subset without type parameters uses subset(name, predicate, inhabited)")
        return Session(_state=self._state.copy()).subset(self._name, predicate, inhabited, self._params, abs_name,
                                                             rep_name)


struct InstanceDefinitionBuilder(Movable):
    """An instance definition with type parameters being made in a session: its parameters, then `finish` with the
    type arguments and the body."""

    var _state: ArcPointer[_DagState]
    var _constant: Expr
    var _params: List[TypeExpr]

    def __init__(out self, state: ArcPointer[_DagState], constant: Expr):
        """Internal; builders come from `Session.instance_definition(constant)`.

        Args:
            state: The session's state.
            constant: The overloaded constant at its declared type.
        """
        self._state = state.copy()
        self._constant = constant
        self._params = List[TypeExpr]()

    def type_var(mut self, name: String, sort: List[Class] = List[Class]()) raises LibError -> TypeExpr:
        """Declare a type parameter of the instance, as `InstanceDefinitionBuilder.type_var`.

        Args:
            name: A name no other parameter of this definition uses.
            sort: Its classes; empty by default.

        Returns:
            The parameter, for the type arguments and the body.

        Raises:
            LibError: `SHAPE` for a repeated or empty name; as `Session.type_var`.
        """
        for p in self._params:
            if self._state[].types[p._row].label == name:
                raise LibError(LibErrorKind.SHAPE, String("the parameter ", name, " repeats"))
        var t = _type_var(self._state, name, sort)
        self._params.append(t)
        return t

    def finish(mut self, type_args: List[TypeExpr], body: Expr) raises LibError -> Fact:
        """Declare `c[τ̄] = body`, generic over the parameters, as `InstanceDefinitionBuilder.finish`.

        Args:
            type_args: One type per parameter of the constant, built from the session's types and the parameters.
            body: A closed expression of the constant's type at those arguments.

        Returns:
            The equation.

        Raises:
            LibError: `SHAPE` for a parameter missing from the type arguments; as
                `Session.instance_definition`.
        """
        for p in self._params:
            p._check()
            var found = False
            for t in type_args:
                _own(self._state, t)
                var occurs: Bool
                try:
                    occurs = _type_occurs(self._state[], self._state[].types[p._row].node,
                                          self._state[].types[t._row].node)
                except e:
                    raise _failed(self._state[], e, String("reading a type: ", e))
                if occurs:
                    found = True
                    break
            if not found:
                raise LibError(LibErrorKind.SHAPE, "every parameter must occur in the type arguments")
        return Session(_state=self._state.copy()).instance_definition(self._constant, type_args, body)


struct _TypeOccursVisitor[bo: MutOrigin](GraphVisitor, Movable):
    comptime Node = UInt32
    comptime Error = LibError
    var budget: Pointer[Budget, Self.bo]
    var target: UInt32
    var found: Bool

    def __init__(out self, budget: Pointer[Budget, Self.bo], target: UInt32):
        self.budget = budget
        self.target = target
        self.found = False

    @always_inline
    def visit(mut self, node: UInt32) raises LibError -> Bool:
        if self.found:
            return False
        self.budget[].charge(1)
        if node == self.target:
            self.found = True
            return False
        return True


def _type_occurs(mut st: _DagState, x: UInt32, t: UInt32) raises LibError -> Bool:
    # Whether the type node x occurs in the type node t: a walk over t's distinct nodes, charged one unit each to the
    # session's allowance (G3; a shared type has exponentially many paths).
    var view = st.engine.w[].view()
    var graph = _DagNodeGraphView(Pointer(to=view))
    var visitor = _TypeOccursVisitor(Pointer(to=st.budget), x)
    var scratch = GraphScratch[UInt8]()
    dag_visit_memoized(graph, t, visitor, scratch)
    return visitor.found


struct Step(ImplicitlyCopyable, Writable):
    """A checked proof step of a `Session`: its proof row and its statement as authored; valid while its row is
    (G6)."""

    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _proof: UInt32
    var _row: Int
    var _hyps: ArcPointer[List[Int]]
    var _local: Bool
    var _name: String
    var _scheme: Optional[Fact]

    def __init__(out self, state: ArcPointer[_DagState], generation: UInt32, proof: UInt32, row: Int,
                 var hyps: List[Int], local: Bool, name: String = ""):
        """Internal; steps come from session operations.

        Args:
            state: The session's state.
            generation: The workspace's generation when made.
            proof: Its `PROOF` row.
            row: Its conclusion's authored-syntax row.
            hyps: Its hypotheses' rows, in the row's order.
            local: Whether it lies under a fixed variable or an assumption.
            name: A named assumption's name, which it prints first; empty for none.
        """
        self._state = state.copy()
        self._generation = generation
        self._proof = proof
        self._row = row
        self._hyps = ArcPointer(hyps^)
        self._local = local
        self._name = name
        self._scheme = None

    def _check(self) raises LibError:
        _live_row(self._state, self._generation, T_PROOF, self._proof)
        if self._scheme:
            self._scheme.value()._check()

    def proof(self) raises LibError -> UInt32:
        """The step's proof row, for `Session.prove`.

        Returns:
            The row.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return self._proof

    def context(self) raises LibError -> UInt32:
        """The step's kernel context row (`PROOF.context`).

        For natural-deduction steps (`Session.assume`, `hypothesis`, `imp_intro`, `eq_refl`, etc.), this equals
        `Frame.context()` of the step's site frame. For sequent steps (`refl`, `sequent_assume`) and `Session.cite`,
        it is the kernel construction context recorded on the proof row.

        Returns:
            The context row id.

        Raises:
            LibError: `KERNEL` for a stale handle or when the bank cannot be read.
        """
        self._check()
        ref st = self._state[]
        try:
            return st.ws[][].verified_view().proof_context(ProofId(self._proof)).index
        except e:
            raise _kernel_error("reading the step's context: ", e)

    def hypotheses(self) raises LibError -> List[Expr]:
        """The step's hypotheses as authored, as `Proof`'s premises: a sequent step's, or the assumptions of the
        assume frames a natural-deduction step rests on (tag-4 items of its D-set), in frame order.

        Returns:
            The hypotheses.

        Raises:
            LibError: `KERNEL` for a stale handle; `UNSUPPORTED` for an assumption not made through this session;
                `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        var out = List[Expr]()
        var rows: List[Int]
        if len(self._hyps[]) > 0:
            rows = self._hyps[].copy()
        else:
            var frames: List[UInt32]
            try:
                frames = _step_frames(st, self._proof)
            except e:
                raise _failed(st, e, String("reading the step's hypotheses: ", e))
            rows = List[Int]()
            for f in frames:
                var r = st.tables.frame_rows.get(Int(f))
                if not r:
                    raise LibError(LibErrorKind.UNSUPPORTED, "a hypothesis with no authored assumption")
                rows.append(r.value())
        st.fmt_charge(UInt64(len(rows)) + 1)
        for r in rows:
            out.append(Expr(self._state, self._generation, r))
        return out^

    def claims(self) raises LibError -> List[ClaimAttachment]:
        """The external claims the step rests on: those
        registered on the assume frames among its hypotheses, one per frame and decider, in frame order and then by
        the decider's bytes. Untrusted metadata, never a proof.

        Returns:
            The attachments.

        Raises:
            LibError: `KERNEL` for a stale handle; `UNSUPPORTED` for a claimed frame with no authored assumption;
                `LIMIT`.
        """
        var budget = Budget(UInt64.MAX)
        return self._claims(budget)

    def _claims(self, mut budget: Budget) raises LibError -> List[ClaimAttachment]:
        self._check()
        ref st = self._state[]
        var frames = _step_frames(st, self._proof, budget)
        var out = List[ClaimAttachment]()
        for i in range(len(frames)):
            var key = Int(frames[i])
            if key not in st.tables.claims:
                continue
            var row = st.tables.frame_rows.get(Int(frames[i]))
            if not row:
                raise LibError(LibErrorKind.UNSUPPORTED, "a claimed hypothesis with no authored assumption")
            # One attachment per claim: the frame's deciders in the order of their bytes (D11).
            for claim in _registered(st.tables.claims, key):
                var size = _claim_size(claim.query, claim.decider, claim.version)
                try:
                    budget.charge(size)
                    st.budget.charge(size)
                except e:
                    raise _classified_error(e, LibErrorKind.LIMIT, String(e))
                out.append(ClaimAttachment(frames[i], self._generation, i,
                                           Expr(self._state, self._generation, row.value()), claim.query.copy(),
                                           claim.decider.copy(), claim.version.copy()))
        return out^

    def dependencies(self) raises LibError -> List[Dependency]:
        """The declarations the step rests on, transitively, with their classes:
        its captured canonical signature and citations, through theorems' proofs and declaration witnesses,
        in declaration order.

        Returns:
            The dependencies.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        try:
            return _dependencies(st, _step_roots(st, self._proof),
                                 st.ws[][].verified_view().proof_signature(ProofId(self._proof)).index)
        except e:
            raise _failed(st, e, String("reading the step's dependencies: ", e))

    def axioms(self) raises LibError -> List[String]:
        """The axioms the step assumes, as `Fact.axioms` of the evidence: distinct names in declaration order, through
        its captured canonical signature and cited proofs. Its local hypotheses are not axioms.

        Returns:
            The names.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        try:
            return _step_axiom_names(st, self._proof)
        except e:
            raise _failed(st, e, String("reading the step's axioms: ", e))

    def admissions(self) raises LibError -> List[String]:
        """The labeled admissions the step rests on, in declaration order, as `name: reason`.

        Returns:
            Admission descriptions.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT`.
        """
        self._check()
        ref st = self._state[]
        try:
            return _step_admission_names(st, self._proof)
        except e:
            raise _failed(st, e, String("reading the step's admissions: ", e))

    def depends_on_instance_of(self, constructor: TypeConstructor) raises LibError -> Bool:
        """Whether this proof's evidence uses a class instance for the given type constructor.

        Args:
            constructor: A live constructor of this session.

        Returns:
            True if a checked dependency is an instance for this constructor, including dependencies of
            cited proofs and declaration witnesses in the underlying snapshot.

        Raises:
            LibError: WRONG_KERNEL for another session, KERNEL for a stale handle, or LIMIT for exhausted work.
        """
        self._check()
        _own(self._state, constructor)
        ref st = self._state[]
        try:
            return _uses_instance(st, self._proof, constructor._decl)
        except e:
            raise _failed(st, e, String("reading instance dependencies: ", e))

    def statement(self) raises LibError -> Expr:
        """The step's conclusion as authored.

        Returns:
            The expression.

        Raises:
            LibError: `KERNEL` for a stale handle.
        """
        self._check()
        return Expr(self._state, self._generation, self._row)

    def format(self, details: Bool = False) raises LibError -> String:
        """The step as `Fact.format` renders a fact without global assumptions: `⊢ φ`, `[local] ⊢ φ` under a fixed
        variable or an assumption, `h: [local] ⊢ φ` for a named assumption's hypothesis, and a sequent's hypotheses
        before the turnstile.

        Args:
            details: When True, append global axiom and admission summaries.

        Returns:
            The text.

        Raises:
            LibError: `KERNEL` for a stale handle; `LIMIT` when the allowance runs out.
        """
        self._check()
        var labels: Tuple[String, String]
        try:
            labels = _step_labels(self._state[], self._proof)
        except e:
            raise _failed(self._state[], e, String("reading the step's assumptions: ", e))
        var text = String(self._name, ": ") if self._name.byte_length() else String()
        text += labels[0]
        if self._local:
            text += "[local] "
        ref hyps = self._hyps[]
        for i in range(len(hyps)):
            if i > 0:
                text += ", "
            text += format_syntax(self._state[], hyps[i])
        text += " ⊢ " if len(hyps) else "⊢ "
        text += format_syntax(self._state[], self._row)
        text += labels[1]
        if details:
            try:
                text += _step_details(self._state, self._proof)
            except e:
                raise _failed(self._state[], e, String("reading the step's details: ", e))
        return text^

    def write_to(self, mut writer: Some[Writer]):
        """Write the step's formatted judgment to a writer (`Writable`).

        Args:
            writer: Destination writer.
        """
        try:
            writer.write(self.format())
        except error:
            writer.write("<step: ", error.message, ">")


def _pending_step(state: ArcPointer[_DagState], proof: UInt32, row: Int, var hyps: List[Int], local: Bool,
            name: String = "") raises LibError -> Step:
    # Reconcile the authored statement before verification. The operation holds this handle privately;
    # it is exposed only after settlement succeeds. `local` comes from the frames (a fix or an assumption),
    # never from the engine's moving top.
    ref st = state[]
    var view = st.engine.w[].view()
    var p = view.proof(ProofId(proof))
    var stated = _statement_row(st, row, p.conclusion.index, p.signature.index)
    if stated < 0:
        raise LibError(LibErrorKind.KERNEL, "the authored statement differs from the kernel's conclusion")
    return Step(state, st.epoch, proof, stated, hyps^, local, name)


def _finish(state: ArcPointer[_DagState], proof: UInt32, row: Int, var hyps: List[Int], local: Bool,
            name: String = "") raises LibError -> Step:
    var result = _pending_step(state, proof, row, hyps^, local, name)
    _settle(state[])
    return result


def _sources(step: Step) -> List[Int]:
    # The authored rows a step's hypotheses can be named by: its statement and its hypotheses.
    var out: List[Int] = [step._row]
    out.extend(step._hyps[].copy())
    return out^


struct _AuthorInstanceVisitor[so: ImmOrigin, bo: MutOrigin, to: MutOrigin](GraphVisitor, Movable):
    comptime Node = Int
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var budget: Pointer[Budget, Self.bo]
    var terms: Pointer[Dict[Int, Int], Self.to]

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        budget: Pointer[Budget, Self.bo],
        terms: Pointer[Dict[Int, Int], Self.to],
    ):
        self.syntax = syntax
        self.budget = budget
        self.terms = terms

    @always_inline
    def visit(mut self, row: Int) raises LibError -> Bool:
        if row < 0:
            return False
        _fmt_charge_budget(self.budget[], 1)
        var node = Int(self.syntax[][row].node)
        if node not in self.terms[]:
            self.terms[][node] = row
        return True


def _author_instance(mut st: _DagState, mut a: _Author, conclusion: UInt32, terms: List[Expr]) raises LibError -> Int:
    # A fact's instance as the kernel concludes it (`use`), authored over the caller's `_Author` (made at the frame):
    # the terms' rows stand for their nodes, so their text and fixed variables are kept, and the remaining universals
    # are fixed under the frame, on one chain with them. One unit per term row read; `a.unsupported` as
    # `_author_term`.
    var graph = _SyntaxGraphView(Pointer(to=st.syntax))
    var visitor = _AuthorInstanceVisitor(Pointer(to=st.syntax), Pointer(to=st.budget), Pointer(to=a.terms))
    var scratch = GraphScratch[UInt8]()
    for t in terms:
        if t._row >= 0:
            dag_visit_memoized(graph, t._row, visitor, scratch, keep_memo=True)
    return _author_term(st, a, conclusion)


def _snapshot_fact_at(state: ArcPointer[_DagState], d: UInt32) raises LibError -> Fact:
    # The snapshot's fact of a declaration, unauthored (`snapshot_fact`): an axiom's or a theorem's at generation 0 over
    # its stored statement; a definition's equation, or a statement-only import's statement, at the session's
    # generation.
    var statement: UInt32
    try:
        var view = state[].ws[][].view()
        if view.decl_kind(DeclId(d)) == DECL_DEFINITION:
            statement = NONE
        else:
            statement = view.decl_operand(DeclId(d), 1)
    except e:
        raise _failed(state[], e, String("the snapshot's fact: ", e))
    if statement == NONE:
        var equation = _definition_equation(state, d)
        return Fact(state, state[].epoch, d, equation)
    # A statement-only import (`import_theorem(s)`) is the session's declaration, not the snapshot's: a rollback can
    # drop it, so its handle has the session's generation.
    var generation: UInt32 = 0
    try:
        if d >= state[].ws[][].view().counts_at(state[].snapshot_seq)[T_DECL]:
            generation = state[].epoch
    except e:
        raise _failed(state[], e, String("the snapshot's fact: ", e))
    return Fact(state, generation, d, statement)
