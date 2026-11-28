"""Checked, fixed session theories for read-only queries and engine boundaries."""
from .errors import _classified_error
from std.collections import Dict
from std.memory import ArcPointer
from termbank import BankErrorKind, Budget
from termbank.dag import CtxId, DeclId, NodeId, NONE, ProofId, PoolId, TheoryId, T_THEORY, T_NODE, T_POOL, T_HSET, T_DSET, T_LOCAL
from judgment_core import DagCheckView, FACT_CANONICAL, RefusalKind, Scratch, ScratchLimits, term_info, th_includes, member_answer
from .errors import LibError, LibErrorKind, _charge, _kernel_error, from_check_fail
from ._ws_state import _DagState
from ._ws_rows import TypeExpr, _payload_local, _same
from ._ws_terms import _live_row
from ._ws_replay import _scope_theory
from ._ws_handles import Expr, Frame, Step, _own
from .ws_session import Session


struct DagTheory(ImplicitlyCopyable):
    """A construction-time theory identity, checked against its owner's generation on every read."""
    var _state: ArcPointer[_DagState]
    var _generation: UInt32
    var _theory: UInt32
    var _signature: UInt32

    def __init__(out self, d: Session):
        """Capture the session's exact theory without allocating or scanning declarations.

        Args:
            d: The owner; liveness is validated on use.
        """
        self._state = d._state.copy()
        self._generation = d._state[].epoch
        self._theory = d._state[].engine.theory
        self._signature = d._state[].engine.sig

    def __init__(out self, d: Session, frame: Frame) raises LibError:
        """Capture the exact checked theory and signature of a live lexical frame.

        Args:
            d: The owning session.
            frame: The authenticated frame whose theory is selected.

        Raises:
            LibError: Foreign or stale frame, unreadable theory, or exhausted session allowance.
        """
        var signature = d._site_signature(frame)
        var theory: UInt32
        try:
            theory = d._state[].ws[][].verified_view().context(CtxId(frame._context)).theory.index
        except error:
            raise _kernel_error("reading captured frame theory: ", error)
        self._state = d._state.copy()
        self._generation = frame._generation
        self._theory = theory
        self._signature = signature

    def _check(self, d: Session) raises LibError:
        _same(self._state, d._state)
        _live_row(self._state, self._generation, T_THEORY, self._theory)

    def same_as(self, other: Self) raises LibError -> Bool:
        """Compare exact live theory identities.

        Args:
            other: A theory capture from the same session.

        Returns:
            Whether the theory versions are identical.

        Raises:
            LibError: WRONG_KERNEL for another owner or KERNEL for stale captures.
        """
        _same(self._state, other._state)
        _live_row(self._state, self._generation, T_THEORY, self._theory)
        _live_row(other._state, other._generation, T_THEORY, other._theory)
        return self._theory == other._theory

    def _includes(self, required: UInt32, mut budget: Budget) raises LibError:
        _charge(budget)
        var visible: Bool
        try:
            visible = _scope_theory(self._state[].ws[][].verified_view(), TheoryId(required),
                                    TheoryId(self._theory), None, budget)
        except e:
            if e.kind == BankErrorKind.LIMIT:
                raise _classified_error(e, LibErrorKind.LIMIT, String(e))
            raise _kernel_error("reading query theory inclusion: ", e)
        if not visible:
            raise LibError(LibErrorKind.SHAPE, "Input requires a theory outside the query snapshot")

    def _frame(self, d: Session, frame: Frame, mut budget: Budget) raises LibError:
        self._check(d)
        _own(self._state, frame)
        _charge(budget)
        var theory: UInt32
        try:
            theory = self._state[].ws[][].verified_view().context(CtxId(frame._context)).theory.index
        except e:
            raise _kernel_error("reading query frame: ", e)
        if theory != self._theory:
            raise LibError(LibErrorKind.SHAPE, "Engine frame differs from the query theory snapshot")

    def _declaration(self, decl: UInt32, mut budget: Budget) raises LibError:
        _charge(budget)
        var visible: Bool
        try:
            visible = self._state[].ws[][].verified_view().visible(TheoryId(self._theory), DeclId(decl))
        except e:
            raise _kernel_error("reading query declaration visibility: ", e)
        if not visible:
            raise LibError(LibErrorKind.SHAPE, "Declaration is outside the query theory snapshot")

    def _preflight(self, node: UInt32, mut budget: Budget) raises LibError:
        # Admit the physical DAG before a cold checker fact can derive it. This walk is
        # charged on cache hits too, so cache presence never changes acceptance (G1, G2).
        _charge(budget)
        self._state[].fmt_charge(1)
        var pending: List[UInt32] = [node]
        var seen = Dict[UInt32, Bool]()
        try:
            var bank = self._state[].ws[][].verified_view()
            while len(pending):
                budget.charge(1)
                self._state[].budget.charge(1)
                var id = pending.pop()
                if id in seen:
                    continue
                seen[id] = True
                var row = bank.node(NodeId(id))
                if bank.head_class(row.head) == 8:
                    var bytes = UInt64(bank.pool_length(PoolId(UInt32(row.payload))))
                    budget.charge(bytes)
                    self._state[].budget.charge(bytes)
                budget.charge(UInt64(row.arity))
                self._state[].budget.charge(UInt64(row.arity))
                for i in range(Int(row.arity)):
                    pending.append(bank.child(NodeId(id), i).index)
                if bank.head_class(row.head) == 1:
                    var local = _payload_local(bank, row.payload)
                    if local:
                        budget.charge(1)
                        self._state[].budget.charge(1)
                        pending.append(bank.local(local.value()).type.index)
        except error:
            if error.kind == BankErrorKind.LIMIT:
                raise _classified_error(error, LibErrorKind.LIMIT, String(error))
            raise _kernel_error("reading query syntax admission: ", error)

    def _scratch(self, budget: Budget) raises LibError -> Scratch:
        var bank = self._state[].ws[][].verified_view()
        var scratch = Scratch(ScratchLimits(1 << 12, 1 << 24))
        scratch.steps = min(budget.remaining, self._state[].budget.remaining)
        try:
            var counts = bank.counts_at(bank.watermark())
            scratch.row = bank.watermark()
            scratch.below_node = counts[T_NODE]
            scratch.below_pool = counts[T_POOL]
            scratch.below_hset = counts[T_HSET]
            scratch.below_dset = counts[T_DSET]
            scratch.below_theory = counts[T_THEORY]
            scratch.below_local = counts[T_LOCAL]
        except error:
            raise _kernel_error("reading query inspection bounds: ", error)
        return scratch^

    def _node(self, node: UInt32, mut budget: Budget) raises LibError:
        # The public stateless checker establishes canonicality, type, home and local scope
        # in this capture's signature. Its deterministic fact weight is charged on cache hits too.
        _charge(budget)
        self._preflight(node, budget)
        var bank = self._state[].ws[][].verified_view()
        var view = DagCheckView(bank)
        var scratch = self._scratch(budget)
        var visible: Bool
        try:
            var info = term_info(view, scratch, self._signature, UInt64(node))
            visible = info.flags & FACT_CANONICAL != 0 and th_includes(view, scratch, UInt64(self._theory), info.home)
            if visible and info.scope != NONE:
                visible = th_includes(view, scratch, UInt64(self._theory),
                                      UInt64(view.ctx_theory(info.scope)))
        except error:
            _charge(budget, scratch.charged)
            self._state[].fmt_charge(scratch.charged)
            raise from_check_fail(error)._with_message(String("checking query syntax: ", error))
        _charge(budget, scratch.charged)
        self._state[].fmt_charge(scratch.charged)
        if not visible:
            raise LibError(LibErrorKind.SHAPE, "Syntax is not canonical and visible in the query theory snapshot")

    def _member(self, type: UInt32, variable: UInt32, mut budget: Budget) raises LibError -> Bool:
        self._node(type, budget)
        var view = DagCheckView(self._state[].ws[][].verified_view())
        var scratch = self._scratch(budget)
        var result: UInt64
        try:
            result = member_answer(view, scratch, self._theory, UInt64(type), UInt64(variable))
        except error:
            _charge(budget, scratch.charged)
            self._state[].fmt_charge(scratch.charged)
            raise from_check_fail(error)._with_message(String("checking captured sort: ", error))
        _charge(budget, scratch.charged)
        self._state[].fmt_charge(scratch.charged)
        return result & (UInt64(1) << 32) != 0

    def _receipts(self, d: Session, root: Int, mut budget: Budget) raises LibError:
        # Authored DAGs can retain type arguments erased from physical syntax. Each finite
        # authored row is visited once; charge receipts and edges before queue growth (G2, G6).
        ref st = self._state[]
        if not st.syntax[root].definition_dependencies:
            return
        _charge(budget)
        var pending: List[Int] = [root]
        var seen = Dict[Int, Bool]()
        while len(pending):
            _charge(budget)
            var row = pending.pop()
            if row in seen:
                continue
            seen[row] = True
            var actual = st.syntax[row].definition_args.copy()
            if actual:
                _charge(budget, UInt64(len(actual.value()[])))
                for argument in actual.value()[]:
                    self._type(d, TypeExpr(self._state, argument.generation, argument.row), budget)
            _charge(budget, UInt64(len(st.syntax[row].args)) + 2)
            var function = st.syntax[row].function
            if function >= 0 and st.syntax[function].definition_dependencies:
                pending.append(function)
            var binder = st.syntax[row].binder
            if binder >= 0 and st.syntax[binder].definition_dependencies:
                pending.append(binder)
            for child in st.syntax[row].args:
                if st.syntax[child].definition_dependencies:
                    pending.append(child)

    def _expr(self, d: Session, expression: Expr, mut budget: Budget) raises LibError:
        self._check(d)
        _same(self._state, expression._state)
        self._node(expression.node(), budget)
        self._receipts(d, expression._row, budget)

    def _type(self, d: Session, type: TypeExpr, mut budget: Budget) raises LibError:
        self._check(d)
        _same(self._state, type._state)
        self._node(type.node(), budget)

    def _step(self, d: Session, step: Step, mut budget: Budget) raises LibError:
        self._check(d)
        _own(self._state, step)
        _charge(budget)
        var signature: UInt32
        var home: UInt32
        var context_theory: UInt32
        var natural: Bool
        try:
            var bank = self._state[].ws[][].verified_view()
            var proof = bank.proof(ProofId(step._proof))
            signature = proof.signature.index
            home = proof.home.index
            context_theory = bank.context(proof.context).theory.index
            natural = proof.rule >= 0x40
        except e:
            raise _kernel_error("reading query proof scope: ", e)
        if natural and context_theory != self._theory:
            raise LibError(LibErrorKind.SHAPE, "Proof frame differs from the query theory snapshot")
        self._includes(signature, budget)
        self._includes(home, budget)
        self._expr(d, step.statement(), budget)
