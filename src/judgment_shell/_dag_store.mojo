"""Guarded theorem records and their lookup index over the bank session.

`GuardedTheorem` and `TheoremStore` work over a `Session`. A record is read from a fact (an axiom or a theorem, used as stated): its leading universals are
opened at fresh fixed variables, its first implication is the guard (normalized constructively), and its conclusion's
left side, for an equation, is the index key. Instances are the session's `use` of the fact at any type arguments;
exported claim guards are carried from an optional source step recorded in the store's claim table. A record is
always a fact.
"""
from .errors import _charge as _charge_work

from termbank import Budget

from .errors import LibError, LibErrorKind, _kernel_error
from ._ws_state import _fact_key
from ._ws_rows import TypeExpr, _same
from ._ws_terms import _first_tvars
from ._ws_replay import _ensure_authored
from ._ws_handles import Expr, Fact, Frame, Step, implies
from .ws_session import Session
from ._dag_views import _child_type
from ._dag_theory import DagTheory
from ._dag_builders import Props
from ._dag_interpret_port import transport_fix
from ._dag_claims import ClaimTable, _DagGuard, discharge
from ._dag_derived import fresh_name, _instance, move_to, _type_of
from ._dag_guards import Guard, _dag_from_term, meaning, normalize
from ._dag_index import DiscriminationIndex
from ._dag_labels import EvidenceLabel, label
from ._theorem_ids import TheoremId


comptime _charge = _charge_work["theorem store work: ", True]


def _own_types(d: Session, fact: Fact, mut budget: Budget) raises LibError -> List[TypeExpr]:
    # The fact's own type parameters in `use`'s order: its explicitly declared header when present (including unused
    # parameters), otherwise its authored statement's type variables by first occurrence; none for a monomorphic fact
    # or one with no authored statement. A snapshot's fact is authored first (`_ensure_authored`); one the session
    # cannot author has none.
    var result = List[TypeExpr]()
    try:
        _ensure_authored(d._state, fact._decl, fact._part)
    except error:
        if error.kind != LibErrorKind.UNSUPPORTED:
            raise error^
    ref st = d._state[]
    var key = _fact_key(fact._decl, fact._part)
    if key in st.tables.header_params:
        var declared = fact.type_params()
        for t in declared:
            _charge(budget)
            result.append(t)
        return result^
    var row = st.tables.fact_rows.get(key)
    if not row:
        return result^
    var rows = List[Int]()
    try:
        var alphas = _first_tvars(st, st.syntax[row.value()].node)
        var view = st.ws[][].view()
        for alpha in alphas:
            rows.append(_child_type(st, view, alpha))
    except e:
        raise _kernel_error("reading the fact's type variables: ", e)
    for r in rows:
        _charge(budget)
        result.append(TypeExpr(d._state, st.epoch, r))
    return result^


def _authored(e: Expr, form: Int, label: StaticString) raises LibError -> Bool:
    e._check()
    ref row = e._state[].syntax[e._row]
    return row.form == form and (form != 2 or row.label == label)


def _side(e: Expr, k: Int) raises LibError -> Expr:
    return Expr(e._state, e._generation, e._state[].syntax[e._row].args[k])


struct GuardedTheorem(Movable):
    """A fact's quantified interface, normalized guard and conclusion, as `GuardedTheorem`."""

    var fact: Fact
    """The registered fact."""
    var parameters: List[Tuple[String, TypeExpr]]
    """Term parameter names and types, outermost first."""
    var variables: List[Expr]
    """The opened parameters, fixed variables to match with."""
    var guard: Guard
    """The normalized antecedent, or TOP for an unguarded fact."""
    var conclusion: Expr
    """The proposition after the quantifier prefix and the first implication, over the variables."""
    var frame: Frame
    """The innermost opened parameter's frame (the base for none)."""
    var guarded: Bool
    """Whether the fact has an outer implication after its universals."""
    var _source: Optional[Step]

    def __init__(out self, fact: Fact, var parameters: List[Tuple[String, TypeExpr]], var variables: List[Expr],
                 var guard: Guard, conclusion: Expr, frame: Frame, guarded: Bool, source: Optional[Step]):
        """A record.

        Args:
            fact: The fact.
            parameters: Its parameters.
            variables: Its opened parameters.
            guard: Its normalized guard.
            conclusion: Its conclusion.
            frame: The innermost parameter's frame.
            guarded: Whether it has a guard.
            source: The step its exported claims are tracked on, if any.
        """
        self.fact = fact
        self.parameters = parameters^
        self.variables = variables^
        self.guard = guard^
        self.conclusion = conclusion
        self.frame = frame
        self.guarded = guarded
        self._source = source


def _read_record(d: Session, fact: Fact, source: Optional[Step], frame: Frame,
                 mut budget: Budget, internal: Bool = False) raises LibError -> GuardedTheorem:
    _charge(budget)
    var signature = d._site_signature(frame)
    var statement = d.use(frame, fact, type_args=_own_types(d, fact, budget)).statement()
    if source and not internal:
        if source.value().statement().node() != statement.node():
            raise LibError(LibErrorKind.SHAPE, "the source step differs from the fact's statement")
    var current = frame
    var body = statement
    var parameters = List[Tuple[String, TypeExpr]]()
    var variables = List[Expr]()
    while _authored(body, 3, ""):
        _charge(budget)
        ref row = body._state[].syntax[body._row]
        var binder = Expr(body._state, body._generation, row.binder)
        var inner = _side(body, 0)
        var kind = _type_of(binder)
        var fixed = transport_fix(d, current, kind, budget) if internal else d.fix(current, fresh_name(d, "x"), kind)
        parameters.append((String("x", len(parameters)), kind))
        variables.append(fixed[1])
        current = fixed[0]
        body = _instance(d, inner, binder, fixed[1]._row, signature)
    var guarded = _authored(body, 2, "→")
    var guard = Guard.top(d)
    if guarded:
        guard = _dag_from_term(d, _side(body, 0), budget)
        body = _side(body, 1)
    var proofs = normalize(d, current, guard, budget)
    var normalized = Guard.top(d)
    swap(normalized, proofs.normalized)
    return GuardedTheorem(fact, parameters^, variables^, normalized^, body, current, guarded, source)


struct TheoremStore(Movable):
    """Guarded theorem store indexed by conclusion head over a `Session`."""

    var _records: List[GuardedTheorem]
    var _index: DiscriminationIndex
    var _claims: ClaimTable

    def __init__(out self, session: Session):
        """Create an empty theorem store for `session`.

        Args:
            session: Owning session.
        """
        self._records = List[GuardedTheorem]()
        self._index = DiscriminationIndex(session)
        self._claims = ClaimTable(session)

    def __init__(out self, session: Session, var claims: ClaimTable) raises LibError:
        """Create a theorem store backed by `claims`.

        Args:
            session: Owning session.
            claims: Claim table owned by `session`.

        Raises:
            LibError: `WRONG_KERNEL` for another session's table.
        """
        _same(claims._state, session._state)
        self._records = List[GuardedTheorem]()
        self._index = DiscriminationIndex(session)
        self._claims = claims^

    def _checked(self, id: TheoremId) raises LibError -> Int:
        if id.index < 0 or id.index >= len(self._records):
            raise LibError(LibErrorKind.FORMAT, "invalid theorem id")
        _ = self._records[id.index].fact.declaration()
        _ = self._records[id.index].conclusion.node()
        return id.index

    def register(mut self, session: Session, fact: Fact, source: Optional[Step],
                 mut budget: Budget) raises LibError -> TheoremId:
        """Register a guarded theorem from `fact` (and optional provenance `source`).

        Args:
            session: Owning session.
            fact: Checked fact to index.
            source: Optional step carrying claims.
            budget: Work allowance.

        Returns:
            Assigned `TheoremId`.

        Raises:
            LibError: `SHAPE` for a source of another statement; `KERNEL` for a stale handle; `LIMIT`.
        """
        if source:
            _ = self._claims._carry(session, source.value(), 0, 0, budget)
        var record = _read_record(session, fact, source, session.root(), budget)
        var key = _side(record.conclusion, 0) if _authored(record.conclusion, 2, "=") else record.conclusion
        var id = TheoremId(len(self._records))
        self._index.add(session, id, key, record.variables, budget)
        self._records.append(record^)
        return id

    def _at_frame(self, d: Session, id: TheoremId, frame: Frame,
                  mut budget: Budget) raises LibError -> GuardedTheorem:
        var record = self.get(id, budget)
        if DagTheory(d, record.frame).same_as(DagTheory(d, frame)):
            return record^
        # The quantified parameters are placeholders, not dependencies on the theory
        # in which this store was populated. Reopen the checked original fact at the
        # requested site; never backdate an existing local or construction receipt.
        return _read_record(d, record.fact, record._source, frame, budget, internal=True)

    def get(self, id: TheoremId, mut budget: Budget) raises LibError -> GuardedTheorem:
        """Look up a registered `GuardedTheorem` by id.

        Args:
            id: Theorem identifier.
            budget: Work allowance.

        Returns:
            The stored `GuardedTheorem`.

        Raises:
            LibError: `FORMAT` for another id; `KERNEL` for a stale handle; `LIMIT`.
        """
        var i = self._checked(id)
        ref record = self._records[i]
        _charge(budget, UInt64(len(record.parameters) + len(record.variables)) + 1)
        for parameter in record.parameters:
            _charge(budget, UInt64(parameter[0].byte_length()))
        return GuardedTheorem(record.fact, record.parameters.copy(), record.variables.copy(),
                                 record.guard.clone(budget), record.conclusion, record.frame, record.guarded,
                                 record._source)

    def candidates(self, session: Session, target: Expr, mut budget: Budget) raises LibError -> List[TheoremId]:
        """Look up candidate theorem ids matching `target`.

        Args:
            session: Owning session.
            target: Target expression.
            budget: Work allowance.

        Returns:
            Candidate theorem identifiers.

        Raises:
            LibError: `WRONG_KERNEL`; `KERNEL`; `LIMIT`.
        """
        var result = self._index.candidates(session, target, budget)
        for id in result:
            _charge(budget)
            _ = self._checked(id)
        return result^

    def instantiate(mut self, session: Session, id: TheoremId, frame: Frame, type_args: List[TypeExpr],
                    terms: List[Expr], mut budget: Budget) raises LibError -> Step:
        """Instantiate theorem `id` at `frame`, `type_args`, and `terms`.

        Args:
            session: Owning session.
            id: Theorem identifier.
            frame: Target frame.
            type_args: Type instantiations.
            terms: Term instantiations.
            budget: Work allowance.

        Returns:
            Instantiated checked step.

        Raises:
            LibError: `FORMAT` for another number of terms; `SHAPE` for a failed guard readback; what `use` raises;
                `LIMIT`.
        """
        var record = self._at_frame(session, id, frame, budget)
        _charge(budget)
        if len(terms) != len(record.parameters):
            raise LibError(LibErrorKind.FORMAT, "instantiate requires every leading term parameter")
        var guards = List[_DagGuard]()
        if record._source:
            guards = self._claims._carry(session, record._source.value(), 0, len(terms), budget)
        var types = type_args.copy()
        if len(types) == 0:
            types = _own_types(session, record.fact, budget)
        var result = session.use(frame, record.fact, terms, types)
        if record.guarded:
            var actual = result.statement()
            if not _authored(actual, 2, "→"):
                raise LibError(LibErrorKind.SHAPE, "the instance is not an implication")
            var guard = _dag_from_term(session, _side(actual, 0), budget)
            var proofs = normalize(session, frame, guard, budget)
            var normalized = meaning(session, proofs.normalized, budget, frame)
            var expected = Props(session, frame).imp(normalized, _side(actual, 1))
            _charge(budget)
            var h = session.assume(frame, normalized)
            var original = session.imp_elim(proofs.backward, session.hypothesis(h))
            result = session.imp_intro(h, session.imp_elim(result, original))
            if result.statement().node() != expected.node():
                raise LibError(LibErrorKind.SHAPE, "the instantiated theorem failed constructive guard verification")
        self._claims._publish(result, guards^)
        return result

    def apply(mut self, session: Session, id: TheoremId, frame: Frame, type_args: List[TypeExpr],
              terms: List[Expr], evidence: Step, mut budget: Budget) raises LibError -> Step:
        """Instantiate theorem `id` and discharge its guard with `evidence`.

        Args:
            session: Owning session.
            id: Theorem identifier.
            frame: Target frame.
            type_args: Type instantiations.
            terms: Term instantiations.
            evidence: Checked guard proof.
            budget: Work allowance.

        Returns:
            Checked conclusion step.

        Raises:
            LibError: What `instantiate` raises; `SHAPE` for non-`True` evidence of an unguarded fact.
        """
        var record = self._at_frame(session, id, frame, budget)
        _charge(budget)
        var proof = move_to(session, evidence, frame)
        var guarded = record.guarded
        var result = self.instantiate(session, id, frame, type_args, terms, budget)
        if guarded:
            return discharge(session, self._claims, result, proof, budget)
        if proof.statement().node() != Props(session, frame).true_().node():
            raise LibError(LibErrorKind.SHAPE, "an unguarded theorem requires True evidence")
        return result

    def label(self, session: Session, step: Step, mut budget: Budget) raises LibError -> EvidenceLabel:
        """Label `step` using the external claims tracked by this store.

        Args:
            session: Owning session.
            step: Checked step to label.
            budget: Work allowance.

        Returns:
            The step's evidence label.

        Raises:
            LibError: On invalid handles or exhaustion.
        """
        return label(session, self._claims, step, budget)


