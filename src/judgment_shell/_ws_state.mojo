"""A `Session`'s workspace, engine, tables and rollback state.

Also the claims table keyed by (frame, decider) and the translation of table rows when a fork merges.
"""
from ._construction_types import Constructor
from std.collections import Array, Dict
from std.memory import ArcPointer
from termbank import Budget
from apn_mojo import Integer, Rational
from termbank.dag import (
    DagView, DECL_LITERAL_KIND, DeclId, LocalId, NONE, PoolId, ProofId, T_CONTEXT, T_DECL, T_LOCAL, T_NODE, T_PROOF,
    T_THEORY, TABLES, Translation, Workspace, WorkspaceMark,
)
from termbank.dag import RULE_ND_LIFT
from judgment_core import (
    check_dag_chunk, check_theory, Chunk, ConstructorMark, DagCheckView, encode, LiteralImpl, LiteralValue,
    PolyValue, Refusal, RefusalKind, rows_verdict, Scratch, ScratchLimits, WorkspaceSlot,
)
from .errors import _kernel_error, LibError, LibErrorKind
from .dependency_class import DependencyClass
from .stop import StopSignal
from ._ws_snapshots import Snapshot, TheoremIdentity


@fieldwise_init
struct _Provenance(Copyable):
    var cls: DependencyClass
    var source: String
    var trusted_layer: String


@fieldwise_init
struct _DagTypeArgument(ImplicitlyCopyable):
    # No owning session reference: storing one inside its state would create a cycle.
    var row: Int
    var generation: UInt32


@fieldwise_init
struct _DagSyntax(Copyable):
    # One authored expression: its node, and how its author built it (`_authored_format`'s forms).
    var node: UInt32
    # The canonical signature used by the constructor, including when normalization erases operands.
    var signature: UInt32
    var label: String
    var function: Int
    var args: List[Int]
    var form: Int
    var binder: Int
    var type_id: Int
    var local: UInt32
    # Authored type rows and captured generations, in header order, on an explicit definition occurrence.
    # The kernel constant retains only the parameters its type uses.
    var definition_args: Optional[ArcPointer[List[_DagTypeArgument]]]
    var definition_dependencies: Bool
    var numeric: Bool


@fieldwise_init
struct _RigidParameter(ImplicitlyCopyable):
    # The owner of a proof parameter and the authored type row carrying its display name.
    var scope: Int
    var type_row: Int


@fieldwise_init
struct _DagTypeSyntax(Copyable):
    # One authored type: its node, an atom's or an applied constructor's label, an arrow's domain and codomain rows.
    var node: UInt32
    var label: String
    var domain: Int
    var codomain: Int
    var args: List[Int]


struct _DeclarationHeaders(Copyable):
    # Preserve declaration order and price a copy before touching any parameter vector (G3, G9).
    var _rows: Dict[Int, List[UInt32]]
    var _parameters: UInt64

    def __init__(out self):
        self._rows = {}
        self._parameters = 0

    def __contains__(self, declaration: Int) -> Bool:
        return declaration in self._rows

    def arity(self, declaration: Int) raises LibError -> Int:
        try:
            return len(self._rows[declaration])
        except:
            raise LibError(LibErrorKind.SHAPE, "the declaration has no explicit header")

    def get(self, declaration: Int) -> Optional[List[UInt32]]:
        return self._rows.get(declaration)

    def set(mut self, declaration: Int, var nodes: List[UInt32]):
        _ = self.remove(declaration)
        self._parameters += UInt64(len(nodes))
        self._rows[declaration] = nodes^

    def remove(mut self, declaration: Int) -> List[UInt32]:
        var nodes = self._rows.pop(declaration, List[UInt32]())
        self._parameters -= UInt64(len(nodes))
        return nodes^

    def below(self, limit: Int) -> Self:
        var kept = Self()
        for item in self._rows.items():
            if Int(UInt32(item.key)) < limit:
                kept.set(item.key, item.value.copy())
        return kept^


    def size(self) -> UInt64:
        return UInt64(len(self._rows)) + self._parameters


@fieldwise_init
struct _TheoremOrigin(ImplicitlyCopyable):
    # The exported proof at publication and, for a finished monomorphic draft, its original checked judgment.
    var published: UInt32
    var captured: UInt32

    def translated(self, tr: Translation, counts: Array[UInt32, TABLES]) -> Self:
        return Self(_id(tr, counts, T_PROOF, self.published), _id(tr, counts, T_PROOF, self.captured))


@fieldwise_init
struct _DagArithmeticData(Copyable, Movable):
    # Carrier-keyed arithmetic bindings (symbolic notation and optional exact literal kind).
    var kind: Int
    var zero: Int
    var one: Int
    var add: Int
    var mul: Int
    var neg: Int
    var sub: Int
    var literal: UInt32
    var inverse: Int
    var rational: Bool
    var polynomial: Bool

    def translated(self, tr: Translation, counts: Array[UInt32, TABLES]) -> Self:
        return Self(self.kind, self.zero, self.one, self.add, self.mul, self.neg, self.sub,
                    _id(tr, counts, T_DECL, self.literal), self.inverse, self.rational, self.polynomial)

    def shifted(self, tr: Translation, counts: Array[UInt32, TABLES],
                syntax_prefix: Int, syntax_offset: Int, type_prefix: Int, type_offset: Int) -> Self:
        return Self(
            _shift(self.kind, type_prefix, type_offset),
            _shift(self.zero, syntax_prefix, syntax_offset),
            _shift(self.one, syntax_prefix, syntax_offset),
            _shift(self.add, syntax_prefix, syntax_offset),
            _shift(self.mul, syntax_prefix, syntax_offset),
            _shift(self.neg, syntax_prefix, syntax_offset) if self.neg >= 0 else -1,
            _shift(self.sub, syntax_prefix, syntax_offset) if self.sub >= 0 else -1,
            _id(tr, counts, T_DECL, self.literal),
            _shift(self.inverse, syntax_prefix, syntax_offset) if self.inverse >= 0 else -1,
            self.rational,
            self.polynomial,
        )


struct _SessionTables(Copyable, Movable):
    # The session's names, facts, imports and bindings: what a transaction or a snapshot restores and a fork copies.
    var names: Dict[String, UInt32]
    var fact_rows: Dict[Int, Int]
    var frame_rows: Dict[Int, Int]
    """An assume frame's authored assumption row, by its context id: a natural-deduction step's hypotheses."""
    var claims: Dict[Int, List[_DagClaim]]
    """External claims, by the assume frame whose hypothesis carries them (the DAG ClaimTable): one per decider, in
    the order of the deciders' bytes (D11)."""
    var origin: Dict[Int, _TheoremOrigin]
    var header_params: _DeclarationHeaders
    """A theorem's type parameters in the order its proof's header declared them (`Proof.type_var`'s order,
    unused ones included), by its declaration: the type variable nodes. Set by the proof layer when it declares the
    theorem; positional type arguments follow it there."""
    var rigid_scopes: Dict[Int, _RigidParameter]
    """The live proof parameters by type node, with their proof scopes and display rows."""
    var imported: Dict[TheoremIdentity, UInt32]
    var import_version: Dict[Int, TheoremIdentity]
    var import_identity: Dict[Int, TheoremIdentity]
    var provenance: Dict[Int, _Provenance]
    var imports: Int
    var trusted_layers: List[String]
    var bound_names: Dict[String, Int]
    var rebound: Dict[Int, Int]
    """A bound variable's fixed copies: `(frame << 32) | original local` → the copy's atom row,
    a variable fixed on that frame's chain standing for the original where an expression mixes it with fixed
    variables; binding the original binds its copies."""
    var rebound_origin: Dict[Int, Int]
    """A copy's atom row → its original's atom row."""
    var rebound_tip: Dict[UInt32, UInt32]
    var rebound_copies: Dict[UInt32, List[UInt32]]
    var copy_original: Dict[Int, Int]
    var rebound_indexed: Bool
    # Derived indexes: requested frame → chain tip, original local → copies,
    # and copy local → original row. Restored with the tables (LG5).
    var recorded: Dict[Int, Int]
    """The recorded variables (D10): each local the session holds as a variable (a `fix`, a `bound_var`, a proof's
    variable, a copy, a re-made binder) → the least atom row that records it. `R(F)`, the recorded locals over `F`, is
    read through the `LOCAL` index: a binding site `(F, τ, n)` is in `R(F)` when its local is a key here."""
    var default_frame: UInt32
    """Optional checked default frame nominated for `base()`, preserving finite hypothesis identities; NONE for empty root."""
    var default_frame_sig: UInt32
    """Canonical signature at which `default_frame` was nominated, or NONE."""
    var admitted: Dict[Int, String]
    """Admitted axiom declaration id -> explanation string, for `admissions()` and detailed `format`."""
    var arithmetic: Dict[UInt32, _DagArithmeticData]
    """Carrier type node -> bound arithmetic profile, for `Expr` operators and `Arithmetic`."""

    def __init__(out self):
        self.names = Dict[String, UInt32]()
        self.fact_rows = Dict[Int, Int]()
        self.frame_rows = Dict[Int, Int]()
        self.claims = Dict[Int, List[_DagClaim]]()
        self.origin = Dict[Int, _TheoremOrigin]()
        self.header_params = _DeclarationHeaders()
        self.rigid_scopes = Dict[Int, _RigidParameter]()
        self.imported = Dict[TheoremIdentity, UInt32]()
        self.import_version = Dict[Int, TheoremIdentity]()
        self.import_identity = Dict[Int, TheoremIdentity]()
        self.provenance = Dict[Int, _Provenance]()
        self.imports = 0
        self.trusted_layers = List[String]()
        self.bound_names = Dict[String, Int]()
        self.rebound = Dict[Int, Int]()
        self.rebound_origin = Dict[Int, Int]()
        self.rebound_tip = Dict[UInt32, UInt32]()
        self.rebound_copies = Dict[UInt32, List[UInt32]]()
        self.copy_original = Dict[Int, Int]()
        self.rebound_indexed = True
        self.recorded = Dict[Int, Int]()
        self.default_frame = NONE
        self.default_frame_sig = NONE
        self.admitted = Dict[Int, String]()
        self.arithmetic = Dict[UInt32, _DagArithmeticData]()

    def claim_count(self) -> Int:
        var n = 0
        for item in self.claims.items():
            n += len(item.value)
        return n

    def _invalidate_copies(mut self):
        # Do not retain stale vectors that a snapshot would copy and undercharge.
        self.rebound_tip.clear()
        self.rebound_copies.clear()
        self.copy_original.clear()
        self.rebound_indexed = False

    def entries(self) -> Int:
        # Common entry charge; transaction and fork accounting differ for rebound origins.
        return (len(self.names) + len(self.fact_rows) + len(self.frame_rows) + self.claim_count()
                + len(self.rigid_scopes) + len(self.origin) + len(self.imported) + len(self.import_version)
                + len(self.import_identity) + len(self.provenance) + len(self.trusted_layers)
                + len(self.bound_names) + len(self.rebound) + len(self.recorded) + len(self.admitted)
                + len(self.arithmetic) + len(self.rebound_tip) + len(self.rebound_copies)
                + len(self.rebound_origin) + len(self.copy_original))

    def snapshot_cost(self) -> UInt64:
        # A fixed copy is charged twice; its reverse origin map is not charged separately.
        return UInt64(self.entries() + len(self.rebound)) + self.header_params.size() + 1

    def fork_cost(self) -> UInt64:
        return UInt64(self.entries() + len(self.rebound_origin)) + self.header_params.size()


struct _Scope(Movable):
    # An open transaction: the parent's slot and the session's state when it opened, which a discard restores.
    var parent: ArcPointer[WorkspaceSlot]
    var engine: ConstructorMark
    var open_epoch: UInt32
    var truncations: Int
    var decls: UInt32
    var tables: _SessionTables
    var syntax_len: Int
    var types_len: Int
    var remaining: UInt64

    def __init__(out self, parent: ArcPointer[WorkspaceSlot], engine: ConstructorMark, open_epoch: UInt32,
                 truncations: Int, decls: UInt32, st: _DagState):
        self.parent = parent.copy()
        self.engine = engine.copy()
        self.open_epoch = open_epoch
        self.truncations = truncations
        self.decls = decls
        self.tables = st.tables.copy()
        self.syntax_len = len(st.syntax)
        self.types_len = len(st.types)
        self.remaining = st.budget.remaining


struct _DagState(Movable):
    var tables: _SessionTables
    var ws: ArcPointer[WorkspaceSlot]
    var engine: Constructor
    var profile: Int
    var profile_decls: UInt32
    var profile_only: Bool
    var budget: Budget
    var truncations: List[Tuple[UInt32, Array[UInt32, TABLES]]]
    var exhausted: Bool
    var syntax: List[_DagSyntax]
    var definition_arguments: UInt64
    var types: List[_DagTypeSyntax]
    var ports: Int
    """The transport binders `transport_fix` has fixed: the next one's reserved name is `·port·` and this count, so
    each call fixes a new local (D10)."""
    var core_heads: Dict[String, UInt64]
    var snapshot_seq: UInt64
    var epoch: UInt32
    var closed: List[Tuple[UInt32, UInt32]]
    var scopes: List[_Scope]
    var core_end: UInt64
    var proofs: Int
    """The proofs made in this session: the next proof's identity, for its goals' revision tokens."""
    var forks: Int
    """The forks made of this session, for a snapshot's refusal after a later fork."""
    var fork_of: UInt64
    """A fork's: the address of the state it was forked from; 0 for a session that is not a fork."""
    var fork_decls: UInt32
    """A fork's: its parent's declaration count when it was made."""
    var fork_syntax: Int
    """A fork's: the authored expressions it copied from its parent."""
    var fork_types: Int
    """A fork's: the authored types it copied from its parent."""
    var fork_work: UInt64
    """A fork's: its allowance when it was made, which bounds a merge's adoption."""
    var fork_top: UInt32
    """A fork's: its parent engine's top frame when it was made; a variable the parent makes since moves it."""
    var fork_contexts: UInt32
    """A fork's: its parent's frame count when it was made; a frame below it is both sessions'."""
    var merged: Bool
    """Closed: a fork merged into its parent or a sealed session. Its workspace is gone, its handles are stale and its
    operations refused."""
    var source: Optional[Snapshot]
    """The snapshot the session was opened over, which its seal extends; none for a session opened over a bank."""
    var import_names: Optional[Dict[String, UInt32]]
    """The session's statement-only imports' axioms, theorems and definitions by declaration name (`_imported_fact`),
    built when first needed; dropped whenever the import tables change."""
    var prefix_facts: Optional[Dict[String, UInt32]]
    """The snapshot's axioms and theorems by name, read once, when `import_fact` first asks."""
    var work: Budget
    """The engine's allowance for the current operation, fresh at each (`_begin`): saturating, as conversion's
    (Definition LC-18). Its charges are the facts' weights, tree sizes, which a shared term makes exponential in its
    nodes; the session's own allowance (`budget`) is charged by what it makes instead."""
    var charged_seq: UInt64
    """The workspace's sequence the session's allowance has paid rows up to."""
    var stop: Optional[StopSignal]
    """A proof fork's stop request (`_DagProof.fork`), read before each tactic step; none for any other session."""

    def __init__(out self, var ws: ArcPointer[WorkspaceSlot], var engine: Constructor, profile: Int, core_end: UInt64,
                 profile_decls: UInt32, profile_only: Bool, work: UInt64):
        self.tables = _SessionTables()
        self.ws = ws^
        self.engine = engine^
        self.profile = profile
        self.core_end = core_end
        self.import_names = None
        self.profile_decls = profile_decls
        self.profile_only = profile_only
        self.budget = Budget(work)
        self.truncations = List[Tuple[UInt32, Array[UInt32, TABLES]]]()
        self.exhausted = False
        self.syntax = List[_DagSyntax]()
        self.definition_arguments = 0
        self.types = List[_DagTypeSyntax]()
        self.ports = 0
        self.core_heads = Dict[String, UInt64]()
        self.snapshot_seq = self.ws[][].prefix_seq()
        self.epoch = 0
        self.closed = List[Tuple[UInt32, UInt32]]()
        self.scopes = List[_Scope]()
        self.proofs = 0
        self.forks = 0
        self.fork_of = 0
        self.fork_decls = 0
        self.fork_syntax = 0
        self.fork_types = 0
        self.fork_work = 0
        self.fork_top = 0
        self.fork_contexts = 0
        self.merged = False
        self.source = None
        self.prefix_facts = None
        self.work = Budget(UInt64.MAX)
        self.charged_seq = UInt64(self.ws[][].view().top())
        self.stop = None

    def fmt_charge(mut self, amount: UInt64) raises LibError:
        try:
            self.budget.charge(amount)
        except e:
            raise LibError(LibErrorKind.LIMIT, String(e))

    def valid(self, generation: UInt32, table: Int, id: UInt32) raises LibError -> Bool:
        # A row is citable while it is verified and no truncation since the handle's generation dropped it (G6). A
        # handle made inside a transaction that has closed is stale; a commit reissues the ones it retains. Every
        # handle of a merged fork is stale.
        if self.merged:
            return False
        for c in self.closed:
            if generation >= c[0] and generation < c[1]:
                return False
        var view = self.ws[][].verified_view()
        if id >= view.counts_at(view.watermark())[table]:
            return False
        for t in self.truncations:
            if t[0] > generation and id >= t[1][table]:
                return False
        return True


struct _Marks(Movable):
    var ws: WorkspaceMark
    var engine: ConstructorMark
    var syntax: Int
    """The authored rows when the marks were taken: a name or a recorded variable bound by a later row is dropped by a
    truncation to them, even when its local is older and stays (a shared binding site, D10). `Int.MAX` keeps every
    row's, for a return whose tables are restored afterwards."""

    def __init__(out self, ws: WorkspaceMark, engine: ConstructorMark, syntax: Int = Int.MAX):
        self.ws = ws.copy()
        self.engine = engine.copy()
        self.syntax = syntax


comptime _OP_APPLY = 0


comptime _OP_EQ = 1


comptime _OP_AND = 2


comptime _OP_OR = 3


comptime _OP_IMP = 4


comptime _OP_NOT = 5


comptime _OP_LAMBDA = 6


comptime _OP_FORALL = 7


comptime _OP_EXISTS = 8


comptime _OP_IFF = 9


def _rollback(mut st: _DagState, marks: _Marks) raises LibError:
    try:
        _truncate(st, marks)
    except e:
        raise _kernel_error("truncating the session's workspace: ", e)


def _mark(st: _DagState) -> _Marks:
    # The workspace's and the engine's current marks: where a failed operation truncates back to.
    return _Marks(st.ws[][].mark(), st.engine.mark(), len(st.syntax))


def _start(mut st: _DagState) -> _Marks:
    # An operation starts (`_begin`) and marks where its failure truncates back to.
    _begin(st)
    return _mark(st)


def _operation_after[Built: Movable & Deinitable, Result: Movable & Deinitable,
                     Build: def(ArcPointer[_DagState]) raises LibError -> Built,
                     Finish: def(ArcPointer[_DagState], var Built) raises LibError -> Result](
        state: ArcPointer[_DagState], prefix: Some[Writable], build: Build, finish: Finish) raises LibError -> Result:
    # One G6/G9 operation: checked preflight, marks, construction, verification, then publication.
    # The finish callback only publishes authored metadata/handles; bank writes belong in build.
    _alive(state[])
    var marks = _start(state[])
    try:
        var built = build(state)
        _decide_and_check_state(state[], False)
        return finish(state, built^)
    except error:
        raise _undone(state[], marks, error, String(prefix, error))


def _ready[T: Movable](state: ArcPointer[_DagState], var value: T) -> T:
    return value^


def _operation[Result: Movable & Deinitable, Build: def(ArcPointer[_DagState]) raises LibError -> Result](
        state: ArcPointer[_DagState], prefix: Some[Writable], build: Build) raises LibError -> Result:
    # A result constructed privately and exposed only after the shared verification step.
    return _operation_after[Result, Result](state, prefix, build, _ready[Result])


def _undone(mut st: _DagState, marks: _Marks, e: LibError, message: String,
            classified: LibErrorKind = LibErrorKind.KERNEL) -> LibError:
    # A failed operation's writes are truncated (`_rollback`); its error is LIMIT or KERNEL, as `_failure` reads it
    # after the truncation, or the truncation's own refusal.
    try:
        _truncate(st, marks)
    except t:
        return _kernel_error("truncating the session's workspace: ", t)
    return _failed(st, e, message, classified)


def _fact_key(decl: UInt32, part: UInt32) -> Int:
    # A fact's authored statement is keyed by its declaration and the part that states it.
    return Int(decl) | (Int(part) << 32)


@fieldwise_init
struct _DagClaim(Copyable, Movable):
    # An external claim registered on an assume frame: untrusted metadata, never a proof (as `ExternalClaim`).
    var query: String
    var decider: String
    var version: String


def _claim_size(query: String, decider: String, version: String) -> UInt64:
    return UInt64(query.byte_length()) + UInt64(decider.byte_length()) + UInt64(version.byte_length()) + 1


def _registered(claims: Dict[Int, List[_DagClaim]],
                key: Int) raises LibError -> ref[origin_of(claims[key])] List[_DagClaim]:
    try:
        return claims[key]
    except:
        raise LibError(LibErrorKind.FORMAT, "missing external claim registration")


def _add_claim(mut claims: List[_DagClaim], claim: _DagClaim) raises LibError -> Bool:
    # D11: a frame's claims, one per decider, in the order of the deciders' bytes. The same claim again is kept once
    # (False); a registered decider's claim with another query or version is refused (`FORMAT`).
    var at = 0
    while at < len(claims):
        if claims[at].decider == claim.decider:
            if claims[at].query != claim.query or claims[at].version != claim.version:
                raise LibError(LibErrorKind.FORMAT, "conflicting external claim registration")
            return False
        if claim.decider < claims[at].decider:
            break
        at += 1
    claims.insert(at, claim.copy())
    return True


def _combine_claims(mut table: Dict[Int, List[_DagClaim]], key: Int, claims: List[_DagClaim]) raises LibError:
    # Two claim lists of one frame, as a commit or a merge maps them onto one key (D11): one entry per decider when
    # they agree, `FORMAT` when they disagree.
    var known = table.get(key)
    if not known:
        table[key] = claims.copy()
        return
    var combined = known.value().copy()
    for c in claims:
        _ = _add_claim(combined, c)
    table[key] = combined^


def _claims_size(claims: List[_DagClaim]) -> UInt64:
    var size = UInt64(0)
    for c in claims:
        size += _claim_size(c.query, c.decider, c.version)
    return size


def _pool_string(view: DagView, p: PoolId) raises LibError -> String:
    # A pooled name as text: valid UTF-8 as it is; any other byte escaped as `\xNN`, since an import's names come
    # from library and article bytes.
    var bytes = List[UInt8]()
    for i in range(view.pool_length(p)):
        bytes.append(view.pool_byte(p, i))
    var out = List[UInt8]()
    var i = 0
    while i < len(bytes):
        var n = _utf8_length(bytes, i)
        if n == 0:
            var hex = "0123456789abcdef".as_bytes()
            out.append(UInt8(ord("\\")))
            out.append(UInt8(ord("x")))
            out.append(hex[Int(bytes[i] >> 4)])
            out.append(hex[Int(bytes[i] & 15)])
            i += 1
            continue
        for k in range(n):
            out.append(bytes[i + k])
        i += n
    return String(unsafe_from_utf8=out)


def _utf8_length(bytes: List[UInt8], i: Int) -> Int:
    # The length of the well-formed UTF-8 sequence at `i`, or 0 (overlong forms, surrogates and values past U+10FFFF
    # are ill-formed).
    var b = bytes[i]
    if b < 0x80:
        return 1
    var n: Int
    var low = UInt8(0x80)
    var high = UInt8(0xBF)
    if b >= 0xC2 and b <= 0xDF:
        n = 2
    elif b >= 0xE0 and b <= 0xEF:
        n = 3
        if b == 0xE0:
            low = 0xA0
        elif b == 0xED:
            high = 0x9F
    elif b >= 0xF0 and b <= 0xF4:
        n = 4
        if b == 0xF0:
            low = 0x90
        elif b == 0xF4:
            high = 0x8F
    else:
        return 0
    if i + n > len(bytes):
        return 0
    for k in range(1, n):
        var c = bytes[i + k]
        var lo = low if k == 1 else UInt8(0x80)
        var hi = high if k == 1 else UInt8(0xBF)
        if c < lo or c > hi:
            return 0
    return n


def _id(tr: Translation, counts: Array[UInt32, TABLES], table: Int, id: UInt32) -> UInt32:
    # A child id in the parent; `NONE` for a row the child no longer holds (a truncated or discarded operation's,
    # whose handles are stale).
    if id == NONE or id >= counts[table]:
        return NONE
    return tr.index(table, id)


def _literal_encoding(st: _DagState, kind: UInt32, value: LiteralValue) raises LibError -> List[UInt8]:
    # A literal kind's canonical encoding of a value, by the kind's implementation (operand 1, `decl_layout`).
    var view = st.ws[][].view()
    if view.decl(DeclId(kind)).kind != DECL_LITERAL_KIND:
        raise LibError(LibErrorKind.KERNEL, "not a literal kind")
    return encode(LiteralImpl(UInt8(view.decl_operand(DeclId(kind), 1))), value)


def _literal_unit(st: _DagState, kind: UInt32, value: LiteralValue, encoding: List[UInt8]) raises LibError -> Int:
    # `LiteralOp` ZERO (0) or ONE (1) when the value is 0 or 1, by its canonical encoding; -1 otherwise.
    var impl = LiteralImpl(UInt8(st.ws[][].view().decl_operand(DeclId(kind), 1)))
    for code in range(2):
        var unit: LiteralValue
        if value.is_integer():
            unit = LiteralValue(Integer(code))
        elif value.is_polynomial():
            unit = LiteralValue(PolyValue.constant(Rational(code)))
        else:
            unit = LiteralValue(Rational(code))
        if encode(impl, unit) == encoding:
            return code
    return -1


def _decide_and_check_state(mut st: _DagState, trusted: Bool) raises LibError:
    # The theory pass over the undecided rows, then every row above the watermark; refusals raise. Each pass runs on a
    # fresh saturating allowance, as a CG2 chunk: its charges are weights, tree sizes (Definition LC-18), while its
    # work is proportional to the cone's nodes through the memo. The session's allowance pays one unit per row the call
    # made (the rows are what the session built), first, so an oversized build is refused before it is checked.
    ref ws = st.ws[][]
    _ = ws.writer().publish()
    var view = ws.view()
    var top = view.top()
    var made = UInt64(top)
    if made > st.charged_seq:
        var rows = made - st.charged_seq
        if rows > st.budget.remaining:
            st.exhausted = True
            raise LibError(LibErrorKind.LIMIT, String("LIMIT: the session's allowance cannot pay for ", rows, " rows"))
        st.budget.remaining -= rows
    st.charged_seq = made
    if view.theory_mark() < top:
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(view, view.theory_mark(), top, Budget(UInt64.MAX), ts, trusted)
        _spend(st, tv.stop)
        if tv.stop:
            raise _kernel_error("the theory pass refused a row: ", tv.stop.value())
        _ = ws.submit(tv^.take())
    var cv = ws.view()
    if cv.watermark() < top:
        var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var verdict = check_dag_chunk(DagCheckView(cv), Chunk(cv.watermark(), top), Budget(UInt64.MAX), s)
        _spend(st, verdict.stop)
        if verdict.stop:
            raise _kernel_error("a row is refused: ", verdict.stop.value())
        if len(verdict.refused) > 0:
            raise _kernel_error("a row is refused: ", verdict.refused[0])
        _ = ws.submit(rows_verdict(cv, verdict))
        if ws.watermark() != top:
            raise LibError(LibErrorKind.KERNEL, "the rows are not all verified")


def _begin(mut st: _DagState):
    # An operation starts: not exhausted, and the engine's saturating allowance is fresh. It is the operation's own, as
    # CG2's per-chunk allowances, and never a ledger across operations: a saturated weight one operation charged would
    # otherwise refuse every later operation.
    st.exhausted = False
    st.work = Budget(UInt64.MAX)


def _spend(mut st: _DagState, stop: Optional[Refusal]):
    # A pass runs on its own saturating allowance; a pass stopped at LIMIT is reported as one: a charge saturated at
    # 2^64 - 1 (a weight past it, Definition LC-18) cannot be paid with anything else charged.
    if stop and stop.value().kind == RefusalKind.LIMIT:
        st.exhausted = True


def _failed(st: _DagState, e: LibError, message: String, classified: LibErrorKind = LibErrorKind.KERNEL) -> LibError:
    # Classification changes never discard the structured cause or checker coordinates.
    var result = e._with_message(message)
    result.kind = classified if classified != LibErrorKind.KERNEL else _failure(st, e)
    return result^


def _failure(st: _DagState, e: LibError) -> LibErrorKind:
    return LibErrorKind.LIMIT if st.exhausted or e._is_limit() else LibErrorKind.KERNEL


def _declare_theorem(mut st: _DagState, name: String, mut proof: UInt64) raises LibError -> UInt32:
    var view = st.engine.w[].view()  # publishes the rows built so far
    var row = view.proof(ProofId(UInt32(proof)))
    if view.hset_count(row.hyps) != 0:
        raise LibError(LibErrorKind.KERNEL, "a theorem's proof has hypotheses")
    if row.signature.index != st.engine.sig:
        # A proof can finish in a frame captured before an ACU or literal registration. D-7 supplies the
        # checked proof in the declaring theory, with its conclusion rebuilt at that theory's signature.
        proof = UInt64(st.engine.nd_row(RULE_ND_LIFT, [proof], st.work))
        row = st.engine.w[].view().proof(ProofId(UInt32(proof)))
    var pool = st.engine.w[].intern_bytes(name.as_bytes(), st.work)
    var d = st.engine.theorem(proof, List[UInt64](), UInt64(row.conclusion.index), st.work, name=UInt64(pool.index))
    return d[0].index


def _imported(st: _DagState, d: UInt32) -> Bool:
    for item in st.tables.imported.items():
        if item.value == d:
            return True
    return False


comptime _SETUP_WORK: UInt64 = 1 << 20


def _alive(st: _DagState) raises LibError:
    # A merged fork's workspace is its parent's now, a sealed session's the bank's: the session is closed.
    if st.merged:
        raise LibError(LibErrorKind.SHAPE, "this session is closed: a fork merged into its parent, or sealed")


def _keep_least(mut table: Dict[Int, Int], key: Int, row: Int):
    # D11: two entries of one key keep the least row.
    var known = table.get(key)
    if not known or row < known.value():
        table[key] = row


def _rekey_least(table: Dict[Int, Int], tr: Translation, counts: Array[UInt32, TABLES], kind: Int) -> Dict[Int, Int]:
    # A table of rows keyed by ids of one kind, its keys translated; entries mapped onto one key keep the least row.
    var rekeyed = Dict[Int, Int]()
    for item in table.items():
        _keep_least(rekeyed, Int(_id(tr, counts, kind, UInt32(item.key))), item.value)
    return rekeyed^


def _rekey_claims(table: Dict[Int, List[_DagClaim]], tr: Translation,
                  counts: Array[UInt32, TABLES]) raises LibError -> Dict[Int, List[_DagClaim]]:
    # The claim table keyed by the parent's frames: lists mapped onto one frame combined (D11).
    var rekeyed = Dict[Int, List[_DagClaim]]()
    for item in table.items():
        _combine_claims(rekeyed, Int(_id(tr, counts, T_CONTEXT, UInt32(item.key))), item.value)
    return rekeyed^


def _rekey[V: Copyable & Deinitable](table: Dict[Int, V], tr: Translation, counts: Array[UInt32, TABLES], kind: Int) -> Dict[Int, V]:
    # A table keyed by ids of one kind, its keys translated into the parent's ids and its values kept.
    var rekeyed = Dict[Int, V]()
    for item in table.items():
        rekeyed[Int(_id(tr, counts, kind, UInt32(item.key)))] = item.value.copy()
    return rekeyed^


def _remap_rigids(scopes: Dict[Int, _RigidParameter], tr: Translation, counts: Array[UInt32, TABLES],
                  type_prefix: Int = 0, type_offset: Int = 0) -> Dict[Int, _RigidParameter]:
    var retained = Dict[Int, _RigidParameter]()
    for item in scopes.items():
        var node = _id(tr, counts, T_NODE, UInt32(item.key))
        if node != NONE:
            retained[Int(node)] = _RigidParameter(item.value.scope, _shift(item.value.type_row, type_prefix, type_offset))
    return retained^


def _remap_params(params: _DeclarationHeaders, tr: Translation,
                  counts: Array[UInt32, TABLES]) -> _DeclarationHeaders:
    # `header_params` in the parent's ids: declarations and type variable nodes translated.
    var out = _DeclarationHeaders()
    for item in params._rows.items():
        var declaration = _id(tr, counts, T_DECL, UInt32(item.key))
        if declaration == NONE:
            continue
        var nodes = List[UInt32]()
        for n in item.value:
            nodes.append(_id(tr, counts, T_NODE, n))
        out.set(_fact_key(declaration, UInt32(UInt64(item.key) >> 32)), nodes^)
    return out^


def _shift(row: Int, first: Int, at: Int) -> Int:
    # A fork's table row in its parent's: rows it copied keep their index, its own follow the parent's.
    if row < first:
        return row
    return row - first + at


def _truncate(mut st: _DagState, m: _Marks) raises LibError:
    # The import names' index is built again when next needed: a truncation may drop imports.
    st.import_names = None
    st.ws[][].truncate(m.ws)
    st.engine.truncate(m.engine)
    # Rows made again after a truncation are paid again.
    st.charged_seq = min(st.charged_seq, UInt64(st.ws[][].view().top()))
    st.epoch += 1
    st.truncations.append((st.epoch, m.ws.counts.copy()))
    # An assume frame the truncation dropped answers nothing: its id may be the engine's next frame's (G6). A scope's
    # discard and a checkout restore tables saved below their marks.
    var contexts = Int(m.ws.counts[T_CONTEXT])
    var frames = Dict[Int, Int]()
    for item in st.tables.frame_rows.items():
        if item.key < contexts:
            frames[item.key] = item.value
    st.tables.frame_rows = frames^
    # A copy whose frame or variable the truncation dropped is made again when next needed.
    var locals = Int(m.ws.counts[T_LOCAL])
    var rebound = Dict[Int, Int]()
    var origins = Dict[Int, Int]()
    for item in st.tables.rebound.items():
        if (item.key >> 32) < contexts and Int(st.syntax[item.value].local) < locals:
            rebound[item.key] = item.value
            origins[item.value] = st.tables.rebound_origin[item.value]
    st.tables.rebound = rebound^
    st.tables.rebound_origin = origins^
    st.tables._invalidate_copies()
    # A variable's name is free again once the truncation drops its local (a rolled-back or discarded `variable` or
    # `fix`), as a checkout's restored tables would have it (G9).
    # A variable's term node is made after its local, so an entry whose node the truncation dropped goes too.
    var nodes = Int(m.ws.counts[T_NODE])
    var names = Dict[String, Int]()
    for item in st.tables.bound_names.items():
        if (item.value < len(st.syntax) and item.value < m.syntax and Int(st.syntax[item.value].local) < locals
                and Int(st.syntax[item.value].node) < nodes):
            names[item.key] = item.value
    st.tables.bound_names = names^
    # So is a recorded variable (D10): a later local may take its id.
    var recorded = Dict[Int, Int]()
    for item in st.tables.recorded.items():
        if (item.key < locals and item.value < len(st.syntax) and item.value < m.syntax
                and Int(st.syntax[item.value].node) < nodes):
            recorded[item.key] = item.value
    st.tables.recorded = recorded^
    # A declaration the truncation drops takes its origin and header order with it: a later declaration reusing its
    # id must not inherit them (G9).
    var decls = Int(m.ws.counts[T_DECL])
    var kept_origin = Dict[Int, _TheoremOrigin]()
    for item in st.tables.origin.items():
        if item.key < decls:
            kept_origin[item.key] = item.value
    st.tables.origin = kept_origin^
    st.tables.header_params = st.tables.header_params.below(decls)
    var scopes = Dict[Int, _RigidParameter]()
    for item in st.tables.rigid_scopes.items():
        if item.key < Int(m.ws.counts[T_NODE]):
            scopes[item.key] = item.value
    st.tables.rigid_scopes = scopes^
    # So do its name, its authored statement and its import records: a later declaration reusing its id must not be
    # found under its name (G9). A snapshot's facts lie below every mark and stay.
    var kept_names = Dict[String, UInt32]()
    for item in st.tables.names.items():
        if Int(item.value) < decls:
            kept_names[item.key] = item.value
    st.tables.names = kept_names^
    var kept_rows = Dict[Int, Int]()
    # An entry also needs its row's node and construction signature: a snapshot fact authored inside an operation that
    # this truncation undoes keeps its declaration, but its authored node or signature was dropped; it is authored
    # again when next used (G6).
    var theories = Int(m.ws.counts[T_THEORY])
    for item in st.tables.fact_rows.items():
        if ((item.key & 0xFFFF_FFFF) < decls and Int(st.syntax[item.value].node) < nodes
                and Int(st.syntax[item.value].signature) < theories):
            kept_rows[item.key] = item.value
    st.tables.fact_rows = kept_rows^
    var kept_provenance = Dict[Int, _Provenance]()
    for item in st.tables.provenance.items():
        if item.key < decls:
            kept_provenance[item.key] = item.value.copy()
    st.tables.provenance = kept_provenance^
    var kept_version = Dict[Int, TheoremIdentity]()
    for item in st.tables.import_version.items():
        if item.key < decls:
            kept_version[item.key] = item.value
    st.tables.import_version = kept_version^
    var kept_identity = Dict[Int, TheoremIdentity]()
    for item in st.tables.import_identity.items():
        if item.key < decls:
            kept_identity[item.key] = item.value
    st.tables.import_identity = kept_identity^
    var kept_imported = Dict[TheoremIdentity, UInt32]()
    for item in st.tables.imported.items():
        if Int(item.value) < decls:
            kept_imported[item.key] = item.value
    st.tables.imported = kept_imported^
    var claims = Dict[Int, List[_DagClaim]]()
    for item in st.tables.claims.items():
        if item.key < contexts:
            claims[item.key] = item.value.copy()
    st.tables.claims = claims^
    if st.tables.default_frame != NONE and Int(st.tables.default_frame) >= contexts:
        st.tables.default_frame = NONE
        st.tables.default_frame_sig = NONE
    var kept_admitted = Dict[Int, String]()
    for item in st.tables.admitted.items():
        if item.key < decls:
            kept_admitted[item.key] = item.value.copy()
    st.tables.admitted = kept_admitted^
    var kept_arith = Dict[UInt32, _DagArithmeticData]()
    for item in st.tables.arithmetic.items():
        if Int(item.key) < nodes and (item.value.literal == NONE or Int(item.value.literal) < decls):
            kept_arith[item.key] = item.value.copy()
    st.tables.arithmetic = kept_arith^


def _take_workspace(mut st: _DagState) raises LibError -> Workspace:
    # A closed slot is a typed handle failure, including in mixed authoring/commit operations.
    return st.ws[].take()
