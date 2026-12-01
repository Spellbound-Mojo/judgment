"""The construction engine as an article producer drives it.

`Constructor` builds canonical terms in scratch with the checker's own
engine, interns them into the bank through the writer, declares the
article's declarations, and computes each proof row's stored fields by
running the row's rule in produce mode (`produce_proof_row`), so that the
producer and the checker agree by construction. Rows are still checked:
the producer is untrusted.

**Choices.** Each depends on the article alone (G1) and needs no search.

- **V** is V_r with the premises' retained locals: the minimal set.
- **β** is the top of the producer's one linear chain of frames: every new
  local's fix frame and every declaration's rebase frame is pushed on it,
  so every premise context and every local's frame lies on it, and its
  theory is the article's current theory. A rebase never has another as
  its parent (TD1.7), so after two declarations in a row an assume frame
  of `True` separates their rebases.
- **sig** is the root theory until the engine makes a canonical
  declaration: `declare_acu_operator` and `declare_literal_kind` (and
  `adopt_declaration` of one) enter the theory just after it as the
  current signature theory (`Constructor.sig`), with its complete answers
  (TD1.6) in the engine's own `PendingSignatures`, which its producing
  view reads and which must equal the theory pass's. A theory it has no
  answer for is read in the root's signature, so a loaded library's
  canonical declarations count only once adopted, and a `resume`d
  segment's only through `adopt_declaration`; short of that the engine
  builds unnormalized terms, which the checker refuses (fail closed).
- **Homes** are interned with `intern_theory` before the row is
  committed; so is AFTER(d) after each declaration, which becomes the
  current theory.

**Names.** `bool`, `->` and `=` are the core's `Prop`, arrow and `eq`,
`core.itself` and `core.TYPE` the core's own, and OpenTheory's
`Data.Bool` constants `!`, `==>`, and, or, `T`, `F`, `~` and `?` are the
core's `forall`, `imp`, `and`, `or`, `True`, `False`, `not` and `exists`.
A name the article defines is its declaration's head from then on, even a
mapped one; any other name is declared at its first use, a type
constructor at the arity of its first application and a constant at the
type of its first instance, with its type variables as parameters.

**Witnesses.** `defineTypeOp` and `defineConstList` derive their K2.6
witnesses with natural-deduction rows off the chain and declare them
`Proven` (Definition LC-21(2)): `⊢ ∃x:σ. P x` from the article's `⊢ P t`,
and `⊢ ∀v̄. v₁ = t₁ → … → v_k = t_k → φ` from `{vᵢ = tᵢ} ⊢ φ`. The
predicate `P` is the function of the application the article built for
the theorem's conclusion; an application of a λ is β-reduced, so the
engine keeps the pairs of those applications that it built, and refuses a
conclusion that two different such applications reach. A conclusion no
application of a λ reached is read structurally: `P` is its spine without
the last argument, and `t` that argument.

**Not produced:** keyed axiom statements (an axiom states its own
closure), and steps with a trivial premise (Definition Q-16).

Handles: types and terms are `NodeId`s, locals `LocalId`s, type operators
and constants their heads (an unknown name is `UNKNOWN | name`), and
declarations `DeclId`s.
"""
from fp.adt import (
    Cases,
    Choice,
    Data,
    GraphFoldHandler,
    GraphScratch,
    GraphVisitor,
    Value,
    dag_fold,
    dag_visit_memoized,
)
from fp.effects import ThreadTransferable
from std.collections import Dict
from std.memory import ArcPointer, Pointer

from termbank import BankError, Budget
from ..errors import KernelError, ErrorKind, ConstructionFailure, _ErasedConstructionError
from termbank.dag import (
    CoreIds, CtxId, DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CONSTANT, DECL_LITERAL_KIND, DagView, DECL_DEFINITION, DECL_INSTANCE_DEFINITION, DECL_OVERLOADED_CONSTANT, DECL_PROVEN,
    DECL_CLASS, DECL_CLASS_RELATION, DECL_INSTANCE, DECL_SPECIFICATION, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DSetId, DagWriter,
    DeclId, Workspace, HSetId, HeadId, LocalId, NodeId, PoolId, ProofId, SegId, TheoryId, Translation, proof_layout,
)

from ..checker_base import (
    SCRATCH_BIT,
    CheckFail, Fact, FactKey, Info, RefusalKind, ENTRY_ASSUME, ENTRY_FIX, K_APPLY, K_CLASS, K_CONSTANT, K_LAMBDA, K_LET, K_LITERAL, K_TVAR, K_TYPE_CONSTRUCTOR, NONE, DEP_TVAR,
    RULE_AND_INTRO, RULE_CONVERT, RULE_FIRST_AUTHORING, RULE_OF_CLASS, RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_ELIM, RULE_IMP_INTRO, RULE_PROVE_HYP, RULE_TRUTH, NO_REF, FACT_CANONICAL, OP_COUNT, PAYLOAD_NONE, PAYLOAD_POOLED, Ref, T_CONTEXT, T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_SEGMENT,
    T_THEORY, TAG_INFO, DEP_LOCAL, dep_id, dep_item, dep_tag, is_scratch, scratch_index,
)
from ..checker_engine import (
    abstract, canonical_app, constant_type, instantiate, make_spine, part_generic_type, rebuild, subst_term_types,
    substitute, type_arity, unfold,
)
from ..checker_graph import _BankRefGraphView, _ScratchRefGraphView
from ..checker_keys import PERMUTED, key_variable, statement_key
from ..checker_facts import dset_count, dset_item, term_info, th_after, th_count, th_entry, th_includes
from ..checker_rules import (
    class_statement, produce_accepts, produce_canonical, produce_closure, produce_row_closure, produce_proof_row, specification_fact, type_definition_fact,
)
from ..checker_closure import CanonicalClosure, _sort_words
from ..checker_scratch import MemoTable, SNode, Scratch, ScratchLimits, ScratchMark
from ..checker_sorts import _minimal_classes
from ..checker_terms import (
    make_bvar, make_leaf, make_node, precedes, t_arity, t_payload, t_child, t_class, t_head, t_shash,
    sort_refs, type_params,
)
from .dag_view import DagCheckView, PendingSignatures
from .literal_read import LiteralRead, literal_of
from .sorts import instance_items_hold, relation_items_hold
from .theory import signature_theory_of


comptime UNKNOWN: UInt64 = UInt64(1) << 63
"""Marks a type operator or constant handle that names an undeclared name: `UNKNOWN | name`."""

comptime FACT_CACHE: Int = 1 << 18
"""Facts the engine keeps across steps before its scratch starts afresh: about 25 MB with the chunk memo."""

comptime TAG_INTERNED: UInt64 = 15 << 56
"""Row-memo keys of scratch nodes already interned: `TAG_INTERNED`, node; the value is the `NodeId`."""


def _sort_hypothesis_ids(mut s: Scratch, mut ids: List[NodeId]) raises CheckFail:
    # Keep interning order intact; HSET needs numeric ids, with duplicates retained.
    var reserved = s.temporary_bytes
    try:
        s.reserve_temporary(UInt64(len(ids)) * 8)
        s.charge(UInt64(len(ids)) * 2)
        var words = List[UInt64]()
        for id in ids:
            words.append(UInt64(id.index))
        _sort_words(s, words, 0)
        for i in range(len(ids)):
            ids[i] = NodeId(UInt32(words[i]))
    finally:
        s.temporary_bytes = reserved


@fieldwise_init
struct Produced(ImplicitlyCopyable, Movable):
    """A proof row's stored fields beside its operands (TD1.7), interned."""

    var conclusion: UInt32
    """[`NODE`]."""
    var hyps: UInt32
    """[`HSET`]."""
    var deps: UInt32
    """[`DSET`]."""
    var context: UInt32
    """[`CONTEXT`]: β."""
    var signature: UInt32
    """[`THEORY`]."""
    var home: UInt32
    """[`THEORY`]."""


@fieldwise_init
struct _Sequent(Copyable, Movable):
    # The sequent a declaration kind's row concludes, as the producer chose it.
    var conclusion: UInt32
    var hyps: List[UInt32]
    var locals: List[UInt64]


def _axiom_key(key: UInt32, k: Int, n: Int) -> Int:
    # An axiom's dedup key (K(q), k, n) (Rule L1): one packing for every way an axiom enters the table.
    return Int(key) | (k << 32) | (n << 44)


struct WorkspaceSlot(Movable):
    """A workspace a session shares with its engine's `WriterSource`, which a commit or a discard takes out.

    `Workspace.commit` and `discard` consume the workspace, so that a
    closed one cannot be written again; the slot lets its owner move it out
    of a shared `ArcPointer`. Reading an empty slot aborts: the engine is
    switched to another source before its slot is emptied.
    """

    var ws: Optional[Workspace]
    """The workspace; empty once taken."""

    def __init__(out self, var ws: Workspace):
        """A full slot.

        Args:
            ws: The workspace.
        """
        self.ws = Optional(ws^)

    def __getitem__(mut self) -> ref [MutAnyOrigin] Workspace:
        """The workspace.

        Returns:
            The workspace; any origin, as `WriterSource`'s writer.
        """
        return Pointer(to=self.ws.value()).unsafe_origin_cast[MutAnyOrigin]()[]

    def take(mut self) raises KernelError -> Workspace:
        """Move the workspace out; the slot is empty after.

        Returns:
            The workspace.

        Raises:
            KernelError: BAD_HANDLE for an empty slot.
        """
        if not self.ws:
            raise KernelError(ErrorKind.BAD_HANDLE, "the workspace was already taken")
        return self.ws.take()


@fieldwise_init
struct _BankOwner(Copyable):
    var w: ArcPointer[DagWriter]


@fieldwise_init
struct _WorkspaceOwner(Copyable):
    var ws: ArcPointer[Workspace]


@fieldwise_init
struct _SlotOwner(Copyable):
    var slot: ArcPointer[WorkspaceSlot]


struct _WriterOwnerForm(Data):
    comptime Layer[R: Value] = Cases[_BankOwner, _WorkspaceOwner, _SlotOwner]


comptime _WriterOwner = Choice[_WriterOwnerForm]


struct WriterSource(Movable):
    """The writer a `Constructor` appends through: a bank's, or a workspace's, kept alive with its owner."""

    var _owner: _WriterOwner
    var _p: Pointer[DagWriter, MutUntrackedOrigin]

    def __init__(out self, w: ArcPointer[DagWriter]):
        """A bank's writer.

        Args:
            w: The writer.
        """
        self._p = Pointer(to=w[]).unsafe_origin_cast[MutUntrackedOrigin]()
        self._owner = _WriterOwner(_BankOwner(w.copy()))

    def __init__(out self, ws: ArcPointer[Workspace]):
        """A workspace's one writer; the workspace stays alive while this does.

        Args:
            ws: The workspace.
        """
        self._p = Pointer(to=ws[].writer()).unsafe_origin_cast[MutUntrackedOrigin]()
        self._owner = _WriterOwner(_WorkspaceOwner(ws.copy()))

    def __init__(out self, slot: ArcPointer[WorkspaceSlot]):
        """The writer of the workspace in a slot; the slot stays alive while this does, and must not be emptied while
        an engine appends through this source.

        Args:
            slot: The slot.
        """
        self._p = Pointer(to=slot[][].writer()).unsafe_origin_cast[MutUntrackedOrigin]()
        self._owner = _WriterOwner(_SlotOwner(slot.copy()))

    def __getitem__(self) -> ref [MutAnyOrigin] DagWriter:
        """The writer, as `ArcPointer[DagWriter]`'s subscript gives it.

        Returns:
            The writer; any origin, so that nothing it may alias, the source's owner included, ends before its use.
        """
        return self._p.unsafe_origin_cast[MutAnyOrigin]()[]


struct _InternFold[
    no: ImmOrigin,
    spo: ImmOrigin,
    bo: ImmOrigin,
    io: ImmOrigin,
    mo: MutOrigin,
    fo: MutOrigin,
    ido: MutOrigin,
    wo: ImmOrigin,
    bgo: MutOrigin,
](GraphFoldHandler):
    comptime Node = Ref
    comptime Result = NodeId
    comptime Error = BankError

    var nodes: Pointer[List[SNode], Self.no]
    var spans: Pointer[List[UInt64], Self.spo]
    var bytes: Pointer[List[UInt8], Self.bo]
    var infos: Pointer[List[Info], Self.io]
    var memo: Pointer[MemoTable, Self.mo]
    var facts: Pointer[List[Fact], Self.fo]
    var ids: Pointer[List[NodeId], Self.ido]
    var w: Pointer[WriterSource, Self.wo]
    var budget: Pointer[Budget, Self.bgo]
    var sig: UInt32
    var row: UInt64

    def __init__(
        out self,
        ref [Self.no] nodes: List[SNode],
        ref [Self.spo] spans: List[UInt64],
        ref [Self.bo] bytes: List[UInt8],
        ref [Self.io] infos: List[Info],
        ref [Self.mo] memo: MemoTable,
        ref [Self.fo] facts: List[Fact],
        ref [Self.ido] ids: List[NodeId],
        ref [Self.wo] w: WriterSource,
        ref [Self.bgo] budget: Budget,
        sig: UInt32,
        row: UInt64,
    ):
        self.nodes = Pointer(to=nodes)
        self.spans = Pointer(to=spans)
        self.bytes = Pointer(to=bytes)
        self.infos = Pointer(to=infos)
        self.memo = Pointer(to=memo)
        self.facts = Pointer(to=facts)
        self.ids = Pointer(to=ids)
        self.w = Pointer(to=w)
        self.budget = Pointer(to=budget)
        self.sig = sig
        self.row = row

    @always_inline
    def enter(mut self, node: Ref, state: NoneType) raises BankError -> Optional[NodeId]:
        if not is_scratch(node):
            return Optional(NodeId(UInt32(node)))
        var done = self.memo[].get(TAG_INTERNED, node)
        if done != UInt64.MAX:
            return Optional(NodeId(UInt32(done)))
        return None

    def fold(mut self, node: Ref, state: NoneType, children: Span[NodeId, _]) raises BankError -> NodeId:
        var n = self.nodes[][scratch_index(node)]
        var payload = n.payload
        if n.spooled != 0:
            var sp = self.spans[][Int(payload)]
            var start = Int(sp >> 32)
            var length = Int(sp & 0xFFFF_FFFF)
            payload = UInt64(
                self.w[][].intern_bytes(Span(self.bytes[])[start : start + length], self.budget[]).index
            )
        # `_ScratchRefGraphView[reverse=True]` visits children right-to-left to preserve
        # exact bank commit sequence order (ST9 SG6); restore child order for `intern_node`.
        self.ids[].clear()
        for i in range(len(children) - 1, -1, -1):
            self.ids[].append(children[i])
        var id = self.w[][].intern_node(HeadId(n.head), payload, Span(self.ids[]), self.budget[])
        self.memo[].put(TAG_INTERNED, node, UInt64(id.index))
        # Carry any fact derived for this scratch node onto its newly interned row.
        var known = self.memo[].get(TAG_INFO | UInt64(self.sig), node)
        if known != UInt64.MAX:
            var info = self.infos[][Int(known)]
            if info.type != NO_REF and is_scratch(info.type):
                var t = self.memo[].get(TAG_INTERNED, info.type)
                if t == UInt64.MAX:
                    return id
                info.type = Ref(t)
            if (
                not is_scratch(info.home)
                and not is_scratch(info.sorts)
                and not is_scratch(info.locals)
            ):
                self.facts[].append(
                    Fact(
                        FactKey(id.index, self.sig),
                        self.row,
                        UInt32(info.type) if info.type != NO_REF else NONE,
                        UInt32(info.home),
                        info.scope,
                        UInt32(info.sorts),
                        UInt32(info.locals),
                        info.flags,
                        info.weight,
                    )
                )
        return id


struct _EntrySortsVisitor[vo: ImmOrigin, fo: MutOrigin, bgo: MutOrigin](GraphVisitor):
    comptime Node = Ref
    comptime Error = CheckFail

    var v: Pointer[DagCheckView, Self.vo]
    var found: Pointer[List[UInt64], Self.fo]
    var budget: Pointer[Budget, Self.bgo]
    var budget_err: Optional[BankError]

    @always_inline
    def __init__(
        out self,
        ref [Self.vo] v: DagCheckView,
        ref [Self.fo] found: List[UInt64],
        ref [Self.bgo] budget: Budget,
    ):
        self.v = Pointer(to=v)
        self.found = Pointer(to=found)
        self.budget = Pointer(to=budget)
        self.budget_err = None

    @always_inline
    def should_stop(self) -> Bool:
        return Bool(self.budget_err)

    @always_inline
    def visit(mut self, node: Ref) raises CheckFail -> Bool:
        var u = UInt32(node)
        var cls = self.v[].head_class(self.v[].node_head(u))
        var arity = self.v[].node_arity(u)
        var units = UInt64(1) if cls == K_TVAR else UInt64(1 + Int(arity))
        try:
            self.budget[].charge(units)
        except e:
            self.budget_err = e^
            return False
        if cls == K_TVAR:
            if arity > 0:
                self.found[].append(dep_item(DEP_TVAR, u))
            return False
        return True


struct _Logged[K: KeyElement & Copyable & Deinitable, V: Copyable & Deinitable, Failure: ConstructionFailure = _ErasedConstructionError](Movable):
    # A name cache whose writes can be undone back to a mark (`Constructor.mark`), once `on`.
    var d: Dict[Self.K, Self.V]
    var log: List[Tuple[Self.K, Optional[Self.V]]]
    var on: Bool

    def __init__(out self):
        self.d = Dict[Self.K, Self.V]()
        self.log = List[Tuple[Self.K, Optional[Self.V]]]()
        self.on = False

    def __contains__(self, k: Self.K) -> Bool:
        return k in self.d

    def get(self, k: Self.K) -> Optional[Self.V]:
        return self.d.get(k)

    def __getitem__(self, k: Self.K) raises Self.Failure -> Self.V:
        try:
            return self.d[k].copy()
        except error:
            raise Self.Failure.from_kind(ErrorKind.INTERNAL, String(error))

    def __setitem__(mut self, var k: Self.K, var v: Self.V):
        if self.on:
            self.log.append((k.copy(), self.d.get(k)))
        self.d[k^] = v^

    def undo(mut self, to: Int) raises Self.Failure:
        while len(self.log) > to:
            var e = self.log.pop()
            if e[1]:
                self.d[e[0].copy()] = e[1].value().copy()
            else:
                try:
                    _ = self.d.pop(e[0])
                except error:
                    raise Self.Failure.from_kind(ErrorKind.INTERNAL, String(error))


@fieldwise_init
struct _ProviderEntry(Copyable):
    # Rule L1 transport data, independent of decimal text and cache lookup order.
    var positions: List[Int]
    var type_variables: List[UInt32]


struct ClosureLocalOrder(Copyable, Movable):
    """How a `Proven` is instantiated from its proof's sequent: `K(s) = cl_{π*,σ*}(N(θ* s))` (Theorem Q-3b).

    Forall-elimination at binder `i` of `K(s)` takes the term for `locals[i]`, and the `i`-th antecedent is
    `hyps[i]` with its locals abstracted and its type variables renamed by `θ*`, which sends
    `type_variables[i]` to `?i` (for more than `PERMUTED` of them: the colour order, then first occurrence).
    """

    var key: UInt32
    """`K(s)`, interned: the `Proven`'s statement."""
    var locals: List[UInt32]
    """π*: the sequent's locals, in the order of `K(s)`'s binders, outermost first."""
    var hyps: List[UInt32]
    """σ*: the sequent's hypotheses, in the order of `K(s)`'s antecedents, outermost first."""
    var type_variables: List[UInt32]
    """θ*'s order: the sequent's type variables, the `i`-th renamed to `?i` in `K(s)` (Definition Q-3d(8))."""

    def __init__(out self, key: UInt32, var locals: List[UInt32], var hyps: List[UInt32], var type_variables: List[UInt32]):
        """Fill the fields.

        Args:
            key: `K(s)`.
            locals: π*.
            hyps: σ*.
            type_variables: θ*'s order.
        """
        self.key = key
        self.locals = locals^
        self.hyps = hyps^
        self.type_variables = type_variables^


struct _Canonical(Copyable, Movable):
    # K(q) interned, π* as locals, θ*'s order as type-variable nodes.
    var key: UInt32
    var pi: List[UInt32]
    var order: List[UInt32]

    def __init__(out self, key: UInt32, var pi: List[UInt32], var order: List[UInt32]):
        self.key = key
        self.pi = pi^
        self.order = order^


@fieldwise_init
struct ConstructorMark(Copyable):
    """The engine state `Constructor.truncate` returns to: its scalars and its name caches' log lengths."""

    var logs: List[Int]
    """The name caches' log lengths, in `Constructor.mark`'s order."""
    var base: List[UInt32]
    """`Constructor.base`."""
    var segment: UInt32
    """`Constructor.segment`."""
    var count: UInt32
    """`Constructor.count`."""
    var theory: UInt32
    """`Constructor.theory`."""
    var top: UInt32
    """`Constructor.top`."""
    var anchor: UInt32
    """`Constructor.anchor`."""
    var names: Int
    """`Constructor.names`."""
    var exists_head: UInt32
    """`Constructor.exists_head`."""
    var unguarded_predicate: UInt32
    """`Constructor.unguarded_predicate`."""
    var sig: UInt32
    """`Constructor.sig`."""
    var sigs: PendingSignatures
    """A copy of `Constructor.sigs`."""


@fieldwise_init
struct ConclusionWork(Movable, ThreadTransferable):
    """An owned inference computation with private scratch and a read-only DAG view.

    The originating constructor must remain idle while `compute` runs on a
    worker. No writer is transferred. Integrate on that constructor after
    joining, in source order; the result still requires ordinary kernel checking.
    """
    var view: DagCheckView
    """Committed premise rows and immutable signature answers."""
    var scratch: Scratch
    """The task's exclusively owned computation and result storage."""
    var rule: UInt8
    """Inference kind."""
    var frame: UInt32
    """Construction frame captured when the operands were prepared."""
    var signature: UInt32
    """Canonical signature for this step."""

    def take_scratch(deinit self) -> Scratch:
        """Return private working storage after integration or a discarded computation.

        Returns:
            Reusable scratch, tied to the originating constructor's DAG.
        """
        return self.scratch^

    @no_inline
    def compute(mut self) raises CheckFail:
        """Compute the rule's conclusion without interning or writing any DAG row.

        Raises:
            CheckFail: The rule's refusal or scratch/work exhaustion.
        """
        produce_proof_row(self.view, self.scratch, self.rule, self.frame, self.signature)



struct ConstructorWithError[Failure: ConstructionFailure = _ErasedConstructionError](Movable):
    """The construction engine over a bank's writer, for one producer on one thread.

    Parameters:
        Failure: The error boundary. KernelError retains typed causes; the default
            preserves diagnostic-only behavior for clients with mixed error handlers.
    """

    var w: WriterSource
    """The writer: a bank's, shared with the producer's sink and nothing else, or a workspace's (`WriterSource`)."""
    var s: Scratch
    """The scratch, reset for every operation."""
    var view: DagCheckView
    """A producer's view of every row committed so far; refreshed by publishing."""
    var core: CoreIds
    """The core prefix's ids."""
    var plain: UInt32
    """The root theory: the signature theory of every theory the engine has no canonical declaration for."""
    var sig: UInt32
    """The current theory's signature theory: the root's, or the theory just after the engine's last canonical
    declaration (`_enter_signature`)."""
    var sigs: ArcPointer[PendingSignatures]
    """The engine's own signature answers, read through its producing view: complete for each signature theory
    it entered, and the signature of each theory it declared in after one."""
    var base: List[UInt32]
    """The root theory's version vector, as (segment, count) pairs."""
    var segment: UInt32
    """The article's segment over the root theory, or `NONE` before its first declaration."""
    var count: UInt32
    """Declarations in the article's segment."""
    var theory: UInt32
    """The current theory: the root theory, or AFTER of the last declaration."""
    var top: UInt32
    """The top of the producer's chain of frames: every row's β."""
    var anchor: UInt32
    """The last frame with an entry on the chain, or the empty frame: a rebase's parent."""
    var no_sorts: UInt32
    """The empty sort set."""
    var open_name: UInt32
    """The name of the binders a Rule L1 index step opens in scratch, interned when the engine is made."""
    var types: _Logged[Int, Int, Self.Failure]
    """Type operators by name: their heads."""
    var constants: _Logged[Int, Int, Self.Failure]
    """Constants by name: their heads."""
    var locals: _Logged[Tuple[UInt64, UInt64], Int, Self.Failure]
    """Locals by (name, type)."""
    var sequents: _Logged[Int, _Sequent, Self.Failure]
    """Declarations' sequents, for their rows."""
    var axioms: _Logged[Int, Int, Self.Failure]
    """Axioms by statement."""
    var ids: List[NodeId]
    """Child buffer for node interning."""
    var hyp_ids: List[NodeId]
    """A produced row's hypotheses, interned."""
    var names: Int
    """Synthetic names made."""
    var sub_locals: List[UInt32]
    """`subst_operands`' reused buffer: the premise's locals."""
    var sub_images: List[UInt32]
    """`subst_operands`' reused buffer: the locals' type images under θ."""
    var sub_out: List[UInt64]
    """`subst_operands`' reused buffer: the row's operands."""
    var sub_pairs: List[UInt64]
    """`subst_operands`' reused buffer: μ's pairs."""
    var _sub_index: MemoTable
    var app_fun: _Logged[Int, Int, Self.Failure]
    """Applications of a λ the engine built, by result: the function, or -1 when two different ones reach it."""
    var app_arg: _Logged[Int, Int, Self.Failure]
    """The same applications' arguments."""
    var exists_head: UInt32
    """The head of `core.exists`."""
    var unguarded_predicate: UInt32
    """The last `define_type_operator`'s predicate before its erased-parameter guard, when it guarded one; else `NONE`."""
    var providers: _Logged[Int, Int, Self.Failure]
    """The providers in declaration order (Rule L1): `rule << 48 | part << 32 | declaration` at 0, 1, …; their
    count at -1."""
    var provider_statements: _Logged[Int, Int, Self.Failure]
    """The same providers' statements, by position."""
    var l1_index: _Logged[Tuple[UInt64, Int, Int], List[Int], Self.Failure]
    """The Rule L1 index: `(h, k, n)`, for `h` the structural hash of `K(o_{k,n}(t))`, to the positions of the providers
    with that hash, in declaration order (Rule L1, Q-3f). A lookup recomputes each one's `K(o)` to resolve collisions."""
    var l1_entries: _Logged[Tuple[Int, Int, Int], _ProviderEntry, Self.Failure]
    """Each provider's entry at a shape, `(i, k, n)`: λ_o's binder positions, then θ_o's type variables."""
    var l1_shapes: _Logged[Tuple[Int, Int], Int, Self.Failure]
    """Each shape `(k, n)` computed: how many providers it indexes."""
    var narrow: List[UInt32]
    """`nd_row`'s reused buffer: the operands at row width."""
    var term_params: List[UInt32]
    """`constant_term`'s reused buffer: the declared type's variables."""
    var match_values: List[UInt32]
    """`_match_term_params`' reused buffer: the variables' values."""
    var match_work: List[Tuple[Ref, Ref]]
    """`_match_term_params`' reused work stack."""
    var match_seen: Dict[Tuple[Ref, Ref], Bool]
    """`_match_term_params`' reused pair memo (prevents exponential DAG retraversal)."""
    var sorts_scratch: GraphScratch[UInt8]
    """`_entry_sorts`' reused generation-stamped visited workspace."""
    var sorts_found: List[UInt64]
    """`_entry_sorts`' reused buffer: the entry's sorted type variables, then the frame's."""

    def __init__(out self, w: ArcPointer[DagWriter], limits: ScratchLimits, mut budget: Budget) raises Self.Failure:
        """Start over a bank whose core prefix is committed and recorded.

        Args:
            w: The writer.
            limits: The scratch's limits.
            budget: Charged for interning the empty sort set.

        Raises:
            Self.Failure: When the core is not recorded, or the writer refuses.
        """
        self = Self(WriterSource(w), limits, budget)

    def __init__(out self, var w: WriterSource, limits: ScratchLimits, mut budget: Budget) raises Self.Failure:
        """Start over a bank or a workspace whose core prefix is committed and recorded.

        Args:
            w: The writer.
            limits: The scratch's limits.
            budget: Charged for interning the empty sort set.

        Raises:
            Self.Failure: When the core is not recorded, or the writer refuses.
        """
        self.w = w^
        var view = self.w[].view()
        self.core = view.core()
        if self.core.root == NONE:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "the core prefix is not recorded")
        self.plain = self.core.root
        self.sig = self.core.root
        self.sigs = ArcPointer(PendingSignatures())
        self.no_sorts = self.w[].intern_dset(Span(List[UInt64]()), budget).index
        self.open_name = self.w[].intern_bytes("·open".as_bytes(), budget).index
        var first_view = DagCheckView.producing(self.w[].view(), self.plain)
        first_view.pending = self.sigs
        self.view = first_view^
        self.s = Scratch(limits)
        self.base = List[UInt32]()
        var n = Int(self.view.theory_count(self.core.root))
        for i in range(n):
            var e = self.view.theory_entry(self.core.root, UInt32(i))
            self.base.append(UInt32(e >> 32))
            self.base.append(UInt32(e & 0xFFFF_FFFF))
        self.segment = NONE
        self.count = 0
        self.theory = self.core.root
        self.top = 0
        self.anchor = 0
        self.types = _Logged[Int, Int, Self.Failure]()
        self.constants = _Logged[Int, Int, Self.Failure]()
        self.locals = _Logged[Tuple[UInt64, UInt64], Int, Self.Failure]()
        self.sequents = _Logged[Int, _Sequent, Self.Failure]()
        self.axioms = _Logged[Int, Int, Self.Failure]()
        self.ids = List[NodeId]()
        self.hyp_ids = List[NodeId]()
        self.names = 0
        self.sub_locals = List[UInt32]()
        self.sub_images = List[UInt32]()
        self.sub_out = List[UInt64]()
        self.sub_pairs = List[UInt64]()
        self._sub_index = MemoTable(128)
        self.app_fun = _Logged[Int, Int, Self.Failure]()
        self.app_arg = _Logged[Int, Int, Self.Failure]()
        self.exists_head = NONE
        self.unguarded_predicate = NONE
        self.narrow = List[UInt32]()
        self.term_params = List[UInt32]()
        self.match_values = List[UInt32]()
        self.match_work = List[Tuple[Ref, Ref]]()
        self.match_seen = Dict[Tuple[Ref, Ref], Bool]()
        self.sorts_scratch = GraphScratch[UInt8]()
        self.sorts_found = List[UInt64]()
        self.providers = _Logged[Int, Int, Self.Failure]()
        self.provider_statements = _Logged[Int, Int, Self.Failure]()
        self.l1_index = _Logged[Tuple[UInt64, Int, Int], List[Int], Self.Failure]()
        self.l1_entries = _Logged[Tuple[Int, Int, Int], _ProviderEntry, Self.Failure]()
        self.l1_shapes = _Logged[Tuple[Int, Int], Int, Self.Failure]()
        # The core's names.
        self.types[self._name("bool", budget)] = Int(self.view.node_head(self.core.prop))
        self.types[self._name("->", budget)] = Int(self.core.arrow)
        self.constants[self._name("=", budget)] = Int(self.core.eq)
        # OpenTheory's standard Boolean constants are the logic core's, unless an article defines one itself.
        self._map("Data.Bool.!", "core.forall", budget)
        self._map("Data.Bool.==>", "core.imp", budget)
        self._map("Data.Bool./\\", "core.and", budget)
        self._map("Data.Bool.\\/", "core.or", budget)
        self._map("Data.Bool.T", "core.True", budget)
        self._map("Data.Bool.F", "core.False", budget)
        self._map("Data.Bool.~", "core.not", budget)
        self._map("Data.Bool.?", "core.exists", budget)
        # The class machinery's `itself` and `TYPE[α]` (Definition Y-7), under their core names.
        self._map("core.TYPE", "core.TYPE", budget)
        self._map("core.itself", "core.itself", budget, type=True)
        self._core_names()
        self.exists_head = UInt32(self.constants[self._name("Data.Bool.?", budget)])
        self._index_core(budget)

    def _index_core(mut self, mut budget: Budget) raises Self.Failure:
        # The core's providers (Rule L1): its axioms, cited by axiom rows, and its definitions' equations, by their
        # defineConst rows, so that an article restating a core statement declares nothing.
        var e = self.view.theory_entry(self.core.root, 0)
        var seg = SegId(UInt32(e >> 32))
        for pos in range(1, Int(e & 0xFFFF_FFFF) + 1):
            var found = self.w[].view().decl_at(seg, UInt32(pos))
            if not found:
                continue
            var d = found.value().index
            var kind = self.view.decl_kind(d)
            if kind == DECL_AXIOM:
                var statement = self.view.decl_operand(d, 1)
                self.sequents[Int(d)] = _Sequent(statement, List[UInt32](), List[UInt64]())
                self._provide(statement, 0x10, d, 0, budget)
            elif kind == DECL_DEFINITION and self.view.decl_head(d) != NONE:
                self._definition_sequent(d, budget)

    def _core_names(mut self) raises Self.Failure:
        # Every core type constructor and constant under its own name (`core.Prop`, `core.eq`, `core.imp`, ...); a
        # name already mapped keeps its head.
        var e = self.view.theory_entry(self.core.root, 0)
        var seg = SegId(UInt32(e >> 32))
        for pos in range(1, Int(e & 0xFFFF_FFFF) + 1):
            var found = self.w[].view().decl_at(seg, UInt32(pos))
            if not found:
                continue
            var d = found.value()
            var h = self.w[].view().head_of(d)
            if not h:
                continue
            var name = Int(self.w[].view().decl(d).name.index)
            var kind = self.view.decl_kind(d.index)
            if kind == DECL_TYPE_CONSTRUCTOR:
                if name not in self.types:
                    self.types[name] = Int(h.value().index)
            elif kind == DECL_CONSTANT or kind == DECL_DEFINITION:
                if name not in self.constants:
                    self.constants[name] = Int(h.value().index)

    def _map(mut self, article: StaticString, core_name: StaticString, mut budget: Budget, type: Bool = False) raises Self.Failure:
        # An article name for a core constant (or, with `type`, a type operator): its head, found by its declaration's
        # name in the core's segment.
        var e = self.view.theory_entry(self.core.root, 0)
        var name = self.w[].intern_bytes(core_name.as_bytes(), budget)
        var found = self.w[].view().lookup_decl(SegId(UInt32(e >> 32)), name, UInt32(e & 0xFFFF_FFFF))
        if not found:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, String("the core declares no ", core_name))
        var h = self.w[].view().head_of(found.value())
        if not h:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, String("the core's ", core_name, " has no head"))
        if type:
            self.types[self._name(article, budget)] = Int(h.value().index)
        else:
            self.constants[self._name(article, budget)] = Int(h.value().index)

    # ------------------------------------------------------------------ plumbing

    def _name(mut self, text: StaticString, mut budget: Budget) raises Self.Failure -> Int:
        return Int(self.w[].intern_bytes(text.as_bytes(), budget).index)

    def _begin(mut self, mut budget: Budget) raises Self.Failure:
        # Publish and read back, then start a step charged against the budget. The facts derived so far stay, a
        # session cache: the last step's join the chunk memo, as a chunk's rows do (KC1.4), so each (node, signature)
        # is derived once; the step-local areas go. Past `FACT_CACHE` facts the scratch starts afresh. Facts hold
        # only rows of the bank, which only grows, and a fact is a function of its node and signature, so the cache
        # changes no output, only the work.
        self.view = self._producing(self.w[].view())
        if len(self.s.facts) > FACT_CACHE:
            self.s.reset()
        else:
            for i in range(self.s.indexed_facts, len(self.s.facts)):
                var f = self.s.facts[i]
                if self.s.chunk.get(UInt64(f.key.node), UInt64(f.key.signature)) == UInt64.MAX:
                    self.s.chunk.put(UInt64(f.key.node), UInt64(f.key.signature), UInt64(i))
            self.s.indexed_facts = len(self.s.facts)
            self.s.truncate(ScratchMark(0, 0, 0, 0, 0, 0, len(self.s.facts), 0, 0))
            self.s.refusals.clear()
            self.s.comp = 0
            self.s.charged = 0
            self.s.produce = False
            self.s.out_ops.clear()
            self.s.out_hyps.clear()
            self.s.out_locals.clear()
            self.s.out_deps.clear()
        self.s.steps = budget.remaining
        # The counts below the view's top are the view's own (no scan).
        ref dv = self.view.view
        self.s.row = dv.top()
        self.s.below_node = dv.count[T_NODE]()
        self.s.below_pool = dv.count[T_POOL]()
        self.s.below_hset = dv.count[T_HSET]()
        self.s.below_dset = dv.count[T_DSET]()
        self.s.below_theory = dv.count[T_THEORY]()
        self.s.below_local = dv.count[T_LOCAL]()

    def _end(mut self, mut budget: Budget) raises Self.Failure:
        budget.charge(self.s.charged)
        self.s.charged = 0
        # Binders opened in the scratch end with the step: a local written later may take one of their ids.
        self.view.opened.clear()
        self.view.opened_depth.clear()

    def _intern(mut self, r: Ref, mut budget: Budget) raises Self.Failure -> NodeId:
        # A scratch node and everything below it, children first.
        if not is_scratch(r):
            return NodeId(UInt32(r))
        var done = self.s.memo.get(TAG_INTERNED, r)
        if done != UInt64.MAX:
            return NodeId(UInt32(done))
        var graph = _ScratchRefGraphView[reverse=True](self.s.nodes, self.s.ops)
        var handler = _InternFold(
            self.s.nodes,
            self.s.spans,
            self.s.bytes,
            self.s.infos,
            self.s.memo,
            self.s.facts,
            self.ids,
            self.w,
            budget,
            self.sig,
            self.s.row,
        )
        return dag_fold(graph, r, handler)

    def _intern_theory(mut self, t: UInt64, mut budget: Budget) raises Self.Failure -> UInt32:
        # A theory reference, a scratch join included, as a THEORY row.
        if not is_scratch(t):
            return UInt32(t)
        var entries = List[UInt32]()
        for i in range(th_count(self.view, self.s, t)):
            var e = th_entry(self.view, self.s, t, i)
            entries.append(UInt32(e >> 32))
            entries.append(UInt32(e & 0xFFFF_FFFF))
        return self.w[].intern_theory(Span(entries), 0, TheoryId.none(), budget).index

    def _pool_text(mut self, p: UInt64) raises Self.Failure -> List[UInt8]:
        # A name's bytes, read from the engine's last view when it has the row: `DagWriter.view` publishes, and between
        # `_declare` and the heads its caller registers nothing may publish (see `_declare`). Every name an operation
        # is given was interned before it, so `_declare`'s own publication covers it.
        var out = List[UInt8]()
        if UInt32(p) >= self.view.view.count[T_POOL]():
            self.view = self._producing(self.w[].view())
        ref view = self.view.view
        var n = view.pool_length(PoolId(UInt32(p)))
        for i in range(n):
            out.append(view.pool_byte(PoolId(UInt32(p)), i))
        return out^

    def _head_name(mut self, prefix: StaticString, name: UInt64) raises Self.Failure -> List[UInt8]:
        var out = List[UInt8]()
        for b in prefix.as_bytes():
            out.append(b)
        for b in self._pool_text(name):
            out.append(b)
        return out^

    def _note_theory(mut self, theory: UInt32):
        # The signature of a theory the engine now declares in: the current one, recorded when it is not the root's
        # (the producing view reads the root's for a theory it has no answer for). Declaring, adopting and resuming
        # all record it, so the view answers alike whatever the history.
        if self.sig != self.plain:
            self.sigs[].signature[Int(theory)] = self.sig

    def producing_view(self) -> DagCheckView:
        """The engine's producing view of its writer's current rows, with its own signature answers: the view its
        operations read, for a client's read-only structural queries (`compare_refs`).

        Returns:
            The view.
        """
        return self._producing(self.w[].view())

    def _producing(self, view: DagView) -> DagCheckView:
        # The producing view (the root's signature for any theory it has no answer for) with the engine's own
        # signature answers.
        var v = DagCheckView.producing(view, self.plain)
        v.pending = self.sigs
        return v^

    def _enter_signature(mut self, d: UInt32, theory: UInt32, mut budget: Budget) raises Self.Failure:
        # After a canonical declaration d (an ACU operator or a literal kind), `theory` = AFTER(d) is its own signature
        # theory (TD1.6): its complete answers are the current signature's with d's added, as the theory pass computes
        # them, and it becomes the current signature.
        # The engine is at the signature just before d: that of the theory d was declared in; adopting
        # out of order, or another base's declaration, would derive answers the theory pass does not.
        # Computed as the theory pass computes it, from the parent's own declarations, not from this engine's records.
        var parent = self.w[].view().decl(DeclId(d)).parent.index
        self._begin(budget)
        var before = signature_theory_of(self.view, self.s, parent)
        self._end(budget)
        if before != self.sig:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a canonical declaration entered from another signature than the one it was declared in")
        ref p = self.sigs[]
        var old = UInt64(self.sig)
        var new = UInt64(theory)
        var acu = List[Tuple[Int, UInt32]]()
        for item in p.acu.items():
            if UInt64(item.key) >> 32 == old:
                acu.append((Int(UInt64(item.key) & 0xFFFF_FFFF), item.value))
        var binding = List[Tuple[Int, UInt32]]()
        for item in p.binding.items():
            if UInt64(item.key) >> 32 == old:
                binding.append((Int(UInt64(item.key) & 0xFFFF_FFFF), item.value))
        var carrier = List[Tuple[Int, UInt32]]()
        for item in p.carrier.items():
            if UInt64(item.key) >> 32 == old:
                carrier.append((Int(UInt64(item.key) & 0xFFFF_FFFF), item.value))
        for e in acu:
            p.acu[Int((new << 32) | UInt64(e[0]))] = e[1]
        for e in binding:
            p.binding[Int((new << 32) | UInt64(e[0]))] = e[1]
        for e in carrier:
            p.carrier[Int((new << 32) | UInt64(e[0]))] = e[1]
        var view = self.w[].view()
        var kind = view.decl_kind(DeclId(d))
        if kind == DECL_ACU_OPERATOR:
            var c = view.decl_operand(DeclId(d), 0)
            var items = List[UInt64]()
            var prior = p.acu.get(Int((new << 32) | UInt64(c)))
            if prior:
                var set = DSetId(prior.value())
                for i in range(Int(view.dset_count(set))):
                    items.append(view.dset_item(set, i))
            items.append((UInt64(1) << 32) | UInt64(d))
            sort(items)
            var found = view.lookup_dset(Span(items), budget)
            if not found:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "an ACU declaration's answer set is not interned")
            p.acu[Int((new << 32) | UInt64(c))] = found.value().index
        elif kind == DECL_LITERAL_KIND:
            var carrier_t = view.decl_operand(DeclId(d), 2)
            p.carrier[Int((new << 32) | UInt64(carrier_t))] = d
            for op in range(OP_COUNT):
                var x = view.literal_binding(DeclId(d), op)
                if x != NONE:
                    p.binding[Int((new << 32) | UInt64(x))] = (d << 4) | UInt32(op)
        p.decided[Int(new)] = True
        p.signature[Int(new)] = UInt32(new)
        self.sig = UInt32(new)
        self.view = self._producing(self.w[].view())

    def declare_acu_operator(mut self, instance: UInt64, unit: UInt64, associativity: UInt32, commutativity: UInt32,
                             unit_law: UInt32, mut budget: Budget) raises Self.Failure -> DeclId:
        """Declare an ACU operator (K1.3, Definition T-6), layout `D*T;?R;DD?D;`; its theory becomes the current
        signature theory, so the engine builds what follows canonically for it.

        The `ACU_OPERATORS` set for the constant in the new signature is
        interned between the declaration and its theory row, where the theory
        pass reads it (TD1.6, "Signature answers"). The laws must be stated
        canonically for the current signature, before this declaration.

        Args:
            instance: The operator `c[ρ̄]`: a constant's instance at its type arguments, with no term argument.
            unit: The unit's node, or `UInt64.MAX` for none.
            associativity: The associativity law's declaration.
            commutativity: The commutativity law's declaration.
            unit_law: The unit law's declaration, or `NONE` (with no unit).
            budget: Charged.

        Returns:
            The declaration.

        Raises:
            Self.Failure: For an instance whose head has no declaration; what the writer raises. The theory pass decides the
                declaration.
        """
        self.view = self._producing(self.w[].view())
        var c = self.view.head_decl(self.view.node_head(UInt32(instance)))
        if c == NONE:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "an ACU operator of a head without a declaration")
        var n = Int(self.view.node_arity(UInt32(instance)))
        var ops: List[UInt32] = [c, UInt32(n)]
        for i in range(n):
            ops.append(self.view.node_child(UInt32(instance), UInt32(i)))
        if unit != UInt64.MAX:
            ops.append(1)
            ops.append(UInt32(unit))
        else:
            ops.append(0)
        ops.append(associativity)
        ops.append(commutativity)
        if unit_law != NONE:
            ops.append(1)
            ops.append(unit_law)
        else:
            ops.append(0)
        # The constant's ACU declarations in the current signature; with this one they must be exactly the set the
        # theory pass derives for the declaration's own theory (TD1.6), which `_enter_signature` then reads back.
        var others = List[UInt32]()
        var prior = self.sigs[].acu.get(Int((UInt64(self.sig) << 32) | UInt64(c)))
        if prior:
            var view = self.w[].view()
            var set = DSetId(prior.value())
            for i in range(Int(view.dset_count(set))):
                others.append(UInt32(view.dset_item(set, i) & 0xFFFF_FFFF))
        var d = self._declare(DECL_ACU_OPERATOR, ops, budget, acu_set=others^)
        self._enter_signature(d.index, self.theory, budget)
        return d

    def declare_literal_kind(mut self, name: UInt64, implementation: UInt32, carrier: UInt64, domain: UInt64,
                             bindings: List[Tuple[Int, UInt64]], laws: List[Tuple[Int, UInt32]], base: UInt32,
                             mut budget: Budget) raises Self.Failure -> DeclId:
        """Declare a literal kind (K1.3, Definition T-7; C1.4; K2.2), layout `SNT?T;*NR;*ND;?D;`, with its head
        `lit:<name>`; its theory becomes the current signature theory.

        Args:
            name: The name, a `POOL` row.
            implementation: `EXACT_INTEGER` 1, `EXACT_RATIONAL` 2 or `FORMAL_POLYNOMIAL` 3.
            carrier: The carrier type.
            domain: The domain predicate, or `UInt64.MAX` for none.
            bindings: `(LiteralOp code, instance)` pairs.
            laws: `(LiteralLaw code, declaration)` pairs.
            base: A polynomial kind's base kind, or `NONE`.
            budget: Charged.

        Returns:
            The declaration.

        Raises:
            Self.Failure: What the writer raises. The theory pass decides the declaration.
        """
        var ops: List[UInt32] = [UInt32(name), implementation, UInt32(carrier)]
        if domain != UInt64.MAX:
            ops.append(1)
            ops.append(UInt32(domain))
        else:
            ops.append(0)
        ops.append(UInt32(len(bindings)))
        for p in bindings:
            ops.append(UInt32(p[0]))
            ops.append(UInt32(p[1]))
        ops.append(UInt32(len(laws)))
        for l in laws:
            ops.append(UInt32(l[0]))
            ops.append(l[1])
        if base != NONE:
            ops.append(1)
            ops.append(base)
        else:
            ops.append(0)
        var d = self._declare(DECL_LITERAL_KIND, ops, budget)
        _ = self.w[].register_head(Span(self._head_name("lit:", name)), 0, False, PAYLOAD_POOLED, 0, False, 0, d,
                                   budget, kind=K_LITERAL)
        self._enter_signature(d.index, self.theory, budget)
        return d

    def literal(mut self, kind: UInt32, encoding: List[UInt8], mut budget: Budget) raises Self.Failure -> UInt64:
        """A literal atom of a kind: its head over the pooled canonical encoding.

        The encoding is not validated here: the checker refuses a
        non-canonical one, or one of the values 0 and 1, which are the kind's
        `ZERO` and `ONE` instances.

        Args:
            kind: The literal kind's declaration.
            encoding: The canonical encoding.
            budget: Charged.

        Returns:
            The atom's node.

        Raises:
            Self.Failure: For a kind without its head; what the writer raises.
        """
        self.view = self._producing(self.w[].view())
        if self.view.decl_kind(kind) != DECL_LITERAL_KIND:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a literal of a declaration that is not a literal kind")
        var h = self.view.decl_head(kind)
        if h == NONE:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a literal of a kind without its head")
        var pool = self.w[].intern_bytes(Span(encoding), budget)
        return UInt64(self.w[].intern_node(HeadId(h), UInt64(pool.index), Span(List[NodeId]()), budget).index)

    def _declare(mut self, kind: UInt8, ops: List[UInt32], mut budget: Budget,
                 acu_set: Optional[List[UInt32]] = None) raises Self.Failure -> DeclId:
        # A declaration in the article's segment at the current theory; the current theory becomes AFTER(d), and a
        # rebase frame at it goes on top of the chain. `acu_set`, for an ACU declaration: the other ACU declarations
        # of its constant in the new signature, whose set with this one is interned before the theory row, as the
        # theory pass's ACU_OPERATORS answer reads it (TD1.6, "Signature answers").
        if self.segment == NONE:
            # A segment over the current theory: the root, or what closed segments declared (close_segment).
            self.segment = self.w[].new_segment(TheoryId(self.theory)).index
        # Everything this declaration and its caller's heads read is published, and read, before the declaration is
        # written: `DagWriter.view` publishes, and a declaration must not be published before the heads its caller
        # registers next (a checker thread would see it without them). The frames' sorts and the heads' names
        # (`_pool_text`) come from this view. An assume frame of `True` adds no sorted type variable.
        self.view = self._producing(self.w[].view())
        var sorts = self.view.view.context(CtxId(self.top)).sorts.index
        var d = self.w[].declare(kind, SegId(self.segment), TheoryId(self.theory), Span(ops))
        if acu_set:
            var items = List[UInt64]()
            for o in acu_set.value():
                items.append((UInt64(1) << 32) | UInt64(o))
            items.append((UInt64(1) << 32) | UInt64(d.index))
            sort(items)
            _ = self.w[].intern_dset(Span(items), budget)
        self.count += 1
        var vec = self.base.copy()
        vec.append(self.segment)
        vec.append(self.count)
        self.theory = self.w[].intern_theory(Span(vec), 0, TheoryId.none(), budget).index
        self._note_theory(self.theory)
        if self.top != self.anchor:
            # The top is a rebase, and a rebase never has another as its parent (TD1.7): an assume frame of `True`
            # goes between them, so the chain stays one line. Sequent rows never read context hypotheses.
            self.anchor = self.w[].assume(CtxId(self.top), NodeId(self.core.true_), DSetId(sorts)).index
        self.top = self.w[].intern_context(CtxId(self.anchor), TheoryId(self.theory), DSetId(sorts)).index
        return d

    def _ctx_sorts(mut self, c: UInt32) raises Self.Failure -> UInt32:
        # A frame's stored sorted type variables.
        return self.w[].view().context(CtxId(c)).sorts.index

    def _entry_sorts(mut self, parent: UInt32, entry: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        # Definition LC-7(5): the parent's sorted type variables with those of the entry node (a fix's type or an
        # assume's proposition), as tag-6 items; the parent's set when the entry adds none. A local's type adds nothing
        # more: its fix frame is on the parent's chain, so its sorted type variables are already the parent's.
        # Over reused buffers: no allocation in the steady state.
        var view = self._producing(self.w[].view())
        self.sorts_found.clear()
        var graph = _BankRefGraphView(view)
        var visitor = _EntrySortsVisitor(view, self.sorts_found, budget)
        dag_visit_memoized(graph, Ref(entry), visitor, self.sorts_scratch)
        if visitor.budget_err:
            raise visitor.budget_err.take()
        var ps = self._ctx_sorts(parent)
        if len(self.sorts_found) == 0:
            return ps
        var pv = self.w[].view()
        for i in range(pv.dset_count(DSetId(ps))):
            self.sorts_found.append(pv.dset_item(DSetId(ps), i))
        sort(self.sorts_found)
        # Duplicates out, in place.
        var kept = 0
        for i in range(len(self.sorts_found)):
            var x = self.sorts_found[i]
            if kept == 0 or self.sorts_found[kept - 1] != x:
                self.sorts_found[kept] = x
                kept += 1
        self.sorts_found.shrink(kept)
        return self.w[].intern_dset(Span(self.sorts_found), budget).index

    def log_caches(mut self):
        """Make the name caches' writes undoable, for an engine over a workspace (`mark`, `truncate`; G9)."""
        self.types.on = True
        self.constants.on = True
        self.locals.on = True
        self.sequents.on = True
        self.axioms.on = True
        self.app_fun.on = True
        self.app_arg.on = True
        self.providers.on = True
        self.provider_statements.on = True
        self.l1_index.on = True
        self.l1_entries.on = True
        self.l1_shapes.on = True

    def mark(self) -> ConstructorMark:
        """The state `truncate` returns to; take it with the workspace's mark.

        Returns:
            The mark.
        """
        var logs: List[Int] = [
            len(self.types.log), len(self.constants.log), len(self.locals.log), len(self.sequents.log),
            len(self.axioms.log), len(self.app_fun.log), len(self.app_arg.log), len(self.providers.log),
            len(self.provider_statements.log), len(self.l1_index.log), len(self.l1_entries.log), len(self.l1_shapes.log),
        ]
        return ConstructorMark(logs^, self.base.copy(), self.segment, self.count, self.theory, self.top, self.anchor,
                               self.names, self.exists_head, self.unguarded_predicate, self.sig, self.sigs[].snapshot())

    def truncate(mut self, m: ConstructorMark) raises Self.Failure:
        """Return to a mark after the workspace was truncated to its own: the caches forget what came after it.

        The fact cache starts afresh: its facts may name dropped rows. That
        changes the work, never an output.

        Args:
            m: A mark of this engine, taken while `log_caches` was on.

        Raises:
            Self.Failure: For a mark the logs have passed below.
        """
        if not self.types.on:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "truncating an engine whose caches are not logged")
        # The engine's own rows (the empty sort set, the core's names) precede every mark of its workspace; a
        # truncation below the engine's creation would leave them dangling.
        var view = self.w[].view()
        if UInt64(self.no_sorts) >= UInt64(view.counts_at(view.top())[T_DSET]):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "the workspace was truncated below the engine's creation")
        self.types.undo(m.logs[0])
        self.constants.undo(m.logs[1])
        self.locals.undo(m.logs[2])
        self.sequents.undo(m.logs[3])
        self.axioms.undo(m.logs[4])
        self.app_fun.undo(m.logs[5])
        self.app_arg.undo(m.logs[6])
        self.providers.undo(m.logs[7])
        self.provider_statements.undo(m.logs[8])
        self.l1_index.undo(m.logs[9])
        self.l1_entries.undo(m.logs[10])
        self.l1_shapes.undo(m.logs[11])
        self.base = m.base.copy()
        self.segment = m.segment
        self.count = m.count
        self.theory = m.theory
        self.top = m.top
        self.anchor = m.anchor
        self.names = m.names
        self.exists_head = m.exists_head
        self.unguarded_predicate = m.unguarded_predicate
        self.sig = m.sig
        self.sigs[] = m.sigs.snapshot()
        self.s.reset()
        self.view = self._producing(self.w[].view())

    def adopt_declaration(mut self, d: UInt32, mut budget: Budget, provider: Bool = True) raises Self.Failure:
        """Adopt a declaration this engine did not make: its names resolve to its heads, it provides what it provides
        when this engine declares it (`adopt_provider`), and a canonical one enters its signature theory.

        Args:
            d: The declaration.
            budget: Charged for interning its names and keying its statements.
            provider: False for a declaration whose statement a later version supersedes (Rule L1, as amended): it
                is named but provides nothing, so the version's own proof of the statement is declared.

        Raises:
            Self.Failure: What the view or the writer raises.
        """
        var view = self.w[].view()
        var row = view.decl(DeclId(d))
        var kind = view.decl_kind(DeclId(d))
        var bytes = List[UInt8]()
        if row.name.index != NONE:
            view.append_bytes(row.name, bytes)
        var names = List[List[UInt8]]()
        names.append(List[UInt8]())
        for c in bytes:
            if c == 0:
                names.append(List[UInt8]())
            else:
                names[len(names) - 1].append(c)
        var parts = List[Tuple[Int, Bool]]()
        if kind == DECL_TYPE_CONSTRUCTOR:
            parts.append((0, True))
        elif kind == DECL_CONSTANT or kind == DECL_OVERLOADED_CONSTANT or kind == DECL_DEFINITION:
            parts.append((0, False))
        elif kind == DECL_TYPE_DEFINITION:
            parts.append((0, True))
            parts.append((1, False))
            parts.append((2, False))
        elif kind == DECL_SPECIFICATION:
            for i in range(len(names)):
                parts.append((i + 1, False))
        for i in range(min(len(parts), len(names))):
            if len(names[i]) == 0:
                continue
            var head = view.head_of(DeclId(d), UInt16(parts[i][0]))
            if not head:
                continue
            var name = UInt64(self.w[].intern_bytes(Span(names[i]), budget).index)
            if parts[i][1]:
                self.adopt_type_operator(name, head.value().index)
            else:
                self.adopt_constant(name, head.value().index)
        if kind == DECL_CLASS:
            # The article name `class.<name>` resolves to the class's predicate (part 1), as `declare_class` maps it.
            var predicate = view.head_of(DeclId(d), UInt16(1))
            if predicate:
                var class_name = PoolId(view.decl_operand(DeclId(d), 0))
                var mapped = List[UInt8]()
                for b in "class.".as_bytes():
                    mapped.append(b)
                for i in range(view.pool_length(class_name)):
                    mapped.append(view.pool_byte(class_name, i))
                var key = UInt64(self.w[].intern_bytes(Span(mapped), budget).index)
                self.adopt_constant(key, predicate.value().index)
        if provider:
            self.adopt_provider(d, budget)
        if kind == DECL_ACU_OPERATOR or kind == DECL_LITERAL_KIND:
            # A canonical declaration: the theory just after it is its own signature theory, entered as declaring it
            # enters it, so the engine builds for it from then on (TD1.6). Adopted in order, each extends the last.
            self._enter_signature(d, self._after_row(d, budget), budget)
        elif self.sig != self.plain:
            # AFTER(d), when it is a row: a library loaded by ST9 need not intern one per declaration, and a theory
            # with no row needs no record.
            self._begin(budget)
            var t = th_after(self.view, self.s, d)
            self._end(budget)
            if not is_scratch(t):
                var after = UInt32(t)
                var canonical = False
                if kind == DECL_INSTANCE or kind == DECL_CLASS_RELATION:
                    # An instance relevant to a class-level ACU declaration of the signature, or a class relation in
                    # such a signature, is canonical (Definition Y-15a).
                    self._begin(budget)
                    canonical = signature_theory_of(self.view, self.s, after) == after
                    self._end(budget)
                if canonical:
                    self._enter_signature(d, after, budget)
                else:
                    self._note_theory(after)

    def _after_row(mut self, d: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        # AFTER(d) as a theory row, which the declaring producer interned.
        self._begin(budget)
        var t = th_after(self.view, self.s, d)
        self._end(budget)
        if is_scratch(t):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "the theory after an adopted canonical declaration is not interned")
        return UInt32(t)

    def after_commit(mut self, var source: WriterSource, m: ConstructorMark, translation: Translation,
                     committed: List[UInt32], allowance: UInt64) raises Self.Failure:
        """Continue in the parent after this engine's workspace was committed into it (TD1.12(6)).

        The engine appended through a child workspace since `m`; the child's
        rows are now the parent's, under `translation`. In one place: the
        parent's source replaces the child's, the caches return to `m` (so a
        child id never resolves in the parent), the declaration state takes
        the child's final values translated, and the committed declarations
        are adopted, as a loaded library's are. Caches the child learned
        otherwise (locals, applications) are relearned on demand: a change of
        work, never of an output.

        Args:
            source: The parent's writer; the child's slot may be emptied once this returns.
            m: The mark taken when the child was opened, its caches logged.
            translation: The commit's translation of the child's ids.
            committed: The committed declarations, in the parent's ids, in order.
            allowance: What the caller charged for the adoption before the commit, while a refusal changed nothing:
                what the child spent, which bounds it, since adoption interns the declarations' names and keys their
                statements as declaring them did. The commit is irreversible, and an adoption stopped halfway would
                leave names unresolved, a change of output (G-atomic).

        Raises:
            Self.Failure: For a mark the logs have passed below; what adopting raises, an exhausted allowance included
                (the bound failed: a defect, not a refusal).
        """
        var segment = self.segment
        var count = self.count
        var theory = self.theory
        var top = self.top
        var anchor = self.anchor
        var base = self.base.copy()
        var names = self.names
        var exists_head = self.exists_head
        var unguarded = self.unguarded_predicate
        # The parent's source before anything reads the view: the child's slot may be emptied after this.
        self.w = source^
        self.truncate(m)
        self.segment = translation.index(T_SEGMENT, segment)
        self.count = count
        self.theory = translation.index(T_THEORY, theory)
        self.top = translation.index(T_CONTEXT, top)
        self.anchor = translation.index(T_CONTEXT, anchor)
        self.base.clear()
        for i in range(len(base)):
            self.base.append(translation.index(T_SEGMENT, base[i]) if i % 2 == 0 else base[i])
        self.names = names
        self.exists_head = translation.index(T_HEAD, exists_head)
        self.unguarded_predicate = translation.index(T_NODE, unguarded)
        self.view = self._producing(self.w[].view())
        var own = Budget(allowance)
        for d in committed:
            self.adopt_declaration(d, own)

    def variables(self) -> Dict[Tuple[UInt64, UInt64], Int]:
        """The variables this engine made or adopted, for a sibling's `adopt_branch`.

        Returns:
            Each variable's key (its name's `POOL` row and its type's node, as `(name, type)`) and its local.
        """
        return self.locals.d.copy()

    def adopt_branch(mut self, branch: ConstructorMark, branch_locals: Dict[Tuple[UInt64, UInt64], Int], translation: Translation,
                     committed: List[UInt32], allowance: UInt64) raises Self.Failure:
        """Take a sibling engine's declarations after its workspace, a child of this engine's, was committed into
        this engine's (a session's fork merged back, TD1.12(6)).

        The sibling started from this engine's declarations and this engine
        declared nothing since, so the sibling's declaration state extends
        this one's: it becomes this engine's, translated, and the committed
        declarations are adopted, as a loaded library's are. This engine's
        caches stay: the commit only appended rows.

        Args:
            branch: The sibling's state (`mark`), taken before its workspace was committed.
            branch_locals: The sibling's variables (name and type to local), whose ids the translation maps.
            translation: The commit's translation of the sibling's ids.
            committed: The sibling's declarations, in this engine's ids, in order.
            allowance: What the caller charged for the adoption before the commit (as `after_commit`'s).

        Raises:
            Self.Failure: When this engine declared since the sibling started from it (its base is not a prefix of the
                sibling's), changing nothing; what adopting raises, an exhausted allowance included.
        """
        # The precondition, checked before anything changes: the sibling started from this engine's declarations,
        # its base this engine's segments and then its open one at its count (it closed each segment it resumed), so
        # a declaration this engine made since would differ there.
        var expected = self.base.copy()
        if self.segment != NONE:
            expected.append(self.segment)
            expected.append(self.count)
        var extends = len(branch.base) >= len(expected)
        for i in range(len(expected)):
            if not extends:
                break
            var b = translation.index(T_SEGMENT, branch.base[i]) if i % 2 == 0 else branch.base[i]
            extends = b == expected[i]
        if not extends:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "adopt_branch: this engine declared since its sibling started from it")
        self.segment = translation.index(T_SEGMENT, branch.segment)
        self.count = branch.count
        self.theory = translation.index(T_THEORY, branch.theory)
        self.top = translation.index(T_CONTEXT, branch.top)
        self.anchor = translation.index(T_CONTEXT, branch.anchor)
        self.base.clear()
        for i in range(len(branch.base)):
            self.base.append(translation.index(T_SEGMENT, branch.base[i]) if i % 2 == 0 else branch.base[i])
        self.names = max(self.names, branch.names)
        if self.exists_head == NONE:
            self.exists_head = translation.index(T_HEAD, branch.exists_head)
        if self.unguarded_predicate == NONE:
            self.unguarded_predicate = translation.index(T_NODE, branch.unguarded_predicate)
        # The sibling's variables resolve here to their translated locals, as its declarations do by name.
        for item in branch_locals.items():
            var name = translation.index(T_POOL, UInt32(item.key[0]))
            var type = translation.index(T_NODE, UInt32(item.key[1]))
            var key = (UInt64(name), UInt64(type))
            if key not in self.locals:
                self.locals[key] = Int(translation.index(T_LOCAL, UInt32(item.value)))
        self.view = self._producing(self.w[].view())
        var own = Budget(allowance)
        for d in committed:
            self.adopt_declaration(d, own)

    def close_segment(mut self):
        """End the open declaration segment; the next declaration opens a new one over the current theory.

        A library profile built through the engine (a foundation) is then one
        segment, and an article's declarations start a fresh one whose base
        is the profile's theory. Without an open segment, nothing changes.
        """
        if self.segment == NONE:
            return
        self.base.append(self.segment)
        self.base.append(self.count)
        self.segment = NONE
        self.count = 0

    def resume(mut self, segment: UInt32, count: UInt32, mut budget: Budget) raises Self.Failure:
        """Continue a segment that already holds `count` declarations, as a loaded library's (ST7.2's later versions).

        The engine's open segment becomes `segment`, and its current theory
        the one just after the last of those declarations: the engine's base
        joined with (`segment`, `count`). The next declaration goes at
        position `count + 1`, parented on that theory, as if this engine had
        declared the earlier ones. Their names and providers are adopted
        separately (`adopt_constant`, `adopt_type_operator`, `adopt_provider`).

        Args:
            segment: The segment, over the engine's base theory.
            count: The declarations it holds.
            budget: Charged for interning the theory.

        Synthetic names (`judgment.axiom.N`, `judgment.thm.N`) continue
        past the largest the segment's declarations carry, so a later
        declaration never repeats one of their names.

        Raises:
            Self.Failure: When the engine has an open segment of its own, when `segment` does not extend the engine's
                current theory, or when it does not hold exactly `count` declarations.
        """
        if self.segment != NONE:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "resume: the engine has an open segment of its own")
        var view = self.w[].view()
        if view.segment_base(SegId(segment)).index != self.theory:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "resume: the segment does not extend the engine's current theory")
        if count == 0 or not view.decl_at(SegId(segment), count) or view.decl_at(SegId(segment), count + 1):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, String("resume: the segment does not hold ", count, " declarations"))
        var name = List[UInt8]()
        for k in range(1, Int(count) + 1):
            # A declaration without a name (an instance, a class relation) carries no synthetic number.
            var pool = view.decl(view.decl_at(SegId(segment), UInt32(k)).value()).name
            if pool.index == NONE:
                continue
            name.clear()
            view.append_bytes(pool, name)
            self.names = max(self.names, _synthetic_number(name))
        self.view = self._producing(view)
        self.segment = segment
        self.count = count
        var vec = self.base.copy()
        vec.append(segment)
        vec.append(count)
        self.theory = self.w[].intern_theory(Span(vec), 0, TheoryId.none(), budget).index
        self._note_theory(self.theory)
        if self.top != self.anchor:
            # As `_declare` leaves it: an assume frame of `True` between a rebase top and the next rebase.
            self.anchor = self.w[].assume(CtxId(self.top), NodeId(self.core.true_), DSetId(self._ctx_sorts(self.top))).index
        self.top = self.w[].intern_context(CtxId(self.anchor), TheoryId(self.theory),
                                           DSetId(self._ctx_sorts(self.anchor))).index

    def adopt_constant(mut self, name: UInt64, head: UInt32):
        """Resolve the constant name `name` (a `POOL` row) to `head`, a declaration of a loaded library.

        Args:
            name: The name.
            head: The head it resolves to.
        """
        self.constants[Int(name)] = Int(head)

    def adopt_type_operator(mut self, name: UInt64, head: UInt32):
        """Resolve the type operator name `name` (a `POOL` row) to `head`, a declaration of a loaded library.

        Args:
            name: The name.
            head: The head it resolves to.
        """
        self.types[Int(name)] = Int(head)

    def adopt_provider(mut self, d: UInt32, mut budget: Budget) raises Self.Failure:
        """Index a loaded declaration as a provider (Rule L1), as if this engine had declared it.

        Each provides what it provides when this engine declares it: an
        `Axiom` or a `Proven` its statement (and an axiom is reused by a
        later article axiom of that statement); a `Definition` with a head
        its equation; a type definition its two facts (parts 3 and 4); a
        specification its fact (part k + 1); an instance definition its
        equation. A class's predicate is resolved by `definitionThm` from
        the declaration itself.

        Args:
            d: The declaration.
            budget: Charged for keying the statement.

        Raises:
            Self.Failure: What the view, the writer or keying raises.
        """
        self.view = self._producing(self.w[].view())
        var kind = self.view.decl_kind(d)
        if kind == DECL_AXIOM or kind == DECL_PROVEN:
            var statement = self.view.decl_operand(d, 1)
            self.sequents[Int(d)] = _Sequent(statement, List[UInt32](), List[UInt64]())
            if kind == DECL_AXIOM:
                var akey = self._closed_axiom_key(statement, budget)
                if akey not in self.axioms:
                    self.axioms[akey] = Int(d)
            self._provide(statement, 0x10, d, 0, budget)
        elif kind == DECL_DEFINITION and self.view.decl_head(d) != NONE:
            self._definition_sequent(d, budget)
        elif kind == DECL_TYPE_DEFINITION:
            self._type_definition_sequents(d, budget)
        elif kind == DECL_SPECIFICATION:
            self._specification_sequent(d, budget)
        elif kind == DECL_INSTANCE_DEFINITION:
            var eq = self._instance_equation(d, budget)
            self.sequents[Int(d)] = _Sequent(eq, List[UInt32](), List[UInt64]())
            self._provide(eq, 0x16, d, 0, budget)

    def _params(mut self, t: Ref) raises Self.Failure -> List[UInt32]:
        # A type's variables in first-occurrence order (Definition S-3).
        var at = len(self.s.words)
        var n = type_params(self.view, self.s, t)
        var out = List[UInt32]()
        for i in range(n):
            out.append(UInt32(self.s.words[at + i]))
        self.s.words.shrink(at)
        return out^

    def _synthetic(mut self, prefix: StaticString, mut budget: Budget) raises Self.Failure -> UInt32:
        self.names += 1
        return self.w[].intern_bytes(String(prefix, self.names).as_bytes(), budget).index

    # ------------------------------------------------------------------ types

    def type_operator(mut self, name: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """A type operator by name.

        Args:
            name: The name, a `POOL` row.
            budget: Charged.

        Returns:
            Its head, or `UNKNOWN | name` until its first application declares it.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        budget.charge(1)
        var found = self.types.get(Int(name))
        return UInt64(found.value()) if found else UNKNOWN | name

    def type_variable(mut self, name: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """A type variable of the empty sort.

        Args:
            name: The name, a `POOL` row.
            budget: Charged.

        Returns:
            Its node.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        return UInt64(self.w[].intern_node(HeadId(self.core.tvar), name, Span(List[NodeId]()), budget).index)

    def sorted_type_variable(mut self, name: UInt64, classes: Span[UInt64, _], mut budget: Budget) raises Self.Failure -> UInt64:
        """A type variable `α^S` of the sort of some classes, normalized structurally (Definition Y-9; K2.8).

        The sort is the minimal classes under the initial class order (the
        superclass edges alone, not class relations: the classes page,
        "Structural and semantic sorts"), as class atoms in the structural
        order, the form the fact walk requires (`check_sort_atoms`). No
        class is a type variable of the empty sort.

        Args:
            name: The name, a `POOL` row.
            classes: Classes, in any order, possibly repeated.
            budget: Charged.

        Returns:
            Its node.

        Raises:
            Self.Failure: For a declaration that is not a class; what the engine, the view or the writer raises.
        """
        self._begin(budget)
        var minimal = List[UInt32]()
        for c in classes:
            if self.view.decl_kind(UInt32(c)) != DECL_CLASS:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "sortedVarType names a declaration that is not a class")
        for c in classes:
            self.s.charge(1)
            self.s.reserve_temporary(4)
            minimal.append(UInt32(c))
        _minimal_classes(self.view, self.s, minimal)
        self._end(budget)
        self.ids.clear()
        for c in minimal:
            var atom = self.w[].intern_node(HeadId(self.view.decl_head(c)), 0, Span(List[NodeId]()), budget)
            self.ids.append(atom)
        # T1.6 orders atoms, not declaration ids. Intern survivors in their original order.
        self._begin(budget)
        var start = len(self.s.refs)
        self.s.charge(UInt64(len(self.ids)) * 2)
        self.s.room(UInt64(len(self.ids)) * 8)
        for atom in self.ids:
            self.s.refs.append(Ref(atom.index))
        sort_refs(self.view, self.s, start)
        for i in range(len(self.ids)):
            self.ids[i] = NodeId(UInt32(self.s.refs[start + i]))
        self.s.refs.shrink(start)
        self._end(budget)
        # Its sort node too (the empty name over the same atoms): a rule that loses the variable records the sort by
        # that node (Definition Y-13), and only a row of the bank can be recorded.
        var empty = self.w[].intern_bytes(Span(List[UInt8]()), budget)
        _ = self.w[].intern_node(HeadId(self.core.tvar), UInt64(empty.index), Span(self.ids), budget)
        return UInt64(self.w[].intern_node(HeadId(self.core.tvar), name, Span(self.ids), budget).index)

    def type_application(mut self, operator: UInt64, arguments: Span[UInt64, _], mut budget: Budget) raises Self.Failure -> UInt64:
        """A type operator applied to types; an unknown operator is declared at this arity.

        Args:
            operator: A type operator handle.
            arguments: Types.
            budget: Charged.

        Returns:
            The type's node.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        var head = operator
        if operator & UNKNOWN != 0:
            var name = operator & ~UNKNOWN
            var found = self.types.get(Int(name))
            if found:
                head = UInt64(found.value())
            else:
                head = self.declare_type_operator(name, len(arguments), budget)
        self.ids.clear()
        for a in arguments:
            self.ids.append(NodeId(UInt32(a)))
        return UInt64(self.w[].intern_node(HeadId(UInt32(head)), 0, Span(self.ids), budget).index)

    def declare_type_operator(mut self, name: UInt64, arity: Int, mut budget: Budget) raises Self.Failure -> UInt64:
        """Declare an opaque type operator of an arity (a `TypeConstructor`, K1.3), as an unknown one's first
        application does.

        Args:
            name: The name, a `POOL` row, not yet a type operator's.
            arity: Its arity, at most 65,535.
            budget: Charged.

        Returns:
            Its head.

        Raises:
            Self.Failure: For a name already a type operator's or an arity out of range; what the writer raises.
        """
        if Int(name) in self.types:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a type operator of this name exists")
        if arity < 0 or arity > 65535:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a type operator's arity exceeds 65,535")
        var d = self._declare(DECL_TYPE_CONSTRUCTOR, [UInt32(name), UInt32(arity)], budget)
        var h = self.w[].register_head(
            Span(self._head_name("type:", name)), UInt32(arity), False, PAYLOAD_NONE, 0, False, 0, d,
            budget, kind=K_TYPE_CONSTRUCTOR,
        )
        self.types[Int(name)] = Int(h.index)
        return UInt64(h.index)

    # ------------------------------------------------------------------ terms

    def constant(mut self, name: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """A constant by name.

        Args:
            name: The name, a `POOL` row.
            budget: Charged.

        Returns:
            Its head, or `UNKNOWN | name` until its first instance declares it.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        budget.charge(1)
        var found = self.constants.get(Int(name))
        return UInt64(found.value()) if found else UNKNOWN | name

    def variable(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """A variable as a local: the same local for the same name and type, fixed over the top on a miss.

        Args:
            name: The name, a `POOL` row.
            type: Its type.
            budget: Charged.

        Returns:
            The local.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        budget.charge(1)
        var key = (name, type)
        var found = self.locals.get(key)
        if found:
            return UInt64(found.value())
        # The frame's sorts first: a fix frame is the row just after its local.
        var sorts = self._entry_sorts(self.top, UInt32(type), budget)
        var pair = self.w[].fix(CtxId(self.top), NodeId(UInt32(type)), PoolId(UInt32(name)), DSetId(sorts))
        self.top = pair[1].index
        self.anchor = self.top
        self.locals[key] = Int(pair[0].index)
        return UInt64(pair[0].index)

    def variant_e(mut self, name: UInt64, type: UInt64, mut budget: Budget, prefix: StaticString = "") raises Self.Failure -> UInt64:
        """A name for a new local of a type through the variable cache: `variant_e(τ, n)` (D10).

        It is the first of `n`, `n′`, `n″`, … (`n` with `prefix` in front, then
        `i` copies of U+2032) that the cache does not hold for `τ` and that no
        local over the top of type `τ` carries, so `variable` fixes a new
        local under it. A caller that wants the cache's sharing passes its name
        to `variable` unchanged.

        Args:
            name: The base name, a `POOL` row.
            type: The type.
            budget: Charged, one unit per name tried.
            prefix: Bytes put in front of the base name, such as a reserved `·r·`.

        Returns:
            The name, a `POOL` row.

        Raises:
            Self.Failure: What the view or the writer raises.
        """
        var base = List[UInt8]()
        for b in prefix.as_bytes():
            base.append(b)
        for b in self._pool_text(name):
            base.append(b)
        var candidate = UInt64(self.w[].intern_bytes(Span(base), budget).index)
        var primes = 0
        while True:
            budget.charge(1)
            var view = self.w[].view()
            if ((candidate, type) not in self.locals
                    and not view.lookup_local(CtxId(self.top), NodeId(UInt32(type)), PoolId(UInt32(candidate)))):
                return candidate
            primes += 1
            var next = base.copy()
            for _ in range(primes):
                for b in String("′").as_bytes():
                    next.append(b)
            candidate = UInt64(self.w[].intern_bytes(Span(next), budget).index)

    def variant_e(mut self, name: String, type: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """`variant_e(τ, n)` for a name given as text (D10): the base name is interned first.

        Args:
            name: The base name, reserved prefix included.
            type: The type.
            budget: Charged, one unit per name tried.

        Returns:
            The name, a `POOL` row.

        Raises:
            Self.Failure: What the view or the writer raises.
        """
        var base = UInt64(self.w[].intern_bytes(name.as_bytes(), budget).index)
        return self.variant_e(base, type, budget)

    def variable_term(mut self, local: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """A local as a term.

        Args:
            local: The local.
            budget: Charged.

        Returns:
            Its node.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        self._begin(budget)
        return UInt64(self.w[].intern_node(HeadId(self.core.local), local, Span(List[NodeId]()), budget).index)

    def _match_term_params(mut self, pattern: Ref, target: Ref) raises Self.Failure:
        # `_match` of `term_params` into `match_values`, over reused buffers, memoizing visited `(p, t)` pairs.
        self.match_values.clear()
        for _ in range(len(self.term_params)):
            self.match_values.append(NONE)
        self.match_seen.clear()
        self.match_work.clear()
        self.match_work.append((pattern, target))
        while len(self.match_work) > 0:
            var pair = self.match_work.pop()
            if pair in self.match_seen:
                continue
            self.match_seen[pair] = True
            var p = pair[0]
            var t = pair[1]
            var hp = t_head(self.view, self.s, p)
            if hp == self.core.tvar:
                var bound = False
                for i in range(len(self.term_params)):
                    if p == Ref(self.term_params[i]):
                        if self.match_values[i] != NONE and self.match_values[i] != UInt32(t):
                            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a constant's instance binds a type variable twice")
                        self.match_values[i] = UInt32(t)
                        bound = True
                if bound:
                    continue
            var ap = t_arity(self.view, self.s, p)
            if hp != t_head(self.view, self.s, t) or ap != t_arity(self.view, self.s, t):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a constant's instance does not match its declared type")
            for i in range(ap):
                self.match_work.append((t_child(self.view, self.s, p, i), t_child(self.view, self.s, t, i)))
        for v in self.match_values:
            if v == NONE:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a constant's instance leaves a type variable unbound")

    def _generic_type(mut self, name: UInt64, mut budget: Budget) raises Self.Failure -> UInt32:
        # The generic type of a polymorphic OpenTheory standard constant that the core lacks, or `NONE`: an instance
        # cannot reveal it. `select : (A → bool) → A`, Hilbert's choice.
        if Int(name) != self._name("select", budget):
            return NONE
        var a = self.type_variable(UInt64(self._name("A", budget)), budget)
        var prop = UInt64(self.core.prop)
        var arrow = UInt64(self.core.arrow) | 0
        var a_prop = self.w[].intern_node(HeadId(UInt32(arrow)), 0, Span([NodeId(UInt32(a)), NodeId(UInt32(prop))]), budget)
        return self.w[].intern_node(HeadId(UInt32(arrow)), 0, Span([a_prop, NodeId(UInt32(a))]), budget).index

    def declare_constant(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """Declare a non-overloaded constant without a definition at a type (a `Constant`, K1.3), as an unknown
        one's first instance does; its type parameters are the type's variables in first-occurrence order.

        Args:
            name: The name, a `POOL` row, not yet a constant's.
            type: Its declared type.
            budget: Charged.

        Returns:
            Its head.

        Raises:
            Self.Failure: For a name already a constant's; what the view or the writer raises.
        """
        if Int(name) in self.constants:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a constant of this name exists")
        self._begin(budget)
        var params = self._params(Ref(UInt32(type)))
        self._end(budget)
        var ops: List[UInt32] = [UInt32(name), UInt32(type), UInt32(len(params))]
        ops.extend(params.copy())
        var d = self._declare(DECL_CONSTANT, ops, budget)
        var h = self.w[].register_head(
            Span(self._head_name("const:", name)), UInt32(len(params)), True, PAYLOAD_NONE, 0, False, 0, d,
            budget, kind=K_CONSTANT,
        )
        self.constants[Int(name)] = Int(h.index)
        return UInt64(h.index)

    def constant_term(mut self, constant: UInt64, type: UInt64, mut budget: Budget, signature: UInt32 = NONE) raises Self.Failure -> UInt64:
        """A constant at a type: its canonical instance, the type arguments matched against its declared type.

        Args:
            constant: A constant handle; an unknown one is declared at this type.
            type: The instance's type.
            budget: Charged.
            signature: Optional canonical signature for a captured proof. Defaults to the current signature.

        Returns:
            The instance's node.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        var head = constant
        if constant & UNKNOWN != 0:
            var name = constant & ~UNKNOWN
            var found = self.constants.get(Int(name))
            if found:
                head = UInt64(found.value())
            else:
                # Declared at this type, or at its generic type when the name is a polymorphic standard constant.
                var declared = self._generic_type(name, budget)
                if declared == NONE:
                    declared = UInt32(type)
                head = self.declare_constant(name, UInt64(declared), budget)
        self._begin(budget)
        var sig = self.sig if signature == NONE else signature
        var d = self.view.head_decl(UInt32(head))
        var part = self.view.head_part(UInt32(head))
        if d != NONE and part == 1 and self.view.decl_kind(d) == DECL_CLASS:
            # A class predicate of_class_c : itself(τ) → Prop at its one type argument τ (K2.8, Definition Y-7).
            var t = Ref(UInt32(type))
            var arrow = self.core.arrow
            if t_head(self.view, self.s, t) != arrow or t_child(self.view, self.s, t, 1) != Ref(self.core.prop):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a class predicate's instance is not of type itself(τ) → Prop")
            var domain = t_child(self.view, self.s, t, 0)
            var type_h = self.core.type_
            if type_h == NONE or t_arity(self.view, self.s, domain) != 1:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a class predicate's instance is not of type itself(τ) → Prop")
            var tau = t_child(self.view, self.s, domain, 0)
            var at = len(self.s.refs)
            self.s.refs.append(tau)
            var type_tau = make_node(self.view, self.s, type_h, 0, 0, at)
            if constant_type(self.view, self.s, self.view.head_decl(type_h), type_tau) != domain:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a class predicate's instance is not of type itself(τ) → Prop")
            at = len(self.s.refs)
            self.s.refs.append(tau)
            var instance = self._intern(make_spine(self.view, self.s, sig, UInt32(head), at), budget)
            self._end(budget)
            return UInt64(instance.index)
        # The reused buffers keep the steady state free of allocation.
        self.term_params.clear()
        var declared: Ref
        if part == 0:
            for i in range(Int(self.view.decl_params(d))):
                self.term_params.append(self.view.decl_param(d, UInt32(i)))
            declared = Ref(self.view.decl_type(d))
        else:
            # A part's constant: its type's variables in first-occurrence order (Definition S-3).
            declared = part_generic_type(self.view, self.s, d, part)
            var words = len(self.s.words)
            var n = type_params(self.view, self.s, declared)
            for i in range(n):
                self.term_params.append(UInt32(self.s.words[words + i]))
            self.s.words.shrink(words)
        self._match_term_params(declared, Ref(type))
        var at = len(self.s.refs)
        for v in self.match_values:
            self.s.refs.append(Ref(v))
        var out = make_spine(self.view, self.s, sig, UInt32(head), at)
        var id = self._intern(out, budget)
        self._end(budget)
        return UInt64(id.index)

    def canonical_node(mut self, node: UInt32, signature: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        """Rebuild a stored term at a checked canonical signature (Corollary C-9a).

        Args:
            node: A well-typed stored term.
            signature: The destination signature, including that of the source term.
            budget: Pays for normalization and interning.

        Returns:
            The canonical node in this writer.

        Raises:
            Self.Failure: What normalization or the writer raises.
        """
        self._begin(budget)
        var term = rebuild(self.view, self.s, signature, Ref(node))
        var id = self._intern(term, budget)
        self._end(budget)
        return id.index

    def application(mut self, function: UInt64, argument: UInt64, mut budget: Budget, signature: UInt32 = NONE) raises Self.Failure -> UInt64:
        """`N(f(x))`.

        Args:
            function: A term.
            argument: A term.
            budget: Charged.
            signature: Optional canonical signature for a captured proof. Defaults to the current signature.

        Returns:
            The canonical application's node.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        self._begin(budget)
        var sig = self.sig if signature == NONE else signature
        var at = len(self.s.refs)
        self.s.refs.append(Ref(argument))
        var out = canonical_app(self.view, self.s, sig, Ref(function), at)
        var id = self._intern(out, budget)
        if t_class(self.view, self.s, Ref(function)) == K_LAMBDA:
            # β loses the function; a type definition's predicate is read back from here. A result two different
            # applications reach is ambiguous (-1), and a type definition refuses it.
            var key = Int(id.index)
            var seen = self.app_fun.get(key)
            if seen and (seen.value() != Int(function) or self.app_arg[key] != Int(argument)):
                self.app_fun[key] = -1
            elif not seen:
                self.app_fun[key] = Int(function)
                self.app_arg[key] = Int(argument)
        self._end(budget)
        return UInt64(id.index)

    def abstraction(mut self, local: UInt64, body: UInt64, mut budget: Budget, signature: UInt32 = NONE) raises Self.Failure -> UInt64:
        """`λ:τ_v. abs_v(body)`.

        Args:
            local: The bound local.
            body: A term.
            budget: Charged.
            signature: Optional canonical signature for a captured proof. Defaults to the current signature.

        Returns:
            The abstraction's node.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        self._begin(budget)
        var sig = self.sig if signature == NONE else signature
        var l = UInt32(local)
        var b = abstract(self.view, self.s, sig, Ref(body), UInt64(l))
        var at = len(self.s.refs)
        self.s.refs.append(Ref(self.view.local_type(l)))
        self.s.refs.append(b)
        var out = make_node(self.view, self.s, self.core.lam, 0, 0, at)
        var id = self._intern(out, budget)
        self._end(budget)
        return UInt64(id.index)

    def instance(mut self, head: UInt64, type_args: Span[UInt64, _], mut budget: Budget) raises Self.Failure -> UInt64:
        """`c[τ̄]`: a constant's head at its type arguments, without term arguments, the function of its spines.

        Args:
            head: The constant's head.
            type_args: Its type arguments, as many as its type parameters (`type_arity`).
            budget: Charged.

        Returns:
            The instance's node.

        Raises:
            Self.Failure: For a wrong count of type arguments; what the engine, the view or the writer raises.
        """
        self._begin(budget)
        var h = UInt32(head)
        if self.view.head_class(h) != K_CONSTANT:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "an instance is a constant's")
        if type_arity(self.view, self.s, h) != len(type_args):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "an instance needs exactly its constant's type arguments")
        var at = len(self.s.refs)
        for t in type_args:
            self.s.refs.append(Ref(t))
        var out = make_node(self.view, self.s, h, 0, 0, at)
        var id = self._intern(out, budget)
        self._end(budget)
        return UInt64(id.index)

    def literal_read(mut self, node: UInt64, mut budget: Budget) raises Self.Failure -> Optional[LiteralRead]:
        """A node's literal kind and value in the engine's current signature (`literal_of`, K2.3).

        Args:
            node: A term.
            budget: Charged.

        Returns:
            Its kind and value, or none for a node that is not a literal there.

        Raises:
            Self.Failure: What `literal_of` refuses (`UNREADY`, `MISMATCH`); what the view raises.
        """
        self._begin(budget)
        var read = literal_of(self.view, self.s, self.sig, Ref(node))
        self._end(budget)
        return read^

    def convertible(mut self, a: UInt64, b: UInt64, mut budget: Budget) raises Self.Failure -> Bool:
        """Whether two terms convert with no definition unfolded: D_∅(a) and D_∅(b) are one node (Corollary C-8a), the
        test `convert` makes with an empty unfolding list. It writes no row.

        Args:
            a: A term canonical for the engine's current signature.
            b: Another.
            budget: Charged, one unit per node `unfold` visits.

        Returns:
            True when `convert` with no unfolding would accept the one for the other.

        Raises:
            Self.Failure: What `unfold` refuses (`LIMIT`, `CAPACITY`, `STORAGE`); what the view raises.
        """
        self._begin(budget)
        var us = len(self.s.words)
        var x = unfold(self.view, self.s, self.sig, Ref(a), us, 0)
        var same = x == unfold(self.view, self.s, self.sig, Ref(b), us, 0)
        self._end(budget)
        return same

    def instance_arity(mut self, head: UInt64, mut budget: Budget) raises Self.Failure -> Int:
        """How many type arguments a constant's head takes: its spines' leading children (`type_arity`, S-3).

        Args:
            head: The constant's head.
            budget: Charged.

        Returns:
            The count.

        Raises:
            Self.Failure: What the engine or the view raises.
        """
        self._begin(budget)
        var n = type_arity(self.view, self.s, UInt32(head))
        self._end(budget)
        return n

    def open_body(mut self, binder: UInt64, value: UInt64, mut budget: Budget, signature: UInt32 = NONE) raises Self.Failure -> UInt64:
        """A λ's or a let's body with its bound variable replaced: `body{0 := value}`.

        A let's value is not substituted: the body is opened at `value`, as a λ's is. `instantiate` re-canonicalizes
        only the spines over the bound variable, so a binder built in an older signature can open to a body that
        is not canonical in the engine's current one (an ACU declaration since then); such a body is refused here,
        never handed out for a rule to refuse.

        Args:
            binder: A λ or a let.
            value: A term of the binder's type, closed under binders (a local, typically).
            budget: Charged.
            signature: The checked construction signature; NONE selects the current signature.

        Returns:
            The opened body's node.

        Raises:
            Self.Failure: For another form; for a body not canonical in the current signature; what the engine, the view
                or the writer raises.
        """
        self._begin(budget)
        var sig = self.sig if signature == NONE else signature
        var b = Ref(binder)
        var c = t_class(self.view, self.s, b)
        if c != K_LAMBDA and c != K_LET:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "only a λ or a let has a body to open")
        var body = t_child(self.view, self.s, b, t_arity(self.view, self.s, b) - 1)
        var out = instantiate(self.view, self.s, sig, body, Ref(value))
        if term_info(self.view, self.s, sig, out).flags & FACT_CANONICAL == 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "the opened body is not canonical in the selected signature (C1.2)")
        var id = self._intern(out, budget)
        self._end(budget)
        return UInt64(id.index)

    def app_argument(mut self, first: UInt64, second: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """`appThm`'s optional term (Definition Q-16): none, unless the second premise concludes `True`.

        Args:
            first: The first premise.
            second: The second premise.
            budget: Charged.

        Returns:
            `UInt64.MAX` for none.

        Raises:
            Self.Failure: For a `True` premise, whose literal the producer does not choose yet.
        """
        self._begin(budget)
        if self.view.proof_conclusion(UInt32(second)) == self.core.true_:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "appThm with a True premise is not produced yet (Definition Q-16)")
        return UInt64.MAX

    # ------------------------------------------------------------------ rows

    def subst_operands(mut self, mut operands: List[UInt64], mut budget: Budget) raises Self.Failure:
        """Compose an article `subst`'s two stages into one `inst` row's operands (Definition Q-8).

        The article gives θ and a term part σ keyed by variables of the
        type-instantiated theorem. The row's μ is keyed by the premise's own
        locals: for each local ℓ of the premise's V, ρ(ℓ) is the local of
        type τ_ℓθ with ℓ's name (ℓ itself when θ does not move its type),
        and μ(ℓ) = σ(ρ(ℓ)). Exactly the locals with μ(ℓ) ≠ ℓ are listed, in
        V's order; a pair of σ whose variable is no ρ(ℓ) has no effect and is
        dropped.

        The operands are rewritten in place through reused buffers. Exact
        lookup indexes replace pairwise searches: expected linear work in
        the collected type variables, substitution pairs and premise locals,
        in addition to the existing type walks. Their retained capacity is
        proportional to the largest substitution, like the operand buffers.
        Traversals retain their scratch work allowance; index loops are
        bounded by those collected variables and the finite operand lists.

        Args:
            operands: `J*TT;*LR;` as the article gives them; on return, as the row stores them.
            budget: Charged.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        var p = UInt32(operands[0])
        var nt = Int(operands[1])
        var at_terms = 2 + 2 * nt
        var nl = Int(operands[at_terms])
        self._begin(budget)
        self._sub_index.clear()
        var deps = self.view.proof_deps(p)
        var premise_locals = List[UInt32]()
        swap(premise_locals, self.sub_locals)
        premise_locals.clear()
        for i in range(Int(self.view.dset_count(deps))):
            var item = self.view.dset_item(deps, UInt32(i))
            if dep_tag(item) == DEP_LOCAL:
                premise_locals.append(dep_id(item))
        # θ names its variables; each is the premise's type variable of that name with its actual sort (ST6.5: subst
        # retains the normalized sorts of its named type variables), else the empty-sort one the article built.
        if nt > 0:
            var tv = len(self.s.words)
            _ = type_params(self.view, self.s, Ref(self.view.proof_conclusion(p)))
            var h = self.view.proof_hyps(p)
            for i in range(Int(self.view.hset_count(h))):
                _ = type_params(self.view, self.s, Ref(self.view.hset_item(h, UInt32(i))))
            for l in premise_locals:
                _ = type_params(self.view, self.s, Ref(self.view.local_type(l)))
            # Preserve the first candidate different from alpha, including
            # equal names with different sorts. Two distinct IDs per name
            # suffice; repeated occurrences do not displace the second.
            for k in range(tv, len(self.s.words)):
                var beta = Ref(UInt32(self.s.words[k]))
                var name = t_payload(self.view, self.s, beta)
                var first = self._sub_index.get(0, name)
                if first == UInt64.MAX:
                    self._sub_index.put(0, name, UInt64(beta))
                elif first != UInt64(beta) and self._sub_index.get(1, name) == UInt64.MAX:
                    self._sub_index.put(1, name, UInt64(beta))
            for i in range(nt):
                var alpha = Ref(UInt32(operands[2 + 2 * i]))
                var name = t_payload(self.view, self.s, alpha)
                var beta = self._sub_index.get(0, name)
                if beta == UInt64(alpha):
                    beta = self._sub_index.get(1, name)
                if beta != UInt64.MAX:
                    operands[2 + 2 * i] = beta
            self.s.words.shrink(tv)
        # τ_ℓθ for each premise local, interned.
        var images = List[UInt32]()
        swap(images, self.sub_images)
        images.clear()
        var map_start = len(self.s.words)
        for i in range(2 * nt):
            self.s.words.append(operands[2 + i])
        for l in premise_locals:
            var t = Ref(self.view.local_type(l))
            var image = t if nt == 0 else subst_term_types(self.view, self.s, self.sig, t, map_start, nt)
            images.append(self._intern(image, budget).index)
        self.s.words.shrink(map_start)
        self._end(budget)
        var out = List[UInt64]()
        swap(out, self.sub_out)
        out.clear()
        for i in range(at_terms):
            out.append(operands[i])
        var pairs = List[UInt64]()
        swap(pairs, self.sub_pairs)
        pairs.clear()
        # Store input positions, so even an invalid sentinel-valued operand
        # retains the previous last-match behavior. Variable construction
        # may reset scratch maps; this constructor-owned index survives it.
        if len(premise_locals):
            for j in range(nl):
                self._sub_index.put(2, operands[at_terms + 1 + 2 * j], UInt64(j))
        for k in range(len(premise_locals)):
            var l = premise_locals[k]
            var rho = UInt64(l)
            if images[k] != self.view.local_type(l):
                # The article's variable of that name at the image type: OpenTheory's instantiation renames x:a to
                # the variable x:σ(a), which an article's later steps name as x:σ(a) (Rule L1's converter, D10).
                var name = UInt64(self.w[].view().local(LocalId(l)).name.index)
                rho = self.variable(name, UInt64(images[k]), budget)
            var value = UInt64.MAX
            var found = self._sub_index.get(2, rho)
            if found != UInt64.MAX:
                value = operands[at_terms + 2 + 2 * Int(found)]
            if value == UInt64.MAX:
                if rho == UInt64(l):
                    continue
                value = self.variable_term(rho, budget)
            pairs.append(UInt64(l))
            pairs.append(value)
        out.append(UInt64(len(pairs) // 2))
        for x in pairs:
            out.append(x)
        operands.clear()
        for x in out:
            operands.append(x)
        # The buffers go back, keeping their capacity. A raise drops them, which only costs a reallocation.
        swap(premise_locals, self.sub_locals)
        swap(images, self.sub_images)
        swap(out, self.sub_out)
        swap(pairs, self.sub_pairs)

    def conclusion(mut self, rule: UInt8, operands: Span[UInt64, _], mut budget: Budget,
                   at: Optional[UInt32] = None, *, capture_sequent: Bool = False) raises Self.Failure -> Produced:
        """A step's stored fields, computed by its rule in produce mode and interned (the module's choices).

        Args:
            rule: The kind (TD1.8).
            operands: The operands in the kind's layout, every one committed.
            budget: Charged.
            at: The construction frame. For a natural-deduction row at an explicit frame, use that
                frame's checked canonical signature.
            capture_sequent: Use the explicit frame's signature for a sequent as well.

        Returns:
            The fields.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        var frame_sig = self._prepare_conclusion(rule, operands, budget, at, capture_sequent=capture_sequent)
        produce_proof_row(self.view, self.s, rule, frame_sig[0], frame_sig[1])
        return self._finish_conclusion(rule, frame_sig[0], frame_sig[1], budget)

    def _prepare_conclusion(mut self, rule: UInt8, operands: Span[UInt64, _], mut budget: Budget,
                            at: Optional[UInt32], *, capture_sequent: Bool) raises Self.Failure -> Tuple[UInt32, UInt32]:
        if rule == 0x10:
            self._axiom_row_states(Int(operands[0]), budget)
        self._begin(budget)
        var frame = at.value() if at else self.top
        var sig = self.sig
        if at and (rule >= 0x40 or capture_sequent):
            var theory = self.view.ctx_theory(frame)
            if theory != self.theory:
                sig = self.view.signature_of(theory)
        for o in operands:
            self.s.out_ops.append(UInt32(o))
        if rule >= 0x10 and rule <= 0x19 and rule != RULE_OF_CLASS:
            # A declaration's row concludes its recorded sequent; ofClass (`TD`) is computed like an inference.
            var d = Int(operands[1] if rule == 0x11 else operands[0])
            if rule == 0x14 or rule == 0x15:
                # A type definition's two facts are its parts 3 and 4.
                d |= Int(operands[1]) << 32
            var found = self.sequents.get(d)
            if not found:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a declaration row for a declaration the producer did not make")
            var q = found.value().copy()
            self.s.out_conclusion = Ref(q.conclusion)
            # A declaration's statement is read in the row's signature (`use`, Definition Q-9: N(stmt(d)), a lift when
            # the row's signature is larger): a later ACU declaration or literal kind can rewrite it, so a closed
            # recorded sequent is rebuilt for the current signature (the identity when nothing rewrites it). An open
            # one is not rebuilt part by part, since sorting with locals differs from sorting its closure; the row's
            # own check refuses it if the signature rewrote its closure.
            if len(q.hyps) == 0 and len(q.locals) == 0:
                self.s.out_conclusion = rebuild(self.view, self.s, sig, self.s.out_conclusion)
            for h in q.hyps:
                self.s.out_hyps.append(Ref(h))
            for l in q.locals:
                self.s.out_locals.append(l)
        return (frame, sig)

    @no_inline
    def prepare_conclusion(mut self, rule: UInt8, operands: Span[UInt64, _], var scratch: Scratch,
                           mut budget: Budget) raises Self.Failure -> ConclusionWork:
        """Capture an inference over committed operands for a joined worker.

        Args:
            rule: Inference kind.
            operands: Committed operands in the rule's layout.
            scratch: Private reusable scratch from this constructor's worker pool.
            budget: The step's work allowance; computation is charged on integration.

        Returns:
            Owned work; no writer or mutable constructor state is transferred.

        Raises:
            Self.Failure: A preparation refusal.
        """
        swap(self.s, scratch)
        try:
            var frame_sig = self._prepare_conclusion(rule, operands, budget, None, capture_sequent=False)
            swap(self.s, scratch)
            return ConclusionWork(self.view.copy(), scratch^, rule, frame_sig[0], frame_sig[1])
        except e:
            swap(self.s, scratch)
            raise e^

    @no_inline
    def integrate_conclusion(mut self, mut work: ConclusionWork, mut budget: Budget) raises Self.Failure -> Produced:
        """Intern a completed computation on its originating constructor's thread.

        Args:
            work: A successfully computed result, joined before this call.
            budget: Charged for computation and interning.

        Returns:
            Stored fields; `work` keeps its scratch for reuse.

        Raises:
            Self.Failure: Work exhaustion or a writer refusal.
        """
        swap(self.s, work.scratch)
        swap(self.view, work.view)
        try:
            var out = self._finish_conclusion(work.rule, work.frame, work.signature, budget)
            swap(self.s, work.scratch)
            swap(self.view, work.view)
            return out
        except e:
            swap(self.s, work.scratch)
            swap(self.view, work.view)
            raise e^

    def _finish_conclusion(mut self, rule: UInt8, frame: UInt32, sig: UInt32, mut budget: Budget) raises Self.Failure -> Produced:
        var conclusion = self._intern(self.s.out_conclusion, budget)
        # Interned into `self.hyp_ids`, separate from `self.ids` used by type/term constructors.
        self.hyp_ids.clear()
        for h in self.s.out_hyps:
            var id = self._intern(h, budget)
            self.hyp_ids.append(id)
        # An `HSET` lists its items by increasing id. Scratch hypotheses come in scratch order, and one can intern to
        # a row made after another's, such as a renamed hypothesis that a theorem's key already holds.
        _sort_hypothesis_ids(self.s, self.hyp_ids)
        var hyps = self.w[].intern_hset(Span(self.hyp_ids), budget)
        var deps = self.w[].intern_dset(Span(self.s.out_deps), budget)
        # The item sets of the per-type answers the row computed: interned, the check of the row logs the answers
        # (checker_answers, Definition LC-13).
        for items in self.s.answer_sets:
            _ = self.w[].intern_dset(Span(items), budget)
        self.s.answer_sets.clear()
        var home = self._intern_theory(self.s.out_home, budget)
        var context = frame
        if rule >= 0x40:
            # A natural-deduction row lies at its site (Definition LC-9): the entry frame, or its rebase to the
            # site's theory, interned (an existing rebase is found).
            var entry = self.s.out_site_entry
            var theory = self._intern_theory(self.s.out_site_theory, budget)
            context = entry
            if self.view.ctx_theory(entry) != theory:
                context = self.w[].intern_context(CtxId(entry), TheoryId(theory), DSetId(self._ctx_sorts(entry))).index
        self._end(budget)
        return Produced(conclusion.index, hyps.index, deps.index, context, sig, home)

    def nd_fix(mut self, parent: UInt32, name: UInt64, type: UInt64, mut budget: Budget) raises Self.Failure -> Tuple[UInt32, UInt32]:
        """The local with this binding site and its fix frame over `parent`, for a natural-deduction derivation; the
        chain's top stays.

        Args:
            parent: The frame to extend.
            name: The local's name, a `POOL` row.
            type: Its type.
            budget: Charged.

        Returns:
            The local and its frame.

        Raises:
            Self.Failure: What the writer raises.
        """
        budget.charge(1)
        var sorts = self._entry_sorts(parent, UInt32(type), budget)
        var pair = self.w[].fix(CtxId(parent), NodeId(UInt32(type)), PoolId(UInt32(name)), DSetId(sorts))
        return (pair[0].index, pair[1].index)

    def nd_assume(mut self, parent: UInt32, proposition: UInt64, mut budget: Budget) raises Self.Failure -> UInt32:
        """An assume frame over `parent`, for a natural-deduction derivation; the chain's top stays.

        Args:
            parent: The frame to extend.
            proposition: The hypothesis, a canonical proposition.
            budget: Charged.

        Returns:
            The frame.

        Raises:
            Self.Failure: What the writer raises.
        """
        budget.charge(1)
        var sorts = self._entry_sorts(parent, UInt32(proposition), budget)
        return self.w[].assume(CtxId(parent), NodeId(UInt32(proposition)), DSetId(sorts)).index

    def _axiom_row_states(mut self, d: Int, mut budget: Budget) raises Self.Failure:
        # An `axiom` row concludes the sequent recorded for its declaration, which the declaration's statement must
        # accept (Definition Q-2). An axiom declared from a sequent states its canonical closure, which need not
        # accept that sequent: the row would be refused late (MISMATCH CONCLUSION), so it is refused here by name.
        var found = self.sequents.get(d)
        if not found:
            return
        self.view = self._producing(self.w[].view())
        if self.view.decl_kind(UInt32(d)) != DECL_AXIOM:
            return
        if not self._accepted(self.view.decl_operand(UInt32(d), 1), found.value(), budget):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "an axiom row of an axiom whose statement does not accept the sequent: cite the axiom "
                        "through resolve_axiom, which opens the statement and adds the inst row")

    def nd_row(mut self, rule: UInt8, operands: List[UInt64], mut budget: Budget,
               at: Optional[UInt32] = None) raises Self.Failure -> UInt32:
        """Commit a natural-deduction row (or any row) the engine derives itself, at its computed fields.

        Args:
            rule: The kind (TD1.8).
            operands: Its operands in the kind's layout.
            budget: Charged.
            at: Explicit construction context. The checker validates the row's scope.

        Returns:
            The proof row.

        Raises:
            Self.Failure: What the rule or the writer raises.
        """
        var site = at
        if not site and rule <= RULE_PROVE_HYP:
            # Q-15 C1/C2. In the elementary HOL layouts the proof and local
            # operands are in the first two slots. appThm's optional literal
            # is closed. Parents precede children, so the largest required
            # frame is the deepest on a chain. The rule itself rejects siblings.
            var layout = proof_layout(rule).as_bytes()
            var view = self.w[].view()
            for i in range(min(2, min(len(layout), len(operands)))):
                var letter = Int(layout[i])
                if letter == ord("J"):
                    budget.charge(1)
                    var ctx = view.proof_context(ProofId(UInt32(operands[i]))).index
                    site = max(site.or_else(UInt32(0)), ctx)
                elif letter == ord("L"):
                    budget.charge(1)
                    var fix = view.local_frame(LocalId(UInt32(operands[i])))
                    if fix:
                        site = max(site.or_else(UInt32(0)), fix.value().index)
        var f = self.conclusion(rule, Span(operands), budget, site, capture_sequent=Bool(at))
        self.narrow.clear()
        for o in operands:
            self.narrow.append(UInt32(o))
        return self.w[].intern_proof(rule, Span(self.narrow), NodeId(f.conclusion), HSetId(f.hyps), DSetId(f.deps),
                                     CtxId(f.context), TheoryId(f.signature), TheoryId(f.home), budget).index

    def _sequent(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64) raises Self.Failure -> _Sequent:
        # A sequent with V the locals of its parts.
        var hyps = List[UInt32]()
        for h in hypotheses:
            var x = UInt32(h)
            if x not in hyps:
                hyps.append(x)
        sort(hyps)
        var locals = List[UInt64]()
        var parts = hyps.copy()
        parts.append(UInt32(conclusion))
        for p in parts:
            var info = term_info(self.view, self.s, self.sig, Ref(p))
            for i in range(dset_count(self.view, self.s, info.locals)):
                var item = dset_item(self.view, self.s, info.locals, i)
                if dep_tag(item) == DEP_LOCAL and item not in locals:
                    locals.append(item)
        sort(locals)
        return _Sequent(UInt32(conclusion), hyps^, locals^)

    def _load(mut self, q: _Sequent):
        self.s.out_hyps.clear()
        self.s.out_locals.clear()
        self.s.out_conclusion = Ref(q.conclusion)
        for h in q.hyps:
            self.s.out_hyps.append(Ref(h))
        for l in q.locals:
            self.s.out_locals.append(l)

    def _closure(mut self, q: _Sequent) raises Self.Failure -> Ref:
        # The row closure cl_r(q) (Definition Q-2).
        self._load(q)
        return produce_row_closure(self.view, self.s, self.sig)

    def _canonical(mut self, q: _Sequent) raises Self.Failure -> Ref:
        # The canonical closure K(q) (Definition Q-3d).
        self._load(q)
        return produce_closure(self.view, self.s, self.sig)

    # ------------------------------------------------------------------ declarations

    def _provide(mut self, statement: UInt32, rule: UInt8, d: UInt32, part: UInt32, mut budget: Budget) raises Self.Failure:
        # Add a provider of a statement, in declaration order (Rule L1). Its index entries are computed when a lookup
        # of a shape first needs them (`_index_shape`); the first provider of a key wins.
        budget.charge(1)
        var count = self.providers.get(-1).or_else(0)
        self.providers[count] = (Int(rule) << 48) | (Int(part) << 32) | Int(d)
        self.provider_statements[count] = Int(statement)
        self.providers[-1] = count + 1

    def _peel(mut self, t: Ref, k: Int, n: Int) raises Self.Failure -> Bool:
        # Inside _begin/_end: whether `t` has the shape (k, n) (Rule L1, Q-3f): k leading ∀ over a λ, then, when n > 0, no
        # further ∀ and n implications whose antecedents are distinct.
        var x = t
        for _ in range(k):
            if (t_head(self.view, self.s, x) != self.core.forall_ or t_arity(self.view, self.s, x) != 2
                    or t_class(self.view, self.s, t_child(self.view, self.s, x, 1)) != K_LAMBDA):
                return False
            x = t_child(self.view, self.s, t_child(self.view, self.s, x, 1), 1)
        if n == 0:
            return True
        if t_head(self.view, self.s, x) == self.core.forall_:
            return False
        var at = len(self.s.refs)
        for _ in range(n):
            if t_head(self.view, self.s, x) != self.core.imp or t_arity(self.view, self.s, x) != 2:
                self.s.refs.shrink(at)
                return False
            var a = t_child(self.view, self.s, x, 0)
            for i in range(at, len(self.s.refs)):
                if self.s.refs[i] == a:
                    self.s.refs.shrink(at)
                    return False
            self.s.refs.append(a)
            x = t_child(self.view, self.s, x, 1)
        self.s.refs.shrink(at)
        return True

    def _open(mut self, statement: UInt32, k: Int, n: Int, parent: UInt32, mut budget: Budget) raises Self.Failure -> Tuple[_Sequent, UInt32]:
        # o_{k,n}(t) (Rule L1, Q-3f): t opened at u₁, …, u_k, fixed in binder order under the reserved names ·open·i (u₁ over
        # `parent`, each next one over the previous one's frame), and its n antecedents. Returns o and u_k's frame.
        var frame = parent
        var x = UInt32(statement)
        var locals = List[UInt64]()
        for i in range(k):
            self._begin(budget)
            var tau = UInt32(t_child(self.view, self.s, Ref(x), 0))
            var body = t_child(self.view, self.s, t_child(self.view, self.s, Ref(x), 1), 1)
            var body_id = self._intern(body, budget).index
            self._end(budget)
            var name = UInt64(self.w[].intern_bytes(String("·open·", i + 1).as_bytes(), budget).index)
            var fixed = self.nd_fix(frame, name, UInt64(tau), budget)
            frame = fixed[1]
            locals.append(dep_item(DEP_LOCAL, fixed[0]))
            var u = self.variable_term(UInt64(fixed[0]), budget)
            self._begin(budget)
            x = self._intern(instantiate(self.view, self.s, self.sig, Ref(body_id), Ref(u)), budget).index
            self._end(budget)
        var hyps = List[UInt32]()
        self._begin(budget)
        for _ in range(n):
            hyps.append(UInt32(t_child(self.view, self.s, Ref(x), 0)))
            x = UInt32(t_child(self.view, self.s, Ref(x), 1))
        self._end(budget)
        sort(hyps)
        sort(locals)
        return (_Sequent(x, hyps^, locals^), frame)

    def _canonical_of(mut self, q: _Sequent, mut budget: Budget) raises Self.Failure -> _Canonical:
        # K(q) interned, with π (the locals of λ*, in order) and θ's order (the type variables sent to ?0, ?1, …).
        self._begin(budget)
        self._load(q)
        var st = produce_canonical(self.view, self.s, self.sig)
        var key = self._intern(st.key, budget).index
        var pi = st.best_locals()
        var order = List[UInt32]()
        for t in st.best_order():
            if is_scratch(t):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a sequent's type variable is not a bank node")
            order.append(UInt32(t))
        self._end(budget)
        return _Canonical(key, pi^, order^)

    def _closed_axiom_key(mut self, statement: UInt32, mut budget: Budget) raises Self.Failure -> Int:
        # The axiom key (K(q), 0, 0) of the closed sequent q = ∅ ⊢ t, as `axiom` keys an article axiom (Rule L1).
        var c = self._canonical_of(_Sequent(statement, List[UInt32](), List[UInt64]()), budget)
        return _axiom_key(c.key, 0, 0)

    def _open_scratch(mut self, statement: UInt32, k: Int, n: Int) raises Self.Failure -> Tuple[List[UInt64], List[Ref], Ref]:
        # Inside _begin/_end: o_{k,n}(t) in the scratch (Rule L1, Q-3f), its binders opened at locals the view alone answers
        # (`open_local`): u₁, …, u_k in binder order, at increasing depths on one chain over the top. No row is
        # written. Returns o's locals (in binder order), antecedents and conclusion.
        var x = Ref(statement)
        var locals = List[UInt64]()
        for i in range(k):
            var tau = UInt32(t_child(self.view, self.s, x, 0))
            var body = t_child(self.view, self.s, t_child(self.view, self.s, x, 1), 1)
            var l = self.view.open_local(tau, UInt32(i + 1), self.open_name, self.top)
            locals.append(dep_item(DEP_LOCAL, l))
            var u = make_leaf(self.view, self.s, self.core.local, UInt64(l))
            x = instantiate(self.view, self.s, self.sig, body, u)
        var hyps = List[Ref]()
        for _ in range(n):
            hyps.append(t_child(self.view, self.s, x, 0))
            x = t_child(self.view, self.s, x, 1)
        return (locals^, hyps^, x)

    def _scratch_canonical(mut self, locals: List[UInt64], hyps: List[Ref], conclusion: Ref) raises Self.Failure -> CanonicalClosure:
        # Inside _begin/_end: the search for K of a sequent given in the scratch, nothing interned.
        self.s.out_locals.clear()
        self.s.out_hyps.clear()
        for l in locals:
            self.s.out_locals.append(l)
        for h in hyps:
            self.s.out_hyps.append(h)
        self.s.out_conclusion = conclusion
        return produce_canonical(self.view, self.s, self.sig)

    def _provider_canonical(mut self, i: Int, k: Int, n: Int) raises Self.Failure -> Tuple[CanonicalClosure, List[UInt64]]:
        # Inside _begin/_end: K(o_{k,n}(t)) of provider i, opened in the scratch, and o's locals in binder order.
        var opened = self._open_scratch(UInt32(self.provider_statements[i]), k, n)
        var st = self._scratch_canonical(opened[0], opened[1], opened[2])
        return (st^, opened[0].copy())

    def _index_shape(mut self, k: Int, n: Int, mut budget: Budget) raises Self.Failure:
        # The index entries of shape (k, n) of every provider not yet indexed for it, in declaration order: the
        # structural hash of K(o) beside the provider, with λ_o's binder positions and θ_o's order kept. o is opened
        # in the scratch, so indexing writes no row and the bank does not depend on which shapes were looked up.
        var shape = (k, n)
        var done = self.l1_shapes.get(shape).or_else(0)
        var count = self.providers.get(-1).or_else(0)
        for i in range(done, count):
            var statement = UInt32(self.provider_statements[i])
            # Peeling reads at most k binders and n antecedents, each compared with the earlier ones (G3).
            budget.charge(UInt64(1 + k + n + n * n))
            self._begin(budget)
            var fits = self._peel(Ref(statement), k, n)
            if not fits:
                self._end(budget)
                continue
            var found = self._provider_canonical(i, k, n)
            ref st = found[0]
            var entry = _ProviderEntry(List[Int](), List[UInt32]())
            # π_o as binder positions in o.
            for l in st.best_locals():
                for j in range(len(found[1])):
                    if dep_id(found[1][j]) == l:
                        entry.positions.append(j)
            for r in st.best_order():
                if is_scratch(r):
                    raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a statement's type variable is not a bank node")
                entry.type_variables.append(UInt32(r))
            var key = (t_shash(self.view, self.s, st.key), k, n)
            self._end(budget)
            self.l1_entries[(i, k, n)] = entry^
            var candidates = self.l1_index.get(key).or_else(List[Int]())
            candidates.append(i)
            self.l1_index[key] = candidates^
        self.l1_shapes[shape] = count

    def _lookup(mut self, q: _Sequent, mut budget: Budget) raises Self.Failure -> Tuple[_Canonical, Int]:
        # K(q)'s π* and θ*'s order, and the first provider whose entry is (K(q), k, n), or -1. Nothing is written:
        # K(q) stays in the scratch, and each provider with K(q)'s hash has its K(o) recomputed in the same step and
        # compared with it, so a hash collision only costs work.
        var k = len(q.locals)
        var n = len(q.hyps)
        self._index_shape(k, n, budget)
        self._begin(budget)
        self._load(q)
        var st = produce_canonical(self.view, self.s, self.sig)
        var kq = st.key
        var pi = st.best_locals()
        var order = List[UInt32]()
        for t in st.best_order():
            if is_scratch(t):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a sequent's type variable is not a bank node")
            order.append(UInt32(t))
        var found = -1
        var candidates = self.l1_index.get((t_shash(self.view, self.s, kq), k, n))
        if candidates:
            for i in candidates.value():
                if self._provider_canonical(i, k, n)[0].key == kq:
                    found = i
                    break
        self._end(budget)
        return (_Canonical(UInt32.MAX, pi^, order^), found)

    def closure_local_order(mut self, proof: UInt64, mut budget: Budget) raises Self.Failure -> ClosureLocalOrder:
        """The canonical closure of a committed sequent row's sequent, with the leaf and renaming that give it.

        A `Proven` declared by `theorem` from this proof states `K(s)`. Its
        instance from the proof's own sequent takes the quantifiers in the
        order π* and the antecedents in the order σ* (Theorem Q-3b), not in
        binding order and structural order. Charged like the theory pass's check.

        Args:
            proof: A committed sequent row.
            budget: Charged.

        Returns:
            `K(s)`, π*, σ* and θ*'s order.

        Raises:
            Self.Failure: For locals off one chain or hypotheses with one closed form; what the engine or the view raises.
        """
        self._begin(budget)
        var p = UInt32(proof)
        var hyps = List[UInt32]()
        var h = self.view.proof_hyps(p)
        for i in range(Int(self.view.hset_count(h))):
            hyps.append(self.view.hset_item(h, UInt32(i)))
        var locals = List[UInt64]()
        var deps = self.view.proof_deps(p)
        for i in range(Int(self.view.dset_count(deps))):
            var item = self.view.dset_item(deps, UInt32(i))
            if dep_tag(item) == DEP_LOCAL:
                locals.append(item)
        self._load(_Sequent(self.view.proof_conclusion(p), hyps^, locals^))
        var st = produce_canonical(self.view, self.s, self.sig)
        var key = self._intern(st.key, budget).index
        var sigma = List[UInt32]()
        for r in st.best_hyps():
            sigma.append(UInt32(r))
        var order = List[UInt32]()
        for t in st.best_order():
            if is_scratch(t):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a sequent's type variable is not a bank node")
            order.append(UInt32(t))
        var pi = st.best_locals()
        self._end(budget)
        return ClosureLocalOrder(key, pi^, sigma^, order^)

    def holds_variable(self, name: UInt64, type: UInt64) -> Bool:
        """Whether the variable cache holds a local for a name and a type (D10).

        Args:
            name: The name, a `POOL` row.
            type: The type.

        Returns:
            True when `variable(name, type)` would return a cached local.
        """
        return (name, type) in self.locals

    def _accepted(mut self, statement: UInt32, q: _Sequent, mut budget: Budget) raises Self.Failure -> Bool:
        # Whether a `use` row of the statement concludes q itself (Definition Q-2).
        self._begin(budget)
        self._load(q)
        if len(q.hyps) == 0 and len(q.locals) == 0:
            # A declaration row rebuilds a closed recorded sequent for the current signature (`conclusion`), as
            # acceptance reads the statement: one declared before an ACU declaration that rewrites it stays citable.
            self.s.out_conclusion = rebuild(self.view, self.s, self.sig, self.s.out_conclusion)
        var ok = produce_accepts(self.view, self.s, self.sig, Ref(statement))
        self._end(budget)
        return ok

    def _resolve(mut self, q: _Sequent, c: _Canonical, i: Int, mut budget: Budget) raises Self.Failure -> UInt64:
        # The row concluding q from provider i (Proposition Q-3f): `use d` on q when the statement accepts q;
        # otherwise `use d` on o = o_{k,n}(t) over the top, then `inst` with θ = θ_q⁻¹∘θ_o and ρ(u_{π_o(j)}) = ℓ_{π_q(j)}.
        var packed = self.providers[i]
        var rule = UInt8(packed >> 48)
        var part = UInt32((packed >> 32) & 0xFFFF)
        var d = UInt32(packed & 0xFFFF_FFFF)
        var statement = UInt32(self.provider_statements[i])
        var key = Int(d) | (Int(part) << 32) if rule == 0x14 or rule == 0x15 else Int(d)
        if self._accepted(statement, q, budget):
            self.sequents[key] = q.copy()
            return UInt64(self.nd_row(rule, [UInt64(d), UInt64(part)], budget))
        var k = len(q.locals)
        var n = len(q.hyps)
        var entry = self.l1_entries[(i, k, n)]
        ref positions = entry.positions
        ref tvars = entry.type_variables
        var opened = self._open(statement, k, n, self.top, budget)
        var o = opened[0].copy()
        if k > 0:
            # The rows lie at u_k's frame, which has an entry: the chain's new top and anchor, as `variable` moves them.
            self.top = opened[1]
            self.anchor = self.top
        self.sequents[key] = o.copy()
        var row = self.nd_row(rule, [UInt64(d), UInt64(part)], budget)
        # The opened locals in binder order: o's locals are sorted by id, which is their order of fixing.
        var us = List[UInt64]()
        for item in o.locals:
            us.append(UInt64(dep_id(item)))
        var ops: List[UInt64] = [UInt64(row)]
        var types = List[UInt64]()
        for j in range(len(tvars)):
            if tvars[j] != c.order[j]:
                types.append(UInt64(tvars[j]))
                types.append(UInt64(c.order[j]))
        ops.append(UInt64(len(types) // 2))
        ops.extend(types^)
        ops.append(UInt64(k))
        for j in range(k):
            ops.append(us[positions[j]])
            ops.append(self.variable_term(UInt64(c.pi[j]), budget))
        var inst = self.nd_row(0x0A, ops, budget)
        # Proposition Q-3f: the inst row concludes q itself. Anything else is the engine's fault.
        var view = self.w[].view()
        var p = view.proof(ProofId(inst))
        var got = List[UInt32]()
        for j in range(Int(view.hset_count(p.hyps))):
            got.append(view.hset_item(p.hyps, j).index)
        sort(got)
        var same = p.conclusion.index == q.conclusion and len(got) == len(q.hyps)
        if same:
            for j in range(len(got)):
                if got[j] != q.hyps[j]:
                    same = False
        if not same:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "internal: resolve_axiom's inst row concludes another sequent than the article axiom's")
        return UInt64(inst)

    def resolve_axiom(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """Prove an article axiom `Γ ⊢ φ` from a provider of its canonical closure, declaring nothing (Rule L1).

        The provider is the first declaration whose statement `t` has an index
        entry `(K(o_{k,n}(t)), k, n)` equal to `(K(q), k, n)` for `q = Γ ⊢ φ`
        (Definition Q-3d): an axiom or a `Proven`, cited by an `axiom` row, or
        a definition's, type definition's or specification's fact, cited by its
        definitional row `[d, part]` (Definition Q-17). When `t` accepts `q`
        (Definition Q-2), that row concludes `q`. Otherwise the engine fixes
        `u₁, …, u_k` over the top under the reserved names `·open·i`, the row
        concludes `o_{k,n}(t)`, and an `inst` row maps it onto `q`
        (Proposition Q-3f). The rows are committed here.

        Args:
            hypotheses: Γ.
            conclusion: φ.
            budget: Charged.

        Returns:
            The proof row concluding `Γ ⊢ φ`, or `UInt64.MAX` when no provider states its canonical closure.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        self._begin(budget)
        var q = self._sequent(hypotheses, conclusion)
        self._end(budget)
        var found = self._lookup(q, budget)
        if found[1] < 0:
            return UInt64.MAX
        return self._resolve(q, found[0], found[1], budget)

    def statement_provided(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises Self.Failure -> Bool:
        """Whether a provider already states the canonical closure of `Γ ⊢ φ` (Rule L1).

        An article theorem whose statement is provided declares nothing: the
        producer commits no `thm` row, and its proof rows stay checked and
        unreferenced.

        Args:
            hypotheses: Γ.
            conclusion: φ.
            budget: Charged.

        Returns:
            True when the key `(K(q), k, n)` has a provider.

        Raises:
            Self.Failure: What the engine or the view raises.
        """
        self._begin(budget)
        var q = self._sequent(hypotheses, conclusion)
        self._end(budget)
        return self._lookup(q, budget)[1] >= 0

    def statement_provider(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64,
                           mut budget: Budget) raises Self.Failure -> Optional[Tuple[UInt32, UInt32]]:
        """The provider of the canonical closure of `Γ ⊢ φ` (Rule L1): its declaration and part, or None.

        As `statement_provided`, but naming the provider, for a name a
        source gives the statement (ST6.5 version 6).

        Args:
            hypotheses: Γ.
            conclusion: φ.
            budget: Charged.

        Returns:
            The declaration and part of the first provider of the key, or None when none provides it.

        Raises:
            Self.Failure: What the engine or the view raises.
        """
        self._begin(budget)
        var q = self._sequent(hypotheses, conclusion)
        self._end(budget)
        var i = self._lookup(q, budget)[1]
        if i < 0:
            return None
        var packed = self.providers[i]
        return Optional((UInt32(packed & 0xFFFF_FFFF), UInt32((packed >> 32) & 0xFFFF)))

    def axiom(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises Self.Failure -> DeclId:
        """An axiom stating the canonical closure `K(q)` of `q = Γ ⊢ φ`, or the axiom already stating it.

        Axioms are deduplicated by `(K(q), k, n)` (Rule L1). The statement's
        parameters are its type variables in first-occurrence order; with 1 to
        `PERMUTED` of them it is in key form (Theorem Q-3e(1)). Its `axiom`
        row concludes `Γ ⊢ φ` only when the statement accepts it:
        `resolve_axiom` proves `Γ ⊢ φ` from it in every case.

        Args:
            hypotheses: Γ.
            conclusion: φ.
            budget: Charged.

        Returns:
            The axiom; the row is part 0 of it.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        self._begin(budget)
        var q = self._sequent(hypotheses, conclusion)
        self._end(budget)
        var c = self._canonical_of(q, budget)
        var akey = _axiom_key(c.key, len(q.locals), len(q.hyps))
        var found = self.axioms.get(akey)
        var d: UInt32
        if found:
            d = UInt32(found.value())
        else:
            self._begin(budget)
            var params = self._params(Ref(c.key))
            self._end(budget)
            var ops: List[UInt32] = [self._synthetic("judgment.axiom.", budget), c.key, UInt32(len(params))]
            ops.extend(params.copy())
            d = self._declare(DECL_AXIOM, ops, budget).index
            self.axioms[akey] = Int(d)
            self._provide(c.key, 0x10, d, 0, budget)
        self.sequents[Int(d)] = q^
        return DeclId(d)

    def term_type(mut self, term: UInt64, mut budget: Budget, signature: UInt32 = NONE) raises Self.Failure -> UInt64:
        """The type of a term the engine built, for an authoring session that refuses an ill-typed one when it is
        built.

        Args:
            term: A node of the writer's view.
            budget: Charged the fact's derivation, as the checker charges it.
            signature: Optional canonical signature for a captured proof. Defaults to the current signature.

        Returns:
            Its type's node.

        Raises:
            Self.Failure: When the term is ill-typed or not bound-closed; what the view or the writer raises.
        """
        self._begin(budget)
        var sig = self.sig if signature == NONE else signature
        var info = term_info(self.view, self.s, sig, Ref(term))
        self._end(budget)
        if info.type == NO_REF:
            # An ill-typed term has no type: the derivation was charged above.
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "an ill-typed term")
        return UInt64(self._intern(info.type, budget).index)

    def axiom_named(mut self, name: UInt64, statement: UInt64, mut budget: Budget) raises Self.Failure -> DeclId:
        """A named axiom stating a closed proposition, for a foundation whose identities include the name.

        Its parameters are the statement's type variables in order of first
        occurrence (Definition S-3), not key form; its row `[d, 0]`
        concludes `∅ ⊢ φ`. An article axiom stating the same proposition
        later reuses it, as it reuses any axiom of the producer's.

        Args:
            name: The axiom's name, a `POOL` row.
            statement: φ, closed.
            budget: Charged.

        Returns:
            The axiom.

        Raises:
            Self.Failure: When φ is not a closed proposition; what the engine, the view or the writer raises.
        """
        self._begin(budget)
        var info = term_info(self.view, self.s, self.sig, Ref(statement))
        if info.type != Ref(self.core.prop) or dset_count(self.view, self.s, info.locals) != 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a named axiom states a closed proposition")
        var params = self._params(Ref(statement))
        self._end(budget)
        # The key before the declaration: declaring moves the writer past this engine's view.
        var akey = self._closed_axiom_key(UInt32(statement), budget)
        var ops: List[UInt32] = [UInt32(name), UInt32(statement), UInt32(len(params))]
        ops.extend(params.copy())
        var d = self._declare(DECL_AXIOM, ops, budget)
        if akey not in self.axioms:
            self.axioms[akey] = Int(d.index)
        self._provide(UInt32(statement), 0x10, d.index, 0, budget)
        self.sequents[Int(d.index)] = _Sequent(UInt32(statement), List[UInt32](), List[UInt64]())
        return d

    def proven(mut self, name: UInt64, statement: UInt64, proof: UInt64, mut budget: Budget) raises Self.Failure -> Tuple[DeclId, UInt32]:
        """A named `Proven` declaration of a committed proof of `∅ ⊢ φ`, as `theorem` declares one.

        With 1 to `PERMUTED` type variables it is in key form under the
        given name (Definition I-5), and an `inst` row may be its proof.
        A natural-deduction proof qualifies when it is closed (Definition
        LC-21(2)).

        Args:
            name: The declaration's name, a `POOL` row.
            statement: φ: the proof's conclusion.
            proof: The committed proof row, without hypotheses.
            budget: Charged.

        Returns:
            The declaration, and the proof row its `thm` row must cite.

        Raises:
            Self.Failure: When the proof concludes another proposition or has hypotheses; what `theorem` raises.
        """
        return self.theorem(proof, List[UInt64](), statement, budget, name=name)

    def theorem(mut self, proof: UInt64, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget,
                name: UInt64 = UInt64.MAX) raises Self.Failure -> Tuple[DeclId, UInt32]:
        """A `Proven` declaration of the canonical closure `K(s)` of a committed proof's sequent, which must be `Γ ⊢ φ`.

        Its parameters are the statement's type variables in first-occurrence
        order (Definition S-3). With 1 to `PERMUTED` of them the statement is in
        key form (Definition I-5, Theorem Q-3e(1)), as ST1.4 writes a keyed
        theorem. The declaration cites the proof itself: `K` does not depend on
        the names of the sequent's locals or type variables (Theorem Q-3a). A
        `thm` row citing it is a `use` with `V = Γ = ∅` (Definition Q-17): it
        concludes `∅ ⊢ K(s)`, closed, not the proof's own sequent.

        Args:
            proof: The committed proof row.
            hypotheses: Γ as the article states it.
            conclusion: φ as the article states it.
            budget: Charged.
            name: The declaration's name, a `POOL` row; by default a synthetic `judgment.thm.<n>`.

        Returns:
            The declaration, and the proof row its `thm` row must cite.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        self._begin(budget)
        var p = UInt32(proof)
        if self.view.proof_conclusion(p) != UInt32(conclusion):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "thm states another conclusion than its proof's")
        var h = self.view.proof_hyps(p)
        if Int(self.view.hset_count(h)) != len(hypotheses):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "thm states other hypotheses than its proof's")
        for x in hypotheses:
            var present = False
            for i in range(Int(self.view.hset_count(h))):
                if self.view.hset_item(h, UInt32(i)) == UInt32(x):
                    present = True
            if not present:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "thm states other hypotheses than its proof's")
        var hyps = List[UInt32]()
        for i in range(Int(self.view.hset_count(h))):
            hyps.append(self.view.hset_item(h, UInt32(i)))
        var locals = List[UInt64]()
        var deps = self.view.proof_deps(p)
        for i in range(Int(self.view.dset_count(deps))):
            var item = self.view.dset_item(deps, UInt32(i))
            if dep_tag(item) == DEP_LOCAL:
                locals.append(item)
        # K(s) is in key form for 1 to PERMUTED type variables (Theorem Q-3e(1)); its parameters are its type
        # variables in first-occurrence order (Definition S-3), as ST1.4 writes a keyed theorem. `_proven` compares
        # the statement with K of the proof's own sequent, so the proof is cited as it is (Theorem Q-3a).
        var closure = self._canonical(_Sequent(UInt32(conclusion), hyps^, locals^))
        var statement = self._intern(closure, budget)
        # The parameters may be scratch nodes (the key's ?i): interned by their full references.
        var params = List[UInt32]()
        var first = len(self.s.words)
        var m = type_params(self.view, self.s, closure)
        for i in range(m):
            params.append(self._intern(Ref(self.s.words[first + i]), budget).index)
        self.s.words.shrink(first)
        self._end(budget)
        var cited = p
        var decl_name = self._synthetic("judgment.thm.", budget) if name == UInt64.MAX else UInt32(name)
        var decl_ops: List[UInt32] = [decl_name, statement.index, UInt32(len(params))]
        decl_ops.extend(params.copy())
        decl_ops.append(cited)
        var d = self._declare(DECL_PROVEN, decl_ops, budget)
        self.sequents[Int(d.index)] = _Sequent(statement.index, List[UInt32](), List[UInt64]())
        self._provide(statement.index, 0x10, d.index, 0, budget)
        return (d, cited)

    def define_constant(mut self, name: UInt64, term: UInt64, mut budget: Budget, transparent: Bool = False) raises Self.Failure -> DeclId:
        """A definition `c := t` at the type of `t`, opaque unless asked; its row concludes `∅ ⊢ Eq(c[ᾱ_c], t)`.

        Args:
            name: The name, a `POOL` row.
            term: The closed body.
            budget: Charged.
            transparent: Whether `convert` may unfold it (operand 3 is 1, K1.3); an article's definitions are opaque.

        Returns:
            The definition; its row is part 0 of it.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        self._begin(budget)
        var info = term_info(self.view, self.s, self.sig, Ref(term))
        if info.type == NO_REF or dset_count(self.view, self.s, info.locals) != 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConst needs a closed, well-typed term")
        # σ may be a scratch node; the scratch is reset before the equation is built, so it is interned now.
        var sigma = Ref(self._intern(info.type, budget).index)
        var params = self._params(info.type)
        for i in range(len(params)):
            params[i] = self._intern(Ref(params[i]), budget).index
        self._end(budget)
        var ops: List[UInt32] = [UInt32(name), UInt32(sigma), UInt32(term), UInt32(1) if transparent else UInt32(0),
                                 UInt32(len(params))]
        ops.extend(params.copy())
        var d = self._declare(DECL_DEFINITION, ops, budget)
        var h = self.w[].register_head(
            Span(self._head_name("const:", name)), UInt32(len(params)), True, PAYLOAD_NONE, 0, False, 0, d, budget,
            kind=K_CONSTANT,
        )
        self.constants[Int(name)] = Int(h.index)
        self._definition_sequent(d.index, budget)
        return d

    def claim(mut self, p: UInt32, mut budget: Budget) raises Self.Failure -> NodeId:
        """A proof row's claim, as a natural-deduction row reads it as a premise (Definition LC-21(1)), interned: a
        natural-deduction row's conclusion, or the closure of a sequent row's stored sequent (Definition Q-3: ⇒ over
        its hypotheses, ∀ over the locals of its dependency set), built as the checker builds it.

        Args:
            p: A proof row.
            budget: Charged.

        Returns:
            The claim's node.

        Raises:
            Self.Failure: What the engine, the view or the writer raises.
        """
        self.view = self._producing(self.w[].view())
        var view = self.w[].view()
        var row = view.proof(ProofId(p))
        if row.rule >= RULE_FIRST_AUTHORING:
            return row.conclusion
        var hyps = List[UInt32]()
        for i in range(view.hset_count(row.hyps)):
            hyps.append(view.hset_item(row.hyps, i).index)
        var locals = List[UInt64]()
        for i in range(view.dset_count(row.deps)):
            var item = view.dset_item(row.deps, i)
            if dep_tag(item) == DEP_LOCAL:
                locals.append(item)
        self._begin(budget)
        var closure = self._intern(self._closure(_Sequent(row.conclusion.index, hyps^, locals^)), budget)
        self._end(budget)
        return closure

    def provided_statement(mut self, d: UInt32, mut budget: Budget, part: UInt32 = 0) raises Self.Failure -> NodeId:
        """The key (Definition I-5) of the statement a declaration's row at a part concludes, closed, as a bank node.

        At part 0 a `Proven`'s or an `Axiom`'s statement, a Definition's
        equation `Eq(c[ᾱ_c], t)` (Definition L-1), or an instance
        definition's `Eq(c[τ̄], t)` (K2.7); a type definition's facts at
        parts 3 and 4, `∀a. abs(rep a) = a` and `∀r. P r = (rep(abs r) = r)`,
        the closures of what its rows `[d, 3]` and `[d, 4]` conclude (Definition
        Q-17); a specification's fact `φ[c̄/v̄]` at part k + 1. Keyed in this
        engine's signature theory and interned, so that a library writer can
        serialize it for its statement identity (Definition I-6). Interning
        is deterministic and adds no row any declaration or proof reaches.

        Args:
            d: A visible declaration of one of those kinds.
            budget: Charged.
            part: The part.

        Returns:
            The key's node.

        Raises:
            Self.Failure: For another kind of declaration or part; what the engine, the view or the writer raises.
        """
        self.view = self._producing(self.w[].view())
        var kind = self.view.decl_kind(d)
        var statement: Ref
        if part == 0 and (kind == DECL_PROVEN or kind == DECL_AXIOM):
            statement = Ref(self.view.decl_operand(d, 1))
        elif part == 0 and kind == DECL_DEFINITION:
            if Int(d) not in self.sequents:
                self._definition_sequent(d, budget)
            statement = Ref(self.sequents[Int(d)].conclusion)
        elif part == 0 and kind == DECL_INSTANCE_DEFINITION:
            var eq = Ref(self._instance_equation(d, budget))
            self._begin(budget)
            var key_i = statement_key(self.view, self.s, self.sig, eq)
            var node_i = self._intern(key_i.node, budget)
            self._end(budget)
            return node_i
        elif (kind == DECL_TYPE_DEFINITION and (part == 3 or part == 4)) or (
            kind == DECL_SPECIFICATION and part == self.view.decl_operand(d, 0) + 1
        ):
            self._begin(budget)
            var fact = type_definition_fact(self.view, self.s, self.sig, d, part) if kind == DECL_TYPE_DEFINITION else specification_fact(
                self.view, self.s, self.sig, d, part
            )
            var key_f = statement_key(self.view, self.s, self.sig, fact)
            var node_f = self._intern(key_f.node, budget)
            self._end(budget)
            return node_f
        else:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "no statement this engine keys at that part of that declaration")
        self._begin(budget)
        var key = statement_key(self.view, self.s, self.sig, statement)
        var node = self._intern(key.node, budget)
        self._end(budget)
        return node

    def statement_type_variables(mut self, d: UInt32, mut budget: Budget, part: UInt32 = 0) raises Self.Failure -> List[UInt32]:
        """The type variables of the statement a declaration provides at a part, as it states them, by their key
        positions (Definition I-5): the order an alias names them in (Definition L-3).

        A read: the statement is built in scratch and keyed there, so the
        writer gains no row and no provider is registered (Rule L1).

        Args:
            d: A visible declaration of a kind `provided_statement` keys.
            budget: Charged.
            part: The part.

        Returns:
            The statement's type-variable nodes; position i is the one the key renames to `?i`.

        Raises:
            Self.Failure: For another kind of declaration or part; what the engine or the view raises.
        """
        self.view = self._producing(self.w[].view())
        var kind = self.view.decl_kind(d)
        if not ((part == 0 and (kind == DECL_PROVEN or kind == DECL_AXIOM or kind == DECL_DEFINITION
                                or kind == DECL_INSTANCE_DEFINITION))
                or (kind == DECL_TYPE_DEFINITION and (part == 3 or part == 4))
                or (kind == DECL_SPECIFICATION and part == self.view.decl_operand(d, 0) + 1)):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "no statement this engine keys at that part of that declaration")
        var out = List[UInt32]()
        self._begin(budget)
        var statement: Ref
        if kind == DECL_PROVEN or kind == DECL_AXIOM:
            statement = Ref(self.view.decl_operand(d, 1))
        elif kind == DECL_DEFINITION:
            statement = self._definition_equation(d)
        elif kind == DECL_INSTANCE_DEFINITION:
            statement = self._instance_equation_ref(d)
        elif kind == DECL_TYPE_DEFINITION:
            statement = type_definition_fact(self.view, self.s, self.sig, d, part)
        else:
            statement = specification_fact(self.view, self.s, self.sig, d, part)
        var key = statement_key(self.view, self.s, self.sig, statement)
        for i in range(key.count):
            var v = UInt64(self.s.words[key.order_start + i])
            if v & SCRATCH_BIT != 0:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a statement's type variable is not a bank node")
            out.append(UInt32(v))
        self._end(budget)
        return out^

    def _definition_equation(mut self, d: UInt32) raises Self.Failure -> Ref:
        # Inside _begin/_end: Eq(c[ᾱ_c], t) for a definition (`STRN*T;`), in scratch, not interned.
        var h = self.view.decl_head(d)
        if h == NONE or self.view.decl_kind(d) != DECL_DEFINITION:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a definition's theorem needs a Definition declaration with a head")
        var sigma = Ref(self.view.decl_operand(d, 1))
        var term = Ref(self.view.decl_operand(d, 2))
        var at = len(self.s.refs)
        for i in range(Int(self.view.decl_operand(d, 4))):
            self.s.refs.append(Ref(self.view.decl_operand(d, UInt32(5 + i))))
        var c = make_spine(self.view, self.s, self.sig, h, at)
        at = len(self.s.refs)
        self.s.refs.append(sigma)
        self.s.refs.append(c)
        self.s.refs.append(term)
        return make_spine(self.view, self.s, self.sig, self.core.eq, at)

    def _definition_sequent(mut self, d: UInt32, mut budget: Budget) raises Self.Failure:
        # ∅ ⊢ Eq(c[ᾱ_c], t) for a definition (`STRN*T;`): the sequent its `defineConst` row concludes (Q-17).
        self._begin(budget)
        var eq = self._intern(self._definition_equation(d), budget)
        self._end(budget)
        self.sequents[Int(d)] = _Sequent(eq.index, List[UInt32](), List[UInt64]())
        self._provide(eq.index, 0x12, d, 0, budget)

    def _instance_equation(mut self, d: UInt32, mut budget: Budget) raises Self.Failure -> UInt32:
        # ∅ ⊢ Eq(c[τ̄], t) for an instance definition (Definition Y-3), interned: what its row concludes.
        self._begin(budget)
        var eq = self._intern(self._instance_equation_ref(d), budget)
        self._end(budget)
        return eq.index

    def _instance_equation_ref(mut self, d: UInt32) raises Self.Failure -> Ref:
        # Inside _begin/_end: Eq(c[τ̄], t) for an instance definition, in scratch, not interned.
        var c = self.view.decl_operand(d, 0)
        var h = self.view.decl_head(c)
        var n = Int(self.view.decl_operand(d, 1))
        var at = len(self.s.refs)
        for i in range(n):
            self.s.refs.append(Ref(self.view.decl_operand(d, UInt32(2 + i))))
        var instance = make_spine(self.view, self.s, self.sig, h, at)
        var sigma = constant_type(self.view, self.s, c, instance)
        at = len(self.s.refs)
        self.s.refs.append(sigma)
        self.s.refs.append(instance)
        self.s.refs.append(Ref(self.view.decl_operand(d, UInt32(2 + n))))
        return make_spine(self.view, self.s, self.sig, self.core.eq, at)

    def declare_class(mut self, name: UInt64, superclasses: Span[UInt64, _], parameters: Span[UInt64, _], axiom: UInt64,
                      mut budget: Budget) raises Self.Failure -> DeclId:
        """Declare a class (K2.8, `S*D;*D;R`) with its sort atom (part 0) and its predicate `of_class_c` (part 1).

        The article name `class.<name>` resolves to the predicate from then
        on, for `constTerm` and `definitionThm`.

        Args:
            name: The name, a `POOL` row.
            superclasses: Classes.
            parameters: Overloaded constants' heads.
            axiom: The axiom A(α), a closed proposition.
            budget: Charged.

        Returns:
            The class.

        Raises:
            Self.Failure: What the engine or the writer raises.
        """
        self.view = self._producing(self.w[].view())
        var ops: List[UInt32] = [UInt32(name), UInt32(len(superclasses))]
        for c in superclasses:
            ops.append(UInt32(c))
        ops.append(UInt32(len(parameters)))
        for o in parameters:
            ops.append(self.view.head_decl(UInt32(o)))
        ops.append(UInt32(axiom))
        var d = self._declare(DECL_CLASS, ops, budget)
        _ = self.w[].register_head(Span(self._head_name("class:", name)), 0, False, PAYLOAD_NONE, 0, False, 0, d, budget,
                                   kind=K_CLASS)
        # The predicate's head is named `const:class.<name>`, after its definition `class.<name>` (Definition Y-8): head
        # names enter structural hashes, so the structural order and with it statement keys depend on it (T1.6,
        # Definition I-5).
        var pred = self.w[].register_head(Span(self._head_name("const:class.", name)), 1, True, PAYLOAD_NONE, 0, False, 0, d,
                                          budget, kind=K_CONSTANT, part=1)
        var mapped = self._head_name("class.", name)
        self.constants[Int(self.w[].intern_bytes(Span(mapped), budget).index)] = Int(pred.index)
        return d

    def sort_node(mut self, classes: Span[UInt64, _], mut budget: Budget) raises Self.Failure -> UInt64:
        """The sort node of some classes: the `tvar` node with the empty name over their normalized atoms.

        Args:
            classes: Classes, in any order, possibly repeated.
            budget: Charged.

        Returns:
            Its node.

        Raises:
            Self.Failure: As `sorted_type_variable`.
        """
        var empty = self.w[].intern_bytes(Span(List[UInt8]()), budget)
        return self.sorted_type_variable(UInt64(empty.index), classes, budget)

    def witness_declaration(mut self, proof: UInt64, mut budget: Budget) raises Self.Failure -> DeclId:
        """The declaration that states a closed witness theorem `⊢ φ`: its provider, or a new `Proven` (Rule L1).

        An instance or a class relation cites a theorem of its parent by
        declaration (Definitions Y-10, Y-10a; ST6.5 retains it as an
        auxiliary `Proven`). When an axiom or a `Proven` already states the
        statement's key, that declaration is the witness.

        Args:
            proof: A committed proof row concluding `⊢ φ`.
            budget: Charged.

        Returns:
            The witness.

        Raises:
            Self.Failure: When the key's provider is a definitional part, not an axiom or a `Proven`; what `theorem` raises.
        """
        return self.named_witness(proof, budget)

    def named_witness(mut self, proof: UInt64, mut budget: Budget, name: UInt64 = UInt64.MAX) raises Self.Failure -> DeclId:
        """`witness_declaration` with a name for a new `Proven`: the provider of `⊢ φ`'s key, or a new theorem (Rule L1).

        Every witness a declaration cites goes through here (a type
        definition's, a specification's, an instance's or a class
        relation's), so a witness never restates an earlier provider: a
        library leaves a restatement out (Rule L1), and a declaration citing
        it would then cite nothing.

        Args:
            proof: A committed proof row concluding `⊢ φ`.
            budget: Charged.
            name: The new theorem's name, a `POOL` row; by default a synthetic `judgment.thm.<n>`.

        Returns:
            The witness.

        Raises:
            Self.Failure: When the key's provider is a definitional part, not an axiom or a `Proven`; what `theorem` raises.
        """
        var none = List[UInt64]()
        self.view = self._producing(self.w[].view())
        var conclusion = UInt64(self.view.proof_conclusion(UInt32(proof)))
        self._begin(budget)
        var q = self._sequent(Span(none), conclusion)
        self._end(budget)
        var i = self._lookup(q, budget)[1]
        if i >= 0:
            var packed = self.providers[i]
            var d = UInt32(packed & 0xFFFF_FFFF)
            var kind = self.view.decl_kind(d)
            if (packed >> 32) & 0xFFFF != 0 or (kind != DECL_AXIOM and kind != DECL_PROVEN):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a witness statement is provided by a definition, not by a theorem")
            return DeclId(d)
        return self.theorem(proof, Span(none), conclusion, budget, name=name)[0]

    def declare_instance(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64, witness: UInt64,
                         mut budget: Budget) raises Self.Failure -> DeclId:
        """An instance `κ :: (S̄) c` (K2.8, `D*T;DD`; Definition Y-10).

        The theory pass checks the witness's statement, the arity's
        freshness and hereditary coregularity (Lemma Y-4c).

        Args:
            operator: The type constructor's head.
            sorts: Its argument sorts, as sort nodes (`sort_node`).
            class_: The class.
            witness: The witness declaration (`witness_declaration`).
            budget: Charged.

        Returns:
            The instance.

        Raises:
            Self.Failure: For a head without a type constructor; what the writer raises.
        """
        self.view = self._producing(self.w[].view())
        var kappa = self.view.head_decl(UInt32(operator))
        if kappa == NONE:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "instance of a type operator without a declaration")
        var ops: List[UInt32] = [kappa, UInt32(len(sorts))]
        for x in sorts:
            ops.append(UInt32(x))
        ops.append(UInt32(class_))
        ops.append(UInt32(witness))
        var d = self._declare(DECL_INSTANCE, ops, budget)
        self._enter_if_canonical(d.index, budget)
        return d

    def _enter_if_canonical(mut self, d: UInt32, mut budget: Budget) raises Self.Failure:
        # After an instance or a class relation in a class-level signature: the theory after it is the signature theory
        # when the pass's closure makes it so (Definition Y-15a: relevant instances, every later class relation).
        if self.sig == self.plain:
            return
        self._begin(budget)
        var sig = signature_theory_of(self.view, self.s, self.theory)
        self._end(budget)
        if sig == self.theory:
            self._enter_signature(d, self.theory, budget)

    def arity_visible(mut self, operator: UInt64, class_: UInt64, mut budget: Budget) raises Self.Failure -> UInt32:
        """An instance `κ :: (S̄) c` visible in the current theory, for the producer's derived arities.

        Read from the bank (termbank's class summary of `κ`'s instances, and
        the theory pass's visibility, `th_includes` of the current theory and
        the instance's after-theory), never from producer memory.

        Args:
            operator: The type constructor's head.
            class_: The class.
            budget: Charged.

        Returns:
            The first such instance in commit order, or `NONE`.

        Raises:
            Self.Failure: For a head without a type constructor; what the view raises.
        """
        self._begin(budget)
        var kappa = self.view.head_decl(UInt32(operator))
        if kappa == NONE:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "arity of a type operator without a declaration")
        var found = List[UInt32]()
        self.view.sort_declarations(DECL_INSTANCE, kappa, found)
        var out = NONE
        for x in found:
            var n = self.view.decl_operand_count(x)
            if self.view.decl_operand(x, n - 2) == UInt32(class_) and th_includes(
                    self.view, self.s, UInt64(self.theory), th_after(self.view, self.s, x)):
                out = x
                break
        self._end(budget)
        return out

    def instance_coregular(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64,
                           weakest: Span[UInt64, _], mut budget: Budget) raises Self.Failure -> Bool:
        """Advisory, for the producer: whether `κ :: (S̄) c` declared now would pass Lemma Y-4c's items.

        Decided as the theory pass decides them (`sorts.instance_items_hold`),
        against the instances of `κ` visible in the current theory, with the
        candidate's domain given as classes, so nothing is interned. It writes
        nothing to the bank or the theory. A visible instance in `c` itself
        is not an item: the theory pass refuses a second arity of `κ` at `c`,
        so the caller decides that case itself (`arity_visible`). `weakest`
        names classes in which the caller declares `κ :: (∅, …, ∅)` before
        the candidate (the producer's derived universal arities); they count
        as visible instances. The theory pass still decides; this only lets
        the producer order its declarations.

        An advisory query never refuses: the theory pass owns refusals and
        their kinds. Whatever it cannot evaluate (a head without a type
        constructor, `sorts` malformed, not of `κ`'s arity or naming no class,
        a class operand that is no class, a malformed instance of `κ`) it
        answers `True`, no conflict: the producer declares the instance at
        once, and the theory pass refuses it with its own kind. Only `LIMIT`
        and `STORAGE` are raised.

        Args:
            operator: `κ`'s head.
            sorts: The domain, each argument sort as its class count followed by its class declarations.
            class_: The class declaration.
            weakest: Classes of arities `κ :: (∅, …, ∅)` declared before the candidate.
            budget: Charged: the instances of `κ` and the class walks.

        Returns:
            Whether every item of the candidate's pairs would hold; `True` for whatever it cannot evaluate.

        Raises:
            Self.Failure: `LIMIT`; `STORAGE`.
        """
        self._begin(budget)
        var holds = True
        try:
            holds = self._instance_coregular(operator, sorts, class_, weakest)
        except f:
            if f.kind == RefusalKind.LIMIT or f.kind == RefusalKind.STORAGE:
                self._end(budget)
                raise f
        self._end(budget)
        return holds

    def _instance_coregular(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64,
                            weakest: Span[UInt64, _]) raises CheckFail -> Bool:
        # `instance_coregular`'s answer, `True` for what it cannot evaluate; a malformed bank row raises.
        var kappa = self.view.head_decl(UInt32(operator))
        if kappa == NONE:
            return True
        var kind = self.view.decl_kind(kappa)
        if kind != DECL_TYPE_CONSTRUCTOR and kind != DECL_TYPE_DEFINITION:
            return True
        if self.view.decl_kind(UInt32(class_)) != DECL_CLASS:
            return True
        var dom = List[List[UInt32]]()
        var i = 0
        while i < len(sorts):
            var n = Int(sorts[i])
            if i + 1 + n > len(sorts):
                return True
            var classes = List[UInt32]()
            for k in range(n):
                var c = UInt32(sorts[i + 1 + k])
                if self.view.decl_kind(c) != DECL_CLASS:
                    return True
                classes.append(c)
            dom.append(classes^)
            i += 1 + n
        var arity = Int(self.view.decl_operand(kappa, UInt32(3) if kind == DECL_TYPE_DEFINITION else UInt32(1)))
        if len(dom) != arity:
            return True
        var weak = List[UInt32]()
        for c in weakest:
            if self.view.decl_kind(UInt32(c)) != DECL_CLASS:
                return True
            weak.append(UInt32(c))
        return instance_items_hold(self.view, self.s, UInt64(self.theory), kappa, UInt32(class_), dom, weak)

    def relation_coregular(mut self, sub: UInt64, sup: UInt64, mut budget: Budget) raises Self.Failure -> Bool:
        """Advisory, for the producer: whether a class relation `sub ≤ sup` declared now would pass (Definition Y-10a).

        Decided as the theory pass decides it (`sorts.relation_items_hold`):
        acyclic, and every Lemma Y-4c item with the new edge on a path holds,
        for every pair of visible instances of every `κ`, in the current
        theory with the edge. It writes nothing to the bank or the theory.
        The theory pass still decides.

        An advisory query never refuses. Whatever it cannot evaluate (an
        operand that is no class, a malformed instance) it answers `False`:
        the producer then leaves the relation where the article puts it, and
        the theory pass judges it there. Only `LIMIT` and `STORAGE` are
        raised.

        Args:
            sub: The subclass's declaration.
            sup: The superclass's declaration.
            budget: Charged: every visible instance and the class walks.

        Returns:
            Whether the relation would be acyclic and coregular; `False` for whatever it cannot evaluate.

        Raises:
            Self.Failure: `LIMIT`; `STORAGE`.
        """
        self._begin(budget)
        var holds = False
        try:
            if (self.view.decl_kind(UInt32(sub)) == DECL_CLASS and self.view.decl_kind(UInt32(sup)) == DECL_CLASS):
                holds = relation_items_hold(self.view, self.s, UInt64(self.theory), UInt32(sub), UInt32(sup))
        except f:
            if f.kind == RefusalKind.LIMIT or f.kind == RefusalKind.STORAGE:
                self._end(budget)
                raise f
            holds = False
        self._end(budget)
        return holds

    def class_relation(mut self, sub: UInt64, sup: UInt64, witness: UInt64, mut budget: Budget) raises Self.Failure -> DeclId:
        """A later class relation `c ≤ d` (K2.8, `DDD`; Definition Y-10a).

        The theory pass checks the witness's statement, acyclicity and the
        recheck of coregularity.

        Args:
            sub: The subclass c.
            sup: The superclass d.
            witness: The witness declaration (`witness_declaration`).
            budget: Charged.

        Returns:
            The relation.

        Raises:
            Self.Failure: What the writer raises.
        """
        var d = self._declare(DECL_CLASS_RELATION, [UInt32(sub), UInt32(sup), UInt32(witness)], budget)
        self._enter_if_canonical(d.index, budget)
        return d

    def definition_theorem(mut self, constant: UInt64, mut budget: Budget) raises Self.Failure -> Tuple[DeclId, UInt32]:
        """The defining theorem of a visible definition, for the article's `definitionThm`.

        The producer commits it as the definition's `defineConst` row,
        `[d, 0]`, concluding `∅ ⊢ Eq(c[ᾱ_c], t)` (Definition Q-17). Any
        visible Definition qualifies, not only one this engine declared;
        a class predicate does not yet, as no class is declared.

        Args:
            constant: A constant handle (its head).
            budget: Charged.

        Returns:
            The Definition and the part its row concludes: 0, or 1 for a class's predicate (Definition Y-8).

        Raises:
            Self.Failure: For an unknown constant or one that is not a Definition's or a class predicate; what the engine
                raises.
        """
        if constant & UNKNOWN != 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "definitionThm of an undeclared constant")
        self.view = self._producing(self.w[].view())
        var d = self.view.head_decl(UInt32(constant))
        var part = self.view.head_part(UInt32(constant))
        if d != NONE and self.view.decl_kind(d) == DECL_CLASS and part == 1:
            if Int(d) not in self.sequents:
                self._begin(budget)
                var eq = self._intern(class_statement(self.view, self.s, self.sig, d), budget)
                self._end(budget)
                self.sequents[Int(d)] = _Sequent(eq.index, List[UInt32](), List[UInt64]())
            return (DeclId(d), UInt32(1))
        if d == NONE or self.view.decl_kind(d) != DECL_DEFINITION or part != 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "definitionThm needs a Definition's constant or a class predicate")
        if Int(d) not in self.sequents:
            self._definition_sequent(d, budget)
        return (DeclId(d), UInt32(0))

    def overloaded_constant(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises Self.Failure -> UInt64:
        """Declare an overloaded constant at a type (K2.7), with its type's variables as parameters.

        Args:
            name: The name, a `POOL` row.
            type: Its type.
            budget: Charged.

        Returns:
            Its head; the name resolves to it from then on.

        Raises:
            Self.Failure: What the engine or the writer raises.
        """
        self._begin(budget)
        var params = self._params(Ref(type))
        self._end(budget)
        var ops: List[UInt32] = [UInt32(name), UInt32(type), UInt32(len(params))]
        ops.extend(params.copy())
        var d = self._declare(DECL_OVERLOADED_CONSTANT, ops, budget)
        var h = self.w[].register_head(
            Span(self._head_name("const:", name)), UInt32(len(params)), True, PAYLOAD_NONE, 0, False, 0, d, budget,
            kind=K_CONSTANT,
        )
        self.constants[Int(name)] = Int(h.index)
        return UInt64(h.index)

    def define_instance(mut self, constant: UInt64, types: Span[UInt64, _], term: UInt64,
                        mut budget: Budget) raises Self.Failure -> Tuple[DeclId, UInt32]:
        """An instance definition `c[τ̄] := t` of an overloaded constant (K2.7, Definition Y-3); its row concludes
        `∅ ⊢ Eq(c[τ̄], t)`.

        The engine checks the form: an overloaded constant, τ̄ of its arity, `t` closed of type `σ_c[τ̄]` with its
        type variables in τ̄. Orthogonality against the constant's earlier instance definitions is the theory
        pass's (K2.7). The `defineInstance` row `[d, 0]` concludes the equation (Definition Q-17).

        Args:
            constant: The overloaded constant's head.
            types: τ̄, one type per parameter, in the constant's parameter order.
            term: The body `t`, closed.
            budget: Charged.

        Returns:
            The instance definition, and 0.

        Raises:
            Self.Failure: For a constant that is not overloaded, another number of types, a body that is open, of another
                type or with a type variable not in τ̄; what the engine, the view or the writer raises.
        """
        if constant & UNKNOWN != 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineInstance of an undeclared constant")
        self._begin(budget)
        var h = UInt32(constant)
        var c = self.view.head_decl(h)
        if c == NONE or self.view.head_part(h) != 0 or self.view.decl_kind(c) != DECL_OVERLOADED_CONSTANT:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineInstance needs an overloaded constant")
        var n = len(types)
        if n != Int(self.view.decl_params(c)):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineInstance's types are not one per parameter of the constant")
        var at = len(self.s.refs)
        for t in types:
            self.s.refs.append(Ref(UInt32(t)))
        var instance = make_spine(self.view, self.s, self.sig, h, at)
        var sigma = constant_type(self.view, self.s, c, instance)
        var info = term_info(self.view, self.s, self.sig, Ref(UInt32(term)))
        if info.type != sigma:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineInstance's body is not of the instance's type")
        if dset_count(self.view, self.s, info.locals) != 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineInstance's body is not closed")
        var allowed = List[UInt32]()
        for t in types:
            allowed.extend(self._params(Ref(UInt32(t))))
        for a in self._params(Ref(UInt32(term))):
            if a not in allowed:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineInstance's body has a type variable its types lack")
        at = len(self.s.refs)
        self.s.refs.append(sigma)
        self.s.refs.append(instance)
        self.s.refs.append(Ref(UInt32(term)))
        var eq = self._intern(make_spine(self.view, self.s, self.sig, self.core.eq, at), budget).index
        self._end(budget)
        var ops: List[UInt32] = [c, UInt32(n)]
        for t in types:
            ops.append(UInt32(t))
        ops.append(UInt32(term))
        var d = self._declare(DECL_INSTANCE_DEFINITION, ops, budget)
        self.sequents[Int(d.index)] = _Sequent(eq, List[UInt32](), List[UInt64]())
        self._provide(eq, 0x16, d.index, 0, budget)
        return (d, UInt32(0))

    def _split_application(mut self, c: UInt32, mut budget: Budget) raises Self.Failure -> Tuple[Ref, UInt32]:
        # (P, t) with N(P t) = c: the application the engine built when P is a λ, else c's last term argument. P is
        # a row or a scratch node of this session: the caller interns it once it no longer reads it, since a row
        # interned now is newer than the session's view.
        var f = self.app_fun.get(Int(c))
        if f:
            if f.value() < 0:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's theorem is the result of two different applications of a λ")
            return (Ref(f.value()), UInt32(self.app_arg[Int(c)]))
        var r = Ref(c)
        var h = t_head(self.view, self.s, r)
        var n = t_arity(self.view, self.s, r)
        var kind = self.view.head_class(h)
        var first: Int
        if kind == K_APPLY:
            first = 1
        elif kind == K_CONSTANT:
            first = type_arity(self.view, self.s, h)
        else:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's theorem is not an application")
        if n <= first:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's theorem is not an application")
        var arg = t_child(self.view, self.s, r, n - 1)
        var at = len(self.s.refs)
        var pred: Ref
        if kind == K_APPLY:
            var head_fn = t_child(self.view, self.s, r, 0)
            for i in range(1, n - 1):
                self.s.refs.append(t_child(self.view, self.s, r, i))
            pred = head_fn if len(self.s.refs) == at else canonical_app(self.view, self.s, self.sig, head_fn, at)
        else:
            for i in range(n - 1):
                self.s.refs.append(t_child(self.view, self.s, r, i))
            pred = make_spine(self.view, self.s, self.sig, h, at)
        return (pred, UInt32(arg))

    def _closed_theorem(mut self, p: UInt32, what: StaticString) raises Self.Failure:
        # A proof row without hypotheses and without free locals.
        if self.view.hset_count(self.view.proof_hyps(p)) != 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, String(what, " needs a theorem without hypotheses"))
        var deps = self.view.proof_deps(p)
        for i in range(Int(self.view.dset_count(deps))):
            if dep_tag(self.view.dset_item(deps, UInt32(i))) == DEP_LOCAL:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, String(what, " needs a closed theorem"))

    def _guard_erased(mut self, pred: UInt32, sigma: UInt32, erased: List[UInt32], proof: UInt32,
                      mut budget: Budget) raises Self.Failure -> Tuple[UInt32, UInt32]:
        # A predicate that keeps the parameters β-conversion erased:
        # P' = λc:σ. P c ∧ (∀x₁:A₁. … ∀x_k:A_k. True), provably equivalent to P, and the proof of N(P' t) by ∧I from
        # the proof of N(P t) and the guard, which is a theorem (never an axiom).
        var parent = self.top
        var locals = List[UInt32]()
        for a in erased:
            var fx = self.nd_fix(parent, UInt64(self._name("·parameter", budget)), UInt64(a), budget)
            locals.append(fx[0])
            parent = fx[1]
        var g = self.nd_row(RULE_TRUTH, [UInt64(parent)], budget)
        for i in range(len(locals) - 1, -1, -1):
            g = self.nd_row(RULE_FORALL_INTRO, [UInt64(locals[i]), UInt64(g)], budget)
        var g_stmt = UInt64(self.w[].view().proof(ProofId(g)).conclusion.index)
        var prop = UInt64(self.core.prop)
        var arrow = self.type_operator(UInt64(self._name("->", budget)), budget)
        var pp_args: List[UInt64] = [prop, prop]
        var p_p: List[UInt64] = [prop, self.type_application(arrow, Span(pp_args), budget)]
        var and_type = self.type_application(arrow, Span(p_p), budget)
        var and_t = self.constant_term(self.constant(UInt64(self._name("Data.Bool./\\", budget)), budget), and_type, budget)
        var c = self.variable(UInt64(self._name("·carrier", budget)), UInt64(sigma), budget)
        var applied = self.application(UInt64(pred), self.variable_term(c, budget), budget)
        var conj = self.application(self.application(and_t, applied, budget), g_stmt, budget)
        var guarded = UInt32(self.abstraction(c, conj, budget))
        var both = self.nd_row(RULE_AND_INTRO, [UInt64(proof), UInt64(g)], budget)
        return (guarded, both)

    def define_type_operator(mut self, name: UInt64, abs: UInt64, rep: UInt64, parameters: Span[UInt64, _],
                             proof: UInt64, mut budget: Budget, witness_name: UInt64 = UInt64.MAX,
                             predicate: UInt64 = UInt64.MAX, argument: UInt64 = UInt64.MAX,
                             sorted: Bool = False) raises Self.Failure -> Tuple[DeclId, UInt32]:
        """A type definition (K2.6, Definition Y-1) from the article's `⊢ P t`, with its witness `⊢ ∃x:σ. P x`.

        The witness is derived off the chain and declared `Proven`: fix
        `q : Prop`, assume `∀x. P x → q`, take its instance at `t`, apply it
        to the theorem, discharge, generalize `q`, and `convert` the result
        to `∃x:σ. P x` by unfolding `core.exists`. With 1 to `PERMUTED`
        type variables the witness is in key form (Definition I-5); the
        type definition keeps its declared predicate and parameters.
        Its type constructor, `abs` and `rep` are parts 0, 1 and 2, and its
        two theorems parts 3 and 4, which the producer's rows `[d, 3]` and
        `[d, 4]` conclude.

        Args:
            name: The type operator's name, a `POOL` row.
            abs: `abs`'s name.
            rep: `rep`'s name.
            parameters: The type variables' names, in the type operator's argument order.
            proof: The committed proof of `⊢ P t`, closed.
            budget: Charged.
            witness_name: The witness's name, a `POOL` row; by default a synthetic `judgment.thm.<n>`.
            predicate: `P`, a committed term, with `argument`; by default `P` and `t` are read off the theorem, from
                the application the engine built when `P` is a λ.
            argument: `t`, a committed term, with `predicate`.
            sorted: `defineSortedTypeOp`: `parameters` are type variables, each with exactly the sort it has in `P`.

        Returns:
            The type definition, and 0.

        Raises:
            Self.Failure: When the theorem has hypotheses or free locals, is not an application (or not `N(P t)` for the
                given `P` and `t`), `P` is not closed or not a predicate, or a type variable of `P` is not a
                parameter or a parameter repeats; what the engine, the view or the writer raises. A parameter that `P`
                does not mention (β-conversion erased it from the article's predicate) is kept by guarding `P` as
                `λc. P c ∧ ∀x:A. True`.
        """
        self.unguarded_predicate = NONE
        var ps = List[UInt32]()
        # Read back first: a sorted parameter is a type the article built since the last read.
        self.view = self._producing(self.w[].view())
        for nm in parameters:
            var a = UInt32(nm) if sorted else UInt32(self.type_variable(nm, budget))
            if sorted and t_class(self.view, self.s, Ref(a)) != K_TVAR:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineSortedTypeOp's parameters are not type variables")
            if a in ps:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's parameters repeat a type variable")
            ps.append(a)
        var p = UInt32(proof)
        self._begin(budget)
        self._closed_theorem(p, "defineTypeOp")
        var pred_ref: Ref
        var arg: UInt32
        var explicit = predicate != UInt64.MAX or argument != UInt64.MAX
        if explicit:
            if predicate >= UInt64(NONE) or argument >= UInt64(NONE):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp needs both the predicate and its argument, or neither")
            pred_ref = Ref(UInt32(predicate))
            arg = UInt32(argument)
        else:
            var split = self._split_application(self.view.proof_conclusion(p), budget)
            pred_ref = split[0]
            arg = split[1]
        var info = term_info(self.view, self.s, self.sig, pred_ref)
        if info.type == NO_REF or dset_count(self.view, self.s, info.locals) != 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's predicate is not closed")
        if t_head(self.view, self.s, info.type) != self.core.arrow or t_child(self.view, self.s, info.type, 1) != Ref(self.core.prop):
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's predicate is not a predicate")
        if explicit:
            # t : σ, then N(P t) is the theorem.
            if term_info(self.view, self.s, self.sig, Ref(arg)).type != t_child(self.view, self.s, info.type, 0):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's argument is not of the predicate's domain")
            var at = len(self.s.refs)
            self.s.refs.append(Ref(arg))
            if canonical_app(self.view, self.s, self.sig, pred_ref, at) != Ref(self.view.proof_conclusion(p)):
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's theorem is not the predicate applied to the argument")
        var sigma = self._intern(t_child(self.view, self.s, info.type, 0), budget).index
        var tvs = self._params(pred_ref)
        for a in tvs:
            if a not in ps:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's parameters are not the predicate's type variables")
        # Parameters β-conversion erased from P (the article's predicate mentions them, its normal form does not).
        var erased = List[UInt32]()
        for a in ps:
            if a not in tvs:
                # A parameter named like one of P's type variables but with another sort is not erased: refused (ST6.5).
                for b in tvs:
                    if t_payload(self.view, self.s, Ref(b)) == t_payload(self.view, self.s, Ref(a)):
                        raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineTypeOp's parameter has another sort than in the predicate")
                erased.append(a)
        # Interned last: nothing in this session reads it as a row.
        var pred = self._intern(pred_ref, budget).index
        self._end(budget)
        if len(erased) > 0:
            self.unguarded_predicate = pred
            var guarded = self._guard_erased(pred, sigma, erased, p, budget)
            pred = guarded[0]
            p = guarded[1]
        # ⊢ ∀q. (∀x:σ. P x → q) → q, off the chain.
        var qf = self.nd_fix(self.top, UInt64(self._synthetic("·judgment.q.", budget)), UInt64(self.core.prop), budget)
        var qt = self.variable_term(UInt64(qf[0]), budget)
        self._begin(budget)
        var pr = Ref(pred)
        var px: Ref
        if t_class(self.view, self.s, pr) == K_LAMBDA:
            px = t_child(self.view, self.s, pr, 1)
        else:
            var at = len(self.s.refs)
            self.s.refs.append(make_bvar(self.view, self.s, 0))
            px = canonical_app(self.view, self.s, self.sig, pr, at)
        var at = len(self.s.refs)
        self.s.refs.append(px)
        self.s.refs.append(Ref(qt))
        var body = make_spine(self.view, self.s, self.sig, self.core.imp, at)
        at = len(self.s.refs)
        self.s.refs.append(Ref(sigma))
        self.s.refs.append(body)
        var lam = make_node(self.view, self.s, self.core.lam, 0, 0, at)
        at = len(self.s.refs)
        self.s.refs.append(Ref(sigma))
        self.s.refs.append(lam)
        var all_x = self._intern(make_spine(self.view, self.s, self.sig, self.core.forall_, at), budget).index
        at = len(self.s.refs)
        self.s.refs.append(Ref(sigma))
        self.s.refs.append(pr)
        var ex = self._intern(make_spine(self.view, self.s, self.sig, self.exists_head, at), budget).index
        var exists_decl = self.view.head_decl(self.exists_head)
        self._end(budget)
        var af = self.nd_assume(qf[1], UInt64(all_x), budget)
        var h = self.nd_row(RULE_HYPOTHESIS, [UInt64(af), UInt64(af)], budget)
        var inst = self.nd_row(RULE_FORALL_ELIM, [UInt64(h), UInt64(arg)], budget)
        var q = self.nd_row(RULE_IMP_ELIM, [UInt64(inst), UInt64(p)], budget)
        var discharged = self.nd_row(RULE_IMP_INTRO, [UInt64(af), UInt64(q)], budget)
        var general = self.nd_row(RULE_FORALL_INTRO, [UInt64(qf[0]), UInt64(discharged)], budget)
        var witness = self.nd_row(RULE_CONVERT, [UInt64(general), UInt64(ex), 1, UInt64(exists_decl)], budget)
        # The witness's provider when an earlier declaration states ∃x:σ. P x (two type definitions by one
        # predicate), else a new theorem (Rule L1).
        var wd = self.named_witness(UInt64(witness), budget, name=witness_name)
        # The type definition keeps its declared predicate and parameters; a witness in key form states ∃x:σ. P x up
        # to the key renaming, which the theory pass accepts (K2.6, Proposition I-5).
        return self.define_type_from_witness(name, abs, rep, ps, pred, wd.index, budget)

    def define_type_from_witness(mut self, name: UInt64, abs: UInt64, rep: UInt64, parameters: List[UInt32],
                                 predicate: UInt32, witness: UInt32, mut budget: Budget) raises Self.Failure -> Tuple[DeclId, UInt32]:
        """A type definition (K2.6, Definition Y-1) from its witness, a declaration stating `∃x:σ. P x`, as a session's
        `subset` gives it.

        Its type constructor, `abs` and `rep` are parts 0, 1 and 2, and its two theorems parts 3 and 4, which the
        producer's rows `[d, 3]` and `[d, 4]` conclude. The theory pass decides the predicate, the parameters and the
        witness (Definition Y-1).

        Args:
            name: The type operator's name, a `POOL` row.
            abs: `abs`'s name.
            rep: `rep`'s name.
            parameters: The type variables, nodes, in the type operator's argument order.
            predicate: `P`, a closed predicate's node.
            witness: The witness's declaration, visible in the current theory.
            budget: Charged.

        Returns:
            The type definition, and 0.

        Raises:
            Self.Failure: What the view or the writer raises.
        """
        var ps = parameters.copy()
        var ops: List[UInt32] = [UInt32(name), UInt32(abs), UInt32(rep), UInt32(len(ps))]
        for a in ps:
            ops.append(a)
        ops.append(predicate)
        ops.append(witness)
        var d = self._declare(DECL_TYPE_DEFINITION, ops, budget)
        var n = UInt32(len(ps))
        var kappa = self.w[].register_head(
            Span(self._head_name("type:", name)), n, False, PAYLOAD_NONE, 0, False, 0, d, budget, kind=K_TYPE_CONSTRUCTOR,
        )
        var abs_h = self.w[].register_head(
            Span(self._head_name("const:", abs)), n, True, PAYLOAD_NONE, 0, False, 0, d, budget, kind=K_CONSTANT, part=1,
        )
        var rep_h = self.w[].register_head(
            Span(self._head_name("const:", rep)), n, True, PAYLOAD_NONE, 0, False, 0, d, budget, kind=K_CONSTANT, part=2,
        )
        self.types[Int(name)] = Int(kappa.index)
        self.constants[Int(abs)] = Int(abs_h.index)
        self.constants[Int(rep)] = Int(rep_h.index)
        self._type_definition_sequents(d.index, budget)
        return (d, UInt32(0))

    def _type_definition_sequents(mut self, d: UInt32, mut budget: Budget) raises Self.Failure:
        # The rows conclude the facts open, as Definition Q-17 reads them: ⊢^{a} Eq(abs(rep a), a) with a : κ(ᾱ),
        # and ⊢^{r} Eq(N(P r), Eq(rep(abs r), r)) with r : σ; their closures are the facts, provided at parts 3 and 4.
        for part in range(3, 5):
            self._begin(budget)
            var fact = type_definition_fact(self.view, self.s, self.sig, d, UInt32(part))
            var closed = self._intern(fact, budget).index
            var bound = self._intern(t_child(self.view, self.s, fact, 0), budget).index
            var lam = self._intern(t_child(self.view, self.s, fact, 1), budget).index
            self._end(budget)
            var var_name = self._name("·a", budget) if part == 3 else self._name("·r", budget)
            var l = self.variable(UInt64(var_name), UInt64(bound), budget)
            var lt = self.variable_term(l, budget)
            self._begin(budget)
            var open = self._intern(
                instantiate(self.view, self.s, self.sig, t_child(self.view, self.s, Ref(lam), 1), Ref(lt)), budget,
            )
            self._end(budget)
            var locals: List[UInt64] = [dep_item(DEP_LOCAL, UInt32(l))]
            self.sequents[Int(d) | (part << 32)] = _Sequent(open.index, List[UInt32](), locals^)
            self._provide(closed, 0x14, d, UInt32(part), budget)

    def define_constant_list(mut self, names: Span[UInt64, _], locals: Span[UInt64, _], proof: UInt64,
                             mut budget: Budget, witness_name: UInt64 = UInt64.MAX) raises Self.Failure -> Tuple[DeclId, UInt32]:
        """A specification (K2.6, Definition Y-2) from the article's `{v₁ = t₁, …, v_k = t_k} ⊢ φ`, with its witness.

        The witness `⊢ ∀v̄. v₁ = t₁ → … → v_k = t_k → φ` is derived off the
        chain and declared `Proven`: fix fresh `ūᵢ` in command order, assume
        `uᵢ = tᵢ` in order, instantiate the theorem's closure at the `ū`,
        discharge its antecedents with the hypotheses, then `imp_intro` the
        assumptions and `forall_intro` the `ū`, innermost first. Constant
        `cᵢ` is part `i`; the theorem `φ[c̄/v̄]` is part k + 1, which the
        producer's row `[d, k + 1]` concludes.

        Args:
            names: The constants' names, `POOL` rows.
            locals: The variables v̄, in the same order.
            proof: The committed proof of the theorem.
            budget: Charged.
            witness_name: The witness's name, a `POOL` row; by default a synthetic `judgment.thm.<n>`.

        Returns:
            The specification, and k + 1.

        Raises:
            Self.Failure: When the hypotheses are not exactly the `vᵢ = tᵢ` with each `tᵢ` closed and its type variables in
                `vᵢ`'s type, or the theorem's free locals are not exactly v̄; what the engine, the view or the writer
                raises.
        """
        var k = len(names)
        if k == 0 or len(locals) != k:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList needs as many variables as names, and at least one")
        if UInt64(k) > UInt64(UInt32.MAX):
            raise Self.Failure.from_kind(ErrorKind.CAPACITY, "too many specification variables")
        # These maps and vectors survive nested construction steps, whose _begin
        # resets temporary_bytes. Withhold their allowance until this call exits.
        var available = self.s.limits.max_bytes
        self.s.room(UInt64(k) * 256)
        self.s.limits.max_bytes -= UInt64(k) * 256
        try:
            return self._define_constant_list(names, locals, proof, budget, witness_name)
        finally:
            self.s.limits.max_bytes = available

    def _define_constant_list(mut self, names: Span[UInt64, _], locals: Span[UInt64, _], proof: UInt64,
                              mut budget: Budget, witness_name: UInt64) raises Self.Failure -> Tuple[DeclId, UInt32]:
        var k = len(names)
        var terms = List[UInt32]()
        var local_positions = Dict[UInt64, Int]()
        var term_positions = Dict[UInt32, Int]()
        for i in range(k):
            budget.charge(1)
            if locals[i] in local_positions:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList's variables repeat")
            local_positions[locals[i]] = i
            terms.append(UInt32(self.variable_term(locals[i], budget)))
            term_positions[terms[i]] = i
        var p = UInt32(proof)
        self._begin(budget)
        var types = List[UInt32]()
        var depths = List[UInt32]()
        for i in range(k):
            types.append(self.view.local_type(UInt32(locals[i])))
            depths.append(self.view.local_depth(UInt32(locals[i])))
        # V = v̄.
        var deps = self.view.proof_deps(p)
        var nv = 0
        for i in range(Int(self.view.dset_count(deps))):
            var item = self.view.dset_item(deps, UInt32(i))
            if dep_tag(item) == DEP_LOCAL:
                nv += 1
                if UInt64(dep_id(item)) not in local_positions:
                    raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList's theorem has a free variable that is not defined")
        if nv != k:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList's theorem does not mention every variable")
        # Γ = {vᵢ = tᵢ}, each tᵢ closed with TV(tᵢ) ⊆ TV(τᵢ).
        var hs = self.view.proof_hyps(p)
        if Int(self.view.hset_count(hs)) != k:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList's hypotheses are not one equation per variable")
        var bodies = List[UInt32](length=k, fill=NONE)
        for j in range(k):
            var x = Ref(self.view.hset_item(hs, UInt32(j)))
            if t_head(self.view, self.s, x) != self.core.eq or t_arity(self.view, self.s, x) != 3:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList's hypotheses are not equations")
            var lhs = UInt32(t_child(self.view, self.s, x, 1))
            var i = term_positions.get(lhs).or_else(-1)
            if i < 0 or bodies[i] != NONE:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList's hypotheses are not one equation per variable")
            var rhs = t_child(self.view, self.s, x, 2)
            var info = term_info(self.view, self.s, self.sig, rhs)
            if dset_count(self.view, self.s, info.locals) != 0:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList's definitions are not closed")
            var reserved = self.s.temporary_bytes
            try:
                var parameters = self._params(Ref(types[i]))
                self.s.reserve_temporary(UInt64(len(parameters)) * 32)
                var allowed = Dict[UInt32, Bool]()
                for a in parameters:
                    self.s.charge(1)
                    allowed[a] = True
                for a in self._params(rhs):
                    self.s.charge(1)
                    if a not in allowed:
                        raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList's definition has a type variable its variable's type lacks")
            finally:
                self.s.temporary_bytes = reserved
            bodies[i] = UInt32(rhs)
        self._end(budget)
        # Fix ū and assume uᵢ = tᵢ, off the chain.
        var parent = self.top
        var us = List[UInt32]()
        var uts = List[UInt64]()
        var view = self.w[].view()
        for i in range(k):
            # The reserved ·u· and the article variable's name (D10); chained, so distinct by parent.
            var text = List[UInt8]()
            for b in String("·u·").as_bytes():
                text.append(b)
            for b in self._pool_text(UInt64(view.local(LocalId(UInt32(locals[i]))).name.index)):
                text.append(b)
            var nm = UInt64(self.w[].intern_bytes(Span(text), budget).index)
            var fx = self.nd_fix(parent, nm, UInt64(types[i]), budget)
            us.append(fx[0])
            parent = fx[1]
            uts.append(self.variable_term(UInt64(fx[0]), budget))
        self._begin(budget)
        var eqs = List[UInt32]()
        var equation_positions = Dict[UInt32, Int]()
        for i in range(k):
            var at = len(self.s.refs)
            self.s.refs.append(Ref(types[i]))
            self.s.refs.append(Ref(uts[i]))
            self.s.refs.append(Ref(bodies[i]))
            eqs.append(self._intern(make_spine(self.view, self.s, self.sig, self.core.eq, at), budget).index)
            equation_positions[eqs[i]] = i
        self._end(budget)
        var assumed = List[UInt32]()
        for i in range(k):
            parent = self.nd_assume(parent, UInt64(eqs[i]), budget)
            assumed.append(parent)
        # The closure's quantifiers are V in binding order (Definition Q-3): instantiate them at the matching uᵢ.
        self._begin(budget)
        var order = List[UInt64]()
        for i in range(k):
            self.s.charge(1)
            order.append((UInt64(depths[i]) << 32) | UInt64(i))
        _sort_words(self.s, order, 0)
        self._end(budget)
        var x = p
        for entry in order:
            var i = Int(entry & 0xFFFF_FFFF)
            x = self.nd_row(RULE_FORALL_ELIM, [UInt64(x), uts[i]], budget)
        for _ in range(k):
            self._begin(budget)
            var ant = UInt32(t_child(self.view, self.s, Ref(self.view.proof_conclusion(x)), 0))
            self._end(budget)
            budget.charge(1)
            var i = equation_positions.get(ant).or_else(-1)
            if i < 0:
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "defineConstList: an antecedent of the closure is no assumption")
            var hr = self.nd_row(RULE_HYPOTHESIS, [UInt64(assumed[i]), UInt64(assumed[i])], budget)
            x = self.nd_row(RULE_IMP_ELIM, [UInt64(x), UInt64(hr)], budget)
        for i in range(k - 1, -1, -1):
            x = self.nd_row(RULE_IMP_INTRO, [UInt64(assumed[i]), UInt64(x)], budget)
        for i in range(k - 1, -1, -1):
            x = self.nd_row(RULE_FORALL_INTRO, [UInt64(us[i]), UInt64(x)], budget)
        var w_node = UInt64(self.w[].view().proof(ProofId(x)).conclusion.index)
        _ = w_node
        var wd = self.named_witness(UInt64(x), budget, name=witness_name)
        return self.specify(names, wd.index, budget)

    def specify(mut self, names: Span[UInt64, _], witness: UInt32, mut budget: Budget) raises Self.Failure -> Tuple[DeclId, UInt32]:
        """A specification (K2.6, Definition Y-2) from its witness, a declaration stating
        `∀v₁ … v_k. v₁ = t₁ → … → v_k = t_k → φ`, as a session's `specification` gives it.

        Constant `cᵢ` is part `i`, its arity the type variables of the witness's i-th quantifier as declared
        (Definition S-3); the theorem `φ[c̄/v̄]` is part k + 1, which the producer's row `[d, k + 1]` concludes. The
        engine reads only the k leading quantifiers: the theory pass decides the witness's form and kind.

        Args:
            names: The constants' names, `POOL` rows, one per leading universal.
            witness: The witness's declaration, visible in the current theory.
            budget: Charged.

        Returns:
            The specification, and k + 1.

        Raises:
            Self.Failure: For no names, or a witness with fewer than k leading universals; what the view or the writer
                raises.
        """
        var k = len(names)
        if k == 0:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a specification needs at least one name")
        self.view = self._producing(self.w[].view())
        var ops: List[UInt32] = [UInt32(k)]
        for nm in names:
            ops.append(UInt32(nm))
        ops.append(witness)
        # Each constant's arity: its type's variables, the witness's i-th quantifier as declared (Definition S-3).
        self._begin(budget)
        var arities = List[UInt32]()
        var y = Ref(self.view.decl_operand(witness, 1))
        for _ in range(k):
            if (t_head(self.view, self.s, y) != self.core.forall_ or t_arity(self.view, self.s, y) != 2
                    or t_class(self.view, self.s, t_child(self.view, self.s, y, 1)) != K_LAMBDA):
                # An η-short quantifier (∀ of a named predicate) has no body to read the next one from.
                raise Self.Failure.from_kind(ErrorKind.DECLARATION, "a specification's witness has fewer leading universals, each over a λ, than names")
            arities.append(UInt32(len(self._params(t_child(self.view, self.s, y, 0)))))
            y = t_child(self.view, self.s, t_child(self.view, self.s, y, 1), 1)
        self._end(budget)
        var d = self._declare(DECL_SPECIFICATION, ops, budget)
        for i in range(k):
            var hc = self.w[].register_head(
                Span(self._head_name("const:", names[i])), arities[i], True, PAYLOAD_NONE, 0, False, 0, d, budget,
                kind=K_CONSTANT, part=UInt16(i + 1),
            )
            self.constants[Int(names[i])] = Int(hc.index)
        self._specification_sequent(d.index, budget)
        return (d, UInt32(k + 1))

    def _specification_sequent(mut self, d: UInt32, mut budget: Budget) raises Self.Failure:
        # ∅ ⊢ the specification's fact, provided at part k + 1 (Definition Y-2).
        self._begin(budget)
        var k = self.view.decl_operand(d, 0)
        var fact = self._intern(specification_fact(self.view, self.s, self.sig, d, k + 1), budget)
        self.sequents[Int(d)] = _Sequent(fact.index, List[UInt32](), List[UInt64]())
        self._end(budget)
        self._provide(fact.index, 0x13, d, k + 1, budget)

    def defined_constant(mut self, declaration: UInt64, index: Int) raises Self.Failure -> UInt64:
        """A constant a declaration defines.

        Args:
            declaration: A definition, a type definition or a specification.
            index: 0 for a definition; 0 (`abs`) or 1 (`rep`) for a type definition; i for a specification's c_{i+1}.

        Returns:
            Its head.

        Raises:
            Self.Failure: For another index; what the view raises.
        """
        self.view = self._producing(self.w[].view())
        var d = UInt32(declaration)
        var kind = self.view.decl_kind(d)
        var parts = 1
        if kind == DECL_TYPE_DEFINITION:
            parts = 2
        elif kind == DECL_SPECIFICATION:
            parts = Int(self.view.decl_operand(d, 0))
        if index < 0 or index >= parts:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "no such defined constant")
        if kind == DECL_TYPE_DEFINITION or kind == DECL_SPECIFICATION:
            return UInt64(self.view.part_head(d, UInt32(index + 1)))
        return UInt64(self.view.decl_head(d))

    def defined_type_operator(mut self, declaration: UInt64) raises Self.Failure -> UInt64:
        """The type operator a type definition defines.

        Args:
            declaration: A type definition.

        Returns:
            Its head.

        Raises:
            Self.Failure: For another declaration; what the view raises.
        """
        self.view = self._producing(self.w[].view())
        var d = UInt32(declaration)
        if self.view.decl_kind(d) != DECL_TYPE_DEFINITION:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, "not a type definition")
        return UInt64(self.view.part_head(d, 0))

    # ------------------------------------------------------------------ core axioms

    def core_axiom(mut self, name: StaticString, mut budget: Budget) raises Self.Failure -> DeclId:
        """An axiom of the logic core by its name (`core.propext`), made citable: its `axiom` row (part 0) concludes
        `⊢` its closed statement.

        Args:
            name: The core declaration's name.
            budget: Charged.

        Returns:
            The axiom.

        Raises:
            Self.Failure: When the core declares no axiom of that name; what the writer raises.
        """
        var e = self.view.theory_entry(self.core.root, 0)
        var n = self.w[].intern_bytes(name.as_bytes(), budget)
        var found = self.w[].view().lookup_decl(SegId(UInt32(e >> 32)), n, UInt32(e & 0xFFFF_FFFF))
        if not found:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, String("the core declares no ", name))
        var d = found.value().index
        if self.view.decl_kind(d) != DECL_AXIOM:
            raise Self.Failure.from_kind(ErrorKind.DECLARATION, String("the core's ", name, " is not an axiom"))
        self.sequents[Int(d)] = _Sequent(self.view.decl_operand(d, 1), List[UInt32](), List[UInt64]())
        return DeclId(d)


def _synthetic_number(name: List[UInt8]) -> Int:
    # N for a declaration name `judgment.axiom.N` or `judgment.thm.N` (`_synthetic`), else 0.
    var text = String(unsafe_from_utf8=name)
    var digits: String
    if text.startswith("judgment.axiom."):
        digits = String(text[byte=15:])
    elif text.startswith("judgment.thm."):
        digits = String(text[byte=13:])
    else:
        return 0
    if digits.byte_length() == 0 or digits.byte_length() > 18:
        return 0
    var n = 0
    for b in digits.as_bytes():
        if b < 48 or b > 57:
            return 0
        n = n * 10 + Int(b - 48)
    return n


comptime Constructor = ConstructorWithError[]
"""Construction with the existing diagnostic-only error boundary."""
