"""OpenTheory article (version 6) output of replayed theorems.

`_ArticleWriter` walks each theorem's proof rows in a bank (after `_ChangeBank` replayed and checked them) and emits
OpenTheory commands: every sequent rule is one OpenTheory primitive (`refl`, `betaConv`, `assume`, `sym`, `trans`,
`appThm`, `absThm`, `eqMp`, `deductAntisym`, `proveHyp`, `subst`); `lift` has no content; a row using a
declaration's fact (an axiom's or theorem's statement, a definition's equation, a specification's or type
definition's fact) is an `axiom` stating it, which the read-back resolves to the declaration; the theorem's `thm` row is a `thm`. Rows and terms under the same binder environment
are shared through the article's dictionary (`def`/`ref`), numbered in first-use order, so the same rows give
the same bytes (G1).

Natural-deduction rows are written through the profile's schemas (DISCH, GEN, SPEC, CONJ, …) and OpenTheory's
primitives: the equational kinds as `sym`, `trans` and `appThm` chains, `export` as DISCH and GEN along the premise's
chain, `transport` as `subst` and `proveHyp`, the natural-deduction `lift` as its premise's theorem. `of_class`,
`unconstrain`, classes and class predicates' definitions, sorted type variables and the extended constructs are
refused (`LIBRARY`): they have no version-6 form.

The writer is untrusted: `write_article` reads its output back through the checking converter and pins it.
"""
from std.collections import Dict
from std.memory import Pointer
from fp.adt import Cases, Choice, Data, GraphFoldHandler, GraphScratch, GraphVisitor, Value, dag_fold, dag_visit_memoized
from termbank import Budget
from termbank.dag import (
    CtxId, DECL_CLASS, DECL_SPECIFICATION, ProofRow, DECL_TYPE_DEFINITION, DEP_HYP, DEP_LOCAL, DagView, DeclId, ENTRY_ASSUME,
    ENTRY_FIX, HSetId, HeadId, LocalId, NONE, NodeId, PoolId, ProofId, RULE_ABS_THM, RULE_AND_INTRO, RULE_AND_LEFT,
    RULE_AND_RIGHT, RULE_APP_THM, RULE_ASSUME, RULE_AXIOM, RULE_BETA_CONV, RULE_CONVERT, RULE_DEDUCT_ANTISYM,
    RULE_DEFINE_CONST, RULE_DEFINE_INSTANCE, RULE_EQ_ABSTRACT, RULE_EQ_APPLY, RULE_EQ_MP, RULE_EQ_REFL, RULE_EQ_SUBST,
    RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EXPORT, RULE_FALSE_ELIM, RULE_FIRST_AUTHORING, RULE_FORALL_ELIM,
    RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_ELIM, RULE_IMP_INTRO, RULE_LIFT, RULE_ND_LIFT, RULE_OR_ELIM,
    RULE_OR_LEFT, RULE_OR_RIGHT, RULE_PROVE_HYP, RULE_REFL, RULE_SUBST, RULE_SYM, RULE_THM, RULE_TRANS, RULE_TRANSPORT,
    RULE_TRUTH, T_DECL, T_LOCAL, proof_layout,
)
from ._construction_types import Constructor
from ._dag_graph import _StoreDagNodeGraph

from .errors import StoreError, StoreErrorKind, _charge


comptime _DEF_T = "judgment_store.hol.definition.Data.Bool.T"
comptime _DEF_AND = "judgment_store.hol.definition.Data.Bool./\\\\"
comptime _DEF_IMP = "judgment_store.hol.definition.Data.Bool.==>"
comptime _DEF_FORALL = "judgment_store.hol.definition.Data.Bool.!"
comptime _DEF_OR = "judgment_store.hol.definition.Data.Bool.\\\\/"
comptime _DEF_FALSE = "judgment_store.hol.definition.Data.Bool.F"


def _unwritable(what: String) -> StoreError:
    return StoreError(StoreErrorKind.LIBRARY, String("not writable as an OpenTheory article (version 6): ", what))


def _escaped(name: List[UInt8]) -> Bool:
    """Whether a stored local name is an escaped article name: it begins with `··` (two U+00B7, D10)."""
    return len(name) >= 4 and name[0] == 0xC2 and name[1] == 0xB7 and name[2] == 0xC2 and name[3] == 0xB7


def _key_index(name: String) -> Int:
    """`i` for a key type variable's name `?i` (Definition I-5), else -1."""
    var b = name.as_bytes()
    if len(b) < 2 or b[0] != 63:
        return -1
    var k = 0
    for i in range(1, len(b)):
        if b[i] < 48 or b[i] > 57:
            return -1
        k = 10 * k + Int(b[i] - 48)
    return k


def _quote(s: String, global_: Bool = False) raises StoreError -> String:
    # An OpenTheory name literal: double quotes, with a double quote and a backslash escaped by a backslash. A line
    # break has no escape in an article (a command per line): such a name is refused. With `global_`, a dot is escaped
    # too, so the name is one component of the global namespace, as a variable's must be: the engine's reserved names,
    # such as `·judgment.derived.a`, have dots.
    var out = List[UInt8]()
    out.append(34)
    for c in s.as_bytes():
        if c == 10 or c == 13:
            raise _unwritable(String("a name with a line break"))
        if c == 34 or c == 92 or (global_ and c == 46):
            out.append(92)
        out.append(c)
    out.append(34)
    return String(unsafe_from_utf8=out)


@fieldwise_init
struct _TermVisit(ImplicitlyCopyable):
    var node: UInt32


@fieldwise_init
struct _TermPublish(ImplicitlyCopyable):
    var node: UInt32
    var environment: Int


@fieldwise_init
struct _TermCloseLam(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _TermApply(ImplicitlyCopyable):
    pass


struct _TermWorkForm(Data):
    comptime Layer[R: Value] = Cases[_TermVisit, _TermPublish, _TermCloseLam, _TermApply]


comptime _TermWork = Choice[_TermWorkForm]


@fieldwise_init
struct _NormEnter(ImplicitlyCopyable):
    pass


@fieldwise_init
struct _NormAfterLam(ImplicitlyCopyable):
    var binder_var: Int


@fieldwise_init
struct _NormAfterDelta(ImplicitlyCopyable):
    var proof: Int


@fieldwise_init
struct _NormCollectApp(ImplicitlyCopyable):
    var slot: Int


@fieldwise_init
struct _NormAfterBeta(ImplicitlyCopyable):
    var proof: Int
    var beta: Int


struct _NormPhaseForm(Data):
    comptime Layer[R: Value] = Cases[_NormEnter, _NormAfterLam, _NormAfterDelta, _NormCollectApp, _NormAfterBeta]


comptime _NormPhase = Choice[_NormPhaseForm]


struct _NormalTask(Movable):
    var node: UInt32
    var environment: Int
    var binders: List[Int]
    var phase: _NormPhase

    def __init__(out self, node: UInt32, environment: Int, var binders: List[Int]):
        self.node = node
        self.environment = environment
        self.binders = binders^
        self.phase = _NormPhase(_NormEnter())


struct _TypeEmitFold[wo: MutOrigin, bo: MutOrigin](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = NoneType
    comptime Error = StoreError

    var writer: Pointer[_ArticleWriter, Self.wo]
    var budget: Pointer[Budget, Self.bo]

    @always_inline
    def __init__(out self, ref [Self.wo] writer: _ArticleWriter, ref [Self.bo] budget: Budget):
        self.writer = Pointer(to=writer)
        self.budget = Pointer(to=budget)

    def enter(mut self, node: UInt32, state: NoneType) raises StoreError -> Optional[NoneType]:
        var k = self.writer[].type_key.get(Int(node))
        if k:
            self.writer[].line(String(k.value()), self.budget[])
            self.writer[].line("ref", self.budget[])
            return Optional(NoneType())
        var core = self.writer[].view.core()
        var n = self.writer[].view.node(NodeId(node))
        if n.head.index == core.tvar:
            if n.arity != 0:
                raise _unwritable("a sorted type variable")
            self.writer[].line(_quote(self.writer[].pool(UInt32(n.payload)), global_=True), self.budget[])
            self.writer[].line("varType", self.budget[])
            self.writer[].type_key[Int(node)] = self.writer[].define(self.budget[])
            return Optional(NoneType())
        self.writer[].line(_quote(self.writer[].head_name(n.head.index)), self.budget[])
        self.writer[].line("typeOp", self.budget[])
        return None

    def fold(mut self, node: UInt32, state: NoneType, children: Span[NoneType, _]) raises StoreError -> NoneType:
        self.writer[].line("nil", self.budget[])
        for _ in range(len(children)):
            self.writer[].line("cons", self.budget[])
        self.writer[].line("opType", self.budget[])
        self.writer[].type_key[Int(node)] = self.writer[].define(self.budget[])
        return NoneType()


struct _DepthFold[lo: MutOrigin, bo: MutOrigin](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = Int
    comptime Error = StoreError

    var view: DagView
    var loose: Pointer[Dict[Int, Int], Self.lo]
    var budget: Pointer[Budget, Self.bo]

    @always_inline
    def __init__(out self, view: DagView, ref [Self.lo] loose: Dict[Int, Int], ref [Self.bo] budget: Budget):
        self.view = view.copy()
        self.loose = Pointer(to=loose)
        self.budget = Pointer(to=budget)

    @always_inline
    def enter(mut self, node: UInt32, state: NoneType) raises StoreError -> Optional[Int]:
        self.budget[].charge(1)
        var known = self.loose[].get(Int(node))
        if known:
            return known
        var core = self.view.core()
        var n = self.view.node(NodeId(node))
        if n.head.index == core.bvar:
            var d = Int(n.payload) + 1
            self.loose[][Int(node)] = d
            return Optional(d)
        self.budget[].charge(UInt64(n.arity))
        return None

    @always_inline
    def fold(mut self, node: UInt32, state: NoneType, children: Span[Int, _]) raises StoreError -> Int:
        var core = self.view.core()
        var n = self.view.node(NodeId(node))
        var d = 0
        self.budget[].charge(UInt64(len(children)))
        for q in range(len(children)):
            var c = children[q]
            if n.head.index == core.lam and q == 1:
                c = max(c - 1, 0)
            d = max(d, c)
        self.loose[][Int(node)] = d
        return d


struct _LsubstFold[wo: MutOrigin, mpo: ImmOrigin, mmo: MutOrigin, eo: MutOrigin, bo: MutOrigin](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = UInt32
    comptime Error = StoreError

    var writer: Pointer[_ArticleWriter, Self.wo]
    var map: Pointer[Dict[Int, UInt32], Self.mpo]
    var memo: Pointer[Dict[Int, UInt32], Self.mmo]
    var engine: Pointer[Constructor, Self.eo]
    var budget: Pointer[Budget, Self.bo]

    @always_inline
    def __init__(
        out self,
        ref [Self.wo] writer: _ArticleWriter,
        ref [Self.mpo] map: Dict[Int, UInt32],
        ref [Self.mmo] memo: Dict[Int, UInt32],
        ref [Self.eo] engine: Constructor,
        ref [Self.bo] budget: Budget,
    ):
        self.writer = Pointer(to=writer)
        self.map = Pointer(to=map)
        self.memo = Pointer(to=memo)
        self.engine = Pointer(to=engine)
        self.budget = Pointer(to=budget)

    def enter(mut self, node: UInt32, state: NoneType) raises StoreError -> Optional[UInt32]:
        var known = self.memo[].get(Int(node))
        if known:
            return known
        self.budget[].charge(1)
        var n = self.writer[].view.node(NodeId(node))
        var core = self.writer[].view.core()
        if n.head.index == core.local:
            var to = self.map[].get(Int(n.payload))
            var out = to.value() if to else node
            self.memo[][Int(node)] = out
            return Optional(out)
        if n.arity == 0:
            self.memo[][Int(node)] = node
            return Optional(node)
        return None

    def fold(mut self, node: UInt32, state: NoneType, children: Span[UInt32, _]) raises StoreError -> UInt32:
        var n = self.writer[].view.node(NodeId(node))
        var same = True
        var kids = List[UInt32](capacity=len(children))
        for q in range(len(children)):
            var c = self.writer[].view.child(NodeId(node), q).index
            var d = children[q]
            same = same and d == c
            kids.append(d)
        var out = node if same else self.writer[].raw(n.head.index, n.payload, kids, self.engine[], self.budget[])
        self.memo[][Int(node)] = out
        return out


struct _LocalsOfVisitor[uo: MutOrigin, bo: MutOrigin](GraphVisitor):
    comptime Node = UInt32
    comptime Error = StoreError

    var view: DagView
    var locals: UInt32
    var used: Pointer[Dict[Int, Bool], Self.uo]
    var budget: Pointer[Budget, Self.bo]

    @always_inline
    def __init__(out self, view: DagView, locals: UInt32, ref [Self.uo] used: Dict[Int, Bool], ref [Self.bo] budget: Budget):
        self.view = view.copy()
        self.locals = locals
        self.used = Pointer(to=used)
        self.budget = Pointer(to=budget)

    @always_inline
    def visit(mut self, node: UInt32) raises StoreError -> Bool:
        self.budget[].charge(1)
        var n = self.view.node(NodeId(node))
        if n.head.index == self.view.core().local:
            if n.payload < UInt64(self.locals):
                self.used[][Int((DEP_LOCAL << 32) | n.payload)] = True
            return False
        return True


struct _LiftFold[wo: MutOrigin, eo: MutOrigin, bo: MutOrigin](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = UInt32
    comptime State = Int
    comptime Error = StoreError

    var writer: Pointer[_ArticleWriter, Self.wo]
    var by: Int
    var engine: Pointer[Constructor, Self.eo]
    var budget: Pointer[Budget, Self.bo]

    @always_inline
    def __init__(
        out self,
        ref [Self.wo] writer: _ArticleWriter,
        by: Int,
        ref [Self.eo] engine: Constructor,
        ref [Self.bo] budget: Budget,
    ):
        self.writer = Pointer(to=writer)
        self.by = by
        self.engine = Pointer(to=engine)
        self.budget = Pointer(to=budget)

    def enter(mut self, node: UInt32, state: Int) raises StoreError -> Optional[UInt32]:
        if self.by == 0 or self.writer[].depth(node, self.budget[]) <= state:
            return Optional(node)
        var key = (UInt8(0), node, self.by, state)
        var known = self.writer[].shifted.get(key)
        if known:
            return known
        var n = self.writer[].view.node(NodeId(node))
        var core = self.writer[].view.core()
        if n.head.index == core.bvar:
            return Optional(self.writer[].raw(core.bvar, n.payload + UInt64(self.by), [], self.engine[], self.budget[]))
        return None

    @always_inline
    def child_state(mut self, node: UInt32, state: Int, index: Int, child: UInt32) raises StoreError -> Int:
        var n = self.writer[].view.node(NodeId(node))
        return state + 1 if n.head.index == self.writer[].view.core().lam and index == 1 else state

    def fold(mut self, node: UInt32, state: Int, children: Span[UInt32, _]) raises StoreError -> UInt32:
        var n = self.writer[].view.node(NodeId(node))
        var kids = List[UInt32](capacity=len(children))
        for q in range(len(children)):
            kids.append(children[q])
        var out = self.writer[].raw(n.head.index, n.payload, kids, self.engine[], self.budget[])
        self.writer[].shifted[(UInt8(0), node, self.by, state)] = out
        return out


struct _InstantiateFold[wo: MutOrigin, eo: MutOrigin, bo: MutOrigin](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = UInt32
    comptime State = Int
    comptime Error = StoreError

    var writer: Pointer[_ArticleWriter, Self.wo]
    var arg: UInt32
    var engine: Pointer[Constructor, Self.eo]
    var budget: Pointer[Budget, Self.bo]

    @always_inline
    def __init__(
        out self,
        ref [Self.wo] writer: _ArticleWriter,
        arg: UInt32,
        ref [Self.eo] engine: Constructor,
        ref [Self.bo] budget: Budget,
    ):
        self.writer = Pointer(to=writer)
        self.arg = arg
        self.engine = Pointer(to=engine)
        self.budget = Pointer(to=budget)

    def enter(mut self, node: UInt32, state: Int) raises StoreError -> Optional[UInt32]:
        if self.writer[].depth(node, self.budget[]) <= state:
            return Optional(node)
        var key = (UInt8(1), node, Int(self.arg), state)
        var known = self.writer[].shifted.get(key)
        if known:
            return known
        var n = self.writer[].view.node(NodeId(node))
        var core = self.writer[].view.core()
        if n.head.index == core.bvar:
            var i = Int(n.payload)
            if i == state:
                return Optional(self.writer[].lift(self.arg, state, 0, self.engine[], self.budget[]))
            return Optional(self.writer[].raw(core.bvar, UInt64(i - 1), [], self.engine[], self.budget[]) if i > state else node)
        return None

    @always_inline
    def child_state(mut self, node: UInt32, state: Int, index: Int, child: UInt32) raises StoreError -> Int:
        var n = self.writer[].view.node(NodeId(node))
        return state + 1 if n.head.index == self.writer[].view.core().lam and index == 1 else state

    def fold(mut self, node: UInt32, state: Int, children: Span[UInt32, _]) raises StoreError -> UInt32:
        var n = self.writer[].view.node(NodeId(node))
        var kids = List[UInt32](capacity=len(children))
        for q in range(len(children)):
            kids.append(children[q])
        var out = self.writer[].raw(n.head.index, n.payload, kids, self.engine[], self.budget[])
        self.writer[].shifted[(UInt8(1), node, Int(self.arg), state)] = out
        return out


struct _TsubstFold[wo: MutOrigin, mo: MutOrigin, eo: MutOrigin, bo: MutOrigin](GraphFoldHandler):
    comptime Node = UInt32
    comptime Result = UInt32
    comptime Error = StoreError

    var writer: Pointer[_ArticleWriter, Self.wo]
    var map: Pointer[Dict[Int, UInt32], Self.mo]
    var engine: Pointer[Constructor, Self.eo]
    var budget: Pointer[Budget, Self.bo]

    @always_inline
    def __init__(
        out self,
        ref [Self.wo] writer: _ArticleWriter,
        ref [Self.mo] map: Dict[Int, UInt32],
        ref [Self.eo] engine: Constructor,
        ref [Self.bo] budget: Budget,
    ):
        self.writer = Pointer(to=writer)
        self.map = Pointer(to=map)
        self.engine = Pointer(to=engine)
        self.budget = Pointer(to=budget)

    def enter(mut self, node: UInt32, state: NoneType) raises StoreError -> Optional[UInt32]:
        var found = self.map[].get(Int(node))
        if found:
            return found
        var n = self.writer[].view.node(NodeId(node))
        if n.arity == 0:
            self.map[][Int(node)] = node
            return Optional(node)
        return None

    def fold(mut self, node: UInt32, state: NoneType, children: Span[UInt32, _]) raises StoreError -> UInt32:
        var n = self.writer[].view.node(NodeId(node))
        var same = True
        var kids = List[UInt32](capacity=len(children))
        for q in range(len(children)):
            var c = self.writer[].view.child(NodeId(node), q).index
            var d = children[q]
            same = same and d == c
            kids.append(d)
        var out = node if same else self.writer[].raw(n.head.index, n.payload, kids, self.engine[], self.budget[])
        self.map[][Int(node)] = out
        return out


struct _ArticleWriter(Movable):
    """The commands of one article, with its dictionary."""

    var view: DagView
    var out: String
    var next_key: Int
    var row_key: Dict[Int, Int]
    """A proof row's dictionary slot."""
    var term_key: Dict[Int, Int]
    """A closed term's (no loose bound variable) dictionary slot."""
    var open_terms: Dict[Tuple[UInt32, Int], Int]
    var environments: Dict[Tuple[Int, Int], Int]
    """Interned exact sequences of article variable slots, innermost first; 0 is empty."""
    var type_key: Dict[Int, Int]
    var var_key: Dict[Int, Int]
    """A local's `var` object's slot."""
    var loose: Dict[Int, Int]
    """A term's loose bound-variable depth: 0 when closed."""
    var locals: UInt32
    """The view's `LOCAL` count: a local node's payload, its `LOCAL` row's id, lies below it."""
    var used_names: Dict[String, Bool]
    var fresh: Int
    var budget_steps: Int
    var schema: Dict[String, Int]
    """A natural-deduction schema's slot, proved once (the article's preamble, in first-use order)."""
    var predicates: Dict[UInt32, Tuple[Int, Int]]
    """The polymorphic P and y variable slots, by instantiated type."""
    var corrupt: Bool
    """Tests only: TRUTH's derivation drops a step, which the read-back refuses."""
    var name_p: String
    """The ∀ schemas' variable P's name, chosen once."""
    var name_y: String
    """The ∀ schemas' variable y's name, chosen once."""
    var unfolding: Dict[Int, Int]
    """The definitions a conversion unfolds (U), by head: their declarations."""
    var deltas: Dict[Int, Tuple[Int, UInt32]]
    """A δ-step's theorem ⊢ c[τ̄] = t[ᾱ := τ̄] and its right side, by the constant's node."""
    var shifted: Dict[Tuple[UInt8, UInt32, Int, Int], UInt32]
    """`lift` and `instantiate` results, by (operation, node, operands): pure, so kept for the write."""
    var normal: Dict[Tuple[Int, UInt32, Int], Tuple[Int, UInt32]]
    """A term's conversion, by (unfolding set, node, binder environment)."""
    var generation: Int
    """The unfolding set's number: each `convert` that unfolds starts a new one."""
    var claim_key: Dict[Int, Int]
    """A sequent premise's closure's theorem, by the premise (`closed_claim`)."""
    var claim_node: Dict[Int, UInt32]
    """A sequent premise's closure, built as plain nodes, by the premise."""

    def __init__(out self, view: DagView) raises StoreError:
        self.view = view.copy()
        self.out = String("6\nversion\n")
        self.next_key = 0
        self.row_key = Dict[Int, Int]()
        self.term_key = Dict[Int, Int]()
        self.open_terms = Dict[Tuple[UInt32, Int], Int]()
        self.environments = Dict[Tuple[Int, Int], Int]()
        self.type_key = Dict[Int, Int]()
        self.var_key = Dict[Int, Int]()
        self.loose = Dict[Int, Int]()
        self.locals = 0
        self.used_names = Dict[String, Bool]()
        self.fresh = 0
        self.budget_steps = 0
        self.schema = Dict[String, Int]()
        self.predicates = Dict[UInt32, Tuple[Int, Int]]()
        self.corrupt = False
        self.name_p = String()
        self.name_y = String()
        self.unfolding = Dict[Int, Int]()
        self.deltas = Dict[Int, Tuple[Int, UInt32]]()
        self.shifted = Dict[Tuple[UInt8, UInt32, Int, Int], UInt32]()
        self.normal = Dict[Tuple[Int, UInt32, Int], Tuple[Int, UInt32]]()
        self.generation = 0
        self.claim_key = Dict[Int, Int]()
        self.claim_node = Dict[Int, UInt32]()
        self.locals = self.view.counts_at(self.view.top())[T_LOCAL]
        for l in range(Int(self.locals)):
            self.used_names[self.local_name(UInt32(l))] = True

    def line(mut self, s: String, mut budget: Budget) raises StoreError:
        budget.charge(1)
        self.out += s
        self.out += "\n"

    def pool(self, p: UInt32) raises StoreError -> String:
        var bytes = List[UInt8]()
        self.view.append_bytes(PoolId(p), bytes)
        return String(unsafe_from_utf8=bytes)

    def local_name(self, l: UInt32) raises StoreError -> String:
        """A local's name as an article writes it: the converter's escape removed (D10), so an article variable whose
        name begins with `·`, stored with one more `·` in front, gets its own name back."""
        var bytes = List[UInt8]()
        self.view.append_bytes(self.view.local(LocalId(l)).name, bytes)
        if _escaped(bytes):
            return String(unsafe_from_utf8=bytes[2:])
        return String(unsafe_from_utf8=bytes)

    def define(mut self, mut budget: Budget) raises StoreError -> Int:
        # Store the value on top of the stack in a new slot, keeping it on the stack.
        var k = self.next_key
        self.next_key += 1
        self.line(String(k), budget)
        self.line("def", budget)
        return k

    def head_name(self, h: UInt32) raises StoreError -> String:
        # The name an article uses for a head: its declaration's name for the head's part, else the head's own.
        var row = self.view.head(HeadId(h))
        if row.decl == NONE:
            return self.pool(row.name.index)
        var d = DeclId(row.decl)
        var bytes = List[UInt8]()
        self.view.append_bytes(self.view.decl(d).name, bytes)
        var names = List[String]()
        var cur = List[UInt8]()
        for c in bytes:
            if c == 0:
                names.append(String(unsafe_from_utf8=cur))
                cur = List[UInt8]()
            else:
                cur.append(c)
        names.append(String(unsafe_from_utf8=cur))
        var kind = self.view.decl_kind(d)
        var part = Int(row.part)
        if kind == DECL_CLASS:
            raise _unwritable("a class")
        var i = 0
        if kind == DECL_TYPE_DEFINITION:
            i = part
        elif kind == DECL_SPECIFICATION:
            i = part - 1
        if i < 0 or i >= len(names) or names[i].byte_length() == 0:
            raise _unwritable(String("a head with no name, of declaration ", row.decl))
        return names[i]

    # ------------------------------------------------------------------ types and terms

    def type_(mut self, t: UInt32, mut budget: Budget) raises StoreError:
        var k = self.type_key.get(Int(t))
        if k:
            self.line(String(k.value()), budget)
            self.line("ref", budget)
            return
        var graph = _StoreDagNodeGraph(self.view)
        var handler = _TypeEmitFold(self, budget)
        _ = dag_fold(graph, t, handler)

    def depth(mut self, t: UInt32, mut budget: Budget) raises StoreError -> Int:
        # The loose bound-variable depth of a term: one more than its largest free de Bruijn index, 0 when closed.
        var known = self.loose.get(Int(t))
        if known:
            return known.value()
        var graph = _StoreDagNodeGraph(self.view)
        var handler = _DepthFold(self.view, self.loose, budget)
        return dag_fold(graph, t, handler)

    def variable(mut self, l: UInt32, mut budget: Budget) raises StoreError:
        # A local's `var` object, made once.
        var k = self.var_key.get(Int(l))
        if k:
            self.line(String(k.value()), budget)
            self.line("ref", budget)
            return
        var row = self.view.local(LocalId(l))
        self.line(_quote(self.local_name(l), global_=True), budget)
        self.type_(row.type.index, budget)
        self.line("var", budget)
        self.var_key[Int(l)] = self.define(budget)

    def fresh_name(mut self) -> String:
        # A bound variable's name: no local of the bank has it, so no free variable is captured.
        while True:
            var name = String("bound", self.fresh)
            self.fresh += 1
            if name not in self.used_names:
                return name

    def environment(mut self, t: UInt32, binders: List[Int], mut budget: Budget) raises StoreError -> Int:
        # Only the suffix addressing t's loose indices matters. Exact interning, never a digest identity (SG2).
        budget.charge(1)
        var depth = self.depth(t, budget)
        if depth > len(binders):
            raise _unwritable("a loose bound variable")
        var environment = 0
        for i in range(depth):
            budget.charge(1)
            var edge = (environment, binders[len(binders) - 1 - i])
            var known = self.environments.get(edge)
            if known:
                environment = known.value()
            else:
                if len(self.environments) == Int.MAX - 1:
                    raise StoreError(StoreErrorKind.LIMIT, "Too many article binder environments")
                environment = len(self.environments) + 1
                self.environments[edge] = environment
        return environment

    def term(mut self, t: UInt32, mut binders: List[Int], mut engine: Constructor, mut budget: Budget) raises StoreError:
        # Publication is postorder; each open term belongs to its exact article-variable environment, never merely its
        # binder depth.
        var work: List[_TermWork] = [_TermWork(_TermVisit(t))]
        var outer = len(binders)
        try:
            while len(work):
                _charge(budget, 1)
                var task = work.pop()
                if task.isa[_TermPublish]():
                    ref pub = task[_TermPublish]
                    var slot = self.define(budget)
                    if pub.environment == 0:
                        self.term_key[Int(pub.node)] = slot
                    else:
                        self.open_terms[(pub.node, pub.environment)] = slot
                    continue
                if task.isa[_TermCloseLam]():
                    _ = binders.pop()
                    self.line("absTerm", budget)
                    continue
                if task.isa[_TermApply]():
                    self.line("appTerm", budget)
                    continue
                var node = task[_TermVisit].node
                var environment = self.environment(node, binders, budget)
                var known = self.term_key.get(Int(node)) if environment == 0 else self.open_terms.get((node, environment))
                if known:
                    self.line(String(known.value()), budget)
                    self.line("ref", budget)
                    continue
                work.append(_TermWork(_TermPublish(node, environment)))
                var core = self.view.core()
                var n = self.view.node(NodeId(node))
                var h = n.head.index
                if h == core.bvar:
                    self.line(String(binders[len(binders) - 1 - Int(n.payload)]), budget)
                    self.line("ref", budget)
                    self.line("varTerm", budget)
                elif h == core.lam:
                    self.line(_quote(self.fresh_name()), budget)
                    self.type_(self.view.child(NodeId(node), 0).index, budget)
                    self.line("var", budget)
                    binders.append(self.define(budget))
                    work.append(_TermWork(_TermCloseLam()))
                    work.append(_TermWork(_TermVisit(self.view.child(NodeId(node), 1).index)))
                elif h == core.app:
                    budget.charge(UInt64(n.arity))
                    for q in range(Int(n.arity) - 1, 0, -1):
                        work.append(_TermWork(_TermApply()))
                        work.append(_TermWork(_TermVisit(self.view.child(NodeId(node), q).index)))
                    work.append(_TermWork(_TermVisit(self.view.child(NodeId(node), 0).index)))
                elif h == core.local:
                    if n.payload >= UInt64(self.locals):
                        raise _unwritable("a local node of no local")
                    self.variable(UInt32(n.payload), budget)
                    self.line("varTerm", budget)
                elif h == core.tvar:
                    raise _unwritable("a type in term position")
                else:
                    var np = Int(self.view.head(n.head).arity)
                    if np > Int(n.arity):
                        raise _unwritable("a constant with fewer arguments than type parameters")
                    var bare = NodeId(node)
                    budget.charge(UInt64(n.arity))
                    if np < Int(n.arity):
                        var kids = List[NodeId]()
                        for q in range(np):
                            kids.append(self.view.child(NodeId(node), q))
                        bare = engine.w[].intern_node(n.head, n.payload, Span(kids), budget)
                    var ty: UInt64
                    try:
                        ty = engine.term_type(UInt64(bare.index), budget)
                    except e:
                        raise _unwritable(String("a constant whose type is not computed: ", e))
                    self.view = engine.w[].view()
                    self.line(_quote(self.head_name(h)), budget)
                    self.line("const", budget)
                    self.type_(UInt32(ty), budget)
                    self.line("constTerm", budget)
                    for q in range(Int(n.arity) - 1, np - 1, -1):
                        work.append(_TermWork(_TermApply()))
                        work.append(_TermWork(_TermVisit(self.view.child(NodeId(node), q).index)))
        finally:
            binders.shrink(outer)

    def terms(mut self, hyps: HSetId, mut engine: Constructor, mut budget: Budget) raises StoreError:
        # A list of terms: a sequent's hypotheses.
        var binders = List[Int]()
        var n = self.view.hset_count(hyps)
        for i in range(n):
            self.term(self.view.hset_item(hyps, i).index, binders, engine, budget)
        self.line("nil", budget)
        for _ in range(n):
            self.line("cons", budget)

    # ------------------------------------------------------------------ proofs

    def proof(mut self, root: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError:
        # Every row of the proof after its premises, each into its slot (popped), iteratively.
        var stack: List[UInt32] = [root]
        while len(stack) > 0:
            var top = stack[len(stack) - 1]
            if Int(top) in self.row_key:
                _ = stack.pop()
                continue
            var premises = self.premises(top)
            var pending = False
            for p in premises:
                if Int(p) not in self.row_key:
                    stack.append(p)
                    pending = True
            if pending:
                continue
            _ = stack.pop()
            self.row(top, engine, budget)

    def premises(self, p: UInt32) raises StoreError -> List[UInt32]:
        var out = List[UInt32]()
        var rule = self.view.proof(ProofId(p)).rule
        var layout = proof_layout(rule).as_bytes()
        var n = Int(self.view.proof_ops_count(ProofId(p)))
        var ops = List[UInt32]()
        for i in range(n):
            ops.append(self.view.proof_operand(ProofId(p), i))
        if rule == RULE_SUBST or rule == RULE_LIFT or rule == RULE_SYM or rule == RULE_ABS_THM:
            out.append(ops[1] if rule == RULE_ABS_THM else ops[0])
        elif rule == RULE_TRANS or rule == RULE_APP_THM or rule == RULE_EQ_MP or rule == RULE_DEDUCT_ANTISYM or rule == RULE_PROVE_HYP:
            out.append(ops[0])
            out.append(ops[1])
        elif rule == RULE_IMP_ELIM or rule == RULE_AND_INTRO:
            out.append(ops[0])
            out.append(ops[1])
        elif rule == RULE_IMP_INTRO:
            out.append(ops[1])
        elif rule == RULE_AND_LEFT or rule == RULE_AND_RIGHT or rule == RULE_FORALL_ELIM or rule == RULE_OR_LEFT or rule == RULE_FALSE_ELIM:
            out.append(ops[0])
        elif rule == RULE_OR_RIGHT:
            out.append(ops[1])
        elif rule == RULE_OR_ELIM:
            out.append(ops[0])
            out.append(ops[1])
            out.append(ops[2])
        elif rule == RULE_FORALL_INTRO or rule == RULE_EQ_ABSTRACT:
            out.append(ops[1])
        elif rule == RULE_THM or rule == RULE_CONVERT or rule == RULE_EQ_SYM or rule == RULE_ND_LIFT or rule == RULE_EXPORT:
            out.append(ops[0])
        elif rule == RULE_EQ_TRANS:
            out.append(ops[0])
            out.append(ops[1])
        elif rule == RULE_EQ_APPLY:
            out.append(ops[0])
            for i in range(2, len(ops)):
                out.append(ops[i])
        elif rule == RULE_EQ_SUBST:
            out.append(ops[1])
            out.append(ops[2])
        elif rule == RULE_TRANSPORT:
            # The premise, and each hypothesis pair's judgment (`JC*LR;*HJ;`).
            out.append(ops[0])
            var hs = 3 + 2 * Int(ops[2])
            for i in range(Int(ops[hs])):
                out.append(ops[hs + 2 + 2 * i])
        _ = layout
        return out^

    def ref_row(mut self, p: UInt32, mut budget: Budget) raises StoreError:
        self.line(String(self.row_key[Int(p)]), budget)
        self.line("ref", budget)

    def row(mut self, p: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError:
        var r = self.view.proof(ProofId(p))
        var n = Int(self.view.proof_ops_count(ProofId(p)))
        var ops = List[UInt32]()
        for i in range(n):
            ops.append(self.view.proof_operand(ProofId(p), i))
        var binders = List[Int]()
        var rule = r.rule
        if rule == RULE_LIFT:
            # A theory move: the same sequent, no command.
            self.row_key[Int(p)] = self.row_key[Int(ops[0])]
            return
        if rule == RULE_REFL or rule == RULE_BETA_CONV or rule == RULE_ASSUME:
            self.term(ops[0], binders, engine, budget)
            self.line("refl" if rule == RULE_REFL else ("betaConv" if rule == RULE_BETA_CONV else "assume"), budget)
        elif rule == RULE_SYM:
            self.ref_row(ops[0], budget)
            self.line("sym", budget)
        elif rule == RULE_TRANS or rule == RULE_EQ_MP or rule == RULE_DEDUCT_ANTISYM or rule == RULE_PROVE_HYP:
            self.ref_row(ops[0], budget)
            self.ref_row(ops[1], budget)
            var name = "trans"
            if rule == RULE_EQ_MP:
                name = "eqMp"
            elif rule == RULE_DEDUCT_ANTISYM:
                name = "deductAntisym"
            elif rule == RULE_PROVE_HYP:
                name = "proveHyp"
            self.line(name, budget)
        elif rule == RULE_APP_THM:
            if n > 2 and ops[2] != 0:
                raise _unwritable("an appThm with a stated conclusion")
            self.ref_row(ops[0], budget)
            self.ref_row(ops[1], budget)
            self.line("appThm", budget)
        elif rule == RULE_ABS_THM:
            self.variable(ops[0], budget)
            self.ref_row(ops[1], budget)
            self.line("absThm", budget)
        elif rule == RULE_SUBST:
            # [[(name, type)...], [(var, term)...]], then the theorem.
            var at = 1
            var nt = Int(ops[at])
            at += 1
            for _ in range(nt):
                var tv = self.view.node(NodeId(ops[at]))
                if tv.arity != 0:
                    raise _unwritable("a sorted type variable")
                self.line(_quote(self.pool(UInt32(tv.payload)), global_=True), budget)
                self.type_(ops[at + 1], budget)
                self.line("nil", budget)
                self.line("cons", budget)
                self.line("cons", budget)
                at += 2
            self.line("nil", budget)
            for _ in range(nt):
                self.line("cons", budget)
            var nl = Int(ops[at])
            at += 1
            for _ in range(nl):
                self.variable(ops[at], budget)
                self.term(ops[at + 1], binders, engine, budget)
                self.line("nil", budget)
                self.line("cons", budget)
                self.line("cons", budget)
                at += 2
            self.line("nil", budget)
            for _ in range(nl):
                self.line("cons", budget)
            self.line("nil", budget)
            self.line("cons", budget)
            self.line("cons", budget)
            self.ref_row(ops[0], budget)
            self.line("subst", budget)
        elif rule == RULE_THM:
            # `use` of a Proven whose proof is the premise, concluding the declared statement K(s) (the checker's
            # `_thm`, V = Γ = ∅; §7.8). When the premise is that statement, its theorem. A closed premise with type
            # variables concludes them, K their key renaming (θ*, `closure_local_order`): the premise's theorem, then
            # `subst` of each θ*ᵢ by the parameter `?i`. The converter's `cite` makes such rows for a polymorphic
            # foundation Proven. A thm row of an open sequent is refused: it fails closed, and no producer reaches the
            # writer with one, since `Article.write` writes `theorem(proof)` and sessions declare only closed theorems.
            var q = self.view.proof(ProofId(ops[0]))
            if q.conclusion.index == r.conclusion.index and q.hyps.index == r.hyps.index:
                self.row_key[Int(p)] = self.row_key[Int(ops[0])]
                return
            var open = self.view.hset_count(q.hyps) != 0
            for i in range(self.view.dset_count(q.deps)):
                open = open or (self.view.dset_item(q.deps, i) >> 32) == DEP_LOCAL
            if open:
                raise _unwritable("a thm row concluding another sequent than its premise's")
            var order = engine.closure_local_order(UInt64(ops[0]), budget).type_variables.copy()
            self.view = engine.w[].view()
            var d = DeclId(ops[1])
            var params = Int(self.view.decl_operand(d, 2))
            var key = List[UInt32](length=len(order), fill=NONE)
            for j in range(params):
                var parameter = self.view.decl_operand(d, 3 + j)
                var k = _key_index(self.pool(UInt32(self.view.node(NodeId(parameter)).payload)))
                if k >= 0 and k < len(order):
                    key[k] = parameter
            for i in range(len(order)):
                if key[i] == NONE or self.view.node(NodeId(order[i])).arity != 0:
                    raise _unwritable("a thm row concluding another sequent than its premise's")
                self.line(_quote(self.pool(UInt32(self.view.node(NodeId(order[i])).payload)), global_=True), budget)
                self.type_(key[i], budget)
                self.line("nil", budget)
                self.line("cons", budget)
                self.line("cons", budget)
            self.line("nil", budget)
            for _ in range(len(order)):
                self.line("cons", budget)
            self.line("nil", budget)
            self.line("nil", budget)
            self.line("cons", budget)
            self.line("cons", budget)
            self.ref_row(ops[0], budget)
            self.line("subst", budget)
        elif rule == RULE_AXIOM or (rule >= RULE_DEFINE_CONST and rule <= RULE_DEFINE_INSTANCE):
            # `use` of a declaration's fact, as the row concludes it, assumed: an axiom's or a theorem's statement, a
            # definition's or an instance definition's equation, a specification's or a type definition's fact. The
            # declaration is an import's, the profile's or the core's; the read-back resolves the statement to it.
            if rule == RULE_DEFINE_CONST and self.view.decl_kind(DeclId(ops[0])) == DECL_CLASS:
                raise _unwritable("a class predicate's definition (Definition Y-8)")
            self.terms(r.hyps, engine, budget)
            self.term(r.conclusion.index, binders, engine, budget)
            self.line("axiom", budget)
        elif rule == RULE_CONVERT:
            # Conv: the premise's claim A and the target Q have one D_U (Corollary C-8a). To Q itself (always so when
            # U = ∅) it is the premise's theorem; otherwise ⊢ A = D_U(A) and ⊢ Q = D_U(Q) by δ for U and β, and
            # eqMp of the first with the second turned around.
            self.closed_claim(ops[0], engine, budget)
            var a = self.conclusion(ops[0])
            if ops[1] == a:
                self.row_key[Int(p)] = self.key(ops[0])
                return
            self.unfolding.clear()
            self.generation += 1
            for i in range(3, len(ops)):
                var head = self.view.head_of(DeclId(ops[i]), 0)
                if not head:
                    raise _unwritable("a conversion unfolding a definition with no head")
                self.unfolding[Int(head.value().index)] = Int(ops[i])
            var da = self.norm(a, [], engine, budget)
            var dq = self.norm(ops[1], [], engine, budget)
            self.unfolding.clear()
            self.generation += 1
            var aq = self.op2(self.or_refl(da[0], a, budget, engine), self.op1(self.or_refl(dq[0], ops[1], budget, engine), "sym", budget),
                              "trans", budget)
            self.put(aq, budget)
            self.put(self.key(ops[0]), budget)
            self.line("eqMp", budget)
        elif rule >= RULE_FIRST_AUTHORING:
            self.row_key[Int(p)] = self.nd_row(p, rule, ops, engine, budget)
            return
        else:
            raise _unwritable(String("a row of rule ", Int(rule), " (ofClass, an instance's or a class relation's witness)"))
        self.row_key[Int(p)] = self.define(budget)
        self.line("pop", budget)

    def theorem(mut self, proof: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError:
        """Export a theorem: its proof's rows, then `thm` of the proof's sequent."""
        self.proof(proof, engine, budget)
        var q = self.view.proof(ProofId(proof))
        var binders = List[Int]()
        self.ref_row(proof, budget)
        self.terms(q.hyps, engine, budget)
        self.term(q.conclusion.index, binders, engine, budget)
        self.line("thm", budget)

    # ------------------------------------------------------------------ natural deduction
    #
    # A natural-deduction row is written as an instance of a schema: a theorem with hypotheses over the variables
    # p and q, proved once per article from the classical profile's definitions of the connectives (HOL Light's
    # derivations), instantiated by `subst` and discharged by `proveHyp`. The definitions are the profile's
    # statements: their `axiom`s resolve to the profile on reading, so the article assumes nothing new.

    def store(mut self, mut budget: Budget) raises StoreError -> Int:
        var k = self.define(budget)
        self.line("pop", budget)
        return k

    def put(mut self, k: Int, mut budget: Budget) raises StoreError:
        self.line(String(k), budget)
        self.line("ref", budget)

    def op1(mut self, a: Int, command: StaticString, mut budget: Budget) raises StoreError -> Int:
        self.put(a, budget)
        self.line(command, budget)
        return self.store(budget)

    def op2(mut self, a: Int, b: Int, command: StaticString, mut budget: Budget) raises StoreError -> Int:
        self.put(a, budget)
        self.put(b, budget)
        self.line(command, budget)
        return self.store(budget)

    def node_term(mut self, t: UInt32, var binders: List[Int], mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # A bank term, its loose bound variables bound to the given `var` slots (innermost last), as a slot.
        self.term(t, binders, engine, budget)
        return self.store(budget)

    def new_var(mut self, name: String, type: UInt32, mut budget: Budget) raises StoreError -> Int:
        self.line(_quote(name), budget)
        self.type_(type, budget)
        self.line("var", budget)
        return self.store(budget)

    def var_term(mut self, v: Int, mut budget: Budget) raises StoreError -> Int:
        return self.op1(v, "varTerm", budget)

    def app_term(mut self, f: Int, x: Int, mut budget: Budget) raises StoreError -> Int:
        return self.op2(f, x, "appTerm", budget)

    def abs_term(mut self, v: Int, body: Int, mut budget: Budget) raises StoreError -> Int:
        return self.op2(v, body, "absTerm", budget)

    def axiom_of(mut self, statement: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # `⊢ φ` assumed: a profile statement, which the read-back resolves to the profile's provider.
        var binders = List[Int]()
        self.line("nil", budget)
        self.term(statement, binders, engine, budget)
        self.line("axiom", budget)
        return self.store(budget)

    def last2(self, n: UInt32) raises StoreError -> Tuple[UInt32, UInt32]:
        # An application's or a binary connective's two arguments: its last two children.
        var row = self.view.node(NodeId(n))
        if row.arity < 2:
            raise _unwritable("a binary term with fewer than two arguments")
        return (self.view.child(NodeId(n), Int(row.arity) - 2).index, self.view.child(NodeId(n), Int(row.arity) - 1).index)

    def body(self, lam: UInt32) raises StoreError -> UInt32:
        var row = self.view.node(NodeId(lam))
        if row.head.index != self.view.core().lam:
            raise _unwritable("a definition of another shape than the classical profile's")
        return self.view.child(NodeId(lam), 1).index

    def definition(self, name: StaticString) raises StoreError -> UInt32:
        # The statement of a profile definition, by its declaration's name.
        var n = Int(self.view.counts_at(self.view.top())[T_DECL])
        var bytes = List[UInt8]()
        for d in range(n):
            bytes.clear()
            var row = self.view.decl(DeclId(UInt32(d)))
            if row.name.index == NONE:
                continue
            self.view.append_bytes(row.name, bytes)
            if String(unsafe_from_utf8=bytes) == name:
                return self.view.decl_operand(DeclId(UInt32(d)), 1)
        raise _unwritable("natural deduction needs the classical profile's definitions of the connectives")

    def own_name(mut self, base: String) -> String:
        # A schema variable's name: `base`, or `base` with a number, so that no local of the bank has it.
        if base not in self.used_names:
            self.used_names[base] = True
            return base
        var i = 0
        while True:
            var name = String(base, i)
            i += 1
            if name not in self.used_names:
                self.used_names[name] = True
                return name

    def pq(mut self, mut budget: Budget) raises StoreError -> Tuple[Int, Int, Int, Int]:
        # The schemas' variables p and q : bool, and their terms.
        var vp = self.schema.get("var.p")
        if not vp:
            var prop = self.view.core().prop
            var p = self.new_var(self.own_name("p"), prop, budget)
            var q = self.new_var(self.own_name("q"), prop, budget)
            self.schema["var.p"] = p
            self.schema["var.q"] = q
            self.schema["term.p"] = self.var_term(p, budget)
            self.schema["term.q"] = self.var_term(q, budget)
        return (self.schema["var.p"], self.schema["var.q"], self.schema["term.p"], self.schema["term.q"])

    def truth(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # ⊢ T, from T = ((λp. p) = (λp. p)): EQ_MP (SYM T_DEF) (REFL (λp. p)).
        var known = self.schema.get("truth")
        if known:
            return known.value()
        var tdef = self.definition(_DEF_T)
        var sides = self.last2(tdef)
        var ident = self.last2(sides[1])[0]
        var ax = self.axiom_of(tdef, engine, budget)
        var refl = self.op1(self.node_term(ident, [], engine, budget), "refl", budget)
        var k = self.op2(ax if self.corrupt else self.op1(ax, "sym", budget), refl, "eqMp", budget)
        self.schema["truth"] = k
        self.schema["term.T"] = self.node_term(sides[0], [], engine, budget)
        return k

    def unfold(mut self, name: StaticString, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # ⊢ c p q = B[p, q] from the definition c = λp q. B: AP_THM twice and two β-steps.
        var key = String("unfold.", name)
        var known = self.schema.get(key)
        if known:
            return known.value()
        var pqs = self.pq(budget)
        var stmt = self.definition(name)
        var a = self.last2(stmt)[1]
        var a1 = self.body(a)
        var ax = self.axiom_of(stmt, engine, budget)
        var x1 = self.op2(ax, self.op1(pqs[2], "refl", budget), "appThm", budget)
        var x2 = self.op2(x1, self.op1(pqs[3], "refl", budget), "appThm", budget)
        var y1 = self.op1(self.app_term(self.node_term(a, [], engine, budget), pqs[2], budget), "betaConv", budget)
        var y2 = self.op2(y1, self.op1(pqs[3], "refl", budget), "appThm", budget)
        var open1 = self.node_term(a1, [pqs[0]], engine, budget)
        var y3 = self.op1(self.app_term(open1, pqs[3], budget), "betaConv", budget)
        var k = self.op2(x2, self.op2(y2, y3, "trans", budget), "trans", budget)
        self.schema[key] = k
        self.schema[String("const.", name)] = self.node_term(self.last2(stmt)[0], [], engine, budget)
        self.schema[String("body.", name)] = Int(self.body(a1))
        return k

    def binary(mut self, name: StaticString, a: Int, b: Int, mut budget: Budget) raises StoreError -> Int:
        # The term `c a b` for a connective whose definition `unfold` read.
        return self.app_term(self.app_term(self.schema[String("const.", name)], a, budget), b, budget)

    def conj(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # {p, q} ⊢ p ∧ q: from p = T and q = T, ABS f (f p q = f T T), then the definition backwards.
        var known = self.schema.get("conj")
        if known:
            return known.value()
        var pqs = self.pq(budget)
        var truth = self.truth(engine, budget)
        var unfold = self.unfold(_DEF_AND, engine, budget)
        var b = UInt32(self.schema[String("body.", _DEF_AND)])
        var l = self.last2(b)[0]
        var ep = self.op2(self.op1(pqs[2], "assume", budget), truth, "deductAntisym", budget)
        var eq = self.op2(self.op1(pqs[3], "assume", budget), truth, "deductAntisym", budget)
        var vf = self.new_var(self.own_name("f"), self.view.child(NodeId(l), 0).index, budget)
        var a1 = self.op2(self.op1(self.var_term(vf, budget), "refl", budget), ep, "appThm", budget)
        var a2 = self.op2(a1, eq, "appThm", budget)
        var ab = self.op2(vf, a2, "absThm", budget)
        var k = self.op2(self.op1(unfold, "sym", budget), ab, "eqMp", budget)
        self.schema["conj"] = k
        return k

    def conjunct(mut self, first: Bool, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # {p ∧ q} ⊢ p (or q): the definition, applied to the selector λx y. x (or y), β-reduced on both sides.
        var key = String("conjunct1") if first else String("conjunct2")
        var known = self.schema.get(key)
        if known:
            return known.value()
        var pqs = self.pq(budget)
        var truth = self.truth(engine, budget)
        var unfold = self.unfold(_DEF_AND, engine, budget)
        var t = self.schema["term.T"]
        var b = UInt32(self.schema[String("body.", _DEF_AND)])
        var sides = self.last2(b)
        var prop = self.view.core().prop
        var h = self.op1(self.binary(_DEF_AND, pqs[2], pqs[3], budget), "assume", budget)
        var u = self.op2(unfold, h, "eqMp", budget)
        var vx = self.new_var(self.own_name("x"), prop, budget)
        var vy = self.new_var(self.own_name("y"), prop, budget)
        var picked = vx if first else vy
        var sel = self.abs_term(vx, self.abs_term(vy, self.var_term(picked, budget), budget), budget)
        var w = self.op2(u, self.op1(sel, "refl", budget), "appThm", budget)
        # (λf. f p q) sel = sel p q = (λy. p or y) q = p (or q)
        var l1 = self.op1(self.app_term(self.node_term(sides[0], [pqs[0], pqs[1]], engine, budget), sel, budget),
                          "betaConv", budget)
        var lhs = self.reduce_selector(l1, sel, vy, picked, pqs[2], pqs[3], first, budget)
        var r1 = self.op1(self.app_term(self.node_term(sides[1], [pqs[0], pqs[1]], engine, budget), sel, budget),
                          "betaConv", budget)
        var rhs = self.reduce_selector(r1, sel, vy, picked, t, t, first, budget)
        var pt = self.op2(self.op1(lhs, "sym", budget), self.op2(w, rhs, "trans", budget), "trans", budget)
        var k = self.op2(self.op1(pt, "sym", budget), truth, "eqMp", budget)
        self.schema[key] = k
        return k

    def reduce_selector(mut self, step: Int, sel: Int, vy: Int, picked: Int, a: Int, b: Int, first: Bool,
                        mut budget: Budget) raises StoreError -> Int:
        # From ⊢ X = sel a b, the theorem ⊢ X = a (first) or ⊢ X = b: two β-steps through (λy. a or y) b.
        var s1 = self.op1(self.app_term(sel, a, budget), "betaConv", budget)
        var s2 = self.op2(s1, self.op1(b, "refl", budget), "appThm", budget)
        var inner = self.abs_term(vy, a if first else self.var_term(vy, budget), budget)
        var s3 = self.op1(self.app_term(inner, b, budget), "betaConv", budget)
        _ = picked
        return self.op2(step, self.op2(s2, s3, "trans", budget), "trans", budget)

    def impi(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # {(p ∧ q) = p} ⊢ p ⇒ q: the definition of ⇒ backwards.
        var known = self.schema.get("impi")
        if known:
            return known.value()
        var pqs = self.pq(budget)
        var unfold = self.unfold(_DEF_IMP, engine, budget)
        var c = UInt32(self.schema[String("body.", _DEF_IMP)])
        var h = self.op1(self.node_term(c, [pqs[0], pqs[1]], engine, budget), "assume", budget)
        var k = self.op2(self.op1(unfold, "sym", budget), h, "eqMp", budget)
        self.schema["impi"] = k
        return k

    def mp(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # {p ⇒ q, p} ⊢ q: the definition gives (p ∧ q) = p; with p, p ∧ q; CONJUNCT2.
        var known = self.schema.get("mp")
        if known:
            return known.value()
        var pqs = self.pq(budget)
        var unfold = self.unfold(_DEF_IMP, engine, budget)
        var conj2 = self.conjunct(False, engine, budget)
        var h = self.op1(self.binary(_DEF_IMP, pqs[2], pqs[3], budget), "assume", budget)
        var e = self.op2(unfold, h, "eqMp", budget)
        var pq = self.op2(self.op1(e, "sym", budget), self.op1(pqs[2], "assume", budget), "eqMp", budget)
        var k = self.op2(pq, conj2, "proveHyp", budget)
        self.schema["mp"] = k
        return k

    def instance(mut self, schema: Int, p: UInt32, q: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # The schema with p and q replaced by the bank's terms: `subst` of [[], [(p, P), (q, Q)]].
        var pqs = self.pq(budget)
        var binders = List[Int]()
        self.line("nil", budget)
        self.put(pqs[0], budget)
        self.term(p, binders, engine, budget)
        self.line("nil", budget)
        self.line("cons", budget)
        self.line("cons", budget)
        self.put(pqs[1], budget)
        self.term(q, binders, engine, budget)
        self.line("nil", budget)
        self.line("cons", budget)
        self.line("cons", budget)
        self.line("nil", budget)
        self.line("cons", budget)
        self.line("cons", budget)
        self.line("nil", budget)
        self.line("cons", budget)
        self.line("cons", budget)
        self.put(schema, budget)
        self.line("subst", budget)
        return self.store(budget)

    def head_of(self, n: UInt32) raises StoreError -> UInt32:
        # A term's head: an application spine's function's head, else the node's own.
        var row = self.view.node(NodeId(n))
        if row.head.index == self.view.core().app:
            return self.view.node(self.view.child(NodeId(n), 0)).head.index
        return row.head.index

    def arguments(mut self, n: UInt32, name: StaticString, mut engine: Constructor, mut budget: Budget) raises StoreError -> Tuple[UInt32, UInt32]:
        # A binary connective's two arguments, its head checked against the connective the definition defines.
        _ = self.unfold(name, engine, budget)
        var def_head = self.head_of(self.last2(self.definition(name))[0])
        if self.head_of(n) != def_head:
            raise _unwritable(String("a premise of another connective than ", name))
        return self.last2(n)

    def closed_claim(mut self, q: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError:
        # A natural-deduction row reads a sequent premise as its closure (Definition LC-21(1)): ⇒ over its hypotheses
        # in the structural order, the last innermost, then ∀ over its locals in binding order, the last innermost: the
        # row closure cl_r. The closure is the engine's (`Constructor.claim`, the checker's construction), and the
        # writer takes both orders from it, so the two cannot disagree: its ∀ spine gives the order the locals are
        # generalized in (GEN at their types), matched by a walk of the premise's terms against the claim's
        # (`match_binders`), and its ⇒ spine the order the hypotheses are discharged in (DISCH). `key` and
        # `conclusion` read it for the premise.
        var row = self.view.proof(ProofId(q))
        if row.rule >= RULE_FIRST_AUTHORING or Int(q) in self.claim_node:
            return
        var mine = List[UInt32]()
        for i in range(self.view.dset_count(row.deps)):
            var item = self.view.dset_item(row.deps, i)
            if (item >> 32) == DEP_LOCAL:
                mine.append(UInt32(item & 0xFFFF_FFFF))
        var n = self.view.hset_count(row.hyps)
        if n == 0 and len(mine) == 0:
            return
        var core = self.view.core()
        var claim = engine.claim(q, budget).index
        self.view = engine.w[].view()
        # The locals in the order of the claim's ∀ spine, outermost first.
        var locals = List[Tuple[UInt64, UInt32]]()
        for l in self.match_binders(claim, mine, row, budget):
            locals.append((UInt64(0), l))
        # The hypotheses in the claim's order: its ⇒ antecedents under its ∀s, each matched with a hypothesis whose
        # locals are abstracted as the claim abstracts them.
        var body = claim
        for _ in range(len(locals)):
            var bn = self.view.node(NodeId(body))
            if bn.head.index != core.forall_ or bn.arity != 2:
                raise _unwritable("a sequent premise's closure of another shape than its locals'")
            body = self.view.child(NodeId(self.view.child(NodeId(body), 1).index), 1).index
        var abstracted = Dict[Int, UInt32]()
        for i in range(n):
            var h = self.view.hset_item(row.hyps, i).index
            var a = h
            for j in range(len(locals)):
                a = self.abstract(a, locals[j][1], len(locals) - 1 - j, engine, budget)
            abstracted[Int(a)] = h
        var order = List[UInt32]()
        for _ in range(n):
            var bn = self.view.node(NodeId(body))
            var found = abstracted.get(Int(self.view.child(NodeId(body), 0).index)) if bn.head.index == core.imp and bn.arity == 2 else None
            if not found:
                raise _unwritable("a sequent premise's closure of another shape than its hypotheses'")
            order.append(found.value())
            body = self.view.child(NodeId(body), 1).index
        var conclusion = row.conclusion.index
        for j in range(len(locals)):
            conclusion = self.abstract(conclusion, locals[j][1], len(locals) - 1 - j, engine, budget)
        if conclusion != body:
            raise _unwritable("a sequent premise's closure of another conclusion than its own")
        var thm = self.row_key[Int(q)]
        var acc = row.conclusion.index
        for i in range(n - 1, -1, -1):
            var h = order[i]
            thm = self.disch_s(thm, self.node_term(h, [], engine, budget), self.node_term(acc, [], engine, budget),
                               engine, budget)
            acc = self.raw(core.imp, 0, [h, acc], engine, budget)
        if len(locals) > 0:
            _ = self.forall_vars(engine, budget)
        for i in range(len(locals) - 1, -1, -1):
            var local = locals[i][1]
            var tau = self.view.local(LocalId(locals[i][1])).type.index
            var pqs = self.pq(budget)
            var eqt = self.op2(thm, self.inst(self.eqt(engine, budget), NONE, [(pqs[0], self.node_term(acc, [], engine, budget))],
                                              budget), "proveHyp", budget)
            self.variable(locals[i][1], budget)
            var v = self.store(budget)
            var abs = self.op2(v, eqt, "absThm", budget)
            var lam = self.raw(core.lam, 0, [tau, self.abstract(acc, local, 0, engine, budget)], engine, budget)
            thm = self.op2(abs, self.instance_pred(self.gen(engine, budget), lam, NONE, engine, budget), "proveHyp", budget)
            acc = self.raw(core.forall_, 0, [tau, lam], engine, budget)
        self.claim_key[Int(q)] = thm
        self.claim_node[Int(q)] = claim

    def match_binders(self, claim: UInt32, mine: List[UInt32], row: ProofRow, mut budget: Budget) raises StoreError -> List[UInt32]:
        """The locals of a sequent premise in the order its closure `claim` binds them, outermost first.

        A walk of the premise's conclusion against the claim's body, and of
        each of its hypotheses against an antecedent, maps each binder to the
        local whose occurrences it replaced. A local that occurs in no term,
        a retained one, takes a binder of its type that no occurrence named;
        two such locals of one type give one closure either way.
        """
        var core = self.view.core()
        var k = len(mine)
        var types = List[UInt32]()
        var body = claim
        for _ in range(k):
            var bn = self.view.node(NodeId(body))
            if bn.head.index != core.forall_ or bn.arity != 2:
                raise _unwritable("a sequent premise's closure of another shape than its locals'")
            var lam = self.view.child(NodeId(body), 1).index
            types.append(self.view.child(NodeId(lam), 0).index)
            body = self.view.child(NodeId(lam), 1).index
        var binder = List[Int](length=k, fill=-1)
        var antecedents = List[UInt32]()
        var n = self.view.hset_count(row.hyps)
        for _ in range(n):
            var bn = self.view.node(NodeId(body))
            if bn.head.index != core.imp or bn.arity != 2:
                raise _unwritable("a sequent premise's closure of another shape than its hypotheses'")
            antecedents.append(self.view.child(NodeId(body), 0).index)
            body = self.view.child(NodeId(body), 1).index
        if not self.walk(row.conclusion.index, body, mine, binder, budget):
            raise _unwritable("a sequent premise's closure of another conclusion than its own")
        var used = List[Bool](length=n, fill=False)
        for a in antecedents:
            var matched = False
            for i in range(n):
                if used[i]:
                    continue
                var trial = binder.copy()
                if self.walk(self.view.hset_item(row.hyps, i).index, a, mine, trial, budget):
                    binder = trial^
                    used[i] = True
                    matched = True
                    break
            if not matched:
                raise _unwritable("a sequent premise's closure of another shape than its hypotheses'")
        var out = List[UInt32]()
        for j in range(k):
            if binder[j] < 0:
                for m in range(k):
                    if m not in binder and self.view.local(LocalId(mine[m])).type.index == types[j]:
                        binder[j] = m
                        break
                if binder[j] < 0:
                    raise _unwritable("a sequent premise's closure binds a local it does not have")
            out.append(mine[binder[j]])
        return out^

    def walk(self, t: UInt32, u: UInt32, mine: List[UInt32], mut binder: List[Int], mut budget: Budget) raises StoreError -> Bool:
        """Whether `u` is `t` with the locals of `mine` replaced by bound variables of the k binders around it,
        consistently with `binder` (binder index, outermost first, to the position in `mine`), which it extends."""
        var core = self.view.core()
        var k = len(mine)
        var seen = Dict[Tuple[UInt32, UInt32, Int], Bool]()
        var stack: List[Tuple[UInt32, UInt32, Int]] = [(t, u, 0)]
        while len(stack) > 0:
            var top = stack.pop()
            var a = top[0]
            var b = top[1]
            var inner = top[2]
            var key = (a, b, inner)
            if key in seen:
                continue
            seen[key] = True
            budget.charge(1)
            var x = self.view.node(NodeId(a))
            var y = self.view.node(NodeId(b))
            if x.head.index == core.local:
                var m = -1
                for i in range(k):
                    if UInt64(mine[i]) == x.payload:
                        m = i
                if m < 0:
                    if a != b:
                        return False
                    continue
                if y.head.index != core.bvar or y.payload < UInt64(inner) or y.payload >= UInt64(inner + k):
                    return False
                var j = k - 1 - Int(y.payload - UInt64(inner))
                if binder[j] == m:
                    continue
                if binder[j] >= 0 or m in binder:
                    return False
                binder[j] = m
                continue
            if a == b:
                # No local of `mine` below: abstracting one changes every node above it.
                continue
            if x.head.index != y.head.index or x.payload != y.payload or x.arity != y.arity:
                return False
            for i in range(Int(x.arity)):
                var d = inner + 1 if x.head.index == core.lam and i == 1 else inner
                stack.append((self.view.child(NodeId(a), i).index, self.view.child(NodeId(b), i).index, d))
        return True

    def abstract(mut self, t: UInt32, local: UInt32, k: Int, mut engine: Constructor, mut budget: Budget) raises StoreError -> UInt32:
        # t[local := bvar(k)], postorder over (node, depth). The operation tag separates this from lift/instantiate.
        # Keep unchanged results too: a shared local-free DAG must not be traversed once per occurrence (G2/G3).
        var work: List[Tuple[UInt32, Int, Bool]] = [(t, k, False)]
        var core = self.view.core()
        while len(work):
            budget.charge(1)
            var task = work.pop()
            var key = (UInt8(2), task[0], Int(local), task[1])
            if key in self.shifted:
                continue
            var n = self.view.node(NodeId(task[0]))
            if n.head.index == core.local:
                self.shifted[key] = self.raw(core.bvar, UInt64(task[1]), [], engine, budget) if n.payload == UInt64(local) else task[0]
            elif n.arity == 0:
                self.shifted[key] = task[0]
            elif not task[2]:
                budget.charge(UInt64(n.arity) + 1)
                work.append((task[0], task[1], True))
                for q in range(Int(n.arity) - 1, -1, -1):
                    var inner = task[1] + 1 if n.head.index == core.lam and q == 1 else task[1]
                    work.append((self.view.child(NodeId(task[0]), q).index, inner, False))
            else:
                budget.charge(UInt64(n.arity))
                var kids = List[UInt32]()
                var same = True
                for q in range(Int(n.arity)):
                    var c = self.view.child(NodeId(task[0]), q).index
                    var inner = task[1] + 1 if n.head.index == core.lam and q == 1 else task[1]
                    var d = self.shifted[(UInt8(2), c, Int(local), inner)]
                    same = same and d == c
                    kids.append(d)
                self.shifted[key] = task[0] if same else self.raw(n.head.index, n.payload, kids, engine, budget)
        return self.shifted[(UInt8(2), t, Int(local), k)]

    def key(self, q: UInt32) raises StoreError -> Int:
        # A premise's theorem as a natural-deduction row reads it: its closure's for a sequent with locals or
        # hypotheses (`closed_claim`), else its own.
        var c = self.claim_key.get(Int(q))
        return c.value() if c else self.row_key[Int(q)]

    def conclusion(self, p: UInt32) raises StoreError -> UInt32:
        # A row's conclusion, or a sequent premise's closure (`closed_claim`).
        var c = self.claim_node.get(Int(p))
        return c.value() if c else self.view.proof(ProofId(p)).conclusion.index

    def nd_row(mut self, p: UInt32, rule: UInt8, ops: List[UInt32], mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # One natural-deduction row as OpenTheory commands; the result's slot.
        var binders = List[Int]()
        for q in self.premises(p):
            self.closed_claim(q, engine, budget)
        if rule == RULE_HYPOTHESIS:
            var h = self.view.context(CtxId(ops[1]))
            self.term(h.entry, binders, engine, budget)
            self.line("assume", budget)
            return self.store(budget)
        if rule == RULE_TRUTH:
            return self.truth(engine, budget)
        if rule == RULE_IMP_INTRO:
            # DISCH: A ⊢ q gives A ∪ {p} ⊢ p ∧ q (CONJ); with {p ∧ q} ⊢ p, deductAntisym gives A - {p} ⊢ (p ∧ q) = p;
            # the definition of ⇒ backwards.
            var a = self.view.context(CtxId(ops[0])).entry
            var q = self.conclusion(ops[1])
            var conj = self.instance(self.conj(engine, budget), a, q, engine, budget)
            var both = self.op2(self.key(ops[1]), conj, "proveHyp", budget)
            var first = self.instance(self.conjunct(True, engine, budget), a, q, engine, budget)
            var eq = self.op2(both, first, "deductAntisym", budget)
            return self.op2(eq, self.instance(self.impi(engine, budget), a, q, engine, budget), "proveHyp", budget)
        if rule == RULE_IMP_ELIM:
            var pq = self.arguments(self.conclusion(ops[0]), _DEF_IMP, engine, budget)
            var mp = self.instance(self.mp(engine, budget), pq[0], pq[1], engine, budget)
            var r1 = self.op2(self.key(ops[0]), mp, "proveHyp", budget)
            return self.op2(self.key(ops[1]), r1, "proveHyp", budget)
        if rule == RULE_AND_INTRO:
            var a = self.conclusion(ops[0])
            var q = self.conclusion(ops[1])
            var conj = self.instance(self.conj(engine, budget), a, q, engine, budget)
            var r1 = self.op2(self.key(ops[0]), conj, "proveHyp", budget)
            return self.op2(self.key(ops[1]), r1, "proveHyp", budget)
        if rule == RULE_AND_LEFT or rule == RULE_AND_RIGHT:
            var pq = self.arguments(self.conclusion(ops[0]), _DEF_AND, engine, budget)
            var part = self.instance(self.conjunct(rule == RULE_AND_LEFT, engine, budget), pq[0], pq[1], engine, budget)
            return self.op2(self.key(ops[0]), part, "proveHyp", budget)
        if rule == RULE_FORALL_INTRO:
            # GEN: A ⊢ φ gives A ⊢ φ = T (EQT_INTRO's instance), A ⊢ (λx. φ) = (λx. T) (absThm: x is not free in A, the
            # rule's eigenvariable condition), and GEN's instance at P := λx. φ discharges its hypothesis.
            var lam = self.forall_body(self.conclusion(p), engine, budget)
            var phi = self.conclusion(ops[1])
            var eqt = self.op2(self.key(ops[1]), self.instance(self.eqt(engine, budget), phi, phi, engine, budget),
                               "proveHyp", budget)
            self.variable(ops[0], budget)
            var v = self.store(budget)
            var abs = self.op2(v, eqt, "absThm", budget)
            var inst = self.instance_pred(self.gen(engine, budget), lam, NONE, engine, budget)
            return self.op2(abs, inst, "proveHyp", budget)
        if rule == RULE_FORALL_ELIM:
            # SPEC: its instance at P := λx. φ, y := t gives {∀(λx. φ)} ⊢ (λx. φ) t; discharged by the premise, then
            # β-reduced to φ[t].
            var lam = self.forall_body(self.conclusion(ops[0]), engine, budget)
            var inst = self.instance_pred(self.spec(engine, budget), lam, ops[1], engine, budget)
            var applied = self.op2(self.key(ops[0]), inst, "proveHyp", budget)
            # (λx. φ) t to its β-normal form, the row's conclusion: as many β-steps as it takes.
            var redex = self.raw(self.view.core().app, 0, [lam, ops[1]], engine, budget)
            var beta = self.norm(redex, [], engine, budget)
            return self.op2(beta[0], applied, "eqMp", budget)
        if rule == RULE_EQ_REFL:
            # Refl: ⊢ t = t, `refl`; canonical, the conclusion is True for a literal, TRUTH then.
            if self.conclusion(p) == self.view.core().true_:
                return self.truth(engine, budget)
            self.term(ops[1], binders, engine, budget)
            self.line("refl", budget)
            return self.store(budget)
        if rule == RULE_EQ_ABSTRACT:
            # ξ is OpenTheory's absThm: Γ ⊢ a = b gives Γ ⊢ (λx. a) = (λx. b), x not free in Γ (the rule's eigenvariable
            # condition). No schema: it needs no profile.
            self.variable(ops[0], budget)
            var v = self.store(budget)
            return self.op2(v, self.key(ops[1]), "absThm", budget)
        if rule == RULE_OR_LEFT:
            # DISJ1 at p := A, q := B, discharged by the premise.
            var inst = self.instance(self.disj(True, engine, budget), self.conclusion(ops[0]), ops[1], engine, budget)
            return self.op2(self.key(ops[0]), inst, "proveHyp", budget)
        if rule == RULE_OR_RIGHT:
            # DISJ2 at p := A, q := B, discharged by the premise.
            var inst = self.instance(self.disj(False, engine, budget), ops[0], self.conclusion(ops[1]), engine, budget)
            return self.op2(self.key(ops[1]), inst, "proveHyp", budget)
        if rule == RULE_OR_ELIM:
            # DISJ_CASES at p := A, q := B, r := C, its three hypotheses discharged by the premises.
            var ab = self.arguments(self.conclusion(ops[0]), _DEF_OR, engine, budget)
            var ac = self.arguments(self.conclusion(ops[1]), _DEF_IMP, engine, budget)
            var cases = self.disj_cases(engine, budget)
            var a = self.node_term(ab[0], [], engine, budget)
            var b = self.node_term(ab[1], [], engine, budget)
            var c = self.node_term(ac[1], [], engine, budget)
            var pqs = self.pq(budget)
            var vr = self.r_var(budget)
            var inst = self.inst(cases, NONE, [(pqs[0], a), (pqs[1], b), (vr[0], c)], budget)
            var r1 = self.op2(self.key(ops[2]), inst, "proveHyp", budget)
            var r2 = self.op2(self.key(ops[1]), r1, "proveHyp", budget)
            return self.op2(self.key(ops[0]), r2, "proveHyp", budget)
        if rule == RULE_FALSE_ELIM:
            # CONTR at q := Q, discharged by the premise.
            var contr = self.contr(engine, budget)
            if self.head_of(self.conclusion(ops[0])) != self.head_of(self.last2(self.definition(_DEF_FALSE))[0]):
                raise _unwritable("a premise of false_elim that is not F")
            var inst = self.instance(contr, ops[1], ops[1], engine, budget)
            return self.op2(self.key(ops[0]), inst, "proveHyp", budget)
        if rule == RULE_EQ_SYM:
            # Sym: OpenTheory's `sym` of the premise's theorem.
            return self.op1(self.key(ops[0]), "sym", budget)
        if rule == RULE_EQ_TRANS:
            # Trans: OpenTheory's `trans`; the middle terms are one node (the rule's side condition).
            return self.op2(self.key(ops[0]), self.key(ops[1]), "trans", budget)
        if rule == RULE_EQ_APPLY:
            # Cong: appThm of ⊢ f = g with each ⊢ aᵢ = bᵢ gives ⊢ f ā = g b̄; the rule's conclusion is each side's
            # canonical application, which the writer reaches by β (`norm`, nothing unfolded): ⊢ f ā = (f ā)↓ and
            # ⊢ g b̄ = (g b̄)↓, chained around the congruence. An ACU spine or a literal is not β's form: the read-back
            # refuses it.
            var fg = self.conclusion(ops[0])
            var thm = self.key(ops[0])
            var left = self.view.child(NodeId(fg), 1).index
            var right = self.view.child(NodeId(fg), 2).index
            for i in range(2, len(ops)):
                var ab = self.conclusion(ops[i])
                thm = self.op2(thm, self.key(ops[i]), "appThm", budget)
                left = self.apply(left, self.view.child(NodeId(ab), 1).index, engine, budget)
                right = self.apply(right, self.view.child(NodeId(ab), 2).index, engine, budget)
            return self.normalized_equation(thm, left, right, engine, budget)
        if rule == RULE_EQ_SUBST:
            # Subst: appThm of ⊢ P = P (refl) with ⊢ a = b gives ⊢ P a = P b; normalized by β on both sides, it is
            # ⊢ A_q = φ (the rule's canonical applications), and eqMp with q's theorem gives φ.
            var ab = self.conclusion(ops[1])
            var refl = self.refl_under(ops[0], [], engine, budget)
            var app = self.op2(refl, self.key(ops[1]), "appThm", budget)
            var pa = self.apply(ops[0], self.view.child(NodeId(ab), 1).index, engine, budget)
            var pb = self.apply(ops[0], self.view.child(NodeId(ab), 2).index, engine, budget)
            var eq = self.normalized_equation(app, pa, pb, engine, budget)
            return self.op2(eq, self.key(ops[2]), "eqMp", budget)
        if rule == RULE_EXPORT:
            return self.export_row(ops[0], ops[1], engine, budget)
        if rule == RULE_TRANSPORT:
            return self.transport_row(ops, engine, budget)
        if rule == RULE_ND_LIFT:
            # LIFT (Theorem D-7): the same theorem in a larger theory; an article has one theory, so no command.
            return self.key(ops[0])
        raise _unwritable(String("the natural-deduction rule ", Int(rule) - 0x40, " (not yet written)"))

    def entry_frame(self, f: UInt32) raises StoreError -> UInt32:
        # The nearest frame at or above f with an entry; the empty frame 0 when none.
        var x = f
        while x != 0 and self.view.context(CtxId(x)).entry_kind == 0:
            x = self.view.context(CtxId(x)).parent.index
        return x

    def export_row(mut self, q: UInt32, outer: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # Export (Theorem D-4, K1.9) as the checker walks it: q's chain from its entry frame up to the outer frame's,
        # innermost first; each hypothesis q uses is discharged (DISCH, as imp_intro) and each local q uses is
        # generalized (GEN, as forall_intro: absThm, its eigenvariable condition being the rule's A08); unused entries
        # and frames without one are skipped. A sequent premise is read at the root frame, so nothing is discharged.
        var row = self.view.proof(ProofId(q))
        var used = Dict[Int, Bool]()
        var seen = GraphScratch[UInt8]()
        if row.rule >= RULE_FIRST_AUTHORING:
            for i in range(self.view.dset_count(row.deps)):
                var item = self.view.dset_item(row.deps, i)
                if (item >> 32) == DEP_HYP or (item >> 32) == DEP_LOCAL:
                    used[Int(item)] = True
        var thm = self.key(q)
        var acc = self.conclusion(q)
        var core = self.view.core()
        var eo = self.entry_frame(outer)
        var f = self.entry_frame(row.context.index) if row.rule >= RULE_FIRST_AUTHORING else UInt32(0)
        while f != eo:
            if f == 0:
                raise _unwritable("an export whose outer frame is not on its premise's chain")
            var c = self.view.context(CtxId(f))
            if c.entry_kind == ENTRY_ASSUME and Int((DEP_HYP << 32) | UInt64(f)) in used:
                thm = self.disch_s(thm, self.node_term(c.entry, [], engine, budget), self.node_term(acc, [], engine, budget),
                                   engine, budget)
                acc = self.raw(core.imp, 0, [c.entry, acc], engine, budget)
                # The discharged hypothesis's locals join what is generalized (Definition LC-10), as the checker's.
                self.locals_of(c.entry, used, seen, budget)
            elif c.entry_kind == ENTRY_FIX and Int((DEP_LOCAL << 32) | UInt64(c.entry)) in used:
                var local = self.view.local(LocalId(c.entry))
                var eqt = self.op2(thm, self.instance(self.eqt(engine, budget), acc, acc, engine, budget), "proveHyp",
                                   budget)
                self.variable(c.entry, budget)
                var v = self.store(budget)
                var abs = self.op2(v, eqt, "absThm", budget)
                var lam = self.raw(core.lam, 0, [local.type.index, self.abstract(acc, c.entry, 0, engine, budget)],
                                   engine, budget)
                thm = self.op2(abs, self.instance_pred(self.gen(engine, budget), lam, NONE, engine, budget), "proveHyp",
                               budget)
                acc = self.raw(core.forall_, 0, [local.type.index, lam], engine, budget)
            f = self.entry_frame(c.parent.index)
        return thm

    def transport_row(mut self, ops: List[UInt32], mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # Transport (Theorem D-5, K1.12): OpenTheory's `subst` of the map's locals (INST; simultaneous, the hypotheses
        # included), then `proveHyp` of each hypothesis the premise uses by its pair's judgment, which concludes it
        # under the substitution. The premise's frames are dropped: the result's hypotheses are the judgments'.
        var p = ops[0]
        var nl = Int(ops[2])
        var hs = 3 + 2 * nl
        var nh = Int(ops[hs])
        var binders = List[Int]()
        self.line("nil", budget)
        for i in range(nl):
            self.variable(ops[3 + 2 * i], budget)
            self.term(ops[4 + 2 * i], binders, engine, budget)
            self.line("nil", budget)
            self.line("cons", budget)
            self.line("cons", budget)
        self.line("nil", budget)
        for _ in range(nl):
            self.line("cons", budget)
        self.line("nil", budget)
        self.line("cons", budget)
        self.line("cons", budget)
        self.put(self.key(p), budget)
        self.line("subst", budget)
        var thm = self.store(budget)
        # `subst` leaves A[m] as substituted; the rule's terms are canonical. β-normalize what a λ put in an applied
        # position (`norm`; nothing when nothing changes): each hypothesis's instance before its judgment discharges
        # it, and the conclusion.
        var map = Dict[Int, UInt32]()
        for i in range(nl):
            map[Int(ops[3 + 2 * i])] = ops[4 + 2 * i]
        var memo = Dict[Int, UInt32]()
        var conclusion = self.lsubst(self.conclusion(p), map, memo, engine, budget)
        var row = self.view.proof(ProofId(p))
        if row.rule < RULE_FIRST_AUTHORING:
            return self.normalized(thm, conclusion, engine, budget)
        for i in range(self.view.dset_count(row.deps)):
            var item = self.view.dset_item(row.deps, i)
            if (item >> 32) != DEP_HYP:
                continue
            var h = UInt32(item & 0xFFFF_FFFF)
            var found = -1
            for j in range(nh):
                if ops[hs + 1 + 2 * j] == h:
                    found = j
            if found < 0:
                raise _unwritable("a transport that does not map a hypothesis its premise uses")
            var judgment = self.key(ops[hs + 2 + 2 * found])
            var raw = self.lsubst(self.view.context(CtxId(h)).entry, map, memo, engine, budget)
            var nh_ = self.norm(raw, [], engine, budget)
            if nh_[0] >= 0:
                # ⊢ A_h[m]↓ by the judgment, back to the instance subst left: eqMp of ⊢ A_h[m]↓ = A_h[m].
                judgment = self.op2(self.op1(nh_[0], "sym", budget), judgment, "eqMp", budget)
            thm = self.op2(judgment, thm, "proveHyp", budget)
        return self.normalized(thm, conclusion, engine, budget)

    def normalized(mut self, thm: Int, t: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # Γ ⊢ t to Γ ⊢ t↓ (β, nothing unfolded): eqMp of ⊢ t = t↓; the theorem itself when t is normal.
        var n = self.norm(t, [], engine, budget)
        return self.op2(n[0], thm, "eqMp", budget) if n[0] >= 0 else thm

    def lsubst(mut self, t: UInt32, map: Dict[Int, UInt32], mut memo: Dict[Int, UInt32], mut engine: Constructor,
               mut budget: Budget) raises StoreError -> UInt32:
        # t with the locals of `map` (by id, a local node's payload) replaced by their terms, simultaneously, as `subst` does; the terms are
        # closed under binders, so nothing shifts. Not canonicalized. Each node once (`memo`, kept across calls with
        # the same map), one unit each: a shared subterm costs once, not once per path.
        var known = memo.get(Int(t))
        if known:
            return known.value()
        var graph = _StoreDagNodeGraph(self.view)
        var handler = _LsubstFold(self, map, memo, engine, budget)
        return dag_fold(graph, t, handler)

    def locals_of(self, t: UInt32, mut used: Dict[Int, Bool], mut seen: GraphScratch[UInt8], mut budget: Budget) raises StoreError:
        # The locals of t, as DEP_LOCAL items, into `used`. Each node once (`seen`), one unit each.
        var graph = _StoreDagNodeGraph(self.view)
        var visitor = _LocalsOfVisitor(self.view, self.locals, used, budget)
        dag_visit_memoized(graph, t, visitor, seen, keep_memo=True)

    def apply(mut self, f: UInt32, a: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError -> UInt32:
        # f a as the bank spells an application before β: a constant's spine or an `app` node gains the argument; any
        # other function (an abstraction, a local) heads a new `app` node. `norm` then β-reduces.
        var core = self.view.core()
        var n = self.view.node(NodeId(f))
        var h = n.head.index
        if h == core.lam or h == core.bvar or h == core.local or h == core.tvar:
            return self.raw(core.app, 0, [f, a], engine, budget)
        var kids = List[UInt32]()
        for q in range(Int(n.arity)):
            kids.append(self.view.child(NodeId(f), q).index)
        kids.append(a)
        return self.raw(h, n.payload, kids, engine, budget)

    def normalized_equation(mut self, thm: Int, left: UInt32, right: UInt32, mut engine: Constructor,
                            mut budget: Budget) raises StoreError -> Int:
        # From ⊢ left = right, ⊢ left↓ = right↓ by β on each side (`norm`, nothing unfolded). The read-back takes terms
        # canonically, so a spine the β step leaves as an `app` node reads as the rule's form; a canonical form that is
        # not β's (an ACU spine re-sorted, a literal computed) is refused there, as the writer is untrusted.
        var nl = self.norm(left, [], engine, budget)
        var nr = self.norm(right, [], engine, budget)
        var out = thm
        if nl[0] >= 0:
            out = self.op2(self.op1(nl[0], "sym", budget), out, "trans", budget)
        if nr[0] >= 0:
            out = self.op2(out, nr[0], "trans", budget)
        return out

    # ---------------------------------------------------------------- ∀: GEN and SPEC

    def forall_body(mut self, n: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError -> UInt32:
        # The λ a ∀ applies to, its head checked against the definition's ∀.
        var def_head = self.head_of(self.last2(self.definition(_DEF_FORALL))[0])
        if self.head_of(n) != def_head:
            raise _unwritable("a premise that is not a universal quantification")
        var row = self.view.node(NodeId(n))
        var lam = self.view.child(NodeId(n), Int(row.arity) - 1).index
        if self.view.node(NodeId(lam)).head.index != self.view.core().lam:
            raise _unwritable("a universal quantification of no abstraction")
        return lam

    def forall_vars(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Tuple[Int, Int, Int, Int, UInt32]:
        # ∀'s definition ∀ = λP. P = (λx. T), and the schemas' variables P : α → bool and y : α at its own type
        # variable α; returns P's var and term, y's var and term, and α's node. Proves ⊢ ∀ P = (P = λx. T) once.
        var known = self.schema.get("var.P")
        if not known:
            var stmt = self.definition(_DEF_FORALL)
            var lam = self.last2(stmt)[1]
            var p_type = self.body_type(lam)
            var alpha = self.view.child(NodeId(p_type), 0).index
            self.name_p = self.own_name("P")
            self.name_y = self.own_name("y")
            var vp = self.new_var(self.name_p.copy(), p_type, budget)
            var vy = self.new_var(self.name_y.copy(), alpha, budget)
            self.schema["var.P"] = vp
            self.schema["var.y"] = vy
            self.schema["term.P"] = self.var_term(vp, budget)
            self.schema["term.y"] = self.var_term(vy, budget)
            self.schema["type.alpha"] = Int(alpha)
            # ⊢ ∀ P = (P = λx. T): AP_THM of the definition, β.
            var ax = self.axiom_of(stmt, engine, budget)
            var x1 = self.op2(ax, self.op1(self.schema["term.P"], "refl", budget), "appThm", budget)
            var lam_t = self.node_term(lam, [], engine, budget)
            var y1 = self.op1(self.app_term(lam_t, self.schema["term.P"], budget), "betaConv", budget)
            self.schema["unfold.forall"] = self.op2(x1, y1, "trans", budget)
            self.schema["body.forall"] = Int(self.body(lam))
        return (self.schema["var.P"], self.schema["term.P"], self.schema["var.y"], self.schema["term.y"],
                UInt32(self.schema["type.alpha"]))

    def body_type(self, lam: UInt32) raises StoreError -> UInt32:
        # The type of an abstraction's bound variable, the abstraction checked to be of the profile's shape.
        _ = self.body(lam)
        var t = self.view.child(NodeId(lam), 0).index
        var n = self.view.node(NodeId(t))
        if n.head.index != self.view.core().arrow or n.arity != 2:
            raise _unwritable("a definition of ∀ of another shape than the classical profile's")
        return t

    def eqt(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # {p} ⊢ p = T (EQT_INTRO): deductAntisym of p's assumption and TRUTH.
        var known = self.schema.get("eqt")
        if known:
            return known.value()
        var pqs = self.pq(budget)
        var k = self.op2(self.op1(pqs[2], "assume", budget), self.truth(engine, budget), "deductAntisym", budget)
        self.schema["eqt"] = k
        return k

    def gen(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # {P = λx. T} ⊢ ∀ P: the unfolding backwards.
        var known = self.schema.get("gen")
        if known:
            return known.value()
        var fv = self.forall_vars(engine, budget)
        var body = UInt32(self.schema["body.forall"])
        var h = self.op1(self.node_term(body, [fv[0]], engine, budget), "assume", budget)
        var k = self.op2(self.op1(self.schema["unfold.forall"], "sym", budget), h, "eqMp", budget)
        self.schema["gen"] = k
        return k

    def spec(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # {∀ P} ⊢ P y: P = λx. T from the unfolding, applied to y, β, then EQT_ELIM with TRUTH.
        var known = self.schema.get("spec")
        if known:
            return known.value()
        var fv = self.forall_vars(engine, budget)
        var truth = self.truth(engine, budget)
        var unfold = self.schema["unfold.forall"]
        var stmt = self.definition(_DEF_FORALL)
        var all_c = self.node_term(self.last2(stmt)[0], [], engine, budget)
        var h = self.op1(self.app_term(all_c, fv[1], budget), "assume", budget)
        var e = self.op2(unfold, h, "eqMp", budget)
        var a = self.op2(e, self.op1(fv[3], "refl", budget), "appThm", budget)
        var body = UInt32(self.schema["body.forall"])
        var const_t = self.last2(body)[1]
        var b = self.op1(self.app_term(self.node_term(const_t, [], engine, budget), fv[3], budget), "betaConv", budget)
        var py = self.op2(a, b, "trans", budget)
        var k = self.op2(self.op1(py, "sym", budget), truth, "eqMp", budget)
        self.schema["spec"] = k
        return k

    def p_at(mut self, tau: UInt32, mut budget: Budget) raises StoreError -> Tuple[Int, Int]:
        # The ∀ schemas' P and y at α := τ: P : τ → bool and y : τ, under their schema names, made once per τ.
        var known = self.predicates.get(tau)
        if not known:
            _ = self.schema["var.P"]
            self.line(_quote(self.name_p), budget)
            self.line(_quote(self.head_name(self.view.core().arrow)), budget)
            self.line("typeOp", budget)
            self.type_(tau, budget)
            self.type_(self.view.core().prop, budget)
            self.line("nil", budget)
            self.line("cons", budget)
            self.line("cons", budget)
            self.line("opType", budget)
            self.line("var", budget)
            var p = self.store(budget)
            self.line(_quote(self.name_y), budget)
            self.type_(tau, budget)
            self.line("var", budget)
            var y = self.store(budget)
            self.predicates[tau] = (p, y)
        return self.predicates[tau]

    def inst(mut self, schema: Int, tau: UInt32, pairs: List[Tuple[Int, Int]], mut budget: Budget) raises StoreError -> Int:
        # `subst` of a schema: [[(α, τ)] when τ is given, else [], [(var, term) for the slot pairs]].
        if tau != NONE:
            var fv = self.schema["type.alpha"]
            self.line(_quote(self.pool(UInt32(self.view.node(NodeId(UInt32(fv))).payload)), global_=True), budget)
            self.type_(tau, budget)
            self.line("nil", budget)
            self.line("cons", budget)
            self.line("cons", budget)
            self.line("nil", budget)
            self.line("cons", budget)
        else:
            self.line("nil", budget)
        for pair in pairs:
            self.put(pair[0], budget)
            self.put(pair[1], budget)
            self.line("nil", budget)
            self.line("cons", budget)
            self.line("cons", budget)
        self.line("nil", budget)
        for _ in range(len(pairs)):
            self.line("cons", budget)
        self.line("nil", budget)
        self.line("cons", budget)
        self.line("cons", budget)
        self.put(schema, budget)
        self.line("subst", budget)
        return self.store(budget)

    def instance_pred(mut self, schema: Int, lam: UInt32, t: UInt32, mut engine: Constructor,
                      mut budget: Budget) raises StoreError -> Int:
        # A ∀ schema at α := τ, P := λx. φ (and y := t when `t` is given), for λx. φ of type τ → bool. The type
        # substitution is applied first, so P and y are named at τ.
        _ = self.forall_vars(engine, budget)
        var tau = self.view.child(NodeId(lam), 0).index
        var py = self.p_at(tau, budget)
        var pairs: List[Tuple[Int, Int]] = [(py[0], self.node_term(lam, [], engine, budget))]
        if t != NONE:
            pairs.append((py[1], self.node_term(t, [], engine, budget)))
        return self.inst(schema, tau, pairs, budget)

    # ---------------------------------------------------------------- ∨ and ⊥

    def r_var(mut self, mut budget: Budget) raises StoreError -> Tuple[Int, Int]:
        # The schemas' third variable r : bool, and its term.
        var known = self.schema.get("var.r")
        if not known:
            var v = self.new_var(self.own_name("r"), self.view.core().prop, budget)
            self.schema["var.r"] = v
            self.schema["term.r"] = self.var_term(v, budget)
        return (self.schema["var.r"], self.schema["term.r"])

    def imp(mut self, a: Int, b: Int, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        _ = self.unfold(_DEF_IMP, engine, budget)
        return self.binary(_DEF_IMP, a, b, budget)

    def mp_s(mut self, imp: Int, ant: Int, a: Int, b: Int, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # MP on article slots: from Γ ⊢ a ⇒ b and Δ ⊢ a, Γ ∪ Δ ⊢ b.
        var pqs = self.pq(budget)
        var k = self.inst(self.mp(engine, budget), NONE, [(pqs[0], a), (pqs[1], b)], budget)
        return self.op2(ant, self.op2(imp, k, "proveHyp", budget), "proveHyp", budget)

    def disch_s(mut self, thm: Int, a: Int, b: Int, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # DISCH on article slots: from Γ ⊢ b, Γ - {a} ⊢ a ⇒ b (as for imp_intro).
        var pqs = self.pq(budget)
        var pairs: List[Tuple[Int, Int]] = [(pqs[0], a), (pqs[1], b)]
        var both = self.op2(thm, self.inst(self.conj(engine, budget), NONE, pairs, budget), "proveHyp", budget)
        var first = self.inst(self.conjunct(True, engine, budget), NONE, pairs, budget)
        var eq = self.op2(both, first, "deductAntisym", budget)
        return self.op2(eq, self.inst(self.impi(engine, budget), NONE, pairs, budget), "proveHyp", budget)

    def gen_s(mut self, thm: Int, v: Int, phi: Int, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # GEN on article slots, for v : bool not free in Γ: from Γ ⊢ φ, Γ ⊢ ∀(λv. φ).
        var pqs = self.pq(budget)
        var eqt = self.op2(thm, self.inst(self.eqt(engine, budget), NONE, [(pqs[0], phi)], budget), "proveHyp", budget)
        var abs = self.op2(v, eqt, "absThm", budget)
        var prop = self.view.core().prop
        var gen = self.gen(engine, budget)
        var py = self.p_at(prop, budget)
        var lam = self.abs_term(v, phi, budget)
        return self.op2(abs, self.inst(gen, prop, [(py[0], lam)], budget), "proveHyp", budget)

    def spec_s(mut self, thm: Int, lam: Int, t: Int, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # SPEC on article slots, at bool: from Γ ⊢ ∀ lam, Γ ⊢ lam t, β-reduced one step.
        var prop = self.view.core().prop
        var spec = self.spec(engine, budget)
        var py = self.p_at(prop, budget)
        var applied = self.op2(thm, self.inst(spec, prop, [(py[0], lam), (py[1], t)], budget), "proveHyp", budget)
        var beta = self.op1(self.app_term(lam, t, budget), "betaConv", budget)
        return self.op2(beta, applied, "eqMp", budget)

    def or_lambda(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # λr. (p ⇒ r) ⇒ (q ⇒ r) ⇒ r, the abstraction ∨'s definition quantifies, at the schemas' p and q.
        var known = self.schema.get("lam.or")
        if known:
            return known.value()
        _ = self.unfold(_DEF_OR, engine, budget)
        var pqs = self.pq(budget)
        var all = UInt32(self.schema[String("body.", _DEF_OR)])
        var lam = self.forall_body(all, engine, budget)
        var k = self.node_term(lam, [pqs[0], pqs[1]], engine, budget)
        self.schema["lam.or"] = k
        return k

    def disj(mut self, first: Bool, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # DISJ1, {p} ⊢ p ∨ q, or DISJ2, {q} ⊢ p ∨ q: under p ⇒ r (or q ⇒ r), r by MP; both implications
        # discharged (one vacuously), generalized over r, and ∨'s unfolding backwards.
        var key = String("disj1") if first else String("disj2")
        var known = self.schema.get(key)
        if known:
            return known.value()
        var unfold = self.unfold(_DEF_OR, engine, budget)
        _ = self.forall_vars(engine, budget)
        var pqs = self.pq(budget)
        var r = self.r_var(budget)
        var pr = self.imp(pqs[2], r[1], engine, budget)
        var qr = self.imp(pqs[3], r[1], engine, budget)
        var qr_r = self.imp(qr, r[1], engine, budget)
        var body = self.imp(pr, qr_r, engine, budget)
        var used = pr if first else qr
        var m = self.mp_s(self.op1(used, "assume", budget), self.op1(pqs[2] if first else pqs[3], "assume", budget),
                          pqs[2] if first else pqs[3], r[1], engine, budget)
        var d1 = self.disch_s(m, qr, r[1], engine, budget)
        var d2 = self.disch_s(d1, pr, qr_r, engine, budget)
        var g = self.gen_s(d2, r[0], body, engine, budget)
        var k = self.op2(self.op1(unfold, "sym", budget), g, "eqMp", budget)
        self.schema[key] = k
        return k

    def disj_cases(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # DISJ_CASES, {p ∨ q, p ⇒ r, q ⇒ r} ⊢ r: ∨'s unfolding, SPEC at r, MP twice.
        var known = self.schema.get("disj_cases")
        if known:
            return known.value()
        var unfold = self.unfold(_DEF_OR, engine, budget)
        _ = self.forall_vars(engine, budget)
        var pqs = self.pq(budget)
        var r = self.r_var(budget)
        var lam = self.or_lambda(engine, budget)
        var pr = self.imp(pqs[2], r[1], engine, budget)
        var qr = self.imp(pqs[3], r[1], engine, budget)
        var qr_r = self.imp(qr, r[1], engine, budget)
        var h = self.op1(self.binary(_DEF_OR, pqs[2], pqs[3], budget), "assume", budget)
        var e = self.op2(unfold, h, "eqMp", budget)
        var x = self.spec_s(e, lam, r[1], engine, budget)
        var m1 = self.mp_s(x, self.op1(pr, "assume", budget), pr, qr_r, engine, budget)
        var k = self.mp_s(m1, self.op1(qr, "assume", budget), qr, r[1], engine, budget)
        self.schema["disj_cases"] = k
        return k

    def contr(mut self, mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        # CONTR, {F} ⊢ q: F's definition F = ∀(λp. p), SPEC at q.
        var known = self.schema.get("contr")
        if known:
            return known.value()
        _ = self.forall_vars(engine, budget)
        var pqs = self.pq(budget)
        var stmt = self.definition(_DEF_FALSE)
        var sides = self.last2(stmt)
        var lam = self.node_term(self.forall_body(sides[1], engine, budget), [], engine, budget)
        var ax = self.axiom_of(stmt, engine, budget)
        var h = self.op1(self.node_term(sides[0], [], engine, budget), "assume", budget)
        var e = self.op2(ax, h, "eqMp", budget)
        var k = self.spec_s(e, lam, pqs[3], engine, budget)
        self.schema["contr"] = k
        return k

    # ---------------------------------------------------------------- conversion
    #
    # ⊢ t = t' for t' the β-normal form of t with the definitions of `unfolding` unfolded (δ), by congruence (appThm,
    # absThm), betaConv and the definitions' equations at their type instances. The intermediate terms are interned in
    # the writer's own bank (the replay's, private to the write) as plain nodes, in de Bruijn form: the article's
    # terms are written from them. The kernel's N also sorts ACU spines (Definition C-4); a term that needs it does
    # not come out as the row's, and the read-back refuses the article.

    def raw(mut self, head: UInt32, payload: UInt64, kids: List[UInt32], mut engine: Constructor,
            mut budget: Budget) raises StoreError -> UInt32:
        # A node as given, not canonicalized.
        var ids = List[NodeId]()
        for k in kids:
            ids.append(NodeId(k))
        var n = engine.w[].intern_node(HeadId(head), payload, Span(ids), budget).index
        self.view = engine.w[].view()
        return n

    def lift(mut self, t: UInt32, by: Int, cutoff: Int, mut engine: Constructor, mut budget: Budget) raises StoreError -> UInt32:
        # t with its bound variables of index ≥ cutoff raised by `by`.
        if by == 0 or self.depth(t, budget) <= cutoff:
            return t
        var graph = _StoreDagNodeGraph(self.view)
        var handler = _LiftFold(self, by, engine, budget)
        return dag_fold(graph, t, handler, cutoff)

    def instantiate(mut self, b: UInt32, a: UInt32, k: Int, mut engine: Constructor, mut budget: Budget) raises StoreError -> UInt32:
        # b{k := a}: the bound variable k replaced by a (lifted past the binders between), the ones above it lowered.
        if self.depth(b, budget) <= k:
            return b
        var graph = _StoreDagNodeGraph(self.view)
        var handler = _InstantiateFold(self, a, engine, budget)
        return dag_fold(graph, b, handler, k)

    def tsubst(mut self, t: UInt32, mut map: Dict[Int, UInt32], mut engine: Constructor, mut budget: Budget) raises StoreError -> UInt32:
        # t with its type variables replaced as `map` says; each node's image is added to `map`, its memo.
        var found = map.get(Int(t))
        if found:
            return found.value()
        var graph = _StoreDagNodeGraph(self.view)
        var handler = _TsubstFold(self, map, engine, budget)
        return dag_fold(graph, t, handler)

    def or_refl(mut self, th: Int, t: UInt32, mut budget: Budget, mut engine: Constructor) raises StoreError -> Int:
        # A conversion's theorem, or ⊢ t = t when it changed nothing (-1).
        if th >= 0:
            return th
        return self.op1(self.node_term(t, [], engine, budget), "refl", budget)

    def refl_under(mut self, t: UInt32, binders: List[Int], mut engine: Constructor, mut budget: Budget) raises StoreError -> Int:
        return self.op1(self.node_term(t, binders.copy(), engine, budget), "refl", budget)

    def chain(mut self, a: Int, b: Int, mut budget: Budget) raises StoreError -> Int:
        # trans of two conversions, either of which may be none (-1).
        if a < 0:
            return b
        if b < 0:
            return a
        return self.op2(a, b, "trans", budget)

    def delta(mut self, t: UInt32, mut engine: Constructor, mut budget: Budget) raises StoreError -> Tuple[Int, UInt32]:
        # ⊢ c[τ̄] = b[ᾱ := τ̄] for a constant of a definition being unfolded: its equation, `axiom` (resolved to the
        # definition on reading), at the instance's types by `subst`.
        var known = self.deltas.get(Int(t))
        if known:
            return known.value()
        var n = self.view.node(NodeId(t))
        var d = DeclId(UInt32(self.unfolding[Int(n.head.index)]))
        var sigma = self.view.decl_operand(d, 1)
        var body = self.view.decl_operand(d, 2)
        var count = Int(self.view.decl_operand(d, 4))
        var params = List[UInt32]()
        var map = Dict[Int, UInt32]()
        for i in range(count):
            var alpha = self.view.decl_operand(d, 5 + i)
            params.append(alpha)
            map[Int(alpha)] = self.view.child(NodeId(t), i).index
        var generic = self.raw(n.head.index, n.payload, params, engine, budget)
        var eq = self.raw(self.view.core().eq, 0, [sigma, generic, body], engine, budget)
        var ax = self.axiom_of(eq, engine, budget)
        var k = ax
        if count > 0:
            for i in range(count):
                self.line(_quote(self.pool(UInt32(self.view.node(NodeId(params[i])).payload)), global_=True), budget)
                self.type_(map[Int(params[i])], budget)
                self.line("nil", budget)
                self.line("cons", budget)
                self.line("cons", budget)
            self.line("nil", budget)
            for _ in range(count):
                self.line("cons", budget)
            self.line("nil", budget)
            self.line("nil", budget)
            self.line("cons", budget)
            self.line("cons", budget)
            self.put(ax, budget)
            self.line("subst", budget)
            k = self.store(budget)
        var out = (k, self.tsubst(body, map, engine, budget))
        self.deltas[Int(t)] = out
        return out

    def normal_task(mut self, t: UInt32, binders: List[Int], mut budget: Budget) raises StoreError -> _NormalTask:
        var environment = self.environment(t, binders, budget)
        var depth = self.depth(t, budget)
        budget.charge(UInt64(depth) + 1)
        var relevant = List[Int]()
        for i in range(len(binders) - depth, len(binders)):
            relevant.append(binders[i])
        return _NormalTask(t, environment, relevant^)

    def norm(mut self, t: UInt32, binders: List[Int], mut engine: Constructor, mut budget: Budget) raises StoreError -> Tuple[Int, UInt32]:
        # Explicit continuations for lambda, delta, application children and beta reduction. Completed proofs are
        # keyed by the unfolding generation and exact article-variable environment (G2/G3/SG6).
        var work = List[_NormalTask]()
        var collect_slots = List[Tuple[List[UInt32], List[Tuple[Int, UInt32]]]]()
        work.append(self.normal_task(t, binders, budget))
        var answer: Tuple[Int, UInt32] = (-1, t)
        while len(work):
            budget.charge(1)
            var task = work.pop()
            var key = (self.generation, task.node, task.environment)
            var core = self.view.core()
            if task.phase.isa[_NormEnter]():
                var known = self.normal.get(key)
                if known:
                    answer = known.value()
                    continue
                var n = self.view.node(NodeId(task.node))
                var h = n.head.index
                if h == core.lam:
                    var tau = self.view.child(NodeId(task.node), 0).index
                    var v = self.new_var(self.fresh_name(), tau, budget)
                    budget.charge(UInt64(len(task.binders)) + 1)
                    var inner = task.binders.copy()
                    inner.append(v)
                    var child = self.normal_task(self.view.child(NodeId(task.node), 1).index, inner, budget)
                    task.phase = _NormPhase(_NormAfterLam(v))
                    work.append(task^)
                    work.append(child^)
                    continue
                if h == core.bvar or h == core.local or h == core.tvar:
                    answer = (-1, task.node)
                else:
                    var f: UInt32
                    var first: Int
                    if h == core.app:
                        f = self.view.child(NodeId(task.node), 0).index
                        first = 1
                    else:
                        var np = Int(self.view.head(n.head).arity)
                        if np >= Int(n.arity):
                            if Int(h) not in self.unfolding:
                                answer = (-1, task.node)
                                self.normal[key] = answer
                                continue
                            var d = self.delta(task.node, engine, budget)
                            var child = self.normal_task(d[1], task.binders, budget)
                            task.phase = _NormPhase(_NormAfterDelta(d[0]))
                            work.append(task^)
                            work.append(child^)
                            continue
                        budget.charge(UInt64(np))
                        var kids = List[UInt32]()
                        for q in range(np):
                            kids.append(self.view.child(NodeId(task.node), q).index)
                        f = self.raw(h, n.payload, kids, engine, budget)
                        first = np
                    budget.charge(UInt64(Int(n.arity) - first) + 1)
                    var children: List[UInt32] = [f]
                    for q in range(first, Int(n.arity)):
                        children.append(self.view.child(NodeId(task.node), q).index)
                    var child = self.normal_task(f, task.binders, budget)
                    var slot = len(collect_slots)
                    collect_slots.append((children^, List[Tuple[Int, UInt32]]()))
                    task.phase = _NormPhase(_NormCollectApp(slot))
                    work.append(task^)
                    work.append(child^)
                    continue
            elif task.phase.isa[_NormAfterLam]():
                if answer[0] < 0:
                    answer = (-1, task.node)
                else:
                    var tau = self.view.child(NodeId(task.node), 0).index
                    answer = (self.op2(task.phase[_NormAfterLam].binder_var, answer[0], "absThm", budget),
                              self.raw(core.lam, self.view.node(NodeId(task.node)).payload, [tau, answer[1]], engine, budget))
            elif task.phase.isa[_NormAfterDelta]():
                answer = (self.chain(task.phase[_NormAfterDelta].proof, answer[0], budget), answer[1])
            elif task.phase.isa[_NormAfterBeta]():
                ref ab = task.phase[_NormAfterBeta]
                answer = (self.chain(self.chain(ab.proof, ab.beta, budget), answer[0], budget), answer[1])
            else:
                var slot = task.phase[_NormCollectApp].slot
                collect_slots[slot][1].append(answer)
                if len(collect_slots[slot][1]) < len(collect_slots[slot][0]):
                    var next_child = collect_slots[slot][0][len(collect_slots[slot][1])]
                    var child = self.normal_task(next_child, task.binders, budget)
                    work.append(task^)
                    work.append(child^)
                    continue
                var collected = collect_slots.pop() if slot == len(collect_slots) - 1 else (
                    collect_slots[slot][0].copy(),
                    collect_slots[slot][1].copy(),
                )
                ref c_children = collected[0]
                ref c_results = collected[1]
                var nf = c_results[0]
                var changed = nf[0] >= 0
                budget.charge(UInt64(len(c_results)))
                for i in range(1, len(c_results)):
                    changed = changed or c_results[i][0] >= 0
                var th = -1
                if changed:
                    th = nf[0] if nf[0] >= 0 else self.refl_under(c_children[0], task.binders, engine, budget)
                    for i in range(1, len(c_results)):
                        budget.charge(1)
                        var r = c_results[i]
                        var a = r[0] if r[0] >= 0 else self.refl_under(r[1], task.binders, engine, budget)
                        th = self.op2(th, a, "appThm", budget)
                var head = nf[1]
                if self.view.node(NodeId(head)).head.index == core.lam:
                    var arg = c_results[1][1]
                    var redex = self.raw(core.app, 0, [head, arg], engine, budget)
                    budget.charge(UInt64(len(task.binders)))
                    var step = self.op1(self.node_term(redex, task.binders.copy(), engine, budget), "betaConv", budget)
                    var reduced = self.instantiate(self.view.child(NodeId(head), 1).index, arg, 0, engine, budget)
                    var rest: List[UInt32] = [reduced]
                    for i in range(2, len(c_results)):
                        budget.charge(1)
                        var a = c_results[i][1]
                        step = self.op2(step, self.refl_under(a, task.binders, engine, budget), "appThm", budget)
                        rest.append(a)
                    var next = reduced if len(rest) == 1 else self.raw(core.app, 0, rest, engine, budget)
                    var child = self.normal_task(next, task.binders, budget)
                    task.phase = _NormPhase(_NormAfterBeta(th, step))
                    work.append(task^)
                    work.append(child^)
                    continue
                if not changed:
                    answer = (-1, task.node)
                else:
                    var spine: List[UInt32] = [head]
                    budget.charge(UInt64(len(c_results)))
                    for i in range(1, len(c_results)):
                        spine.append(c_results[i][1])
                    answer = (th, self.raw(core.app, 0, spine, engine, budget))
            self.normal[key] = answer
        return answer
