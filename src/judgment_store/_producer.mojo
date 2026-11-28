"""The article producer: OpenTheory's stack machine over the construction engine and `termbank.dag`.

The producer is untrusted. It reads an article's decoded lines
(`_decode_article_chunk`) and runs the article's stack machine. It keeps
the stack, the dictionary and the list cells in its own memory, never
published, and drives two interfaces:

- `_Construction`, the construction engine (S2's builder). It maps raw
  article syntax to canonical nodes, declares axioms, theorems and
  definitions, and computes each inference step's conclusion, hypothesis
  set, dependency set, context, signature and home (`conclusion`).
  Ready inference computations read committed rows with private scratch;
  their results are interned on the producer thread after joining.
- `_DagSink`, the bank's writer (`termbank.dag`). It interns names and
  commits each proof row in article order (G1).

**One article step is one proof row** of TD1.8's sequent kinds. Its
operands follow the kind's layout: premises (`J`) are proof handles, terms
and types (`R`, `T`) node handles, locals (`L`) local handles and
declarations (`D`) declaration handles.

**The look-ahead window.** An inference step enters the window as a
pending slot, and the theorem it pushes names that slot. The window
flushes when it is full, at the end, and before any command that needs a
committed theorem: a declaration, an export, or a list cell holding a
theorem. A flush computes the slots' conclusions and commits them in slot
order. A slot's premises are earlier slots or committed proofs. The flush
then rewrites pending theorems into committed ones on the stack and in the
dictionary entries written since the last flush. Values reach the
dictionary only through `def`, so nothing else can hold a slot, and the
producer's memory for the window stays in proportion to its width. The
flush computes contiguous dependency-ready groups of at most eight slots
on an fp_mojo pool, then interns and commits them in source order. Group
cuts are independent of worker count.

Allocation: the stack, the dictionary, the cell arena and the window grow
by doubling and are reused, so a command allocates nothing in steady
state. List cells are never freed during a run, so their memory use grows
with the number of cells.
"""
from .errors import _charge
from std.collections import Dict
from std.hash import Hasher
from termbank import Budget
from .errors import StoreError, StoreErrorKind
from ._opentheory_decode import _ArticleToken, _DecodedArticleLine
from termbank.dag import (
    RULE_ABS_THM, RULE_APP_THM, RULE_ASSUME, RULE_AXIOM, RULE_BETA_CONV, RULE_DEDUCT_ANTISYM, RULE_DEFINE_CONST,
    RULE_DEFINE_CONST_LIST, RULE_DEFINE_INSTANCE, RULE_DEFINE_SORTED_TYPE_OP, RULE_DEFINE_TYPE_OP, RULE_EQ_MP,
    RULE_OF_CLASS, RULE_PROVE_HYP, RULE_REFL, RULE_SUBST, RULE_SYM, RULE_THM, RULE_TRANS, RULE_TRUTH,
)


comptime _NONE: UInt64 = UInt64.MAX

# Value kinds on the stack and in the dictionary.
comptime _V_NUM: UInt8 = 1
comptime _V_NAME: UInt8 = 2
comptime _V_LIST: UInt8 = 3
comptime _COLLECT_CELLS = 1 << 16
"""List cells allocated past the last collection's survivors before the next command collects (at least)."""
comptime _V_TYPEOP: UInt8 = 4
comptime _V_TYPE: UInt8 = 5
comptime _V_CONST: UInt8 = 6
comptime _V_VAR: UInt8 = 7
comptime _V_TERM: UInt8 = 8
comptime _SYNTHETIC_TYPES: UInt64 = UInt64(1) << 62
"""Canonical ids of function types no `opType` built are above this; a bank node id never is."""
comptime _QUALIFIED: UInt64 = 1
"""A name's `type` when it has a namespace: an unescaped `.` in its text."""
comptime _EMPTY_NAME: UInt64 = 2
"""A name's `type` when its text is empty (a source names nothing with it)."""
comptime _V_THM: UInt8 = 9
"""A committed proof."""
comptime _V_PENDING: UInt8 = 10
"""A theorem whose step waits in the window; `value` is its slot."""

comptime _WINDOW = 64
"""Pending steps before a flush."""
comptime _TOKEN_NAME: UInt8 = 81
comptime _TOKEN_NUMBER: UInt8 = 78


@fieldwise_init
struct _PValue(ImplicitlyCopyable, Movable):
    """An article object: a kind and one handle. Lists are cell indexes, `_NONE` for nil."""

    var kind: UInt8
    var value: UInt64
    var app_f: UInt64
    """For a term an `appTerm` made, its function; for a theorem an `axiom` made, its conclusion's; else `_NONE`."""
    var app_x: UInt64
    """The application's argument, with `app_f`; else `_NONE`."""
    var type: UInt64
    """For a term or a variable, its type's canonical id (`_canonical`), which OpenTheory's appTerm checks; for a function
    type, its canonical id when it is not the type itself; for a name, `_QUALIFIED` when it has a namespace (variable
    names may not) or `_EMPTY_NAME` when it is empty; else `_NONE`."""


@fieldwise_init
struct _Arrow(Equatable, Hashable, ImplicitlyCopyable, Movable):
    """A function type σ → τ by the canonical ids of σ and τ."""

    var dom: UInt64
    var cod: UInt64

    def __eq__(self, other: Self) -> Bool:
        return self.dom == other.dom and self.cod == other.cod

    def __hash__[H: Hasher](self, mut hasher: H):
        self.dom.__hash__(hasher)
        self.cod.__hash__(hasher)


struct _PendingInstance(Copyable, Movable):
    """An `instance` command held back while it would fail coregularity: its operator, its sorts (each a count, then class names), its
    class's name and its committed witness proof (`_Producer.settle_instances`)."""

    var operator: UInt64
    var sorts: List[UInt64]
    var class_: UInt64
    var proof: UInt64
    var queried: UInt64
    """The engine's `sort_epoch` when it last conflicted, `UInt64.MAX` before its first query."""

    def __init__(out self, operator: UInt64, var sorts: List[UInt64], class_: UInt64, proof: UInt64):
        self.operator = operator
        self.sorts = sorts^
        self.class_ = class_
        self.proof = proof
        self.queried = UInt64.MAX


@fieldwise_init
struct _Step(ImplicitlyCopyable, Movable):
    """What a step's proof row stores beside its operands."""

    var conclusion: UInt64
    var hyps: UInt64
    var deps: UInt64
    var context: UInt64
    var signature: UInt64
    var home: UInt64


comptime _RESOLVED: UInt64 = UInt64.MAX
"""`_Declared.part` of a statement an existing provider states (Rule L1): for an axiom, `declaration` is the committed
proof row; for a theorem, nothing is declared and no `thm` row is committed."""


comptime _NOT_HOISTED: UInt64 = UInt64.MAX - 1
"""`_Declared.part` of a class relation `hoist_relation` declined; `declared` holds the reason (`_HOIST_*`)."""
comptime _HOIST_UNDECLARED: UInt64 = 1
"""A class of the relation is not declared yet."""
comptime _HOIST_STATEMENT: UInt64 = 2
"""The stored theorem is not exactly `⊢ of_class_c(TYPE[α]) ⟹ of_class_d(TYPE[α])`."""
comptime _HOIST_HOLDS: UInt64 = 3
"""`c ≤ d` holds already."""
comptime _HOIST_CYCLE: UInt64 = 4
"""`d ≤ c` holds: the edge would close a cycle."""
comptime _HOIST_COREGULARITY: UInt64 = 5
"""A coregularity item the new edge makes fails at the hoist point (`Constructor.relation_coregular`)."""
comptime _HOIST_KEY: UInt64 = 6
"""The `def` at the hoist line stores another key, or not a theorem."""


@fieldwise_init
struct _Hoist(Copyable, Movable):
    """A class relation the pre-pass found (the hoist list): its proof's dictionary key and the classes' names."""

    var key: Int
    var sub: List[UInt8]
    var sup: List[UInt8]


struct _Declared(ImplicitlyCopyable, Movable):
    """A declaration and the part whose statement a proof row concludes."""

    var declaration: UInt64
    var part: UInt64
    var declared: UInt64
    """For an axiom resolved through a provider (`part == _RESOLVED`): the Axiom it newly declared, else `UInt64.MAX`."""

    def __init__(out self, declaration: UInt64, part: UInt64, declared: UInt64 = UInt64.MAX):
        self.declaration = declaration
        self.part = part
        self.declared = declared


struct _Cited(Movable):
    """A sourced axiom's derivation from a declared statement: cite it, instantiate its types, specialize its binders.

    A binder is specialized by sequent rows, as OpenTheory's SPEC: the
    natural-deduction ∀E would conclude a row whose term's locals make it
    unreadable as a sequent (Definition LC-21(2)). From `∀[τ](λx.φ)` and
    `∀[τ] = λP. P = (λx. True)`, `appThm` and `eqMp` give `(λx.φ) = (λx. True)`,
    `appThm` at `t` gives `φ[t] = True`, and `sym` and `eqMp` with `truth`
    give `φ[t]`.
    """

    var rule: UInt8
    """The citing row's kind: `axiom` or `thm`."""
    var operands: List[UInt64]
    """Its operands."""
    var types: List[UInt64]
    """(type variable, type) pairs for one `subst` row; empty when the types stay."""
    var terms: List[UInt64]
    """One term per binder, outermost first."""
    var spec_rule: UInt8
    """The row citing ∀'s defining equation, when there are binders."""
    var spec_operands: List[UInt64]
    var spec_param: UInt64
    """Its type parameter's node."""
    var parts: List[UInt64]
    """A quantified statement's binder type and abstraction."""
    var last: UInt64
    """The conclusion of the last row committed."""

    def __init__(out self):
        self.rule = 0
        self.operands = List[UInt64]()
        self.types = List[UInt64]()
        self.terms = List[UInt64]()
        self.spec_rule = 0
        self.spec_operands = List[UInt64]()
        self.spec_param = 0
        self.parts = List[UInt64]()
        self.last = 0

    def clear(mut self):
        self.operands.clear()
        self.types.clear()
        self.terms.clear()
        self.spec_operands.clear()


trait _Construction(Movable, Deinitable):
    """The construction engine as the producer sees it. Handles are the bank's ids."""

    comptime Prepared: Movable & Deinitable

    def prepare_conclusions(mut self, rules: List[UInt8], mut operands: List[List[UInt64]],
                            mut budget: Budget) raises StoreError -> List[Self.Prepared]:
        """Compute independent steps, retaining ordered errors and mutable output operands."""
        ...

    def finish_conclusion(mut self, var prepared: Self.Prepared, mut budget: Budget) raises StoreError -> _Step:
        """Intern one joined computation in source order."""
        ...

    def type_operator(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """A type operator by name: its declaration."""
        ...

    def type_variable(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        ...

    def type_application(mut self, operator: UInt64, arguments: Span[UInt64, _], mut budget: Budget) raises StoreError -> UInt64:
        ...

    def constant(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """A constant by name: its declaration."""
        ...

    def strict_type_operator(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """A type operator a `judgment.extended.6` article names (ST6.5): mapped, declared by the article or in the
        parent theory; `MISSING_DEPENDENCY` otherwise, never declared implicitly."""
        ...

    def strict_constant(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """A constant a `judgment.extended.6` article names, as `strict_type_operator`."""
        ...

    def declare_type_operator(mut self, name: UInt64, arity: Int, mut budget: Budget) raises StoreError -> UInt64:
        """`declareTypeOp` (ST6.5): an opaque type operator; `FORMAT` for a name that already resolves or
        the arrow."""
        ...

    def declare_constant(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """`declareConst` (ST6.5): a constant without a definition; `FORMAT` for a name that already
        resolves."""
        ...

    def statement_provider(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64,
                           mut budget: Budget) raises StoreError -> Tuple[UInt64, UInt64]:
        """The declaration and part that provide the closure of `Γ ⊢ φ` (Rule L1), `(_NONE, 0)` when none does: the
        statement a version-6 `source` names (ST6.5)."""
        ...

    def variable(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """A variable as a local. A new local's fix frame is committed as the row just after its `LOCAL` row."""
        ...

    def variable_term(mut self, local: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        ...

    def constant_term(mut self, constant: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """A constant at a type: the canonical spine with its type arguments."""
        ...

    def application(mut self, function: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        ...

    def abstraction(mut self, local: UInt64, body: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        ...

    def subst_operands(mut self, mut operands: List[UInt64], mut budget: Budget) raises StoreError:
        """Rewrite `subst`'s operands in place as its row stores them: the engine composes the article's type and term stages (Q-8)."""
        ...

    def app_argument(mut self, first: UInt64, second: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """`appThm`'s optional `R` (TD1.8, Q-16): the literal `x` when the second premise concludes `True`, else `_NONE`."""
        ...

    def conclusion(mut self, rule: UInt8, operands: Span[UInt64, _], mut budget: Budget) raises StoreError -> _Step:
        """The stored fields of a step whose operands are committed; reads rows only."""
        ...

    def axiom(mut self, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        """An axiom's declaration, part 0; or, with part `_RESOLVED`, the committed proof by an earlier provider."""
        ...

    def overloaded_constant(mut self, name: UInt64, type: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """`overloadedConst` (ST6.5): an overloaded constant of a type (K2.7); the name resolves to it from then on."""
        ...

    def node_children(mut self, node: UInt64, mut out: List[UInt64]) raises StoreError:
        """A node's children: of `∀[τ](λx.φ)`, τ and the abstraction; of `eq[τ](a, b)`, τ, a and b."""
        ...

    def class_parents(mut self, predicate: UInt64, mut budget: Budget) raises StoreError -> Int:
        """After a class: a derived `c ≤ c'` for each `of_class_c'(TYPE[α])` conjunct of its body; the count."""
        ...

    def guarded_predicate(mut self) -> UInt64:
        """The last type definition's predicate `P` when the engine declared it guarded, `λc. P c ∧ G` for erased
        parameters; else `_NONE`. Nothing is built."""
        ...

    def unguarded(mut self, proof: UInt64, predicate: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """A guarded type definition's `⊢ L = (λr. P r ∧ G)` at its predicate `P` (`guarded_predicate`):
        `⊢ L = (λr. P r)`, rewritten by `⊢ P x ∧ G = P x`."""
        ...

    def proof_local(mut self, proof: UInt64) raises StoreError -> UInt64:
        """The one free local of a committed row (its `V`), as a `LOCAL` row; refused unless there is exactly one."""
        ...

    def hoist_relation(mut self, proof: UInt64, sub: UInt64, sup: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        """Declare `c ≤ d` (names) where the article completes its proof `⊢ of_class_c(TYPE[α]) ⟹ of_class_d(TYPE[α])`:
        the theorem (to export) and the relation; part `_NOT_HOISTED` with the reason when declined (K2.8)."""
        ...

    def define_instance(mut self, constant: UInt64, types: Span[UInt64, _], term: UInt64,
                        mut budget: Budget) raises StoreError -> _Declared:
        """`defineInstance` (ST6.5, K2.7): an instance definition `c[τ̄] := t`; its row `[d, 0]` concludes the equation."""
        ...

    def define_class(mut self, name: UInt64, superclasses: Span[UInt64, _], parameters: Span[UInt64, _], axiom: UInt64,
                     mut budget: Budget) raises StoreError -> UInt64:
        """`defineClass` (ST6.5, K2.8): a class with superclasses by name and parameter constants; its predicate's head."""
        ...

    def sorted_type_variable(mut self, name: UInt64, classes: Span[UInt64, _], mut budget: Budget) raises StoreError -> UInt64:
        """`sortedVarType` (ST6.5, K2.8): a type variable of the sort of some classes, by name."""
        ...

    def declare_instance(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64, proof: UInt64,
                 mut budget: Budget) raises StoreError:
        """`instance` (ST6.5, K2.8): `κ :: (S̄) c` witnessed by a committed closed theorem; `sorts` holds each argument
        sort as its class-name count followed by the names."""
        ...

    def sort_epoch(self) -> UInt64:
        """A count that grows with every instance and class relation the engine declares: `instance_conflicts`
        answers the same while it is unchanged."""
        ...

    def instance_conflicts(mut self, operator: UInt64, sorts: Span[UInt64, _], class_: UInt64,
                           mut budget: Budget) raises StoreError -> Bool:
        """Whether an instance `operator :: (sorts) class_` (names, `sorts` as `declare_instance` takes them) would
        fail coregularity now (Lemma Y-4c), as the theory pass decides its items (`Constructor.instance_coregular`).
        Reads the bank; writes nothing."""
        ...

    def class_by_name(mut self, name: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """A class by name (`class.<name>` in the name map): its declaration, for `ofClass`."""
        ...

    def class_relation(mut self, sub: UInt64, sup: UInt64, proof: UInt64, mut budget: Budget) raises StoreError:
        """`classRelation` (ST6.5, K2.8): a later relation between classes by name, witnessed by a committed closed
        theorem."""
        ...

    def mapped_definition(mut self, name: UInt64, term: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> UInt64:
        """`defineConst` of a name the foundation maps (the old `NameMap`): the mapped constant's head, with `out`
        citing the foundation's equation at the article's types; `_NONE` for an unmapped name. The article's body
        must be the equation's right side."""
        ...

    def sourced(mut self, source: Span[UInt64, _], conclusion: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> Bool:
        """A sourced axiom's derivation (ST6.5): the foundation its five source names map to, or a candidate assumption.

        An empty `source` is an axiom without a `source` command: only a candidate may derive it, and only when no
        provider states it exactly.

        False when nothing derives it: the axiom is then declared as usual. A mapped foundation that does not
        derive it is a failure.
        """
        ...

    def defining(mut self, constant: UInt64, mut out: _Cited, mut budget: Budget) raises StoreError -> Bool:
        """`definitionThm` of a constant whose definition a foundation `Proven` states: `out` cites it; false otherwise."""
        ...

    def definition_theorem(mut self, constant: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        """`definitionThm` (ST6.5): the visible Definition declaring a constant, part 0, whose `defineConst` row the producer commits."""
        ...

    def theorem(mut self, proof: UInt64, hypotheses: Span[UInt64, _], conclusion: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        """A `Proven` declaration of an exported theorem; `part` is the proof row its `thm` row cites (key form may add one).

        `part` is `_RESOLVED` when an earlier provider states the theorem's statement: nothing is declared (Rule L1).
        """
        ...

    def define_constant(mut self, name: UInt64, term: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        """The constant's declaration; part 0 is its defining theorem."""
        ...

    def define_constant_list(mut self, names: Span[UInt64, _], locals: Span[UInt64, _], proof: UInt64,
                             mut budget: Budget) raises StoreError -> _Declared:
        """A specification; the constants are `defined_constant(declaration, i)`."""
        ...

    def define_type_operator(mut self, name: UInt64, abs: UInt64, rep: UInt64, parameters: Span[UInt64, _],
                             proof: UInt64, predicate: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        """A type definition; parts 1 and 2 are abs and rep, 3 and 4 its two theorems (Definition I-1). `predicate`
        and `argument` are the article's P and t when known, else `_NONE`."""
        ...

    def define_sorted_type_operator(mut self, name: UInt64, abs: UInt64, rep: UInt64, parameters: Span[UInt64, _],
                                    proof: UInt64, predicate: UInt64, argument: UInt64, mut budget: Budget) raises StoreError -> _Declared:
        """`defineSortedTypeOp` (ST6.5, K2.6): as `define_type_operator`, the parameters type variables with their sorts."""
        ...

    def defined_constant(mut self, declaration: UInt64, index: Int) raises StoreError -> UInt64:
        """Constant `index` of a definition: for a type definition 0 is abs and 1 is rep."""
        ...

    def defined_type_operator(mut self, declaration: UInt64) raises StoreError -> UInt64:
        ...


trait _DagSink(Movable, Deinitable):
    """The bank's writer as the producer sees it."""

    def name(mut self, bytes: Span[UInt8, _], mut budget: Budget) raises StoreError -> UInt64:
        """Intern a name's UTF-8 bytes as a `POOL` row."""
        ...

    def theory(mut self, entries: Span[UInt32, _], kind: UInt8, ambient: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """Intern a theory: a version vector as (segment, count) pairs, its kind and a join's ambient (`_NONE` otherwise).

        The engine interns every home theory a step needs, AFTER(d) after each
        declaration and the joins a conclusion needs, before the step's proof
        row is committed, so that the step's facts stay publishable.
        """
        ...

    def commit(mut self, rule: UInt8, operands: Span[UInt64, _], step: _Step, mut budget: Budget) raises StoreError -> UInt64:
        """Commit a proof row in article order; the bank deduplicates."""
        ...


@fieldwise_init
struct _ProducerLimits(ImplicitlyCopyable, Movable):
    var stack: Int
    var dictionary: Int
    """Dictionary keys are below this."""
    var cells: Int
    var name_bytes: Int


struct _Export(ImplicitlyCopyable, Movable):
    """A `thm` command's result: the declaration and its proof row."""

    var declaration: UInt64
    var proof: UInt64

    def __init__(out self, declaration: UInt64, proof: UInt64):
        self.declaration = declaration
        self.proof = proof


struct _AxiomSource(Copyable, Movable):
    """One `axiom` command: its declaration, the pending `source` names (five `POOL` rows, or none) and its position."""

    var declaration: UInt64
    var names: List[UInt64]
    var count: Int
    """The axiom's position among the article's `axiom` commands, from 0."""

    def __init__(out self, declaration: UInt64, var names: List[UInt64], count: Int):
        self.declaration = declaration
        self.names = names^
        self.count = count


struct _Named(Copyable, Movable):
    """A statement a version-6 `source` names (ST6.5): its provider's declaration and part, and the five names."""

    var declaration: UInt64
    var part: UInt64
    var names: List[UInt64]
    """Five `POOL` rows: prover, release, session, theory, full name."""

    def __init__(out self, declaration: UInt64, part: UInt64, var names: List[UInt64]):
        self.declaration = declaration
        self.part = part
        self.names = names^


struct _Producer[E: _Construction, K: _DagSink](Movable):
    """The stack machine and its look-ahead window."""

    var engine: Self.E
    var sink: Self.K
    var limits: _ProducerLimits
    var stack: List[_PValue]
    var dictionary: List[_PValue]
    """Indexed by key; kind 0 is an absent entry."""
    var heads: List[_PValue]
    var tails: List[UInt64]
    var rules: List[UInt8]
    """The window: each pending slot's rule and its operand run."""
    var starts: List[Int]
    var operands: List[UInt64]
    var pending_flags: List[Bool]
    """Per operand: whether it names a pending slot rather than a committed proof."""
    var resolved: List[UInt64]
    var touched: List[Int]
    """Dictionary keys written since the last flush."""
    var scratch: List[UInt64]
    var name_buffer: List[UInt8]
    var name_qualified: Bool
    """Whether the last name literal has a namespace: an unescaped `.`."""
    var exports: List[_Export]
    var cited: _Cited
    """A sourced axiom's derivation, reused."""
    var version: Int
    var extended: Bool
    """Whether the article uses `judgment.extended.6` (ST6.5); false for standard OpenTheory."""
    var source: List[UInt64]
    """The names of the last `source` command, consumed by the next `thm` or `axiom`; empty when none is pending."""
    var axiom_count: Int
    """The article's `axiom` commands so far; the caller resets it for each article."""
    var axiom_sources: List[_AxiomSource]
    """Each `axiom` command's provenance, for a library's section 4; the caller takes them."""
    var named: List[_Named]
    """Version 6: the statements the article's sources name, in command order."""
    var commands: Int
    var instances: List[_PendingInstance]
    """`instance` commands held back while they would fail coregularity (`settle_instances`)."""
    var arrow: UInt64
    """The `->` type operator's handle, once looked up."""
    var arrows: Dict[_Arrow, UInt64]
    """Each function type the articles built, by its parts, to its canonical id."""
    var function_types: Dict[Int, _Arrow]
    """Each canonical id of a function type to its parts: appTerm's check reads them, not the bank."""
    var synthetic: UInt64
    """The last synthetic id, for an abstraction's function type that no `opType` built first."""
    var steps: Int
    var source_line: Int
    """The caller's number for the line it runs next, carried into each window slot; 0 when the caller sets none."""
    var slot_lines: List[Int]
    """Per pending slot: `source_line` when it was queued."""
    var failed_line: Int
    """After a refusal: the source line of the step that failed, which a flush may reach lines later; 0 before any."""
    var next_collect: Int
    """The cell count at which the next command first collects unreachable list cells."""
    var cell_map: List[UInt64]
    """`collect_cells`' reused buffer: each old cell's new index, or `_NONE`."""
    var cell_work: List[UInt64]
    """`collect_cells`' reused work stack."""
    var hoists: Dict[Int, _Hoist]
    """The hoist list by the line of the proof's last `def`: there the class relation is declared (`hoist`)."""
    var hoist_outcomes: List[Tuple[Int, UInt64]]
    """Each hoist list entry reached: its line and 0 when declared there, else the reason (`_HOIST_*`)."""

    def __init__(out self, var engine: Self.E, var sink: Self.K, limits: _ProducerLimits):
        self.engine = engine^
        self.sink = sink^
        self.limits = limits
        self.stack = List[_PValue]()
        self.dictionary = List[_PValue]()
        self.heads = List[_PValue]()
        self.tails = List[UInt64]()
        self.rules = List[UInt8]()
        self.starts = List[Int]()
        self.starts.append(0)
        self.operands = List[UInt64]()
        self.pending_flags = List[Bool]()
        self.resolved = List[UInt64]()
        self.touched = List[Int]()
        self.scratch = List[UInt64]()
        self.name_buffer = List[UInt8]()
        self.name_qualified = False
        self.exports = List[_Export]()
        self.cited = _Cited()
        self.version = 0
        self.extended = False
        self.source = List[UInt64]()
        self.axiom_count = 0
        self.axiom_sources = List[_AxiomSource]()
        self.named = List[_Named]()
        self.commands = 0
        self.instances = List[_PendingInstance]()
        self.arrow = _NONE
        self.arrows = Dict[_Arrow, UInt64]()
        self.function_types = Dict[Int, _Arrow]()
        self.synthetic = _SYNTHETIC_TYPES
        self.steps = 0
        self.source_line = 0
        self.slot_lines = List[Int]()
        self.failed_line = 0
        self.next_collect = _COLLECT_CELLS
        self.cell_map = List[UInt64]()
        self.cell_work = List[UInt64]()
        self.hoists = Dict[Int, _Hoist]()
        self.hoist_outcomes = List[Tuple[Int, UInt64]]()

    # --- The stack and the dictionary --------------------------------------

    def fail(self, message: String) -> StoreError:
        return StoreError(StoreErrorKind.FORMAT, String("article command ", self.commands, ": ", message))

    def push(mut self, kind: UInt8, value: UInt64, f: UInt64 = _NONE, x: UInt64 = _NONE, type: UInt64 = _NONE) raises StoreError:
        if len(self.stack) >= self.limits.stack:
            raise StoreError(StoreErrorKind.LIMIT, "article stack limit")
        self.stack.append(_PValue(kind, value, f, x, type))

    def pop_variable_name(mut self) raises StoreError -> UInt64:
        """A name a variable or a type variable takes: in the global namespace (OpenTheory)."""
        var v = self.pop_value(_V_NAME, "a name")
        if v.type == _QUALIFIED:
            raise self.fail("variable name must be in the global namespace")
        return v.value

    def require_global_names(self, list: UInt64) raises StoreError:
        """Each name of a list of names is in the global namespace (defineTypeOp's type variables)."""
        var cell = list
        while cell != _NONE:
            ref head = self.heads[Int(cell)]
            if head.kind == _V_NAME and head.type == _QUALIFIED:
                raise self.fail("variable name must be in the global namespace")
            cell = self.tails[Int(cell)]

    def pop_value(mut self, kind: UInt8, what: StaticString) raises StoreError -> _PValue:
        var v = self.pop()
        if v.kind != kind:
            raise self.fail(String("expected ", what))
        return v

    def arrow_operator(mut self, mut budget: Budget) raises StoreError -> UInt64:
        """The function type operator `->`, the handle opType receives for it."""
        if self.arrow == _NONE:
            self.arrow = self.engine.type_operator(self.sink.name("->".as_bytes(), budget), budget)
        return self.arrow

    def arrow_id(mut self, dom: UInt64, cod: UInt64, built: UInt64) -> UInt64:
        """The canonical id of σ → τ: the first one's, `built` when an `opType` built it (`_NONE` for an abstraction's
        type, which is not interned: a synthetic id stands for it). Interning nothing keeps the bank's rows as they
        were."""
        var key = _Arrow(dom, cod)
        var found = self.arrows.get(key)
        if found:
            return found.value()
        var id = built
        if id == _NONE:
            self.synthetic += 1
            id = self.synthetic
        self.arrows[key] = id
        self.function_types[Int(id)] = key
        return id

    def pop(mut self) raises StoreError -> _PValue:
        if len(self.stack) == 0:
            raise self.fail("pop from an empty stack")
        return self.stack.pop()

    def pop_kind(mut self, kind: UInt8, what: StaticString) raises StoreError -> UInt64:
        var v = self.pop()
        if v.kind != kind:
            raise self.fail(String("expected ", what))
        return v.value

    def pop_theorem(mut self) raises StoreError -> _PValue:
        var v = self.pop()
        if v.kind != _V_THM and v.kind != _V_PENDING:
            raise self.fail("expected a theorem")
        return v

    def pop_list(mut self) raises StoreError -> UInt64:
        return self.pop_kind(_V_LIST, "a list")

    def key(mut self) raises StoreError -> Int:
        var k = Int(self.pop_kind(_V_NUM, "a number").cast[DType.int64]())
        if k < 0:
            # A malformed article, not a budget overrun: OpenTheory's dictionary keys are natural numbers.
            raise self.fail("a negative article dictionary key")
        if k >= self.limits.dictionary:
            raise StoreError(StoreErrorKind.LIMIT, "article dictionary key outside its limit")
        return k

    def cons(mut self, head: _PValue, tail: UInt64) raises StoreError -> UInt64:
        if len(self.heads) >= self.limits.cells:
            raise StoreError(StoreErrorKind.LIMIT, "article list cell limit")
        self.heads.append(head)
        self.tails.append(tail)
        return UInt64(len(self.heads) - 1)

    def list_items(mut self, list: UInt64, kind: UInt8, what: StaticString) raises StoreError:
        """Replace `scratch` with a list's items, each of `kind`."""
        self.scratch.clear()
        var cell = list
        while cell != _NONE:
            var head = self.heads[Int(cell)]
            if head.kind != kind:
                raise self.fail(String("expected a list of ", what))
            self.scratch.append(head.value)
            cell = self.tails[Int(cell)]

    def scratch_copy(self) -> List[UInt64]:
        """A copy of `scratch`, for the rare declaration commands."""
        return self.scratch.copy()

    # --- The window --------------------------------------------------------

    def queue(mut self, rule: UInt8, mut budget: Budget) raises StoreError:
        self.rules.append(rule)
        self.slot_lines.append(self.source_line)
        self.starts.append(len(self.operands))
        self.push(_V_PENDING, UInt64(len(self.rules) - 1))
        if len(self.rules) >= _WINDOW:
            self.flush(budget)

    def flush(mut self, mut budget: Budget) raises StoreError:
        """Compute and commit every pending step in order, then rewrite pending theorems."""
        var n = len(self.rules)
        if n == 0:
            return
        self.resolved.clear()
        var first = 0
        while first < n:
            # The same bounded cuts at every worker count. A dependent slot
            # ends the run, so every operand here precedes the committed prefix.
            var end = first + 1
            while end < n and end - first < 8:
                var ready = True
                for i in range(self.starts[end], self.starts[end + 1]):
                    if self.pending_flags[i] and Int(self.operands[i]) >= first:
                        ready = False
                        break
                if not ready:
                    break
                end += 1
            var rules = List[UInt8]()
            var operands = List[List[UInt64]]()
            for slot in range(first, end):
                rules.append(self.rules[slot])
                var args = List[UInt64]()
                for i in range(self.starts[slot], self.starts[slot + 1]):
                    var value = self.operands[i]
                    args.append(self.resolved[Int(value)] if self.pending_flags[i] else value)
                operands.append(args^)
            var computed = self.engine.prepare_conclusions(rules, operands, budget)
            computed.reverse()
            for slot in range(first, end):
                try:
                    var stored = self.engine.finish_conclusion(computed.pop(), budget)
                    self.resolved.append(self.sink.commit(self.rules[slot], operands[slot - first], stored, budget))
                    self.steps += 1
                except e:
                    self.failed_line = self.slot_lines[slot]
                    raise e^
            first = end
        for i in range(len(self.stack)):
            if self.stack[i].kind == _V_PENDING:
                self.stack[i] = _PValue(_V_THM, self.resolved[Int(self.stack[i].value)], self.stack[i].app_f, self.stack[i].app_x, _NONE)
        for k in self.touched:
            if self.dictionary[k].kind == _V_PENDING:
                self.dictionary[k] = _PValue(_V_THM, self.resolved[Int(self.dictionary[k].value)], self.dictionary[k].app_f,
                                             self.dictionary[k].app_x, _NONE)
        self.touched.clear()
        self.rules.clear()
        self.slot_lines.clear()
        self.starts.clear()
        self.starts.append(0)
        self.operands.clear()
        self.pending_flags.clear()

    def flush_slot(mut self, slot: Int, mut budget: Budget) raises StoreError:
        """Compute and commit one pending step; its pending premises are resolved already."""
        self.scratch.clear()
        for i in range(self.starts[slot], self.starts[slot + 1]):
            var v = self.operands[i]
            self.scratch.append(self.resolved[Int(v)] if self.pending_flags[i] else v)
        if self.rules[slot] == RULE_APP_THM:
            # Layout `JJ?R;`: the flag and the term are known only once both premises are committed.
            var x = self.engine.app_argument(self.scratch[0], self.scratch[1], budget)
            self.scratch.append(UInt64(0) if x == _NONE else UInt64(1))
            if x != _NONE:
                self.scratch.append(x)
        if self.rules[slot] == RULE_SUBST:
            self.engine.subst_operands(self.scratch, budget)
        var stored = self.engine.conclusion(self.rules[slot], self.scratch, budget)
        self.resolved.append(self.sink.commit(self.rules[slot], self.scratch, stored, budget))
        self.steps += 1

    def committed(mut self, v: _PValue, mut budget: Budget) raises StoreError -> UInt64:
        """A theorem's committed proof, flushing the window if it is pending."""
        if v.kind == _V_THM:
            return v.value
        var slot = Int(v.value)
        self.flush(budget)
        return self.resolved[slot]

    def derive_cited(mut self, conclusion: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        """Commit `cited`'s rows: the cite, one `subst` when types move, a SPEC per binder; the last must conclude `conclusion`
        unless it is `_NONE`."""
        self.flush(budget)
        self.scratch.clear()
        self.scratch.extend(self.cited.operands[:])
        var p = self.emit(self.cited.rule, budget)
        if len(self.cited.types) > 0:
            self.scratch.clear()
            self.scratch.append(p)
            self.scratch.append(UInt64(len(self.cited.types) // 2))
            self.scratch.extend(self.cited.types[:])
            self.scratch.append(0)
            p = self.emit(RULE_SUBST, budget)
        for j in range(len(self.cited.terms)):
            self.engine.node_children(self.cited.last, self.cited.parts)
            var all = p
            self.scratch.clear()
            self.scratch.extend(self.cited.spec_operands[:])
            var e = self.emit(self.cited.spec_rule, budget)
            self.scratch.clear()
            self.scratch.append(e)
            self.scratch.append(1)
            self.scratch.append(self.cited.spec_param)
            self.scratch.append(self.cited.parts[0])
            self.scratch.append(0)
            e = self.emit(RULE_SUBST, budget)
            e = self.emit_pair(RULE_APP_THM, e, self.emit_one(RULE_REFL, self.cited.parts[1], budget), budget)
            e = self.emit_pair(RULE_EQ_MP, e, all, budget)
            e = self.emit_pair(RULE_APP_THM, e, self.emit_one(RULE_REFL, self.cited.terms[j], budget), budget)
            e = self.emit_one(RULE_SYM, e, budget)
            p = self.emit_pair(RULE_EQ_MP, e, self.emit_one(RULE_TRUTH, 0, budget), budget)
        if conclusion != _NONE and self.cited.last != conclusion:
            raise self.fail("a sourced axiom's foundation instance does not state it")
        return p

    def emit_one(mut self, rule: UInt8, operand: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        self.scratch.clear()
        self.scratch.append(operand)
        return self.emit(rule, budget)

    def emit_pair(mut self, rule: UInt8, first: UInt64, second: UInt64, mut budget: Budget) raises StoreError -> UInt64:
        self.scratch.clear()
        self.scratch.append(first)
        self.scratch.append(second)
        return self.emit(rule, budget)

    def emit(mut self, rule: UInt8, mut budget: Budget) raises StoreError -> UInt64:
        """Commit one row over `scratch` (an `appThm`'s flag and term added); `cited.last` receives its conclusion."""
        if rule == RULE_APP_THM:
            var x = self.engine.app_argument(self.scratch[0], self.scratch[1], budget)
            self.scratch.append(UInt64(0) if x == _NONE else UInt64(1))
            if x != _NONE:
                self.scratch.append(x)
        var stored = self.engine.conclusion(rule, self.scratch, budget)
        self.cited.last = stored.conclusion
        self.steps += 1
        return self.sink.commit(rule, self.scratch, stored, budget)

    def commit_now(mut self, rule: UInt8, operands: Span[UInt64, _], mut budget: Budget) raises StoreError -> UInt64:
        """Commit a declaration step at once, after the window: its operands are committed."""
        self.flush(budget)
        var stored = self.engine.conclusion(rule, operands, budget)
        self.steps += 1
        return self.sink.commit(rule, operands, stored, budget)

    # --- Commands ------------------------------------------------------------

    def name_bytes(mut self, text: Span[UInt8, _], token: _ArticleToken) raises StoreError:
        """Unescape a quoted name into `name_buffer`; the decoder checked its escapes."""
        self.name_buffer.clear()
        self.name_qualified = False
        var i = token.start + 1
        while i < token.end - 1:
            if text[i] == 92:
                i += 1
            elif text[i] == 46:
                self.name_qualified = True
            self.name_buffer.append(text[i])
            i += 1
        if len(self.name_buffer) > self.limits.name_bytes:
            raise StoreError(StoreErrorKind.LIMIT, "article name exceeds its limit")

    def line(mut self, text: Span[UInt8, _], line: _DecodedArticleLine, mut budget: Budget) raises StoreError:
        """Execute one decoded line."""
        var token = line.token
        if token.kind == 0:
            return
        self.commands += 1
        _charge(budget, 1)
        if token.kind == _TOKEN_NUMBER:
            self.push(_V_NUM, UInt64(token.value))
        elif token.kind == _TOKEN_NAME:
            self.name_bytes(text, token)
            var flag = _QUALIFIED if self.name_qualified else (_EMPTY_NAME if len(self.name_buffer) == 0 else _NONE)
            self.push(_V_NAME, self.sink.name(self.name_buffer, budget), type=flag)
        else:
            self.command(text[token.start:token.end], budget)

    def collect_cells(mut self):
        """Drop the list cells no stack entry or dictionary entry reaches, keeping the others in their order.

        Lists are values: a cell is only ever read through a list on the stack or in the dictionary, so between
        commands those are the roots. The cells kept are renumbered in increasing order of their old index, so the
        result depends only on the article. No row records a cell, so the rows do not change.
        """
        var n = len(self.heads)
        self.cell_map.clear()
        for _ in range(n):
            self.cell_map.append(_NONE)
        # Mark: `cell_map[c] = 0` for a reachable cell.
        self.cell_work.clear()
        for v in self.stack:
            if v.kind == _V_LIST and v.value != _NONE:
                self.cell_work.append(v.value)
        for v in self.dictionary:
            if v.kind == _V_LIST and v.value != _NONE:
                self.cell_work.append(v.value)
        while len(self.cell_work) > 0:
            var c = self.cell_work.pop()
            while c != _NONE and self.cell_map[Int(c)] == _NONE:
                self.cell_map[Int(c)] = 0
                var h = self.heads[Int(c)]
                if h.kind == _V_LIST and h.value != _NONE:
                    self.cell_work.append(h.value)
                c = self.tails[Int(c)]
        # Number the reachable cells in order, then move them down and rewrite every list handle.
        var live = 0
        for c in range(n):
            if self.cell_map[c] != _NONE:
                self.cell_map[c] = UInt64(live)
                live += 1
        for c in range(n):
            var to = self.cell_map[c]
            if to == _NONE:
                continue
            var h = self.heads[c]
            if h.kind == _V_LIST and h.value != _NONE:
                h.value = self.cell_map[Int(h.value)]
            var t = self.tails[c]
            self.heads[Int(to)] = h
            self.tails[Int(to)] = t if t == _NONE else self.cell_map[Int(t)]
        self.heads.shrink(live)
        self.tails.shrink(live)
        for i in range(len(self.stack)):
            if self.stack[i].kind == _V_LIST and self.stack[i].value != _NONE:
                self.stack[i].value = self.cell_map[Int(self.stack[i].value)]
        for i in range(len(self.dictionary)):
            if self.dictionary[i].kind == _V_LIST and self.dictionary[i].value != _NONE:
                self.dictionary[i].value = self.cell_map[Int(self.dictionary[i].value)]
        self.next_collect = max(2 * live, live + _COLLECT_CELLS)

    def hoist(mut self, k: Int, mut budget: Budget) raises StoreError:
        """At a hoist list line: declare the class relation whose proof the `def` just stored (`hoist_relation`), and
        export its theorem as the article's later `thm` would; the article's own `thm`, `axiom` and `classRelation`
        then restate it. A declined entry leaves the article's order."""
        var found = self.hoists.get(self.source_line)
        if not found:
            return
        var h = found.value().copy()
        var v = self.dictionary[k]
        if h.key != k or (v.kind != _V_THM and v.kind != _V_PENDING):
            self.hoist_outcomes.append((self.source_line, _HOIST_KEY))
            return
        var proof = self.committed(v, budget)
        var sub = self.sink.name(h.sub, budget)
        var sup = self.sink.name(h.sup, budget)
        self.flush(budget)
        var d = self.engine.hoist_relation(proof, sub, sup, budget)
        if d.part == _NOT_HOISTED:
            self.hoist_outcomes.append((self.source_line, d.declared))
            return
        if d.part != _RESOLVED:
            var ops = List[UInt64]()
            ops.append(d.part)
            ops.append(d.declaration)
            self.exports.append(_Export(d.declaration, self.commit_now(RULE_THM, ops, budget)))
        self.hoist_outcomes.append((self.source_line, UInt64(0)))

    def command(mut self, c: Span[UInt8, _], mut budget: Budget) raises StoreError:
        # Between commands every live list is on the stack or in the dictionary: collect there.
        if len(self.heads) >= self.next_collect:
            self.collect_cells()
        if _is(c, "def"):
            var k = self.key()
            if len(self.stack) == 0:
                raise self.fail("def of an empty stack")
            if k >= len(self.dictionary):
                self.dictionary.resize(max(k + 1, 2 * len(self.dictionary)), _PValue(0, 0, _NONE, _NONE, _NONE))
            self.dictionary[k] = self.stack[len(self.stack) - 1]
            if self.dictionary[k].kind == _V_PENDING:
                self.touched.append(k)
            if len(self.hoists) > 0 and self.source_line in self.hoists:
                self.hoist(k, budget)
        elif _is(c, "ref") or _is(c, "remove"):
            var k = self.key()
            if k >= len(self.dictionary) or self.dictionary[k].kind == 0:
                raise self.fail("reference to an undefined key")
            var v = self.dictionary[k]
            if _is(c, "remove"):
                self.dictionary[k] = _PValue(0, 0, _NONE, _NONE, _NONE)
            # The type comes along (appTerm's check); the appTerm/axiom tags do not, as before.
            self.push(v.kind, v.value, type=v.type)
        elif _is(c, "pop"):
            _ = self.pop()
        elif _is(c, "nil"):
            self.push(_V_LIST, _NONE)
        elif _is(c, "cons"):
            var tail = self.pop_list()
            var head = self.pop()
            if head.kind == _V_PENDING:
                head = _PValue(_V_THM, self.committed(head, budget), head.app_f, head.app_x, _NONE)
            self.push(_V_LIST, self.cons(head, tail))
        elif _is(c, "hdTl"):
            var list = self.pop_list()
            if list == _NONE:
                raise self.fail("hdTl of the empty list")
            var head = self.heads[Int(list)]
            self.push(head.kind, head.value, type=head.type)
            self.push(_V_LIST, self.tails[Int(list)])
        elif _is(c, "version"):
            # The article's second command, over its first, the number (OpenTheory): once, and nothing before it.
            if self.commands != 2 or len(self.stack) != 1:
                raise self.fail("version must follow the initial number")
            self.version = Int(self.pop_kind(_V_NUM, "a version"))
            if self.version != 6:
                raise StoreError(StoreErrorKind.VERSION, "article version other than 6")
        elif _is(c, "pragma"):
            # A pragma is advice a reader may ignore (OpenTheory), except the extended dialect's marker
            # `judgment.extended.N` (ST6.5): it comes once, as the article's fourth command, right after `version 6`,
            # with nothing else on the stack. A name popped here is the one the previous command pushed when it is a
            # marker, so `name_buffer` holds its text.
            var v = self.pop()
            if v.kind == _V_NAME and _extended_marker(self.name_buffer):
                if not _is(self.name_buffer[:], "judgment.extended.6"):
                    raise StoreError(StoreErrorKind.VERSION, "unsupported extended article version")
                if self.version != 6 or self.commands != 4 or len(self.stack) != 0:
                    raise self.fail("extended pragma must immediately follow version 6")
                self.extended = True
        elif _is(c, "typeOp"):
            var name = self.pop_kind(_V_NAME, "a name")
            # The extended dialect resolves names strictly (ST6.5): a name found nowhere is refused, never declared.
            if self.extended:
                self.push(_V_TYPEOP, self.engine.strict_type_operator(name, budget))
            else:
                self.push(_V_TYPEOP, self.engine.type_operator(name, budget))
        elif _is(c, "varType"):
            self.push(_V_TYPE, self.engine.type_variable(self.pop_variable_name(), budget))
        elif _is(c, "opType"):
            var list = self.pop_list()
            var op = self.pop_kind(_V_TYPEOP, "a type operator")
            self.list_items(list, _V_TYPE, "types")
            var arguments = Span(self.scratch)
            var type = self.engine.type_application(op, arguments, budget)
            var canonical = _NONE
            if len(self.scratch) == 2 and op == self.arrow_operator(budget):
                # σ → τ: its canonical id, the one an abstraction of that type may have taken first.
                var second = self.tails[Int(list)]
                canonical = self.arrow_id(_canonical(self.heads[Int(list)]), _canonical(self.heads[Int(second)]), type)
                if canonical == type:
                    canonical = _NONE
            self.push(_V_TYPE, type, type=canonical)
        elif _is(c, "const"):
            var name = self.pop_kind(_V_NAME, "a name")
            if self.extended:
                self.push(_V_CONST, self.engine.strict_constant(name, budget))
            else:
                self.push(_V_CONST, self.engine.constant(name, budget))
        elif _is(c, "var"):
            var type = self.pop_value(_V_TYPE, "a type")
            var name = self.pop_variable_name()
            self.push(_V_VAR, self.engine.variable(name, type.value, budget), type=_canonical(type))
        elif _is(c, "varTerm"):
            var v = self.pop_value(_V_VAR, "a variable")
            self.push(_V_TERM, self.engine.variable_term(v.value, budget), type=v.type)
        elif _is(c, "constTerm"):
            var type = self.pop_value(_V_TYPE, "a type")
            var constant = self.pop_kind(_V_CONST, "a constant")
            self.push(_V_TERM, self.engine.constant_term(constant, type.value, budget), type=_canonical(type))
        elif _is(c, "appTerm"):
            var x = self.pop_value(_V_TERM, "a term")
            var f = self.pop_value(_V_TERM, "a term")
            # OpenTheory's appTerm needs f : σ → τ with x : σ, checked on the types the article built (canonical ids,
            # no bank reads): β-conversion would hide a mismatch, and the engine does not type terms here.
            var type = _NONE
            if f.type != _NONE:
                var parts = self.function_types.get(Int(f.type))
                if not parts or (x.type != _NONE and parts.value().dom != x.type):
                    raise self.fail("appTerm's function is not a function of its argument's type")
                type = parts.value().cod
            # The application, kept with its parts: N(f x) may be reached by other applications too, and a
            # defineTypeOp of an axiom about it needs the article's own predicate (K2.6).
            self.push(_V_TERM, self.engine.application(f.value, x.value, budget), f.value, x.value, type)
        elif _is(c, "absTerm"):
            var body = self.pop_value(_V_TERM, "a term")
            var v = self.pop_value(_V_VAR, "a variable")
            var type = _NONE
            if v.type != _NONE and body.type != _NONE:
                type = self.arrow_id(v.type, body.type, _NONE)
            self.push(_V_TERM, self.engine.abstraction(v.value, body.value, budget), type=type)
        else:
            self.inference(c, budget)

    def premise(mut self, theorem: _PValue):
        """Append a premise operand: a committed theorem, or a pending step's slot."""
        self.operands.append(theorem.value)
        self.pending_flags.append(theorem.kind == _V_PENDING)

    def inference(mut self, c: Span[UInt8, _], mut budget: Budget) raises StoreError:
        # Operands go straight to the window's columns: no temporary lists per step.
        if _is(c, "refl") or _is(c, "betaConv") or _is(c, "assume"):
            self.operands.append(self.pop_kind(_V_TERM, "a term"))
            self.pending_flags.append(False)
            var rule = RULE_REFL if _is(c, "refl") else (RULE_BETA_CONV if _is(c, "betaConv") else RULE_ASSUME)
            self.queue(rule, budget)
        elif _is(c, "sym"):
            self.premise(self.pop_theorem())
            self.queue(RULE_SYM, budget)
        elif _is(c, "trans") or _is(c, "appThm") or _is(c, "eqMp") or _is(c, "deductAntisym") or _is(c, "proveHyp"):
            var second = self.pop_theorem()
            var first = self.pop_theorem()
            self.premise(first)
            self.premise(second)
            var rule = RULE_TRANS
            if _is(c, "appThm"):
                rule = RULE_APP_THM
            elif _is(c, "eqMp"):
                rule = RULE_EQ_MP
            elif _is(c, "deductAntisym"):
                rule = RULE_DEDUCT_ANTISYM
            elif _is(c, "proveHyp"):
                rule = RULE_PROVE_HYP
            self.queue(rule, budget)
        elif _is(c, "absThm"):
            var theorem = self.pop_theorem()
            var v = self.pop_kind(_V_VAR, "a variable")
            # Layout `LJ`: the local, then the premise.
            self.operands.append(v)
            self.pending_flags.append(False)
            self.operands.append(theorem.value)
            self.pending_flags.append(theorem.kind == _V_PENDING)
            self.queue(RULE_ABS_THM, budget)
        elif _is(c, "subst"):
            self.subst(budget)
        else:
            self.declaration(c, budget)

    def subst(mut self, mut budget: Budget) raises StoreError:
        """`subst`: layout `J*TT;*LR;` from the list [[(name, type)...], [(var, term)...]]."""
        var theorem = self.pop_theorem()
        var list = self.pop_list()
        if list == _NONE or self.tails[Int(list)] == _NONE or self.tails[Int(self.tails[Int(list)])] != _NONE:
            raise self.fail("subst expects a list of two lists")
        var types = self.heads[Int(list)]
        var terms = self.heads[Int(self.tails[Int(list)])]
        if types.kind != _V_LIST or terms.kind != _V_LIST:
            raise self.fail("subst expects a list of two lists")
        self.operands.append(theorem.value)
        self.pending_flags.append(theorem.kind == _V_PENDING)
        for group in range(2):
            var cell = types.value if group == 0 else terms.value
            var count_at = len(self.operands)
            self.operands.append(0)
            self.pending_flags.append(False)
            var count = 0
            while cell != _NONE:
                var pair = self.heads[Int(cell)]
                if pair.kind != _V_LIST or pair.value == _NONE or self.tails[Int(pair.value)] == _NONE:
                    raise self.fail("subst expects pairs")
                var first = self.heads[Int(pair.value)]
                var second = self.heads[Int(self.tails[Int(pair.value)])]
                if group == 0:
                    if first.kind != _V_NAME or second.kind != _V_TYPE:
                        raise self.fail("subst expects (name, type) pairs")
                    if first.type == _QUALIFIED:
                        raise self.fail("variable name must be in the global namespace")
                    self.operands.append(self.engine.type_variable(first.value, budget))
                else:
                    if first.kind != _V_VAR or second.kind != _V_TERM:
                        raise self.fail("subst expects (variable, term) pairs")
                    self.operands.append(first.value)
                self.operands.append(second.value)
                self.pending_flags.append(False)
                self.pending_flags.append(False)
                count += 1
                cell = self.tails[Int(cell)]
            self.operands[count_at] = UInt64(count)
        self.queue(RULE_SUBST, budget)

    def declaration(mut self, c: Span[UInt8, _], mut budget: Budget) raises StoreError:
        var ops = List[UInt64]()
        if _is(c, "axiom"):
            var conclusion_value = self.pop()
            if conclusion_value.kind != _V_TERM:
                raise self.fail("expected a term")
            var conclusion = conclusion_value.value
            var tag_f = conclusion_value.app_f
            var tag_x = conclusion_value.app_x
            self.list_items(self.pop_list(), _V_TERM, "terms")
            var hyps = self.scratch_copy()
            # A pending `source` names the axiom's provenance (ST6.5): a foundation, or an assumption, derives it.
            # Every `axiom` command counts (`axiom.<n>`). An extended article's source also names
            # the axiom's statement, once a provider states it.
            var names = self.source.copy()
            var naming = self.extended and len(names) == 5
            # Without a `source` command (an empty source), the engine may still derive it from a candidate.
            if ((len(self.source) == 5 or len(self.source) == 0) and len(hyps) == 0
                    and self.engine.sourced(self.source, conclusion, self.cited, budget)):
                self.source.clear()
                self.axiom_count += 1
                self.push(_V_THM, self.derive_cited(conclusion, budget), tag_f, tag_x)
                if naming:
                    self.name_statement(hyps, conclusion, names^, budget)
                return
            # Otherwise the axiom is declared, and its names and position are kept for the library's provenance.
            self.source.clear()
            # The engine may prove the axiom from an earlier provider with rows of its own (Rule L1): the window's
            # steps go first.
            self.flush(budget)
            var d = self.engine.axiom(hyps, conclusion, budget)
            var named_names = names.copy()
            if d.part == _RESOLVED:
                # Proved from a provider (Rule L1). A newly declared key-form Axiom gets the provenance record; a
                # statement an earlier provider states declares nothing and gets none. The count always advances.
                if d.declared != UInt64.MAX:
                    self.axiom_sources.append(_AxiomSource(d.declared, names^, self.axiom_count))
                self.axiom_count += 1
                self.push(_V_THM, d.declaration, tag_f, tag_x)
            else:
                self.axiom_sources.append(_AxiomSource(d.declaration, names^, self.axiom_count))
                self.axiom_count += 1
                ops.append(d.declaration)
                ops.append(d.part)
                self.push(_V_THM, self.commit_now(RULE_AXIOM, ops, budget), tag_f, tag_x)
            if naming:
                self.name_statement(hyps, conclusion, named_names^, budget)
        elif _is(c, "thm"):
            var conclusion = self.pop_kind(_V_TERM, "a term")
            self.list_items(self.pop_list(), _V_TERM, "terms")
            var hyps = self.scratch_copy()
            var proof = self.committed(self.pop_theorem(), budget)
            var d = self.engine.theorem(proof, hyps, conclusion, budget)
            # Version 6: a pending source names the theorem's statement (ST6.5).
            if self.extended and len(self.source) == 5:
                var names = self.source.copy()
                self.source.clear()
                self.name_statement(hyps, conclusion, names^, budget)
            # A statement an earlier provider states is not declared again (Rule L1): no thm row, no export.
            if d.part != _RESOLVED:
                ops.append(d.part)
                ops.append(d.declaration)
                self.exports.append(_Export(d.declaration, self.commit_now(RULE_THM, ops, budget)))
        elif _is(c, "defineConst"):
            var term = self.pop_kind(_V_TERM, "a term")
            var name = self.pop_kind(_V_NAME, "a name")
            var mapped = self.engine.mapped_definition(name, term, self.cited, budget)
            if mapped != _NONE:
                # The foundation's constant and its equation, which must define it by the article's body.
                var proof = self.derive_cited(_NONE, budget)
                self.engine.node_children(self.cited.last, self.cited.parts)
                if self.cited.parts[2] != term:
                    raise self.fail("an article definition of a mapped constant differs from the foundation's")
                self.push(_V_CONST, mapped)
                self.push(_V_THM, proof)
                return
            var d = self.engine.define_constant(name, term, budget)
            ops.append(d.declaration)
            ops.append(d.part)
            var proof = self.commit_now(RULE_DEFINE_CONST, ops, budget)
            self.push(_V_CONST, self.engine.defined_constant(d.declaration, 0))
            self.push(_V_THM, proof)
        elif _is(c, "defineConstList"):
            var proof = self.committed(self.pop_theorem(), budget)
            var names = List[UInt64]()
            var locals = List[UInt64]()
            var cell = self.pop_list()
            while cell != _NONE:
                var pair = self.heads[Int(cell)]
                if pair.kind != _V_LIST or pair.value == _NONE or self.tails[Int(pair.value)] == _NONE:
                    raise self.fail("defineConstList expects (name, variable) pairs")
                var first = self.heads[Int(pair.value)]
                var second = self.heads[Int(self.tails[Int(pair.value)])]
                if first.kind != _V_NAME or second.kind != _V_VAR:
                    raise self.fail("defineConstList expects (name, variable) pairs")
                names.append(first.value)
                locals.append(second.value)
                cell = self.tails[Int(cell)]
            var d = self.engine.define_constant_list(names, locals, proof, budget)
            ops.append(d.declaration)
            ops.append(d.part)
            var result = self.commit_now(RULE_DEFINE_CONST_LIST, ops, budget)
            var out = _NONE
            for i in range(len(names) - 1, -1, -1):
                out = self.cons(_PValue(_V_CONST, self.engine.defined_constant(d.declaration, i), _NONE, _NONE, _NONE), out)
            self.push(_V_LIST, out)
            self.push(_V_THM, result)
        elif _is(c, "defineTypeOp"):
            var theorem = self.pop_theorem()
            var names = self.pop_list()
            self.require_global_names(names)
            self.list_items(names, _V_NAME, "names")
            self.type_definition(theorem, self.scratch_copy(), False, budget)
        elif self.extended:
            self.extension(c, budget)
        else:
            raise self.fail(String("unknown command ", StringSlice(unsafe_from_utf8=c)))

    def type_definition(mut self, theorem: _PValue, parameters: List[UInt64], sorted: Bool, mut budget: Budget) raises StoreError:
        """`defineTypeOp`, or `defineSortedTypeOp` with type variables as parameters; the theorem and the parameters are
        popped, the names are next (ST6.5, K2.6). The parameters are a copy: committing the theorem reuses `scratch`."""
        var ops = List[UInt64]()
        var proof = self.committed(theorem, budget)
        var rep = self.pop_kind(_V_NAME, "a name")
        var abs = self.pop_kind(_V_NAME, "a name")
        var name = self.pop_kind(_V_NAME, "a name")
        # An axiom's theorem names the article's application P t (its predicate and argument); any other is
        # split by the engine from N(P t).
        var d: _Declared
        if sorted:
            d = self.engine.define_sorted_type_operator(name, abs, rep, parameters, proof, theorem.app_f, theorem.app_x,
                                                        budget)
        else:
            d = self.engine.define_type_operator(name, abs, rep, parameters, proof, theorem.app_f, theorem.app_x, budget)
        self.push(_V_TYPEOP, self.engine.defined_type_operator(d.declaration))
        self.push(_V_CONST, self.engine.defined_constant(d.declaration, 0))
        self.push(_V_CONST, self.engine.defined_constant(d.declaration, 1))
        # P when the engine guarded the declared predicate as λc. P c ∧ G (erased parameters), whether the theorem was
        # the article's axiom or P was split off it; read before anything else is built.
        var unguarded = self.engine.guarded_predicate()
        # The kernel's facts hold a and r free (`use` with V = {a}, {r}); version 6 states them over abstractions
        # (sequents.md, the defineTypeOp row): ⊢ (λa. abs (rep a)) = (λa. a) by `absThm`, and
        # ⊢ (λr. rep (abs r) = r) = (λr. P r) by `sym` and `absThm`.
        for part in range(3, 5):
            ops.clear()
            ops.append(d.declaration)
            ops.append(UInt64(part))
            var fact = self.commit_now(RULE_DEFINE_SORTED_TYPE_OP if sorted else RULE_DEFINE_TYPE_OP, ops, budget)
            var local = self.engine.proof_local(fact)
            var premise = _PValue(_V_THM, fact, _NONE, _NONE, _NONE)
            if part == 4:
                self.premise(premise)
                self.queue(RULE_SYM, budget)
                premise = self.pop_theorem()
            # Layout `LJ`: the local, then the premise.
            self.operands.append(local)
            self.pending_flags.append(False)
            self.premise(premise)
            self.queue(RULE_ABS_THM, budget)
            if part == 4 and unguarded != _NONE:
                # The declaration keeps a predicate guarded for erased parameters (λc. P c ∧ G); the article states
                # its own P: ⊢ (λr. rep (abs r) = r) = (λr. P r). Unguarded declarations add no row.
                var stated = self.committed(self.pop_theorem(), budget)
                self.push(_V_THM, self.engine.unguarded(stated, unguarded, budget))

    def extension(mut self, c: Span[UInt8, _], mut budget: Budget) raises StoreError:
        """The extended dialect's commands (ST6.5), after the `judgment.extended.6` pragma."""
        if _is(c, "source"):
            # Five names: prover, release, session, theory, theorem; the next thm or axiom consumes them.
            # A source while another is pending names nothing (ST6.5).
            if self.extended and len(self.source) == 5:
                raise StoreError(StoreErrorKind.FORMAT, "a source while another is pending names nothing (judgment.extended.6)")
            var names = self.pop_list()
            self.list_items(names, _V_NAME, "names")
            if len(self.scratch) != 5:
                raise self.fail("source needs five names")
            # Each names something (ST6.5); its literal recorded whether it was empty.
            var cell = names
            while cell != _NONE:
                if self.heads[Int(cell)].type == _EMPTY_NAME:
                    raise self.fail("source needs five nonempty names")
                cell = self.tails[Int(cell)]
            self.source.clear()
            self.source.extend(self.scratch[:])
        elif _is(c, "declareTypeOp"):
            # A name and an arity: an opaque type operator (ST6.5).
            var arity = self.pop_kind(_V_NUM, "a number")
            var name = self.pop_kind(_V_NAME, "a name")
            if arity > 65535:
                raise StoreError(StoreErrorKind.FORMAT, "declareTypeOp's arity exceeds 65,535")
            self.push(_V_TYPEOP, self.engine.declare_type_operator(name, Int(arity), budget))
        elif _is(c, "declareConst"):
            # A name and a type: a constant without a definition (ST6.5).
            var type = self.pop_kind(_V_TYPE, "a type")
            var name = self.pop_kind(_V_NAME, "a name")
            self.push(_V_CONST, self.engine.declare_constant(name, type, budget))
        elif _is(c, "defineInstance"):
            # A term, a list of types and an overloaded constant (K2.7): ⊢ c[τ̄] = t, the defineInstance row [d, 0].
            var term = self.pop_kind(_V_TERM, "a term")
            self.list_items(self.pop_list(), _V_TYPE, "types")
            var types = self.scratch_copy()
            var constant = self.pop_kind(_V_CONST, "a constant")
            var d = self.engine.define_instance(constant, types, term, budget)
            var ops = List[UInt64]()
            ops.append(d.declaration)
            ops.append(d.part)
            self.push(_V_THM, self.commit_now(RULE_DEFINE_INSTANCE, ops, budget))
        elif _is(c, "defineClass"):
            # An axiom, a list of parameter constants, a list of superclass names and a name (K2.8); the class's
            # predicate, `class.<name>`, is pushed.
            var axiom = self.pop_kind(_V_TERM, "a term")
            self.list_items(self.pop_list(), _V_CONST, "constants")
            var parameters = self.scratch_copy()
            self.list_items(self.pop_list(), _V_NAME, "names")
            var superclasses = self.scratch_copy()
            var name = self.pop_kind(_V_NAME, "a name")
            var predicate = self.engine.define_class(name, superclasses, parameters, axiom, budget)
            # A parent the axiom states (of_class_c'(TYPE[α])) becomes a derived class relation, so the class order
            # sees it (Lemma Y-4c compares instances by that order).
            self.flush(budget)
            _ = self.engine.class_parents(predicate, budget)
            self.push(_V_CONST, predicate)
        elif _is(c, "overloadedConst"):
            var type = self.pop_kind(_V_TYPE, "a type")
            var name = self.pop_kind(_V_NAME, "a name")
            self.push(_V_CONST, self.engine.overloaded_constant(name, type, budget))
        elif _is(c, "definitionThm"):
            var constant = self.pop_kind(_V_CONST, "a constant")
            if self.engine.defining(constant, self.cited, budget):
                # A foundation's equation states a mapped constant's definition (the old reader's name map).
                self.flush(budget)
                self.scratch.clear()
                self.scratch.extend(self.cited.operands[:])
                self.push(_V_THM, self.emit(self.cited.rule, budget))
            else:
                var d = self.engine.definition_theorem(constant, budget)
                var ops = List[UInt64]()
                ops.append(d.declaration)
                ops.append(d.part)
                self.push(_V_THM, self.commit_now(RULE_DEFINE_CONST, ops, budget))
        elif _is(c, "sortedVarType"):
            # A list of class names and a name; a type variable of their sort is pushed.
            self.list_items(self.pop_list(), _V_NAME, "names")
            var classes = self.scratch_copy()
            var name = self.pop_variable_name()
            self.push(_V_TYPE, self.engine.sorted_type_variable(name, classes, budget))
        elif _is(c, "instance"):
            # A theorem, a class name, a list of sorts (each a list of class names) and a type operator.
            var proof = self.committed(self.pop_theorem(), budget)
            var class_ = self.pop_kind(_V_NAME, "a name")
            var sorts = List[UInt64]()
            var cell = self.pop_list()
            while cell != _NONE:
                var item = self.heads[Int(cell)]
                if item.kind != _V_LIST:
                    raise self.fail("instance expects a list of sorts")
                self.list_items(item.value, _V_NAME, "names")
                sorts.append(UInt64(len(self.scratch)))
                sorts.extend(self.scratch[:])
                cell = self.tails[Int(cell)]
            var operator = self.pop_kind(_V_TYPEOP, "a type operator")
            # Declared now unless it would fail coregularity before a later instance (`settle_instances`).
            self.instances.append(_PendingInstance(operator, sorts^, class_, proof))
            self.settle_instances(False, budget)
        elif _is(c, "classRelation"):
            var proof = self.committed(self.pop_theorem(), budget)
            var sup = self.pop_kind(_V_NAME, "a name")
            var sub = self.pop_kind(_V_NAME, "a name")
            self.flush(budget)
            self.engine.class_relation(sub, sup, proof, budget)
        elif _is(c, "ofClass"):
            # A class name and a type: ⊢ of_class_c(TYPE[τ]) when τ has the class (K2.8, Definition Y-9).
            var cls = self.engine.class_by_name(self.pop_kind(_V_NAME, "a name"), budget)
            self.operands.append(self.pop_kind(_V_TYPE, "a type"))
            self.pending_flags.append(False)
            self.operands.append(cls)
            self.pending_flags.append(False)
            self.queue(RULE_OF_CLASS, budget)
        elif _is(c, "defineSortedTypeOp"):
            # As defineTypeOp, with the parameters as type variables carrying their sorts.
            var theorem = self.pop_theorem()
            self.list_items(self.pop_list(), _V_TYPE, "types")
            self.type_definition(theorem, self.scratch_copy(), True, budget)
        else:
            raise self.fail(String("unknown command ", StringSlice(unsafe_from_utf8=c)))

    def begin_article(mut self):
        """Start the next article: an empty stack and dictionary, no version or pragma yet, command 1 next.

        Declarations, exports and the engine's state carry over: a later
        article builds on the earlier ones.
        """
        self.stack.clear()
        self.dictionary.clear()
        self.touched.clear()
        self.source.clear()
        self.version = 0
        self.extended = False
        self.commands = 0
        self.axiom_count = 0
        self.axiom_sources.clear()
        self.named.clear()
        self.instances.clear()

    def settle_instances(mut self, force: Bool, mut budget: Budget) raises StoreError:
        """Declare each held `instance` command that no longer fails coregularity by its class; with `force`, all.

        Isabelle exports a type's instances by class name, so `vec ::
        cancel_semigroup_add` comes before `vec :: semigroup_add`, and after
        `vec :: ab_semigroup_add` the pair below `semigroup_add` has no arity
        there weaker than both: coregularity refuses the second (Lemma Y-4c).
        An instance is declared as it arrives, as before, unless it would fail
        so now (`instance_conflicts`, the theory pass's items decided in the
        current theory); then it is held,
        and declared right after the instance that resolves the conflict, the
        held ones in the article's order. At the article's end the rest are
        declared in its order, and the theory pass refuses those still in
        conflict. An article whose instances never conflict is converted
        exactly as before. Every declaration is checked as before; only the
        order changes. The steps queued before a declaration are committed
        before it, where the article placed them; the witness, a `Proven` of
        the committed witness proof, is declared with its instance.

        Rows are committed in the theory of the declarations before them, so
        a row after a held instance is checked without it. That is sound: a
        theory with fewer arities proves less (sort membership only grows
        with arities), and every committed theory is checked to be
        coregular. A row that reads a held arity (a sorted `subst` or an
        `ofClass` at κ, an ACU normal form at κ) is refused, never accepted.
        """
        if len(self.instances) == 0:
            return
        # The queued steps first: a witness proof may declare κ, and nothing is declared between them and here.
        self.flush(budget)
        while len(self.instances) > 0:
            var pick = -1
            var epoch = self.engine.sort_epoch()
            for i in range(len(self.instances)):
                # Unchanged instances and relations since it last conflicted: it still does.
                if self.instances[i].queried == epoch:
                    continue
                if not self.engine.instance_conflicts(self.instances[i].operator, Span(self.instances[i].sorts),
                                                    self.instances[i].class_, budget):
                    pick = i
                    break
                self.instances[i].queried = epoch
            if pick < 0:
                if not force:
                    return
                pick = 0
            var p = self.instances.pop(pick)
            self.engine.declare_instance(p.operator, Span(p.sorts), p.class_, p.proof, budget)

    def finish(mut self, mut budget: Budget) raises StoreError:
        """Declare any held-back instances and commit every pending step at the end of the article."""
        self.settle_instances(True, budget)
        self.flush(budget)
        if self.extended and len(self.source) == 5:
            raise StoreError(StoreErrorKind.FORMAT, "a source pending at the end of the article names nothing (judgment.extended.6)")

    def name_statement(mut self, hyps: List[UInt64], conclusion: UInt64, var names: List[UInt64],
                       mut budget: Budget) raises StoreError:
        """Record the statement a version-6 source names: its provider, once one states it (ST6.5). A read of the
        engine's providers: the look-ahead window is left as it is, so a source changes no row and no row order."""
        var p = self.engine.statement_provider(Span(hyps), conclusion, budget)
        if p[0] != _NONE:
            self.named.append(_Named(p[0], p[1], names^))


def _canonical(type: _PValue) -> UInt64:
    """A type value's canonical id: its own, or the function type's that came first."""
    return type.type if type.type != _NONE else type.value


def _extended_marker(name: List[UInt8]) -> Bool:
    """Whether a pragma name is the extended dialect's marker, `judgment.extended.` and anything after it."""
    var prefix = "judgment.extended.".as_bytes()
    if len(name) < len(prefix):
        return False
    for i in range(len(prefix)):
        if name[i] != prefix[i]:
            return False
    return True


def _is(c: Span[UInt8, _], word: StaticString) -> Bool:
    var w = word.as_bytes()
    if len(c) != len(w):
        return False
    for i in range(len(w)):
        if c[i] != w[i]:
            return False
    return True


def _produce_chunk[E: _Construction, K: _DagSink](mut producer: _Producer[E, K], text: String,
                                                  lines: List[_DecodedArticleLine], mut budget: Budget) raises StoreError:
    """Run every decoded line of one chunk in order."""
    var bytes = text.as_bytes()
    for i in range(len(lines)):
        producer.line(bytes, lines[i], budget)
