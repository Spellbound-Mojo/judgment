"""An independent reference check of sequent rows (ground rule G16).

`reference_check` decides again, from the stored fields of a proof row and
of its operand rows, whether the row is an instance of its sequent rule
with the record that Definition Q-4 gives it
(docs/content/theory/sequents.md, Definitions Q-4, Q-6 to Q-9, Q-11, Q-16
and Q-17). It reads the bank only through `termbank.dag`'s `DagView` and
shares no code with the checker (`judgment_core.checker*`) or the
construction engine: its terms live in a hash-consed arena of its own, and
the operations it needs (de Bruijn shifting, instantiation and abstraction,
substitution for locals and type variables, type inference,
β-normalisation, the closure peel of Lemma Q-2(4), and version-vector
joins and inclusion of K1.3) are written here afresh. Arena nodes are
hash-consed, so two arena terms are equal exactly when their indices are.
A rebuilt term is compared with a stored one by finding it in the view
(`lookup_node`): a term the view does not hold is not the stored one,
since nodes are deduplicated exactly.

What it decides, for a row that it supports:

- the conclusion, by identity with what the rule yields from the operand
  rows' stored conclusions and the row's operands;
- the hypothesis set, exactly, as a set of nodes;
- the dependency set: its declarations exactly (the premises' with the
  rule's extra declarations `E` of Definition Q-11), no sort hypothesis,
  and free locals that contain the rule's required set `V_r` and the
  locals of every part. Retained locals (Definition Q-6(3)) are accepted
  as stored; a `use` row (`axiom`, `defineConst`) reads its free locals
  from the row, and `thm` must have none;
- its side conditions: types of the operands and sides, bound-closed
  canonical operands, well-formed types (constructor arities included),
  the middle term of `trans` and `eqMp`, the eigenvariable condition of
  `absThm`, the well-formedness and typing of an `inst` substitution;
- the signature (Definition Q-4, C1 of Definition Q-15): the stored
  signature is `sig(T)` for the theory `T` of the row's context. The check
  supports only banks with no `AcuOperator` and no `LiteralKind`
  declaration, so every theory's canonical signature is empty and its
  signature theory is the root theory (K1.3); every premise has the row's
  signature (Definition Q-6(1));
- the home (R3): the stored home is exactly the join, as version vectors
  (K1.3, pointwise maxima), of the root theory (`sig(T)`), every
  premise's stored home, `home(A)` of every part `A`, `home(τ_ℓ)` for
  every stored free local `ℓ`, the homes of the operand terms, types and
  locals of Definition Q-11, and `T_d⁺ = par(d) ∪ {d}` for every
  `d ∈ E`. A term's or type's home is the join of the root theory and
  `T_d⁺` for the declaration `d` of each constant and type constructor it
  contains, with the homes of its locals' types (K1.6; on an empty
  canonical signature no ACU declaration contributes). The home must be
  included in `T`, which also decides the visibility in `T` of every
  constant, type constructor and cited declaration (`use`, `thm`,
  `propext`) and of the types of the free locals;
- placement (R1): every premise's context, and the frame of every free
  local and of the `absThm` local, lie on the chain of the row's
  context. The scope of every operand term lies on that chain because
  its locals are in `V_r ⊆ V`.

Bounded work: the arena has a node bound, every operation charges a step
budget, the recursive normaliser and type inference have a depth bound,
and shifting, instantiation, abstraction and the substitutions run on an
explicit stack with a memo keyed by node and offset. Exhausting any bound
raises `LIMIT`.

Scope: banks without an ACU operator or a literal kind, a `let`, a head without a declaration (a
literal or class atom), a constant that is not a `Constant`, an `OverloadedConstant`, a
`Definition` or a part of a type definition, a specification or a class
(Definition I-1: abs, rep, a specified constant, a class predicate, each
typed by `part_generic`), a natural-deduction row other than `use`, `export`, `transport`, LIFT, `of_class`,
`unconstrain`, `hypothesis`, `truth`, the ∧ and ∨ rules, `false_elim`, `eq_sym`, `eq_trans`, `eq_apply`,
`eq_subst`, `imp_intro`, `imp_elim`, `forall_intro`, `forall_elim`, `eq_refl`, `eq_abstract` and `convert`, `lift`, the
declaration kinds after `defineInstance` but `ofClass`, `defineConst` of
anything but a `Definition` or a `Class` all raise: the check never
answers for what it does not support.

Closures follow the sequents page's section on closures (Definition Q-2):
a sequent premise reads as its row
closure `cl_r(s)`, its locals in binding order and its hypotheses in the
structural order of their closed forms, which `reference_closure`
computes in its own store; a `use` row is accepted when the statement,
peeled at its free locals in binding order, gives its hypotheses in any
order (acceptance). Two locals of `V` at one binding depth are refused
(`SCOPE`), as are two hypotheses with one closed form (`MISMATCH`).
`reference_proven` checks a `Proven` declaration's statement against the
canonical closure `K` of its proof's sequent. Within that scope a row with a `True` premise in
`appThm` or `absThm` is refused, because Definition Q-16 then needs a
literal, and the scope has none.

The declaration kinds of Definition Q-17 are `use` of the statement of
the named part at the declaration's own type variables, built here from
the theory's definitions: `defineConst` of a `Definition` (part 0,
Eq(c[ᾱ], t)) or of a `Class` (part 1, the class predicate's definition of
Definition Y-8, its superclasses' predicates conjoined to the right before
the axiom); `defineTypeOp` and `defineSortedTypeOp` (parts 3 and 4 of a
`TypeDefinition`, Definition Y-1's ∀a. abs(rep a) = a and
∀r. P r = (rep(abs r) = r), normalised); `defineConstList` (part k + 1 of
a `Specification` of k constants, N(φ[c̄/v̄]) from its witness, Definition
Y-2); `defineInstance` (part 0 of an `InstanceDefinition`, Eq(c[τ̄], t) at
σ_c[τ̄/ᾱ_c], Definition Y-3).

A natural-deduction premise is read as a unified judgment (Definition Q-18): the
row denotes its entry set ⊩ its conclusion, and a sequent rule cites it
only when that entry set is empty (Definition LC-21(2)). It is then read
as ∅ ⊢^∅ A with the row's declarations, and one with a hypothesis or a
local is refused.
"""
from std.collections import Dict
from .reference_closure import ViewTerms, canonical_closure
from std.hash import Hasher

from termbank import Budget
from termbank.dag import (
    CoreIds, CtxId, DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CONSTANT, DECL_DEFINITION, DECL_LITERAL_KIND, DECL_OVERLOADED_CONSTANT, DECL_PROVEN,
    DECL_CLASS, DECL_INSTANCE_DEFINITION, DECL_SPECIFICATION, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DSetId, DagView, DeclId, HSetId, HeadId, LocalId, NONE, NodeId, ProofId, SegId, T_DECL,
    T_LOCAL, TheoryId,
)

# Proof node kinds (TD1.8): the codes, imported and pinned by `_pin_codes` (K1.13); the checking is independent.
from termbank.dag import (
    RULE_ABS_THM, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_APP_THM, RULE_ASSUME, RULE_AXIOM,
    RULE_BETA_CONV, RULE_CONVERT, RULE_DEDUCT_ANTISYM, RULE_DEFINE_CONST, RULE_DEFINE_CONST_LIST,
    RULE_DEFINE_INSTANCE, RULE_DEFINE_SORTED_TYPE_OP, RULE_DEFINE_TYPE_OP, RULE_EQ_ABSTRACT, RULE_EQ_APPLY,
    RULE_EQ_MP, RULE_EQ_REFL, RULE_EQ_SUBST, RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EXPORT, RULE_FALSE_ELIM,
    RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_ELIM, RULE_IMP_INTRO, RULE_ND_LIFT,
    RULE_ND_OF_CLASS, RULE_OF_CLASS, RULE_OR_LEFT, RULE_OR_RIGHT, RULE_PROVE_HYP, RULE_REFL, RULE_SUBST, RULE_SYM,
    RULE_THM, RULE_TRANS, RULE_TRANSPORT, RULE_TRUTH, RULE_UNCONSTRAIN, RULE_USE,
)


@always_inline
def _pin_codes():
    # K1.13: the reference pins the TD1.8 and TD1.7 codes it imports to their literal values, so an edit to
    # `termbank.dag.kinds` cannot move the checker's numbering and the reference's together.
    comptime assert RULE_ABS_THM == 0x04, "TD1.8 code of RULE_ABS_THM"
    comptime assert RULE_AND_INTRO == 0x45, "TD1.8 code of RULE_AND_INTRO"
    comptime assert RULE_AND_LEFT == 0x46, "TD1.8 code of RULE_AND_LEFT"
    comptime assert RULE_AND_RIGHT == 0x47, "TD1.8 code of RULE_AND_RIGHT"
    comptime assert RULE_APP_THM == 0x03, "TD1.8 code of RULE_APP_THM"
    comptime assert RULE_ASSUME == 0x06, "TD1.8 code of RULE_ASSUME"
    comptime assert RULE_AXIOM == 0x10, "TD1.8 code of RULE_AXIOM"
    comptime assert RULE_BETA_CONV == 0x05, "TD1.8 code of RULE_BETA_CONV"
    comptime assert RULE_CONVERT == 0x54, "TD1.8 code of RULE_CONVERT"
    comptime assert RULE_DEDUCT_ANTISYM == 0x08, "TD1.8 code of RULE_DEDUCT_ANTISYM"
    comptime assert RULE_DEFINE_CONST == 0x12, "TD1.8 code of RULE_DEFINE_CONST"
    comptime assert RULE_DEFINE_CONST_LIST == 0x13, "TD1.8 code of RULE_DEFINE_CONST_LIST"
    comptime assert RULE_DEFINE_INSTANCE == 0x16, "TD1.8 code of RULE_DEFINE_INSTANCE"
    comptime assert RULE_DEFINE_SORTED_TYPE_OP == 0x15, "TD1.8 code of RULE_DEFINE_SORTED_TYPE_OP"
    comptime assert RULE_DEFINE_TYPE_OP == 0x14, "TD1.8 code of RULE_DEFINE_TYPE_OP"
    comptime assert RULE_EQ_ABSTRACT == 0x52, "TD1.8 code of RULE_EQ_ABSTRACT"
    comptime assert RULE_EQ_APPLY == 0x51, "TD1.8 code of RULE_EQ_APPLY"
    comptime assert RULE_EQ_MP == 0x07, "TD1.8 code of RULE_EQ_MP"
    comptime assert RULE_EQ_REFL == 0x4E, "TD1.8 code of RULE_EQ_REFL"
    comptime assert RULE_EQ_SUBST == 0x53, "TD1.8 code of RULE_EQ_SUBST"
    comptime assert RULE_EQ_SYM == 0x4F, "TD1.8 code of RULE_EQ_SYM"
    comptime assert RULE_EQ_TRANS == 0x50, "TD1.8 code of RULE_EQ_TRANS"
    comptime assert RULE_EXPORT == 0x57, "TD1.8 code of RULE_EXPORT"
    comptime assert RULE_FALSE_ELIM == 0x4B, "TD1.8 code of RULE_FALSE_ELIM"
    comptime assert RULE_FORALL_ELIM == 0x4D, "TD1.8 code of RULE_FORALL_ELIM"
    comptime assert RULE_FORALL_INTRO == 0x4C, "TD1.8 code of RULE_FORALL_INTRO"
    comptime assert RULE_HYPOTHESIS == 0x40, "TD1.8 code of RULE_HYPOTHESIS"
    comptime assert RULE_IMP_ELIM == 0x44, "TD1.8 code of RULE_IMP_ELIM"
    comptime assert RULE_IMP_INTRO == 0x43, "TD1.8 code of RULE_IMP_INTRO"
    comptime assert RULE_ND_LIFT == 0x58, "TD1.8 code of RULE_ND_LIFT"
    comptime assert RULE_ND_OF_CLASS == 0x5A, "TD1.8 code of RULE_ND_OF_CLASS"
    comptime assert RULE_OF_CLASS == 0x17, "TD1.8 code of RULE_OF_CLASS"
    comptime assert RULE_OR_LEFT == 0x48, "TD1.8 code of RULE_OR_LEFT"
    comptime assert RULE_OR_RIGHT == 0x49, "TD1.8 code of RULE_OR_RIGHT"
    comptime assert RULE_PROVE_HYP == 0x09, "TD1.8 code of RULE_PROVE_HYP"
    comptime assert RULE_REFL == 0x00, "TD1.8 code of RULE_REFL"
    comptime assert RULE_SUBST == 0x0A, "TD1.8 code of RULE_SUBST"
    comptime assert RULE_SYM == 0x01, "TD1.8 code of RULE_SYM"
    comptime assert RULE_THM == 0x11, "TD1.8 code of RULE_THM"
    comptime assert RULE_TRANS == 0x02, "TD1.8 code of RULE_TRANS"
    comptime assert RULE_TRANSPORT == 0x55, "TD1.8 code of RULE_TRANSPORT"
    comptime assert RULE_TRUTH == 0x42, "TD1.8 code of RULE_TRUTH"
    comptime assert RULE_UNCONSTRAIN == 0x5B, "TD1.8 code of RULE_UNCONSTRAIN"
    comptime assert RULE_USE == 0x41, "TD1.8 code of RULE_USE"


# Head classes of the arena.
comptime _BVAR = 0
comptime _LOCAL = 1
comptime _TVAR = 2
comptime _APP = 3
comptime _LAM = 4
comptime _CONST = 5
comptime _TCON = 6
comptime _CLASS = 7
"""A class atom: a child of a sorted type variable or a sort node, naming a class declaration (Definition Y-9)."""

# Whether an arena node is known to be a row of the view.
comptime _UNKNOWN: UInt8 = 0
comptime _FOUND: UInt8 = 1
comptime _MISSING: UInt8 = 2

# The structural maps of the arena, run by `_Ref.map`.
comptime _OP_SHIFT = 1
comptime _OP_INST = 2
comptime _OP_ABS = 3
comptime _OP_REPLACE = 4
comptime _OP_TSUBST = 5

comptime _NOT_LEAF = -2

comptime _MAX_NODES = 1 << 22
"""The arena's bound: a check that would build more nodes raises (bounded work)."""

comptime _MAX_STEPS = 1 << 26
"""The step budget of one check: a check that would take more steps raises (bounded work)."""

comptime _MAX_DEPTH = 2000
"""The depth bound of the recursive normaliser and type inference."""


def _unsupported(what: String) -> Error:
    return Error(String("UNSUPPORTED: ", what))


def _refused(why: String) -> Error:
    # A decision that the row is not an instance of its rule, raised from deep in a read; `reference_check` answers
    # False for it.
    return Error(String("REFUSED: ", why))


def _contains_any(xs: List[UInt32], x: UInt32) -> Bool:
    for y in xs:
        if y == x:
            return True
    return False


def _contains_int(xs: List[Int], x: Int) -> Bool:
    for y in xs:
        if y == x:
            return True
    return False


def _index_of(xs: List[List[UInt32]], x: List[UInt32]) -> Int:
    for i in range(len(xs)):
        if _same_list(xs[i], x):
            return i
    return -1


def _insert_sorted(mut xs: List[UInt32], x: UInt32):
    # Insert into a strictly increasing list, ignoring a duplicate.
    var i = 0
    while i < len(xs) and xs[i] < x:
        i += 1
    if i < len(xs) and xs[i] == x:
        return
    xs.append(x)
    var j = len(xs) - 1
    while j > i:
        xs[j] = xs[j - 1]
        j -= 1
    xs[i] = x


def _contains(xs: List[UInt32], x: UInt32) -> Bool:
    for y in xs:
        if y == x:
            return True
    return False


def _union(a: List[UInt32], b: List[UInt32]) -> List[UInt32]:
    var out = List[UInt32]()
    for x in a:
        _insert_sorted(out, x)
    for x in b:
        _insert_sorted(out, x)
    return out^


def _same_list(a: List[UInt32], b: List[UInt32]) -> Bool:
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if a[i] != b[i]:
            return False
    return True


def _mix(h: UInt64, w: UInt64) -> UInt64:
    return (h ^ w) * 0x100000001B3


@fieldwise_init
struct _Key(Equatable, Hashable, ImplicitlyCopyable):
    """A memo key of four words, compared in full."""

    var a: UInt64
    """The first word."""
    var b: UInt64
    """The second word."""
    var c: UInt64
    """The third word."""
    var d: UInt64
    """The fourth word."""

    def __eq__(self, other: Self) -> Bool:
        """Compare all four words.

        Args:
            other: The key to compare with.

        Returns:
            True when every word is equal.
        """
        return self.a == other.a and self.b == other.b and self.c == other.c and self.d == other.d

    def __hash__[H: Hasher](self, mut hasher: H):
        """Hash all four words.

        Parameters:
            H: The hasher type.

        Args:
            hasher: The hasher to update.
        """
        self.a.__hash__(hasher)
        self.b.__hash__(hasher)
        self.c.__hash__(hasher)
        self.d.__hash__(hasher)


@fieldwise_init
struct _Premise(Copyable, Movable):
    # What a sequent rule reads of an operand row: its stored fields, as sets.
    var id: ProofId
    var conclusion: NodeId
    var hyps: List[UInt32]
    var decls: List[UInt32]
    var locals: List[UInt32]
    var context: CtxId
    var signature: UInt32
    var home: TheoryId
    var sorts: List[UInt32]
    """Its stored sort hypotheses, as sort nodes (Definition Y-13)."""


struct _NdClaim(Copyable, Movable):
    # A premise's claim as a natural-deduction row reads it: its entry frame and theory, conclusion (arena), and the
    # items of its summary (Definition LC-8).
    var entry: CtxId
    var theory: TheoryId
    var a: Int
    var hyps: List[UInt32]
    var locals: List[UInt32]
    var decls: List[UInt32]
    var sorts: List[UInt32]
    var home: TheoryId

    def __init__(out self, entry: CtxId, theory: TheoryId, a: Int, var hyps: List[UInt32], var locals: List[UInt32],
                 var decls: List[UInt32], var sorts: List[UInt32], home: TheoryId):
        self.entry = entry
        self.theory = theory
        self.a = a
        self.hyps = hyps^
        self.locals = locals^
        self.decls = decls^
        self.sorts = sorts^
        self.home = home


struct _Expected(Movable):
    # What the rule yields: a conclusion and hypotheses as arena nodes, the required locals `V_r` and the
    # declarations as sorted ids, whether the stored free locals must be exactly `V_r`, the premises, and the
    # operands of Definition Q-11 whose homes enter (R3): terms and types as arena nodes, locals, and `E`.
    var conclusion: Int
    var hyps: List[Int]
    var required: List[UInt32]
    var decls: List[UInt32]
    var exact_locals: Bool
    var premises: List[_Premise]
    var operands: List[Int]
    var operand_locals: List[UInt32]
    var extra: List[UInt32]
    var premise_terms: List[Int]
    """Terms that count as a premise's for Definition Y-13 besides the premise rows: `use`'s statement."""
    var is_inst: Bool
    """`inst`: (R2)'s In is Definition Q-8's, from `inst_dom`, `inst_vals` and `inst_terms`."""
    var inst_dom: List[Int]
    var inst_vals: List[Int]
    var inst_terms: List[Int]

    def __init__(out self):
        self.conclusion = -1
        self.hyps = List[Int]()
        self.required = List[UInt32]()
        self.decls = List[UInt32]()
        self.exact_locals = False
        self.premises = List[_Premise]()
        self.operands = List[Int]()
        self.operand_locals = List[UInt32]()
        self.extra = List[UInt32]()
        self.premise_terms = List[Int]()
        self.is_inst = False
        self.inst_dom = List[Int]()
        self.inst_vals = List[Int]()
        self.inst_terms = List[Int]()

    def add_extra(mut self, d: UInt32):
        # A declaration of E: in D and, through T_d⁺, in the home.
        _insert_sorted(self.decls, d)
        _insert_sorted(self.extra, d)


struct _Ref(Movable):
    # The arena of terms and types, and the reads of the view the check needs.
    var view: DagView
    var core: CoreIds
    var head: List[UInt32]
    var payload: List[UInt64]
    var start: List[Int]
    var count: List[Int]
    var kids: List[Int]
    var bank: List[UInt32]
    var state: List[UInt8]
    var chain: List[Int]
    var buckets: Dict[UInt64, Int]
    var memo: Dict[UInt32, Int]
    var classes: Dict[UInt32, Int]
    var params: Dict[UInt32, Int]
    var part_types: Dict[UInt32, Int]
    var maps: Dict[_Key, Int]
    var norms: Dict[Int, Int]
    var types: Dict[_Key, Int]
    var good_types: Dict[Int, Bool]
    var loose_memo: Dict[Int, Int]
    var envs: Dict[_Key, Int]
    var env_ty: List[Int]
    var env_rest: List[Int]
    var rep_locals: List[UInt64]
    var rep_values: List[Int]
    var ts_vars: List[Int]
    var ts_values: List[Int]
    var fresh_types: Dict[UInt64, Int]
    """The types of a bridge-rule macro's fresh locals (`br_reference`), by the payload their local nodes carry in the
    arena: `2³² + k`, above every `LOCAL` row id. Empty for a row check."""
    var next_tag: UInt64
    var steps: Int
    var nd_inputs: List[Int]
    """A natural-deduction row's inputs for Definition Y-13: its premises' conclusions and `use`'s type arguments."""
    var nd_in_frames: List[CtxId]
    """Its premises' frames, whose sorted variables are the premises' too (Definition LC-7(5))."""
    var nd_in_sorts: List[UInt32]
    """Its premises' sort hypotheses, as sort nodes."""
    var nd_exempt: List[Int]
    """Type variables whose sort the row's summary does not record (`unconstrain`'s, LC-10)."""
    var depth: Int
    var plain_known: Bool
    """The view's signature is known to be plain (`plain`): a batch checks it once, not once per row."""
    var vt: ViewTerms
    """The reference closure's store over the view, for the structural order and `K`; its steps are charged here."""

    def __init__(out self, view: DagView):
        self.view = view.copy()
        self.core = view.core()
        self.head = List[UInt32]()
        self.payload = List[UInt64]()
        self.start = List[Int]()
        self.count = List[Int]()
        self.kids = List[Int]()
        self.bank = List[UInt32]()
        self.state = List[UInt8]()
        self.chain = List[Int]()
        self.buckets = Dict[UInt64, Int]()
        self.memo = Dict[UInt32, Int]()
        self.classes = Dict[UInt32, Int]()
        self.params = Dict[UInt32, Int]()
        self.part_types = Dict[UInt32, Int]()
        self.maps = Dict[_Key, Int]()
        self.norms = Dict[Int, Int]()
        self.types = Dict[_Key, Int]()
        self.good_types = Dict[Int, Bool]()
        self.loose_memo = Dict[Int, Int]()
        self.envs = Dict[_Key, Int]()
        # Environment 0 is the empty one.
        self.env_ty = [-1]
        self.env_rest = [-1]
        self.rep_locals = List[UInt64]()
        self.rep_values = List[Int]()
        self.ts_vars = List[Int]()
        self.ts_values = List[Int]()
        self.fresh_types = Dict[UInt64, Int]()
        self.next_tag = 0
        self.steps = 0
        self.nd_inputs = List[Int]()
        self.nd_in_frames = List[CtxId]()
        self.nd_in_sorts = List[UInt32]()
        self.nd_exempt = List[Int]()
        self.depth = 0
        self.plain_known = False
        self.vt = ViewTerms(view, _MAX_STEPS)

    # ------------------------------------------------------------------ bounds

    def tick(mut self) raises:
        self.steps += 1
        if self.steps > _MAX_STEPS:
            raise Error("LIMIT: the reference checker's step budget is exhausted")

    def charge_store(mut self, before: Int) raises:
        # Charge the steps the reference closure's store took since `before` to this check's budget (G3).
        self.steps += self.vt.t.steps - before
        if self.steps > _MAX_STEPS:
            raise Error("LIMIT: the reference checker's step budget is exhausted")

    def enter(mut self) raises:
        self.depth += 1
        if self.depth > _MAX_DEPTH:
            raise Error("LIMIT: the reference checker's recursion depth is exhausted")

    def leave(mut self):
        self.depth -= 1

    # ------------------------------------------------------------------ the arena (hash-consed)

    def _equal_node(self, i: Int, head: UInt32, payload: UInt64, ks: List[Int]) -> Bool:
        if self.head[i] != head or self.payload[i] != payload or self.count[i] != len(ks):
            return False
        for j in range(len(ks)):
            if self.kids[self.start[i] + j] != ks[j]:
                return False
        return True

    def make(mut self, head: UInt32, payload: UInt64, ks: List[Int]) raises -> Int:
        # The arena node with this content: an existing one, or a new one.
        self.tick()
        var h = _mix(_mix(_mix(0xCBF29CE484222325, UInt64(head)), payload), UInt64(len(ks)))
        for k in ks:
            h = _mix(h, UInt64(k))
        var first = -1
        var found = self.buckets.get(h)
        if found:
            first = found.value()
        var i = first
        while i >= 0:
            if self._equal_node(i, head, payload, ks):
                return i
            i = self.chain[i]
        var n = len(self.head)
        if n >= _MAX_NODES:
            raise Error("LIMIT: the reference checker's arena is full")
        self.head.append(head)
        self.payload.append(payload)
        self.start.append(len(self.kids))
        self.count.append(len(ks))
        for k in ks:
            self.kids.append(k)
        self.bank.append(NONE)
        self.state.append(_UNKNOWN)
        self.chain.append(first)
        self.buckets[h] = n
        return n

    def kid(self, i: Int, j: Int) raises -> Int:
        if j < 0 or j >= self.count[i]:
            raise Error("INTERNAL: a child index out of range in the reference checker's arena")
        return self.kids[self.start[i] + j]

    def kid_list(self, i: Int) -> List[Int]:
        var out = List[Int]()
        for j in range(self.count[i]):
            out.append(self.kids[self.start[i] + j])
        return out^

    def classify(mut self, h: UInt32) raises -> Int:
        var cached = self.classes.get(h)
        if cached:
            return cached.value()
        var c: Int
        var np = 0
        if h == self.core.bvar:
            c = _BVAR
        elif h == self.core.local:
            c = _LOCAL
        elif h == self.core.tvar:
            c = _TVAR
        elif h == self.core.app:
            c = _APP
        elif h == self.core.lam:
            c = _LAM
        elif h == self.core.let_:
            raise _unsupported("a let node")
        else:
            var row = self.view.head(HeadId(h))
            if row.decl == NONE:
                raise _unsupported("a head without a declaration (a literal, class or foreign atom)")
            var d = DeclId(row.decl)
            var k = self.view.decl_kind(d)
            if row.part != 0:
                # A constant naming a part of a declaration (Definition I-1): its generic type, built here, and its
                # parameters, that type's variables in first-occurrence order (Definition S-3).
                var generic = self.part_generic(d, k, UInt32(row.part))
                np = len(self.tvars_first(generic))
                if not row.at_least or Int(row.arity) != np:
                    raise _unsupported("a part head whose arity is not at least its type parameter count")
                self.part_types[h] = generic
                c = _CONST
            elif k == DECL_CLASS:
                # A class atom (part 0): a leaf under a sorted type variable or a sort node.
                if Int(row.arity) != 0:
                    raise _unsupported("a class atom with children")
                c = _CLASS
            elif k == DECL_TYPE_DEFINITION:
                # A type definition's type constructor κ (part 0): its arity is the parameter count (layout `SSS*T;RD`).
                c = _TCON
                np = Int(self.view.decl_operand(d, 3))
                if row.at_least or Int(row.arity) != np:
                    raise _unsupported("a type constructor head whose arity differs from its declaration's")
            elif k == DECL_TYPE_CONSTRUCTOR:
                c = _TCON
                # A type constructor's arity is its declaration's (layout `SN`); the head must agree.
                np = Int(self.view.decl_operand(d, 1))
                if row.at_least or Int(row.arity) != np:
                    raise _unsupported("a type constructor head whose arity differs from its declaration's")
            elif k == DECL_CONSTANT or k == DECL_DEFINITION or k == DECL_OVERLOADED_CONSTANT:
                # An overloaded constant (K2.7) has a constant's layout and generic type; its instances are
                # declarations of their own, which nothing here unfolds.
                c = _CONST
                np = Int(self.view.decl(d).params)
                if not row.at_least or Int(row.arity) != np:
                    raise _unsupported("a constant head whose arity is not at least its type parameter count")
            else:
                raise _unsupported(String("a head of declaration kind ", k))
        self.classes[h] = c
        self.params[h] = np
        return c

    def part_generic(mut self, d: DeclId, k: UInt8, part: UInt32) raises -> Int:
        # The generic type of the constant naming part `part` of declaration d (Definition I-1), at d's own type
        # variables: a type definition's abs : σ → κ(ᾱ) (1) and rep : κ(ᾱ) → σ (2), σ its predicate's domain; a
        # specification's c_i : τ_i (i), the type of its witness's i-th quantifier; a class's of_class_c :
        # itself(α) → Prop (1), itself(α) being the type of TYPE[α] (Definition Y-7).
        if k == DECL_TYPE_DEFINITION and (part == 1 or part == 2):
            var n = Int(self.view.decl_operand(d, 3))
            var params = List[Int]()
            for i in range(n):
                params.append(self.load(NodeId(self.view.decl_operand(d, 4 + i))))
            var pred = self.load(NodeId(self.view.decl_operand(d, 4 + n)))
            var sigma: Int
            if self.cls(pred) == _LAM:
                sigma = self.kid(pred, 0)
            else:
                var pt = self.closed_type(pred)
                if pt < 0 or self.head[pt] != self.core.arrow:
                    raise Error("INTERNAL: a type definition whose predicate is not a function")
                sigma = self.kid(pt, 0)
            var kappa = self.view.head_of(d, 0)
            if not kappa:
                raise Error("INTERNAL: a type definition without its type constructor's head")
            var kt = self.make(kappa.value().index, 0, params)
            return self.arrow(sigma, kt) if part == 1 else self.arrow(kt, sigma)
        if k == DECL_SPECIFICATION:
            var nc = Int(self.view.decl_operand(d, 0))
            if part < 1 or Int(part) > nc:
                raise _unsupported("a part of a specification beyond its constants")
            var w = DeclId(self.view.decl_operand(d, 1 + nc))
            var x = self.load(NodeId(self.view.decl_operand(w, 1)))
            for _ in range(1, Int(part)):
                if self.head[x] != self.core.forall_ or self.count[x] != 2 or self.cls(self.kid(x, 1)) != _LAM:
                    raise Error("INTERNAL: a specification witness with too few quantifiers")
                x = self.kid(self.kid(x, 1), 1)
            if self.head[x] != self.core.forall_ or self.count[x] != 2:
                raise Error("INTERNAL: a specification witness with too few quantifiers")
            return self.kid(x, 0)
        if k == DECL_CLASS and part == 1:
            var td = DeclId(self.view.head(HeadId(self.core.type_)).decl)
            var sigma = self.view.decl_type(td)
            if sigma == NONE:
                raise Error("INTERNAL: TYPE without a type summary")
            return self.arrow(self.load(NodeId(sigma)), self.prop())
        raise _unsupported(String("a head naming part ", part, " of a declaration of kind ", k))

    def tvars_first(mut self, t: Int) raises -> List[Int]:
        # The type variables of a type, in first-occurrence order (left to right, preorder).
        var out = List[Int]()
        var stack: List[Int] = [t]
        while len(stack) > 0:
            self.tick()
            var n = stack.pop()
            if self.head[n] == self.core.tvar:
                if n not in out:
                    out.append(n)
                continue
            for q in range(self.count[n] - 1, -1, -1):
                stack.append(self.kid(n, q))
        return out^

    def cls(mut self, i: Int) raises -> Int:
        return self.classify(self.head[i])

    def nparams(mut self, i: Int) raises -> Int:
        # A constant's type parameter count, or a type constructor's arity.
        _ = self.classify(self.head[i])
        return self.params[self.head[i]]

    def load(mut self, n: NodeId) raises -> Int:
        # Copy a node of the view into the arena, with its sharing; an explicit stack.
        var m = self.memo.get(n.index)
        if m:
            return m.value()
        var stack: List[UInt32] = [n.index]
        while len(stack) > 0:
            var top = stack[len(stack) - 1]
            if top in self.memo:
                _ = stack.pop()
                continue
            self.tick()
            var row = self.view.node(NodeId(top))
            var c = self.classify(row.head.index)
            var ready = True
            var ks = List[Int]()
            for j in range(Int(row.arity)):
                var ch = self.view.child(NodeId(top), j).index
                var got = self.memo.get(ch)
                if got:
                    ks.append(got.value())
                else:
                    if ch >= top:
                        raise Error("INTERNAL: a view node whose child is not below it")
                    stack.append(ch)
                    ready = False
            if not ready:
                continue
            var i = self.make(row.head.index, row.payload, ks)
            if self.state[i] == _FOUND and self.bank[i] != top:
                raise Error("INTERNAL: two view nodes with the same content")
            self.bank[i] = top
            self.state[i] = _FOUND
            self.memo[top] = i
            _ = stack.pop()
        return self.memo[n.index]

    def find(mut self, i: Int) raises -> Optional[NodeId]:
        # The view's node equal to an arena node, if there is one; an explicit stack.
        var stack: List[Int] = [i]
        while len(stack) > 0:
            var top = stack[len(stack) - 1]
            if self.state[top] != _UNKNOWN:
                _ = stack.pop()
                continue
            self.tick()
            var pending = False
            var missing = False
            for j in range(self.count[top]):
                var k = self.kids[self.start[top] + j]
                if self.state[k] == _UNKNOWN:
                    stack.append(k)
                    pending = True
                elif self.state[k] == _MISSING:
                    missing = True
            if pending:
                continue
            _ = stack.pop()
            if missing:
                self.state[top] = _MISSING
                continue
            var ch = List[NodeId]()
            for j in range(self.count[top]):
                ch.append(NodeId(self.bank[self.kids[self.start[top] + j]]))
            var b = Budget(UInt64.MAX)
            var f = self.view.lookup_node(HeadId(self.head[top]), self.payload[top], Span(ch), b)
            if not f:
                self.state[top] = _MISSING
            else:
                self.state[top] = _FOUND
                self.bank[top] = f.value().index
        if self.state[i] == _FOUND:
            return NodeId(self.bank[i])
        return None

    # ------------------------------------------------------------------ constructors

    def prop(mut self) raises -> Int:
        return self.load(NodeId(self.core.prop))

    def arrow(mut self, a: Int, b: Int) raises -> Int:
        return self.make(self.core.arrow, 0, [a, b])

    def lam(mut self, ty: Int, body: Int) raises -> Int:
        return self.make(self.core.lam, 0, [ty, body])

    def eq(mut self, ty: Int, a: Int, b: Int) raises -> Int:
        # Eq(a, b) = eq[τ](a, b): no literal reaches here (Lemma Q-6).
        return self.make(self.core.eq, 0, [ty, a, b])

    def bvar(mut self, i: Int) raises -> Int:
        return self.make(self.core.bvar, UInt64(i), List[Int]())

    def local_node(mut self, l: LocalId) raises -> Int:
        return self.make(self.core.local, UInt64(l.index), List[Int]())

    def local_type(mut self, payload: UInt64) raises -> Int:
        # The type of the local a local node's payload names: a local of the view by its row, or a fresh local of a
        # bridge-rule macro (`fresh_types`).
        var fresh = self.fresh_types.get(payload)
        if fresh:
            return fresh.value()
        if payload >= UInt64(self.view.count[T_LOCAL]()):
            raise Error("INTERNAL: a local node whose payload names no local of the view")
        return self.load(self.view.local(LocalId(UInt32(payload))).type)

    def is_true(self, i: Int) -> Bool:
        return self.state[i] == _FOUND and self.bank[i] == self.core.true_

    def is_false(self, i: Int) -> Bool:
        return self.state[i] == _FOUND and self.bank[i] == self.core.false_

    def is_eq(mut self, i: Int) raises -> Bool:
        # An equation eq[τ](a, b): the `eq` head, one type argument and two arguments.
        return self.head[i] == self.core.eq and self.count[i] == 3

    # ------------------------------------------------------------------ structural maps (Definitions S-8 to S-11, S-2)

    def _leaf(mut self, op: Int, param: UInt64, n: Int, c: Int) raises -> Int:
        # The image of a node that a map does not descend into; `_NOT_LEAF` otherwise.
        var k = self.cls(n)
        if op == _OP_TSUBST:
            if k == _TVAR:
                for q in range(len(self.ts_vars)):
                    if self.ts_vars[q] == n:
                        return self.ts_values[q]
                return n
            if k == _BVAR or k == _LOCAL or self.count[n] == 0:
                return n
            return _NOT_LEAF
        if k == _TVAR or k == _TCON:
            return n
        if k == _BVAR:
            var i = Int(self.payload[n])
            if op == _OP_SHIFT:
                return self.bvar(i + Int(param)) if i >= c else n
            if op == _OP_INST:
                if i == c:
                    # #j becomes ↑^j_0 s.
                    return self.map(_OP_SHIFT, UInt64(c), Int(param), 0)
                return self.bvar(i - 1) if i > c else n
            if op == _OP_ABS:
                return self.bvar(i + 1) if i >= c else n
            return n
        if k == _LOCAL:
            if op == _OP_ABS and self.payload[n] == param:
                return self.bvar(c)
            if op == _OP_REPLACE:
                for q in range(len(self.rep_locals)):
                    if self.rep_locals[q] == self.payload[n]:
                        return self.rep_values[q]
            return n
        if self.count[n] == 0:
            return n
        return _NOT_LEAF

    def _mapped(mut self, op: Int, n: Int, k: Int, q: Int) raises -> Bool:
        # Whether a map descends into child q: term maps skip annotations and type arguments.
        if op == _OP_TSUBST:
            return True
        if k == _LAM and q == 0:
            return False
        if k == _CONST and q < self.nparams(n):
            return False
        return True

    def map(mut self, op: Int, param: UInt64, t: Int, c: Int) raises -> Int:
        # One structural map over the DAG of t, at offset c, on an explicit stack with a memo by node and offset.
        var root = _Key(UInt64(op), param, UInt64(t), UInt64(c))
        var hit = self.maps.get(root)
        if hit:
            return hit.value()
        var nodes: List[Int] = [t]
        var offs: List[Int] = [c]
        var expanded: List[Bool] = [False]
        while len(nodes) > 0:
            var top = len(nodes) - 1
            var n = nodes[top]
            var cx = offs[top]
            var key = _Key(UInt64(op), param, UInt64(n), UInt64(cx))
            if key in self.maps:
                _ = nodes.pop()
                _ = offs.pop()
                _ = expanded.pop()
                continue
            self.tick()
            var leaf = self._leaf(op, param, n, cx)
            if leaf != _NOT_LEAF:
                self.maps[key] = leaf
                _ = nodes.pop()
                _ = offs.pop()
                _ = expanded.pop()
                continue
            var k = self.cls(n)
            var binds = op != _OP_TSUBST and op != _OP_REPLACE and k == _LAM
            if not expanded[top]:
                expanded[top] = True
                for q in range(self.count[n]):
                    if self._mapped(op, n, k, q):
                        var kc = cx + 1 if binds and q == 1 else cx
                        var x = self.kid(n, q)
                        if _Key(UInt64(op), param, UInt64(x), UInt64(kc)) not in self.maps:
                            nodes.append(x)
                            offs.append(kc)
                            expanded.append(False)
                continue
            var changed = False
            var ks = List[Int]()
            for q in range(self.count[n]):
                var x = self.kid(n, q)
                var y = x
                if self._mapped(op, n, k, q):
                    var kc = cx + 1 if binds and q == 1 else cx
                    y = self.maps[_Key(UInt64(op), param, UInt64(x), UInt64(kc))]
                changed = changed or y != x
                ks.append(y)
            self.maps[key] = self.make(self.head[n], self.payload[n], ks) if changed else n
            _ = nodes.pop()
            _ = offs.pop()
            _ = expanded.pop()
        return self.maps[root]

    def shift(mut self, t: Int, d: Int, c: Int) raises -> Int:
        # ↑^d_c t.
        return self.map(_OP_SHIFT, UInt64(d), t, c)

    def instantiate(mut self, b: Int, j: Int, s: Int) raises -> Int:
        # b{j := s}: #j becomes ↑^j_0 s, larger indices drop by one.
        return self.map(_OP_INST, UInt64(s), b, j)

    def abstract(mut self, t: Int, local: UInt64, j: Int) raises -> Int:
        # abs^j_ℓ t: ℓ becomes #j, bound variables at or above j rise by one.
        return self.map(_OP_ABS, local, t, j)

    def replace_locals(mut self, t: Int, locals: List[UInt64], values: List[Int]) raises -> Int:
        # t[ℓ₁ := u₁, …] at once, for bound-closed uᵢ (Definition S-11).
        self.rep_locals = locals.copy()
        self.rep_values = values.copy()
        self.next_tag += 1
        return self.map(_OP_REPLACE, self.next_tag, t, 0)

    def type_subst(mut self, t: Int, vars: List[Int], values: List[Int]) raises -> Int:
        # tθ: θ on every type, annotation and type argument (Definition S-2, Lemma S-5).
        self.ts_vars = vars.copy()
        self.ts_values = values.copy()
        self.next_tag += 1
        return self.map(_OP_TSUBST, self.next_tag, t, 0)

    def binding_order(mut self, locals: List[UInt32]) raises -> List[UInt32]:
        # π_b: V by binding depth, shallowest first (Definition Q-2). Two locals at one depth lie off one chain: SCOPE (Proposition Q-3c).
        var order = locals.copy()
        for i in range(1, len(order)):
            var j = i
            while j > 0 and self.view.local_depth(LocalId(order[j - 1])) > self.view.local_depth(LocalId(order[j])):
                self.tick()
                var tmp = order[j]
                order[j] = order[j - 1]
                order[j - 1] = tmp
                j -= 1
        for i in range(1, len(order)):
            if self.view.local_depth(LocalId(order[i - 1])) == self.view.local_depth(LocalId(order[i])):
                raise _refused("SCOPE: two locals of V at one binding depth")
        return order^

    def closed_form_order(mut self, order: List[UInt32], hyps: List[UInt32]) raises -> List[UInt32]:
        # Γ by the structural order (T1.6) of the closed forms c_{π_b}(A) = N(abs_{π_b} A) (the row closure, 7.1).
        # The closed forms are built in the arena (abs_π = abs⁰_{ℓ_k} ⋯ abs⁰_{ℓ₁}, Lemma Q-2b(1), then N); two
        # hypotheses with one closed form refuse (MISMATCH, Lemma Q-2b(4)). The arena has no structural order, so
        # the forms are compared in the reference closure's store.
        var forms = List[Int]()
        for h in hyps:
            var x = self.load(NodeId(h))
            for l in order:
                x = self.abstract(x, UInt64(l), 0)
            var f = self.norm(x)
            for g in forms:
                if g == f:
                    raise _refused("MISMATCH: two hypotheses with one closed form")
            forms.append(f)
        if len(hyps) <= 1:
            return hyps.copy()
        var before = self.vt.t.steps
        var memo = Dict[Int, Int]()
        var keys = List[Int]()
        for f in forms:
            keys.append(self.to_store(f, memo))
        var idx = List[Int]()
        for i in range(len(hyps)):
            idx.append(i)
        for i in range(1, len(idx)):
            var j = i
            while j > 0 and self.vt.t.compare(keys[idx[j]], keys[idx[j - 1]]) < 0:
                self.tick()
                var tmp = idx[j]
                idx[j] = idx[j - 1]
                idx[j - 1] = tmp
                j -= 1
        self.charge_store(before)
        var out = List[UInt32]()
        for i in idx:
            out.append(hyps[i])
        return out^

    def to_store(mut self, t: Int, mut memo: Dict[Int, Int]) raises -> Int:
        # An arena term in the reference closure's store, for its structural order.
        var got = memo.get(t)
        if got:
            return got.value()
        self.tick()
        var ks = List[Int]()
        for q in range(self.count[t]):
            ks.append(self.to_store(self.kid(t, q), memo))
        var r = self.vt.raw(Int(self.head[t]), self.payload[t], ks)
        memo[t] = r
        return r

    def locals_of(mut self, t: Int, mut out: List[UInt32]) raises:
        # locs(t), as `LOCAL` ids; an explicit stack over the DAG.
        var seen = Dict[Int, Bool]()
        var stack: List[Int] = [t]
        while len(stack) > 0:
            var n = stack.pop()
            if n in seen:
                continue
            seen[n] = True
            self.tick()
            var k = self.cls(n)
            if k == _LOCAL:
                if self.payload[n] >= UInt64(self.view.count[T_LOCAL]()):
                    raise Error("INTERNAL: a local node whose payload names no local of the view")
                _insert_sorted(out, UInt32(self.payload[n]))
                continue
            if k == _BVAR or k == _TVAR or k == _TCON:
                continue
            for q in range(self.count[n]):
                if self._mapped(_OP_REPLACE, n, k, q):
                    stack.append(self.kid(n, q))

    def loose(mut self, t: Int) raises -> Int:
        # One more than the largest loose bound variable of t; 0 when t is bound-closed.
        var stack: List[Int] = [t]
        while len(stack) > 0:
            var n = stack[len(stack) - 1]
            if n in self.loose_memo:
                _ = stack.pop()
                continue
            self.tick()
            var k = self.cls(n)
            if k == _BVAR:
                self.loose_memo[n] = Int(self.payload[n]) + 1
                _ = stack.pop()
                continue
            var pending = False
            for q in range(self.count[n]):
                var x = self.kid(n, q)
                if x not in self.loose_memo:
                    stack.append(x)
                    pending = True
            if pending:
                continue
            var m = 0
            for q in range(self.count[n]):
                var v = self.loose_memo[self.kid(n, q)]
                if k == _LAM and q == 1:
                    v = v - 1 if v > 0 else 0
                m = max(m, v)
            self.loose_memo[n] = m
            _ = stack.pop()
        return self.loose_memo[t]

    # ------------------------------------------------------------------ homes (K1.6, K1.3)

    def decls_of(mut self, t: Int, mut out: List[UInt32], mut seen: Dict[Int, Bool]) raises:
        # The declarations of the constants and type constructors of t, its annotations and type arguments, and
        # of its locals' types; an explicit stack over the DAG.
        var stack: List[Int] = [t]
        while len(stack) > 0:
            var n = stack.pop()
            if n in seen:
                continue
            seen[n] = True
            self.tick()
            var k = self.cls(n)
            if k == _CONST or k == _TCON or k == _CLASS:
                # A class atom of a sorted type variable counts its class, as a type constructor its declaration
                # (Definition Y-11), so that the home contains it.
                _insert_sorted(out, self.view.head(HeadId(self.head[n])).decl)
            elif k == _LOCAL:
                stack.append(self.local_type(self.payload[n]))
            for q in range(self.count[n]):
                stack.append(self.kid(n, q))

    def vector(mut self, t: TheoryId) raises -> Dict[UInt32, UInt32]:
        # A theory's version vector, as segment → count (K1.3); its entries must increase by segment.
        var out = Dict[UInt32, UInt32]()
        var last: Int = -1
        for i in range(self.view.theory_count(t)):
            self.tick()
            var e = self.view.theory_entry(t, i)
            if Int(e[0].index) <= last:
                raise Error("INTERNAL: a version vector whose segments do not increase")
            last = Int(e[0].index)
            if e[1] != 0:
                out[e[0].index] = e[1]
        return out^

    def join_into(mut self, mut acc: Dict[UInt32, UInt32], other: Dict[UInt32, UInt32]) raises:
        # The pointwise maximum (K1.3's joins).
        for item in other.items():
            self.tick()
            var have = acc.get(item.key)
            if not have or have.value() < item.value:
                acc[item.key] = item.value

    def after(mut self, d: DeclId) raises -> Dict[UInt32, UInt32]:
        # T_d⁺ = par(d) ∪ {d}: the parent, the base of d's segment, and d's segment up to d's position.
        var row = self.view.decl(d)
        var out = self.vector(row.parent)
        self.join_into(out, self.vector(self.view.segment_base(row.segment)))
        var single = Dict[UInt32, UInt32]()
        single[row.segment.index] = row.position
        self.join_into(out, single)
        return out^

    def before(mut self, d: DeclId) raises -> Dict[UInt32, UInt32]:
        # The theory just before d: its parent, the base of d's segment, and d's segment up to the position before
        # d's (positions count from 1, K1.3).
        var row = self.view.decl(d)
        var out = self.vector(row.parent)
        self.join_into(out, self.vector(self.view.segment_base(row.segment)))
        if row.position > 1:
            var single = Dict[UInt32, UInt32]()
            single[row.segment.index] = row.position - 1
            self.join_into(out, single)
        return out^

    def included(mut self, a: Dict[UInt32, UInt32], b: Dict[UInt32, UInt32]) raises -> Bool:
        # a ⊑ b: the pointwise order of version vectors (K1.3).
        for item in a.items():
            self.tick()
            var have = b.get(item.key)
            if not have or have.value() < item.value:
                return False
        return True

    # ------------------------------------------------------------------ β-normal form

    def norm(mut self, t: Int) raises -> Int:
        # N on an empty canonical signature: β-normal, spine-normal, constants absorbing their arguments.
        var hit = self.norms.get(t)
        if hit:
            return hit.value()
        self.tick()
        self.enter()
        var k = self.cls(t)
        var r: Int
        if k == _BVAR or k == _LOCAL or k == _TVAR or k == _TCON:
            r = t
        elif k == _LAM:
            r = self.lam(self.kid(t, 0), self.norm(self.kid(t, 1)))
        elif k == _CONST:
            var np = self.nparams(t)
            var ks = List[Int]()
            for q in range(self.count[t]):
                var x = self.kid(t, q)
                ks.append(x if q < np else self.norm(x))
            r = self.make(self.head[t], self.payload[t], ks)
        else:
            # An application: normalise the head and the arguments, then apply.
            if self.count[t] < 2:
                raise Error("INTERNAL: an application without an argument")
            var f = self.norm(self.kid(t, 0))
            var args = List[Int]()
            for q in range(1, self.count[t]):
                args.append(self.norm(self.kid(t, q)))
            r = self.apply(f, args)
        self.leave()
        self.norms[t] = r
        return r

    def apply(mut self, f: Int, args: List[Int]) raises -> Int:
        # app(f, ā) of normal f and ā, normalised.
        self.tick()
        self.enter()
        var r: Int
        var k = self.cls(f)
        if len(args) == 0:
            r = f
        elif k == _LAM:
            var head = self.norm(self.instantiate(self.kid(f, 1), 0, args[0]))
            var rest = List[Int]()
            for q in range(1, len(args)):
                rest.append(args[q])
            r = self.apply(head, rest)
        elif k == _APP or k == _CONST:
            var ks = self.kid_list(f)
            for a in args:
                ks.append(a)
            r = self.make(self.head[f], self.payload[f], ks)
        elif k == _BVAR or k == _LOCAL:
            var ks: List[Int] = [f]
            for a in args:
                ks.append(a)
            r = self.make(self.core.app, 0, ks)
        else:
            raise Error("INTERNAL: a type applied as a term")
        self.leave()
        return r

    def canonical(mut self, t: Int) raises -> Bool:
        return self.norm(t) == t

    # ------------------------------------------------------------------ typing

    def is_type(mut self, t: Int) raises -> Bool:
        # A well-formed type: type variables and type constructors at their declared arity, all the way down.
        var hit = self.good_types.get(t)
        if hit:
            return hit.value()
        var seen = Dict[Int, Bool]()
        var stack: List[Int] = [t]
        var ok = True
        while len(stack) > 0 and ok:
            var n = stack.pop()
            if n in seen or n in self.good_types:
                if n in self.good_types and not self.good_types[n]:
                    ok = False
                continue
            seen[n] = True
            self.tick()
            var k = self.cls(n)
            if k == _TVAR:
                # A type variable, with its sort's class atoms as children (Definition Y-11).
                for q in range(self.count[n]):
                    if self.cls(self.kid(n, q)) != _CLASS:
                        ok = False
            elif k == _TCON:
                var arity = self.nparams(n)
                ok = self.count[n] == arity
                for q in range(self.count[n]):
                    stack.append(self.kid(n, q))
            else:
                ok = False
        if ok:
            for item in seen.items():
                self.good_types[item.key] = True
        self.good_types[t] = ok
        return ok

    def peel_arrow(mut self, ty: Int, arg_type: Int) raises -> Int:
        # The codomain of ty when it is an arrow from arg_type; -1 otherwise.
        if self.head[ty] != self.core.arrow or self.count[ty] != 2:
            return -1
        if self.kid(ty, 0) != arg_type:
            return -1
        return self.kid(ty, 1)

    def push_env(mut self, env: Int, ty: Int) raises -> Int:
        # The binder environment env extended by an innermost binder of type ty, interned.
        var key = _Key(UInt64(env), UInt64(ty), 0, 0)
        var hit = self.envs.get(key)
        if hit:
            return hit.value()
        var id = len(self.env_ty)
        self.env_ty.append(ty)
        self.env_rest.append(env)
        self.envs[key] = id
        return id

    def type_of(mut self, t: Int, env: Int) raises -> Int:
        # The type of a term under the binder environment env; -1 when ill-typed or open. Memoized by node and,
        # for a term with loose bound variables, environment.
        var e = env if self.loose(t) > 0 else 0
        var key = _Key(UInt64(t), UInt64(e), 0, 0)
        var hit = self.types.get(key)
        if hit:
            return hit.value()
        self.tick()
        self.enter()
        var r = self._type_of(t, e)
        self.leave()
        self.types[key] = r
        return r

    def _type_of(mut self, t: Int, env: Int) raises -> Int:
        var k = self.cls(t)
        if k == _BVAR:
            var e = env
            for _ in range(Int(self.payload[t])):
                if e <= 0:
                    return -1
                self.tick()
                e = self.env_rest[e]
            if e <= 0:
                return -1
            return self.env_ty[e]
        if k == _LOCAL:
            var ty = self.local_type(self.payload[t])
            if not self.is_type(ty):
                return -1
            return ty
        if k == _TVAR or k == _TCON:
            return -1
        if k == _LAM:
            var ty = self.kid(t, 0)
            if not self.is_type(ty):
                return -1
            var body = self.type_of(self.kid(t, 1), self.push_env(env, ty))
            if body < 0:
                return -1
            return self.arrow(ty, body)
        var ty: Int
        var first: Int
        if k == _CONST:
            var np = self.nparams(t)
            if self.count[t] < np:
                return -1
            var generic = self.part_types.get(self.head[t])
            var vars = List[Int]()
            var values = List[Int]()
            var sigma_t: Int
            if generic:
                # A part constant: its parameters are its generic type's variables in first-occurrence order.
                sigma_t = generic.value()
                vars = self.tvars_first(sigma_t)
            else:
                var d = DeclId(self.view.head(HeadId(self.head[t])).decl)
                var sigma = self.view.decl_type(d)
                if sigma == NONE:
                    raise _unsupported("a constant without a type summary")
                sigma_t = self.load(NodeId(sigma))
                for q in range(np):
                    vars.append(self.load(self.view.decl_param(d, q)))
            for q in range(np):
                var a = self.kid(t, q)
                if not self.is_type(a):
                    return -1
                values.append(a)
            ty = self.type_subst(sigma_t, vars, values)
            first = np
        else:
            if self.count[t] < 2:
                return -1
            ty = self.type_of(self.kid(t, 0), env)
            first = 1
        for q in range(first, self.count[t]):
            if ty < 0:
                return -1
            var a = self.type_of(self.kid(t, q), env)
            if a < 0:
                return -1
            ty = self.peel_arrow(ty, a)
        return ty

    def closed_type(mut self, t: Int) raises -> Int:
        return self.type_of(t, 0)

    def operand(mut self, n: UInt32) raises -> Int:
        # A term operand: bound-closed, canonical and well typed; -1 otherwise.
        var t = self.load(NodeId(n))
        var ty = self.closed_type(t)
        if ty < 0 or not self.canonical(t):
            return -1
        return t

    # ------------------------------------------------------------------ sorts (Definitions Y-9, Y-11, Y-12a, Y-13)
    #
    # Written afresh: the class order of a theory, sort entailment, most general domains by the creation-order scan
    # for a weakest candidate (the classes page), membership by one descent with its evidence (the instance
    # declarations of the descent and the class relations of its paths), and witnessed sorts as a least fixed point.
    # Theories are version vectors (`vector`); a declaration is visible in t when T_d⁺ ⊑ t.

    def sort_classes(mut self, n: Int) raises -> List[UInt32]:
        # The classes of a sorted type variable or a sort node: its class atoms' declarations, sorted.
        var out = List[UInt32]()
        for q in range(self.count[n]):
            var a = self.kid(n, q)
            if self.cls(a) != _CLASS:
                raise Error("INTERNAL: a sort child that is not a class atom")
            _insert_sorted(out, self.view.head(HeadId(self.head[a])).decl)
        return out^

    def sort_atoms(mut self, n: Int) raises -> List[UInt32]:
        # The classes of a sorted type variable or a sort node in its children's (structural) order: the order in
        # which membership and entailment try them, which decides the evidence recorded (V1).
        var out = List[UInt32]()
        for q in range(self.count[n]):
            var a = self.kid(n, q)
            if self.cls(a) != _CLASS:
                raise Error("INTERNAL: a sort child that is not a class atom")
            out.append(self.view.head(HeadId(self.head[a])).decl)
        return out^

    def visible_in(mut self, d: UInt32, t: Dict[UInt32, UInt32]) raises -> Bool:
        return self.included(self.after(DeclId(d)), t)

    def class_path(mut self, c: UInt32, d: UInt32, t: Dict[UInt32, UInt32], mut ev: List[UInt32]) raises -> Bool:
        # c ≤ d in t (Definitions Y-9, Y-10a): breadth first over superclass edges (in operand order), then the
        # relations from each class visible in t (in commit order). The relations on the first path found are its
        # evidence.
        if c == d:
            return True
        var nodes: List[UInt32] = [c]
        var via: List[UInt32] = [NONE]
        var parent: List[Int] = [-1]
        var i = 0
        while i < len(nodes):
            self.tick()
            var x = DeclId(nodes[i])
            var nexts = List[UInt32]()
            var rels = List[UInt32]()
            for k in range(Int(self.view.decl_operand(x, 1))):
                nexts.append(self.view.decl_operand(x, 2 + k))
                rels.append(NONE)
            var found = List[DeclId]()
            self.view.relations_from(x, found)
            for r in found:
                if self.visible_in(r.index, t):
                    nexts.append(self.view.decl_operand(r, 1))
                    rels.append(r.index)
            for k in range(len(nexts)):
                self.tick()
                if _contains_any(nodes, nexts[k]):
                    continue
                nodes.append(nexts[k])
                via.append(rels[k])
                parent.append(i)
                if nexts[k] == d:
                    var j = len(nodes) - 1
                    while j > 0:
                        if via[j] != NONE:
                            _insert_sorted(ev, via[j])
                        j = parent[j]
                    return True
            i += 1
        return False

    def below(mut self, c: UInt32, d: UInt32, t: Dict[UInt32, UInt32]) raises -> Bool:
        var ev = List[UInt32]()
        return self.class_path(c, d, t, ev)

    def entails(mut self, a: List[UInt32], b: List[UInt32], t: Dict[UInt32, UInt32]) raises -> Bool:
        # Sort a entails sort b: every class of b lies above some class of a.
        for cb in b:
            var ok = False
            for ca in a:
                if self.below(ca, cb, t):
                    ok = True
                    break
            if not ok:
                return False
        return True

    def entails_ev(mut self, a: List[UInt32], b: List[UInt32], t: Dict[UInt32, UInt32], mut ev: List[UInt32]) raises -> Bool:
        # Sort a entails sort b, with evidence: for each class of b, the first class of a (in a's order) below it,
        # and the relations of that path (Definition Y-10a: entailment carries the relations of its paths).
        var got = List[UInt32]()
        for cb in b:
            var ok = False
            for ca in a:
                var path = List[UInt32]()
                if self.class_path(ca, cb, t, path):
                    for r in path:
                        _insert_sorted(got, r)
                    ok = True
                    break
            if not ok:
                return False
        for r in got:
            _insert_sorted(ev, r)
        return True

    def below_initial(mut self, c: UInt32, d: UInt32) raises -> Bool:
        # c ≤ d by the initial superclass edges alone: the structural order of the classes page.
        if c == d:
            return True
        var nodes: List[UInt32] = [c]
        var i = 0
        while i < len(nodes):
            self.tick()
            var x = DeclId(nodes[i])
            for k in range(Int(self.view.decl_operand(x, 1))):
                var y = self.view.decl_operand(x, 2 + k)
                if y == d:
                    return True
                if not _contains_any(nodes, y):
                    nodes.append(y)
            i += 1
        return False

    def normalize(mut self, xs: List[UInt32], t: Dict[UInt32, UInt32]) raises -> List[UInt32]:
        # A sort's minimal classes by the initial superclass edges only ("Structural and semantic sorts"): an atom
        # made redundant only by a later relation stays, so that its membership is checked and its evidence kept.
        var out = List[UInt32]()
        for c in xs:
            var minimal = True
            for d in xs:
                if d != c and self.below_initial(d, c):
                    minimal = False
                    break
            if minimal:
                _insert_sorted(out, c)
        return out^

    def arity_class(mut self, x: UInt32) raises -> UInt32:
        # An instance κ :: (S̄) c (`D*T;DD`): its class c.
        var d = DeclId(x)
        return self.view.decl_operand(d, 2 + Int(self.view.decl_operand(d, 1)))

    def arity_domain(mut self, x: UInt32) raises -> List[List[UInt32]]:
        # An instance's argument sorts, each as its classes.
        var d = DeclId(x)
        var out = List[List[UInt32]]()
        for m in range(Int(self.view.decl_operand(d, 1))):
            out.append(self.sort_classes(self.load(NodeId(self.view.decl_operand(d, 2 + m)))))
        return out^

    def arity_domain_atoms(mut self, x: UInt32) raises -> List[List[UInt32]]:
        # An instance's argument sorts, each as its classes in structural order.
        var d = DeclId(x)
        var out = List[List[UInt32]]()
        for m in range(Int(self.view.decl_operand(d, 1))):
            out.append(self.sort_atoms(self.load(NodeId(self.view.decl_operand(d, 2 + m)))))
        return out^

    def dom_entails(mut self, a: List[List[UInt32]], b: List[List[UInt32]], t: Dict[UInt32, UInt32]) raises -> Bool:
        if len(a) != len(b):
            return False
        for i in range(len(a)):
            if not self.entails(a[i], b[i], t):
                return False
        return True

    def dom_inst(mut self, kappa: UInt32, c: UInt32, t: Dict[UInt32, UInt32], mut ev: List[UInt32]) raises -> UInt32:
        # dom(κ, c) in t: the weakest candidate among the visible arities κ :: (S̄') c' with c' ≤ c, by a scan in
        # creation order that replaces the current candidate when it entails the new one (the classes page); its
        # instance and its path's relations go to ev. NONE when κ has no candidate at c.
        var found = List[DeclId]()
        self.view.instances_of(DeclId(kappa), found)
        var cur = NONE
        var cur_dom = List[List[UInt32]]()
        var cur_ev = List[UInt32]()
        for x in found:
            self.tick()
            if not self.visible_in(x.index, t):
                continue
            var path = List[UInt32]()
            if not self.class_path(self.arity_class(x.index), c, t, path):
                continue
            var d = self.arity_domain(x.index)
            if cur == NONE or self.dom_entails(cur_dom, d, t):
                cur = x.index
                cur_dom = d^
                cur_ev = path^
        if cur != NONE:
            _insert_sorted(ev, cur)
            for r in cur_ev:
                _insert_sorted(ev, r)
        return cur

    def mgd(mut self, kappa: UInt32, s: List[UInt32], t: Dict[UInt32, UInt32], mut ev: List[UInt32],
            mut out: List[List[UInt32]]) raises -> Bool:
        # mgd(κ, S): the componentwise union of dom(κ, c) for c ∈ S, normalized; False when a class has no domain.
        out.clear()
        var first = True
        for c in s:
            var x = self.dom_inst(kappa, c, t, ev)
            if x == NONE:
                return False
            var d = self.arity_domain(x)
            if first:
                out = d^
                first = False
            elif len(d) != len(out):
                return False
            else:
                for i in range(len(d)):
                    for cl in d[i]:
                        _insert_sorted(out[i], cl)
        for i in range(len(out)):
            out[i] = self.normalize(out[i], t)
        return True

    def member(mut self, tau: Int, s: List[UInt32], t: Dict[UInt32, UInt32], mut ev: List[UInt32]) raises -> Bool:
        # τ : S in t (Definition Y-9), by one descent; its evidence goes to ev.
        if len(s) == 0:
            return True
        var k = self.cls(tau)
        if k == _TVAR:
            var own = self.sort_atoms(tau)
            for c in s:
                var ok = False
                for c2 in own:
                    var path = List[UInt32]()
                    if self.class_path(c2, c, t, path):
                        for r in path:
                            _insert_sorted(ev, r)
                        ok = True
                        break
                if not ok:
                    return False
            return True
        if k == _TCON:
            # Per requested class c: dom(κ, c), then each argument against that arity's own argument sort; no union
            # and no normalization, so every class is checked and its evidence kept (classes page).
            var kappa = self.view.head(HeadId(self.head[tau])).decl
            for c in s:
                var x = self.dom_inst(kappa, c, t, ev)
                if x == NONE:
                    return False
                var d = self.arity_domain_atoms(x)
                if len(d) != self.count[tau]:
                    return False
                for i in range(len(d)):
                    if not self.member(self.kid(tau, i), d[i], t, ev):
                        return False
            return True
        return False

    def witnessed(mut self, s: List[UInt32], t: Dict[UInt32, UInt32], mut ev: List[UInt32]) raises -> Bool:
        # Definition Y-12a: the least set W of sorts with the empty sort, and S when some κ has mgd(κ, S) = S̄ with
        # every S_i ∈ W; only the sorts reachable from S by most general domains matter (Lemma Y-4a). The type
        # constructors are tried in the creation order of their first visible instance; the instances of the
        # witness found go to ev.
        var kappas = List[UInt32]()
        var all = List[DeclId]()
        self.view.all_instances(all)
        for x in all:
            self.tick()
            if not self.visible_in(x.index, t):
                continue
            var kappa = self.view.decl_operand(x, 0)
            if not _contains_any(kappas, kappa):
                kappas.append(kappa)
        var reach = List[List[UInt32]]()
        reach.append(self.normalize(s, t))
        var i = 0
        while i < len(reach):
            for kappa in kappas:
                var scratch = List[UInt32]()
                var m = List[List[UInt32]]()
                if len(reach[i]) > 0 and self.mgd(kappa, reach[i], t, scratch, m):
                    for comp in m:
                        if _index_of(reach, comp) < 0:
                            reach.append(comp.copy())
            i += 1
        var good = List[Bool]()
        var evidence = List[List[UInt32]]()
        for x in reach:
            good.append(len(x) == 0)
            evidence.append(List[UInt32]())
        var changed = True
        while changed:
            changed = False
            for j in range(len(reach)):
                if good[j]:
                    continue
                for kappa in kappas:
                    var e2 = List[UInt32]()
                    var m = List[List[UInt32]]()
                    if not self.mgd(kappa, reach[j], t, e2, m):
                        continue
                    var all_good = True
                    for comp in m:
                        var at = _index_of(reach, comp)
                        if at < 0 or not good[at]:
                            all_good = False
                            break
                        for d in evidence[at]:
                            _insert_sorted(e2, d)
                    if all_good:
                        good[j] = True
                        evidence[j] = e2^
                        changed = True
                        break
        if not good[0]:
            return False
        for d in evidence[0]:
            _insert_sorted(ev, d)
        return True

    def sorted_tvars(mut self, t: Int, mut out: List[Int]) raises:
        # The type variables with a nonempty sort of t: in its annotations and type arguments, and in the types of
        # its locals (Definition Y-13's tv).
        var seen = Dict[Int, Bool]()
        var stack: List[Int] = [t]
        while len(stack) > 0:
            var n = stack.pop()
            if n in seen:
                continue
            seen[n] = True
            self.tick()
            var k = self.cls(n)
            if k == _TVAR and self.count[n] > 0:
                if not _contains_int(out, n):
                    out.append(n)
                continue
            if k == _LOCAL:
                stack.append(self.local_type(self.payload[n]))
            for q in range(self.count[n]):
                stack.append(self.kid(n, q))

    # ------------------------------------------------------------------ rows

    def plain(mut self) raises:
        # An empty canonical signature: no ACU operator and no literal kind anywhere in the view. A scan of every
        # declaration, so it is done once per `_Ref` (the view is immutable).
        if self.plain_known:
            return
        for i in range(Int(self.view.count[T_DECL]())):
            var k = self.view.decl_kind(DeclId(UInt32(i)))
            if k == DECL_ACU_OPERATOR:
                raise _unsupported("a bank with an ACU operator")
            if k == DECL_LITERAL_KIND:
                raise _unsupported("a bank with a literal kind")
        self.plain_known = True

    def deps(self, d: DSetId, mut decls: List[UInt32], mut locals: List[UInt32]) raises -> Bool:
        var sorts = List[UInt32]()
        return self.deps_sorts(d, decls, locals, sorts)

    def deps_sorts(self, d: DSetId, mut decls: List[UInt32], mut locals: List[UInt32], mut sorts: List[UInt32]) raises -> Bool:
        # Split a sequent row's dependency set; False when it holds an item a sequent row never holds.
        for i in range(self.view.dset_count(d)):
            var item = self.view.dset_item(d, i)
            var tag = item >> 32
            var id = UInt32(item & 0xFFFF_FFFF)
            if tag == 1:
                _insert_sorted(decls, id)
            elif tag == 3:
                _insert_sorted(locals, id)
            elif tag == 2:
                _insert_sorted(sorts, id)
            else:
                return False
        return True

    def hyps(self, h: HSetId) raises -> List[UInt32]:
        var out = List[UInt32]()
        for i in range(self.view.hset_count(h)):
            _insert_sorted(out, self.view.hset_item(h, i).index)
        return out^

    def premise(mut self, row: ProofId, i: Int) raises -> _Premise:
        var id = ProofId(self.view.proof_operand(row, i))
        if id.index >= row.index:
            raise Error("INTERNAL: a premise that is not below its row")
        var p = self.view.proof(id)
        var decls = List[UInt32]()
        var locals = List[UInt32]()
        var sorts = List[UInt32]()
        if p.rule >= 0x40:
            # A natural-deduction premise r denotes ent(Γ_r) ⊩ A_r restricted to the entries its summary keeps
            # (Definition Q-18): its hypotheses (assume frames) and its locals. A sequent rule cites one
            # only when that entry set is empty (Definition LC-21(2)): then it reads ∅ ⊢^∅ A_r, with r's declarations.
            for k in range(self.view.dset_count(p.deps)):
                var item = self.view.dset_item(p.deps, k)
                var tag = item >> 32
                if tag == 1:
                    _insert_sorted(decls, UInt32(item & 0xFFFF_FFFF))
                elif tag == 2:
                    _insert_sorted(sorts, UInt32(item & 0xFFFF_FFFF))
                elif tag == 3 or tag == 4:
                    raise _refused("a natural-deduction premise with a hypothesis or a local (Definition LC-21(2))")
                else:
                    raise _unsupported("a natural-deduction premise whose dependency set holds another item")
            return _Premise(id, p.conclusion, List[UInt32](), decls^, locals^, p.context, p.signature.index, p.home,
                            sorts^)
        if not self.deps_sorts(p.deps, decls, locals, sorts):
            raise _unsupported("a premise whose dependency set is not a sequent row's")
        return _Premise(id, p.conclusion, self.hyps(p.hyps), decls^, locals^, p.context, p.signature.index, p.home,
                        sorts^)

    def on_chain(self, inner: CtxId, outer: CtxId) raises -> Bool:
        var di = self.view.context(inner).depth
        var depth = self.view.context(outer).depth
        if depth > di:
            return False
        return self.view.ancestor_at(inner, depth) == outer

    def framed(self, row: CtxId, l: LocalId) raises -> Bool:
        # The frame that fixes l lies on the chain of the row's context.
        var frame = self.view.local_frame(l)
        if not frame:
            raise Error("UNREADY: a local's frame is not in the view")
        return self.on_chain(row, frame.value())

    def finish(mut self, row: ProofId, mut e: _Expected) raises -> Bool:
        # Compare the stored fields with what the rule yields, and decide the record (Definition Q-4).
        var p = self.view.proof(row)
        var c = self.find(e.conclusion)
        if not c or c.value() != p.conclusion:
            return False
        var want = List[UInt32]()
        for h in e.hyps:
            var f = self.find(h)
            if not f:
                return False
            _insert_sorted(want, f.value().index)
        if not _same_list(want, self.hyps(p.hyps)):
            return False
        var decls = List[UInt32]()
        var locals = List[UInt32]()
        var stored_sorts = List[UInt32]()
        if not self.deps_sorts(p.deps, decls, locals, stored_sorts):
            return False
        if not self.sort_hypotheses(p.home, locals, stored_sorts, e):
            return False
        if not _same_list(decls, e.decls):
            return False
        if e.exact_locals:
            if not _same_list(locals, e.required):
                return False
        else:
            for l in e.required:
                if not _contains(locals, l):
                    return False
        var parts = List[UInt32]()
        self.locals_of(e.conclusion, parts)
        for h in e.hyps:
            self.locals_of(h, parts)
        for l in parts:
            if not _contains(locals, l):
                return False
        # The signature: on an empty canonical signature, sig(T) is the root theory for every T (K1.3).
        if p.signature.index != self.core.root:
            return False
        # (R1): premises' contexts and the frames of the free and operand locals on the row's chain.
        for q in e.premises:
            if q.signature != p.signature.index:
                return False
            if not self.on_chain(p.context, q.context):
                return False
        for l in locals:
            if not self.framed(p.context, LocalId(l)):
                return False
        for l in e.operand_locals:
            if not self.framed(p.context, LocalId(l)):
                return False
        # (R3): the home, as a version vector, then H ⊑ T.
        var named = List[UInt32]()
        var seen = Dict[Int, Bool]()
        self.decls_of(e.conclusion, named, seen)
        for h in e.hyps:
            self.decls_of(h, named, seen)
        for l in locals:
            self.decls_of(self.load(self.view.local(LocalId(l)).type), named, seen)
        for l in e.operand_locals:
            self.decls_of(self.load(self.view.local(LocalId(l)).type), named, seen)
        for o in e.operands:
            self.decls_of(o, named, seen)
        for d in e.extra:
            _insert_sorted(named, d)
        var home = self.vector(TheoryId(self.core.root))
        for q in e.premises:
            self.join_into(home, self.vector(q.home))
        for d in named:
            self.join_into(home, self.after(DeclId(d)))
        var stored = self.vector(p.home)
        if not self.included(home, stored) or not self.included(stored, home):
            return False
        var theory = self.view.context(p.context).theory
        return self.included(home, self.vector(theory))

    def sort_hypotheses(mut self, home: TheoryId, locals: List[UInt32], stored: List[UInt32], mut e: _Expected) raises -> Bool:
        # Definition Y-13: the premises' sort hypotheses, and the sort S of every α^S in the tv of a premise (its
        # conclusion, hypotheses and locals' types; `use`'s statement) but not in the row's, unless S is redundant:
        # entailed by the sort of a variable the row keeps, or witnessed in the row's home theory, whose witness's
        # instances then enter the dependencies. The stored sort hypotheses must be exactly that set. The stored
        # home is the row's home: (R3) below checks it exactly.
        var tv_row = List[Int]()
        self.sorted_tvars(e.conclusion, tv_row)
        for h in e.hyps:
            self.sorted_tvars(h, tv_row)
        for l in locals:
            self.sorted_tvars(self.load(self.view.local(LocalId(l)).type), tv_row)
        # (R2): In is the premises' type variables and the operands' (`use`'s statement counts as a premise's,
        # Definition Y-13); for `inst`, Definition Q-8's: the premise's less dom θ, the type variables of θ(α) for each
        # α ∈ dom θ the premise has, and those of each μ(ℓ). A variable θ moves is instantiated, not lost.
        var tv_premises = List[Int]()
        var want = List[List[UInt32]]()
        var tv_in = List[Int]()
        for q in e.premises:
            self.sorted_tvars(self.load(q.conclusion), tv_in)
            for h in q.hyps:
                self.sorted_tvars(self.load(NodeId(h)), tv_in)
            for l in q.locals:
                self.sorted_tvars(self.load(self.view.local(LocalId(l)).type), tv_in)
            for sn in q.sorts:
                var cs = self.sort_classes(self.load(NodeId(sn)))
                if _index_of(want, cs) < 0:
                    want.append(cs^)
        for x in e.premise_terms:
            self.sorted_tvars(x, tv_in)
        if e.is_inst:
            for a in tv_in:
                if not _contains_int(e.inst_dom, a):
                    tv_premises.append(a)
            # `tv_in` holds only sorted variables, while Q-8's TV(s₁) also has unsorted ones. That loses nothing: an α
            # of s₁, sorted or not, has its image θ(α) in the row (its conclusion, a hypothesis, or a kept local's type,
            # or inside a μ(ℓ)), so θ(α)'s sorted variables are in tv(s) and never lost.
            for i in range(len(e.inst_dom)):
                if _contains_int(tv_in, e.inst_dom[i]):
                    self.sorted_tvars(e.inst_vals[i], tv_premises)
            for u in e.inst_terms:
                self.sorted_tvars(u, tv_premises)
        else:
            tv_premises = tv_in^
            for o in e.operands:
                self.sorted_tvars(o, tv_premises)
        var t = self.vector(home)
        # The kept variables in the bank's node order (V2): the first whose sort entails a lost one gives the
        # evidence. A kept variable is a subterm of a stored node, so the view has it.
        var kept_ids = List[UInt32]()
        var kept = List[Int]()
        for b in tv_row:
            var f = self.find(b)
            var key = f.value().index if f else UInt32.MAX
            var at = len(kept_ids)
            for j in range(len(kept_ids)):
                if key < kept_ids[j]:
                    at = j
                    break
            kept_ids.insert(at, key)
            kept.insert(at, b)
        for a in tv_premises:
            if _contains_int(tv_row, a):
                continue
            var lost = self.sort_classes(a)
            var redundant = False
            for b in kept:
                var ev = List[UInt32]()
                if self.entails_ev(self.sort_atoms(b), self.sort_atoms(a), t, ev):
                    redundant = True
                    for d in ev:
                        e.add_extra(d)
                    break
            if not redundant:
                var ev = List[UInt32]()
                if self.witnessed(lost, t, ev):
                    redundant = True
                    for d in ev:
                        e.add_extra(d)
            if not redundant and _index_of(want, lost) < 0:
                want.append(lost^)
        if len(want) != len(stored):
            return False
        for sn in stored:
            if _index_of(want, self.sort_classes(self.load(NodeId(sn)))) < 0:
                return False
        return True

    def any_prop(mut self, row: ProofId, mut e: _Expected) raises -> Bool:
        # A False premise (Definition Q-16): the stored conclusion is any canonical proposition of T.
        var phi = self.load(self.view.proof(row).conclusion)
        var ty = self.closed_type(phi)
        if ty < 0 or ty != self.prop() or not self.canonical(phi):
            return False
        e.conclusion = phi
        return self.finish(row, e)

    def two(mut self, row: ProofId, mut e: _Expected) raises:
        # Read two premises, and the locals and declarations their union gives.
        var q1 = self.premise(row, 0)
        var q2 = self.premise(row, 1)
        e.required = _union(q1.locals, q2.locals)
        e.decls = _union(q1.decls, q2.decls)
        e.premises.append(q1^)
        e.premises.append(q2^)

    def add_hyps(mut self, mut e: _Expected, hs: List[UInt32], without: NodeId):
        for h in hs:
            if h != without.index:
                e.hyps.append(-1 - Int(h))

    def resolve_hyps(mut self, mut e: _Expected) raises:
        # Hypotheses kept by id are loaded into the arena.
        for i in range(len(e.hyps)):
            if e.hyps[i] < 0:
                e.hyps[i] = self.load(NodeId(UInt32(-1 - e.hyps[i])))

    # ------------------------------------------------------------------ natural-deduction rows (LC-8 to LC-11, LC-21)
    #
    # Written from the local-checking page alone. A natural-deduction row's claim is (Γ_r, A_r, H_r, S_r, h_r)
    # (Definition LC-8): H_r is the hypothesis items (assume frames) of its dependency set, S_r its locals,
    # declarations and sort hypotheses. A premise is read as its claim; a sequent premise as its closure at the root
    # frame rebased to its theory, with no hypothesis and no local (Definition LC-21(1)). The row's frame must be the
    # site (Definition LC-9), and its hypotheses, locals, declarations and home exactly the summary (Definition
    # LC-10), its sort hypotheses by Definition Y-13 over the premises' conclusions and frames, the introduced terms
    # and `use`'s type arguments. Supported so far, over plain banks: `use`, `export`, `transport`, LIFT, `of_class`, `unconstrain`,
    # `hypothesis`, `truth`, the ∧ and ∨ rules, `false_elim`, `eq_sym`, `eq_trans`, `eq_apply` and `eq_subst`, and,
    # written by another author from the same page (`nd_binder`, `nd_elim`, `nd_convert`): `imp_intro`, `imp_elim`,
    # `forall_intro`, `forall_elim`, `eq_refl`, `eq_abstract` and `convert`; other kinds raise `UNSUPPORTED`.

    def entry(self, f: CtxId) raises -> CtxId:
        # e(f) (Definition LC-7): f with an entry, the root frame, or the parent's entry frame.
        var c = f
        while c.index != 0:
            var row = self.view.context(c)
            if row.entry_kind != 0:
                return c
            c = row.parent
        return c

    def nd_items(self, d: DSetId, mut hyps: List[UInt32], mut locals: List[UInt32], mut decls: List[UInt32],
                 mut sorts: List[UInt32]) raises:
        # A natural-deduction row's dependency set: hypotheses (assume frames, tag 4), locals (3), declarations (1)
        # and sort hypotheses (2).
        for i in range(self.view.dset_count(d)):
            var item = self.view.dset_item(d, i)
            var tag = item >> 32
            var id = UInt32(item & 0xFFFF_FFFF)
            if tag == 4:
                _insert_sorted(hyps, id)
            elif tag == 3:
                _insert_sorted(locals, id)
            elif tag == 1:
                _insert_sorted(decls, id)
            elif tag == 2:
                _insert_sorted(sorts, id)
            else:
                raise _unsupported("a natural-deduction dependency item of another tag")

    def no_sorted(mut self, ts: List[Int]) raises:
        # The terms a row reads as its premises' (their sorted variables are inputs of Definition Y-13).
        for t in ts:
            self.nd_inputs.append(t)

    def frame_tvars(mut self, c: CtxId, mut out: List[Int]) raises:
        # The sorted variables of a frame's context (Definition LC-7(5)), its tag-6 items.
        var d = self.view.context(c).sorts
        for i in range(self.view.dset_count(d)):
            var item = self.view.dset_item(d, i)
            if (item >> 32) == 6:
                var n = self.load(NodeId(UInt32(item & 0xFFFF_FFFF)))
                if not _contains_int(out, n):
                    out.append(n)

    def nd_sort_hyps(mut self, ctx: CtxId, a: Int, home: Dict[UInt32, UInt32], mut decls: List[UInt32]) raises -> List[List[UInt32]]:
        # LC-10's sort hypotheses (Definition Y-13): the premises' sort hypotheses, and the sort of every sorted variable
        # of the inputs (the premises' conclusions and frames, the introduced terms, `use`'s type arguments) that the
        # row's judgment (its
        # conclusion and frame) lacks, unless redundant: entailed by the sort of a variable the row keeps (in the bank's
        # node order, the first giving the evidence) or witnessed in the home; the evidence's declarations join S.
        var kept = List[Int]()
        self.sorted_tvars(a, kept)
        self.frame_tvars(ctx, kept)
        var inputs = List[Int]()
        for t in self.nd_inputs:
            self.sorted_tvars(t, inputs)
        for f in self.nd_in_frames:
            self.frame_tvars(f, inputs)
        var want = List[List[UInt32]]()
        for sn in self.nd_in_sorts:
            var cs = self.sort_classes(self.load(NodeId(sn)))
            if _index_of(want, cs) < 0:
                want.append(cs^)
        var kept_ids = List[UInt32]()
        var ordered = List[Int]()
        for b in kept:
            var f = self.find(b)
            var key = f.value().index if f else UInt32.MAX
            var at = len(kept_ids)
            for j in range(len(kept_ids)):
                if key < kept_ids[j]:
                    at = j
                    break
            kept_ids.insert(at, key)
            ordered.insert(at, b)
        for x in inputs:
            if _contains_int(kept, x) or _contains_int(self.nd_exempt, x):
                continue
            var lost = self.sort_classes(x)
            var redundant = False
            for b in ordered:
                var ev = List[UInt32]()
                if self.entails_ev(self.sort_atoms(b), self.sort_atoms(x), home, ev):
                    redundant = True
                    for d in ev:
                        _insert_sorted(decls, d)
                    break
            if not redundant:
                var ev = List[UInt32]()
                if self.witnessed(lost, home, ev):
                    redundant = True
                    for d in ev:
                        _insert_sorted(decls, d)
            if not redundant and _index_of(want, lost) < 0:
                want.append(lost^)
        return want^

    def nd_premise(mut self, q: ProofId) raises -> _NdClaim:
        # A premise's claim (Definition LC-8), or a sequent premise's reading (Definition LC-21(1)).
        var row = self.view.proof(q)
        var hyps = List[UInt32]()
        var locals = List[UInt32]()
        var decls = List[UInt32]()
        var sorts = List[UInt32]()
        if row.rule >= 0x40:
            self.nd_items(row.deps, hyps, locals, decls, sorts)
            var c = row.context
            self.nd_in_frames.append(c)
            for x in sorts:
                self.nd_in_sorts.append(x)
            return _NdClaim(self.entry(c), self.view.context(c).theory, self.load(row.conclusion), hyps^, locals^,
                            decls^, sorts^, row.home)
        if not self.deps_sorts(row.deps, decls, locals, sorts):
            raise _unsupported("a sequent premise whose dependency set is not a sequent row's")
        for x in sorts:
            self.nd_in_sorts.append(x)
        # The row closure cl_r(s) (Definition Q-2, Definition LC-21(1)): ⇒ over the hypotheses in the structural order of their
        # closed forms, then ∀ over V's locals in binding order, the last innermost.
        var order = self.binding_order(locals)
        var hs = self.closed_form_order(order, self.hyps(row.hyps))
        var acc = self.load(row.conclusion)
        for i in range(len(hs) - 1, -1, -1):
            acc = self.make(self.core.imp, 0, [self.load(NodeId(hs[i])), acc])
        for i in range(len(order) - 1, -1, -1):
            var lr = self.view.local(LocalId(order[i]))
            acc = self.forall(self.load(lr.type), self.abstract(acc, UInt64(order[i]), 0))
        return _NdClaim(CtxId(0), self.view.context(row.context).theory, acc, List[UInt32](), List[UInt32](), decls^,
                        sorts^, row.home)

    def site(mut self, entries: List[CtxId], theories: List[TheoryId]) raises -> Optional[CtxId]:
        # Definition LC-9: the entry frames on one chain and the theories ordered by inclusion (else none: SCOPE);
        # the deepest entry frame rebased to the largest theory, which must be a row of the view.
        var deepest = entries[0]
        for e in entries:
            if self.on_chain(e, deepest):
                deepest = e
            elif not self.on_chain(deepest, e):
                return None
        var largest = theories[0]
        var lv = self.vector(largest)
        for t in theories:
            var tv = self.vector(t)
            if self.included(lv, tv):
                largest = t
                lv = tv^
            elif not self.included(tv, lv):
                return None
        var dt = self.vector(self.view.context(deepest).theory)
        if self.included(dt, lv) and self.included(lv, dt):
            return deepest
        return self.view.lookup_context(deepest, largest)

    def home_with(mut self, mut home: Dict[UInt32, UInt32], ts: List[Int], decls: List[UInt32]) raises:
        # home_Σ of each term (its constants', type constructors' and locals' types' declarations, K1.6) and after(d)
        # for each used declaration, joined into `home`.
        var named = List[UInt32]()
        var seen = Dict[Int, Bool]()
        for t in ts:
            self.decls_of(t, named, seen)
        for d in decls:
            _insert_sorted(named, d)
        for d in named:
            self.join_into(home, self.after(DeclId(d)))

    def nd_finish(mut self, row: ProofId, a: Int, hyps: List[UInt32], locals: List[UInt32], decls: List[UInt32],
                  home: Dict[UInt32, UInt32], site: Optional[CtxId]) raises -> Bool:
        # The shared steps 3 and 5 of Definition LC-11: the signature, the frame against the site, the conclusion by
        # identity, a canonical proposition, and the summary exactly; the home included in T_r.
        var p = self.view.proof(row)
        if not site or site.value() != p.context:
            return False
        # A natural-deduction row's hypotheses are dependency items; its set of hypothesis propositions is empty
        # (Definition LC-8).
        if self.view.hset_count(p.hyps) != 0:
            return False
        if p.signature.index != self.core.root:
            return False
        var ty = self.closed_type(a)
        if ty < 0 or ty != self.prop() or not self.canonical(a):
            return False
        var c = self.find(a)
        if not c or c.value() != p.conclusion:
            return False
        var sh = List[UInt32]()
        var sl = List[UInt32]()
        var sd = List[UInt32]()
        var ss = List[UInt32]()
        self.nd_items(p.deps, sh, sl, sd, ss)
        var all_decls = decls.copy()
        var want = self.nd_sort_hyps(p.context, a, home, all_decls)
        if len(want) != len(ss):
            return False
        for sn in ss:
            if _index_of(want, self.sort_classes(self.load(NodeId(sn)))) < 0:
                return False
        if not _same_list(sh, hyps) or not _same_list(sl, locals) or not _same_list(sd, all_decls):
            return False
        var stored = self.vector(p.home)
        if not self.included(home, stored) or not self.included(stored, home):
            return False
        return self.included(home, self.vector(self.view.context(p.context).theory))

    def nd_use(mut self, row: ProofId) raises -> Bool:
        # use(Γ, d, τ̄, t̄) (`CD*T;*R;`; LC-11, kernel.md's `use`): d an axiom, a Proven theorem, a definition's
        # equation or an instance definition's, at its stored type parameters ᾱ; |τ̄| = |ᾱ|; its statement ∀x̄. P at
        # τ̄ (in the root signature: the bank is plain, so the K2.9 route and the lift are the identity), then ∀E at
        # each tᵢ, of the quantifier's type. Summary: no hypothesis, the locals of A and t̄, the declaration d, and the
        # home of t̄, τ̄ and A with after(d).
        var p = self.view.proof(row)
        var n = Int(p.ops_count)
        if n < 4:
            return False
        var ctx = CtxId(self.view.proof_operand(row, 0))
        var d = DeclId(self.view.proof_operand(row, 1))
        var nt = Int(self.view.proof_operand(row, 2))
        if n < 4 + nt:
            return False
        var nr = Int(self.view.proof_operand(row, 3 + nt))
        if n != 4 + nt + nr:
            return False
        var k = self.view.decl_kind(d)
        var stmt: Int
        var params = List[Int]()
        if k == DECL_AXIOM or k == DECL_PROVEN or k == DECL_DEFINITION:
            for q in range(Int(self.view.decl(d).params)):
                params.append(self.load(self.view.decl_param(d, q)))
            if k == DECL_DEFINITION:
                var h = self.view.head_of(d, 0)
                if not h:
                    raise Error("UNREADY: the definition has no head in the view")
                stmt = self.eq(self.load(NodeId(self.view.decl_operand(d, 1))), self.make(h.value().index, 0, params),
                               self.load(NodeId(self.view.decl_operand(d, 2))))
            else:
                stmt = self.load(NodeId(self.view.decl_operand(d, 1)))
        elif k == DECL_INSTANCE_DEFINITION:
            var got = self.instance_equation(d)
            if not got:
                return False
            stmt = got.value()
            # ᾱ: the type variables of its τ̄, in first-occurrence order.
            params = self.tvars_first(self.kid(stmt, 1))
        else:
            return False
        if nt != len(params):
            return False
        var taus = List[Int]()
        for i in range(nt):
            var t = self.load(NodeId(self.view.proof_operand(row, 3 + i)))
            if not self.is_type(t):
                return False
            taus.append(t)
        # The type arguments are inputs of Definition Y-13 (LC-10).
        self.no_sorted(taus)
        var a = self.norm(self.type_subst(stmt, params, taus))
        var terms = List[Int]()
        var locals = List[UInt32]()
        for i in range(nr):
            var t = self.operand(self.view.proof_operand(row, 4 + nt + i))
            if t < 0:
                return False
            if self.head[a] != self.core.forall_ or self.count[a] != 2:
                return False
            var f = self.kid(a, 1)
            if self.head[f] != self.core.lam or self.count[f] != 2 or self.closed_type(t) != self.kid(a, 0):
                return False
            a = self.norm(self.instantiate(self.kid(f, 1), 0, t))
            terms.append(t)
            self.locals_of(t, locals)
        # The term arguments are introduced terms: inputs of Definition Y-13 (LC-10).
        self.no_sorted(terms)
        self.locals_of(a, locals)
        # Placement: the given frame and the scopes of the term arguments (Definition LC-9).
        var entries: List[CtxId] = [self.entry(ctx)]
        var theories: List[TheoryId] = [self.view.context(ctx).theory]
        for l in locals:
            var f = self.view.local_frame(LocalId(l))
            if not f:
                raise Error("UNREADY: a local's frame is not in the view")
            entries.append(self.entry(f.value()))
            theories.append(self.view.context(f.value()).theory)
        var home = self.vector(TheoryId(self.core.root))
        var parts = terms.copy()
        for t in taus:
            parts.append(t)
        parts.append(a)
        var decls: List[UInt32] = [d.index]
        self.home_with(home, parts, decls)
        var site = self.site(entries, theories)
        if not site:
            return False
        # Each τᵢ in the sort of αᵢ in T_r (Definition Y-11): its evidence's declarations join U.
        var tr = self.vector(self.view.context(site.value()).theory)
        for i in range(nt):
            if self.count[params[i]] == 0:
                continue
            var ev = List[UInt32]()
            if not self.member(taus[i], self.sort_classes(params[i]), tr, ev):
                return False
            for x in ev:
                _insert_sorted(decls, x)
        return self.nd_finish(row, a, List[UInt32](), locals, decls, home, site)

    def nd_export(mut self, row: ProofId) raises -> Bool:
        # export(p, Γ_o) (`JC`; LC-11, Theorem D-4, K1.9): Γ_o ⪯ Γ_p; walking the entries from e(Γ_p) out to e(Γ_o),
        # a hypothesis of H_p is discharged (B → A, its locals joining the summary's) and a local of the summary
        # generalized (∀, abs), while no kept hypothesis mentions it (A08); the result at Γ_o rebased to p's theory.
        var p = self.view.proof(row)
        if p.ops_count != 2:
            return False
        var q = self.nd_premise(ProofId(self.view.proof_operand(row, 0)))
        var outer = CtxId(self.view.proof_operand(row, 1))
        var eo = self.entry(outer)
        if not self.on_chain(q.entry, eo):
            return False
        if not self.included(self.vector(self.view.context(outer).theory), self.vector(q.theory)):
            return False
        self.no_sorted([q.a])
        var a = q.a
        var hyps = q.hyps.copy()
        var locals = q.locals.copy()
        var f = q.entry
        while f != eo:
            self.tick()
            var fr = self.view.context(f)
            if fr.entry_kind == 2 and _contains(hyps, f.index):
                var b = self.load(NodeId(fr.entry))
                a = self.make(self.core.imp, 0, [b, a])
                var kept = List[UInt32]()
                for h in hyps:
                    if h != f.index:
                        kept.append(h)
                hyps = kept^
                self.locals_of(b, locals)
            elif fr.entry_kind == 1 and _contains(locals, fr.entry):
                var x = fr.entry
                for h in hyps:
                    var hl = List[UInt32]()
                    self.locals_of(self.load(NodeId(self.view.context(CtxId(h)).entry)), hl)
                    if _contains(hl, x):
                        return False
                var lr = self.view.local(LocalId(x))
                a = self.forall(self.load(lr.type), self.abstract(a, UInt64(x), 0))
                var rest = List[UInt32]()
                for l in locals:
                    if l != x:
                        rest.append(l)
                locals = rest^
            f = fr.parent
        self.locals_of(a, locals)
        var home = self.vector(q.home)
        self.join_into(home, self.vector(TheoryId(self.core.root)))
        self.home_with(home, [a], List[UInt32]())
        var et = self.vector(self.view.context(eo).theory)
        var qt = self.vector(q.theory)
        var site = Optional(eo) if self.included(et, qt) and self.included(qt, et) else self.view.lookup_context(eo, q.theory)
        return self.nd_finish(row, a, hyps, locals, q.decls, home, site)

    def nd_premises(mut self, row: ProofId, at: List[Int]) raises -> List[_NdClaim]:
        var out = List[_NdClaim]()
        for i in at:
            var q = ProofId(self.view.proof_operand(row, i))
            if q.index >= row.index:
                raise Error("INTERNAL: a premise that is not below its row")
            out.append(self.nd_premise(q))
        return out^

    def nd_common(mut self, row: ProofId, qs: List[_NdClaim], terms: List[Int], a: Int, frames: List[CtxId] = [],
                  own: List[UInt32] = [], used: List[UInt32] = []) raises -> Bool:
        # The common case of Definitions LC-9 and LC-10: placement over the premises and the scopes of the term
        # arguments; the summary: the premises' hypotheses, their locals with those of A and the terms, their
        # declarations with the used declarations U, and the home of the premises, the terms, A and after(d) for d in U.
        var entries = List[CtxId]()
        var theories = List[TheoryId]()
        var hyps = List[UInt32]()
        var locals = List[UInt32]()
        var decls = List[UInt32]()
        var home = self.vector(TheoryId(self.core.root))
        # Inputs of Definition Y-13: the premises' conclusions (below) and the introduced terms (LC-10).
        var reads = terms.copy()
        for f in frames:
            entries.append(self.entry(f))
            theories.append(self.view.context(f).theory)
        for h in own:
            _insert_sorted(hyps, h)
        for q in qs:
            entries.append(q.entry)
            theories.append(q.theory)
            reads.append(q.a)
            for h in q.hyps:
                _insert_sorted(hyps, h)
            for l in q.locals:
                _insert_sorted(locals, l)
            for d in q.decls:
                _insert_sorted(decls, d)
            self.join_into(home, self.vector(q.home))
        for d in used:
            _insert_sorted(decls, d)
        self.no_sorted(reads)
        var term_locals = List[UInt32]()
        for t in terms:
            self.locals_of(t, term_locals)
        for l in term_locals:
            _insert_sorted(locals, l)
            var f = self.view.local_frame(LocalId(l))
            if not f:
                raise Error("UNREADY: a local's frame is not in the view")
            entries.append(self.entry(f.value()))
            theories.append(self.view.context(f.value()).theory)
        self.locals_of(a, locals)
        var parts = terms.copy()
        parts.append(a)
        self.home_with(home, parts, used)
        if len(entries) == 0:
            return False
        return self.nd_finish(row, a, hyps, locals, decls, home, self.site(entries, theories))

    def eq_parts(mut self, a: Int) raises -> Optional[Tuple[Int, Int, Int]]:
        # (τ, s, t) of an equation eq[τ](s, t).
        if self.head[a] != self.core.eq or self.count[a] != 3:
            return None
        return Optional((self.kid(a, 0), self.kid(a, 1), self.kid(a, 2)))

    def nd_eq(mut self, row: ProofId, rule: UInt8) raises -> Bool:
        # eq_sym(p) (`J`), eq_trans(p, q) (`JJ`), eq_apply(p, q̄) (`J*J;`) and eq_subst(P, p, q) (`RJJ`) (LC-11):
        # the shapes; trans's middle terms one node; apply's f(ā) = g(b̄) re-normalized (β; the bank is plain, so no
        # ACU spine); subst's A_q the rebuilt app(P, a), its conclusion app(P, b).
        var p = self.view.proof(row)
        var n = Int(p.ops_count)
        if rule == RULE_EQ_SYM:
            if n != 1:
                return False
            var qs = self.nd_premises(row, [0])
            var e = self.eq_parts(qs[0].a)
            if not e:
                return False
            var v = e.value()
            return self.nd_common(row, qs, List[Int](), self.eq(v[0], v[2], v[1]))
        if rule == RULE_EQ_TRANS:
            if n != 2:
                return False
            var qs = self.nd_premises(row, [0, 1])
            var e1 = self.eq_parts(qs[0].a)
            var e2 = self.eq_parts(qs[1].a)
            if not e1 or not e2:
                return False
            var x = e1.value()
            var y = e2.value()
            if x[2] != y[1] or x[0] != y[0]:
                return False
            return self.nd_common(row, qs, List[Int](), self.eq(x[0], x[1], y[2]))
        if rule == RULE_EQ_APPLY:
            if n < 2 or n != 2 + Int(self.view.proof_operand(row, 1)):
                return False
            var at: List[Int] = [0]
            for i in range(2, n):
                at.append(i)
            var qs = self.nd_premises(row, at)
            var fg = self.eq_parts(qs[0].a)
            if not fg:
                return False
            var as_ = List[Int]()
            var bs = List[Int]()
            for i in range(1, len(qs)):
                var ab = self.eq_parts(qs[i].a)
                if not ab:
                    return False
                as_.append(ab.value()[1])
                bs.append(ab.value()[2])
            var lhs = self.apply(fg.value()[1], as_)
            var rhs = self.apply(fg.value()[2], bs)
            var ty = self.closed_type(lhs)
            if ty < 0 or self.closed_type(rhs) != ty:
                return False
            return self.nd_common(row, qs, List[Int](), self.eq(ty, lhs, rhs))
        if n != 3:
            return False
        var pred = self.operand(self.view.proof_operand(row, 0))
        if pred < 0:
            return False
        var qs = self.nd_premises(row, [1, 2])
        var ab = self.eq_parts(qs[0].a)
        if not ab:
            return False
        var v = ab.value()
        if self.closed_type(pred) != self.arrow(v[0], self.prop()):
            return False
        if self.apply(pred, [v[1]]) != qs[1].a:
            return False
        return self.nd_common(row, qs, [pred], self.apply(pred, [v[2]]))

    def binary(mut self, a: Int, head: UInt32) raises -> Optional[Tuple[Int, Int]]:
        # The two sides of a ∧, ∨ or ⇒.
        if self.head[a] != head or self.count[a] != 2:
            return None
        return Optional((self.kid(a, 0), self.kid(a, 1)))

    def prop_operand(mut self, n: UInt32) raises -> Int:
        # A term argument that must be a canonical proposition (`or_left`'s B, `or_right`'s A, `false_elim`'s Q).
        var t = self.operand(n)
        if t < 0 or self.closed_type(t) != self.prop():
            return -1
        return t

    def nd_logic(mut self, row: ProofId, rule: UInt8) raises -> Bool:
        # LC-11's rows for hypothesis (`CH`), truth (`C`), and_intro (`JJ`), and_left and and_right (`J`), or_left
        # (`JR`), or_right (`RJ`), or_elim (`JJJ`) and false_elim (`JR`).
        var p = self.view.proof(row)
        var n = Int(p.ops_count)
        if rule == RULE_HYPOTHESIS:
            if n != 2:
                return False
            var g = CtxId(self.view.proof_operand(row, 0))
            var h = CtxId(self.view.proof_operand(row, 1))
            var hr = self.view.context(h)
            if hr.entry_kind != 2 or not self.on_chain(self.entry(g), h):
                return False
            return self.nd_common(row, List[_NdClaim](), List[Int](), self.load(NodeId(hr.entry)), [g, h], [h.index])
        if rule == RULE_TRUTH:
            if n != 1:
                return False
            return self.nd_common(row, List[_NdClaim](), List[Int](), self.load(NodeId(self.core.true_)),
                                  [CtxId(self.view.proof_operand(row, 0))])
        if rule == RULE_AND_INTRO:
            if n != 2:
                return False
            var qs = self.nd_premises(row, [0, 1])
            return self.nd_common(row, qs, List[Int](), self.make(self.core.and_, 0, [qs[0].a, qs[1].a]))
        if rule == RULE_AND_LEFT or rule == RULE_AND_RIGHT:
            if n != 1:
                return False
            var qs = self.nd_premises(row, [0])
            var ab = self.binary(qs[0].a, self.core.and_)
            if not ab:
                return False
            return self.nd_common(row, qs, List[Int](), ab.value()[0] if rule == RULE_AND_LEFT else ab.value()[1])
        if rule == RULE_OR_LEFT or rule == RULE_FALSE_ELIM:
            if n != 2:
                return False
            var qs = self.nd_premises(row, [0])
            var t = self.prop_operand(self.view.proof_operand(row, 1))
            if t < 0:
                return False
            if rule == RULE_FALSE_ELIM:
                if qs[0].a != self.load(NodeId(self.core.false_)):
                    return False
                return self.nd_common(row, qs, [t], t)
            return self.nd_common(row, qs, [t], self.make(self.core.or_, 0, [qs[0].a, t]))
        if rule == RULE_OR_RIGHT:
            if n != 2:
                return False
            var qs = self.nd_premises(row, [1])
            var t = self.prop_operand(self.view.proof_operand(row, 0))
            if t < 0:
                return False
            return self.nd_common(row, qs, [t], self.make(self.core.or_, 0, [t, qs[0].a]))
        # or_elim(d, l, r): A_d = A ∨ B, A_l = A → C, A_r = B → C, by identity; C.
        if n != 3:
            return False
        var qs = self.nd_premises(row, [0, 1, 2])
        var ab = self.binary(qs[0].a, self.core.or_)
        var ac = self.binary(qs[1].a, self.core.imp)
        var bc = self.binary(qs[2].a, self.core.imp)
        if not ab or not ac or not bc:
            return False
        if ac.value()[0] != ab.value()[0] or bc.value()[0] != ab.value()[1] or ac.value()[1] != bc.value()[1]:
            return False
        return self.nd_common(row, qs, List[Int](), ac.value()[1])

    def nd_transport(mut self, row: ProofId) raises -> Bool:
        # transport(p, Γ*, m) (`JC*LR;*HJ;`; LC-11, Theorem D-5, LC-10 for transport): T* ⊒ h_p; each pair of the map
        # valid (a local to a canonical term of its type usable at Γ*; a hypothesis to a judgment whose claim lies at
        # an ancestor of e(Γ*) in a theory T* includes), none twice; every local of S_p and every h ∈ H_p mapped.
        # The conclusion is A_p[m] on the used locals; each used q_h concludes A_h[m]. The summary replaces p's
        # hypotheses and locals: H = ∪ H_{q_h}, the locals of the used terms, of the q_h and of A_p[m]; the
        # declarations of S_p and the q_h; the home h_p ⊔ h_{q_h} ⊔ home(m(ℓ)) ⊔ home(A_p[m]) ⊔ Σ. The site is Γ*.
        var p = self.view.proof(row)
        var n = Int(p.ops_count)
        if n < 4:
            return False
        var q = self.nd_premise(ProofId(self.view.proof_operand(row, 0)))
        var target = CtxId(self.view.proof_operand(row, 1))
        var et = self.entry(target)
        var tstar = self.vector(self.view.context(target).theory)
        if not self.included(self.vector(q.home), tstar):
            return False
        var nl = Int(self.view.proof_operand(row, 2))
        if n < 4 + 2 * nl:
            return False
        var nh = Int(self.view.proof_operand(row, 3 + 2 * nl))
        if n != 4 + 2 * nl + 2 * nh:
            return False
        var mapped = List[UInt32]()
        var local_ids = List[UInt64]()
        var values = List[Int]()
        for i in range(nl):
            var l = self.view.proof_operand(row, 3 + 2 * i)
            if _contains(mapped, l):
                return False
            mapped.append(l)
            var t = self.operand(self.view.proof_operand(row, 4 + 2 * i))
            var lr = self.view.local(LocalId(l))
            if t < 0 or self.closed_type(t) != self.load(lr.type):
                return False
            var tl = List[UInt32]()
            self.locals_of(t, tl)
            for x in tl:
                var f = self.view.local_frame(LocalId(x))
                if not f:
                    raise Error("UNREADY: a local's frame is not in the view")
                if not self.on_chain(et, self.entry(f.value())):
                    return False
            var th = self.vector(TheoryId(self.core.root))
            self.home_with(th, [t], List[UInt32]())
            if not self.included(th, tstar):
                return False
            local_ids.append(UInt64(l))
            values.append(t)
        var hyp_frames = List[UInt32]()
        var hyp_claims = List[_NdClaim]()
        var base = 4 + 2 * nl
        for i in range(nh):
            var h = self.view.proof_operand(row, base + 2 * i)
            if _contains(hyp_frames, h) or self.view.context(CtxId(h)).entry_kind != 2:
                return False
            var qh = self.nd_premise(ProofId(self.view.proof_operand(row, base + 2 * i + 1)))
            if not self.on_chain(et, qh.entry) or not self.included(self.vector(qh.theory), tstar):
                return False
            hyp_frames.append(h)
            hyp_claims.append(qh^)
        for l in q.locals:
            if not _contains(mapped, l):
                return False
        for h in q.hyps:
            if not _contains(hyp_frames, h):
                return False
        # The used locals only: p's summary's.
        var used_locals = List[UInt64]()
        var used_values = List[Int]()
        for i in range(len(mapped)):
            if _contains(q.locals, mapped[i]):
                used_locals.append(local_ids[i])
                used_values.append(values[i])
        var a = self.norm(self.replace_locals(q.a, used_locals, used_values))
        var hyps = List[UInt32]()
        var locals = List[UInt32]()
        var decls = q.decls.copy()
        var home = self.vector(q.home)
        self.join_into(home, self.vector(TheoryId(self.core.root)))
        # Inputs of Definition Y-13: the premises' conclusions (p's and the used q_h's) and the introduced terms, the
        # used locals' images (LC-10).
        var reads: List[Int] = [q.a]
        for v in used_values:
            reads.append(v)
            self.locals_of(v, locals)
        for i in range(len(hyp_frames)):
            if not _contains(q.hyps, hyp_frames[i]):
                continue
            ref qh = hyp_claims[i]
            var ah = self.norm(self.replace_locals(self.load(NodeId(self.view.context(CtxId(hyp_frames[i])).entry)),
                                                   used_locals, used_values))
            if qh.a != ah:
                return False
            reads.append(qh.a)
            for x in qh.hyps:
                _insert_sorted(hyps, x)
            for x in qh.locals:
                _insert_sorted(locals, x)
            for x in qh.decls:
                _insert_sorted(decls, x)
            self.join_into(home, self.vector(qh.home))
        self.no_sorted(reads)
        self.locals_of(a, locals)
        self.home_with(home, used_values, List[UInt32]())
        self.home_with(home, [a], List[UInt32]())
        return self.nd_finish(row, a, hyps, locals, decls, home, Optional(target))

    def nd_lift(mut self, row: ProofId) raises -> Bool:
        # LIFT(p, T') (`J`; LC-11): T' is the row's theory, T' ⊒ T_p; Γ_r is Γ_p rebased to T'; the conclusion is
        # N_sig(T')(A_p), A_p itself on a plain bank. The summary is p's, its home joined with A's and Σ.
        var p = self.view.proof(row)
        if p.ops_count != 1:
            return False
        var q = self.nd_premise(ProofId(self.view.proof_operand(row, 0)))
        self.no_sorted([q.a])
        var target = self.view.context(p.context).theory
        if not self.included(self.vector(q.theory), self.vector(target)):
            return False
        var home = self.vector(q.home)
        self.join_into(home, self.vector(TheoryId(self.core.root)))
        self.home_with(home, [q.a], List[UInt32]())
        var locals = q.locals.copy()
        self.locals_of(q.a, locals)
        return self.nd_finish(row, q.a, q.hyps, locals, q.decls, home, self.site([q.entry], [target]))

    # ------------------------------------------------------------------ imp_intro, imp_elim, forall_intro, forall_elim,
    #                                                                     eq_refl, eq_abstract and convert (LC-11)
    #
    # Written from the local-checking page (Definitions LC-7, LC-9 to LC-11), K1.8's rules and K1.10's layouts, and
    # Theorem C-8 and Corollary C-8a for `convert`, by an author who has not read the kernel's checker.

    def rebased(mut self, f: CtxId, theory: TheoryId) raises -> Optional[CtxId]:
        # f rebased to `theory` (K1.5): f itself when its theory is that theory; else e(f) when its theory is; else the
        # frame without an entry over e(f) in that theory, a deduplicated row of the view (frames without an entry
        # never stack: Definition LC-7(2)).
        var tv = self.vector(theory)
        var fv = self.vector(self.view.context(f).theory)
        if self.included(fv, tv) and self.included(tv, fv):
            return Optional(f)
        var e = self.entry(f)
        var ev = self.vector(self.view.context(e).theory)
        if self.included(ev, tv) and self.included(tv, ev):
            return Optional(e)
        return self.view.lookup_context(e, theory)

    def nd_binder(mut self, row: ProofId, rule: UInt8) raises -> Bool:
        # imp_intro(h, p) (`HJ`), forall_intro(x, p) and eq_abstract(x, p) (`LJ`). The discharged entry is the assume
        # frame h, or x's frame, the row just after x (Definition LC-7(3)); it must be e(Γ_p). The site is that
        # entry's parent rebased to p's theory (Definition LC-9's exception, K1.8). Rebuilt (LC-11):
        #   imp_intro:    A_h → A_p (the lift is the identity on a plain bank); H less h; the locals of A_h join S;
        #   forall_intro: forall[τ_x](λ:τ_x. abs⁰_x A_p); x leaves S;
        #   eq_abstract:  for A_p = eq[τ](s, t), eq[τ_x → τ](λ:τ_x. abs⁰_x s, λ:τ_x. abs⁰_x t); x leaves S.
        # Declarations: p's (U is empty). Home: h_p ⊔ home(A) ⊔ Σ (Definition LC-10).
        var p = self.view.proof(row)
        if p.ops_count != 2:
            return False
        var q = self.nd_premises(row, [1])[0].copy()
        var discharged: CtxId
        var x = LocalId(0)
        if rule == RULE_IMP_INTRO:
            discharged = CtxId(self.view.proof_operand(row, 0))
            if self.view.context(discharged).entry_kind != 2:
                return False
        else:
            x = LocalId(self.view.proof_operand(row, 0))
            var f = self.view.local_frame(x)
            if not f:
                raise Error("UNREADY: a local's frame is not in the view")
            discharged = f.value()
            var fr = self.view.context(discharged)
            if fr.entry_kind != 1 or fr.entry != x.index:
                return False
        if q.entry != discharged:
            return False
        var dr = self.view.context(discharged)
        var site = self.rebased(dr.parent, q.theory)
        var hyps = List[UInt32]()
        var locals = q.locals.copy()
        var a: Int
        if rule == RULE_IMP_INTRO:
            var ah = self.load(NodeId(dr.entry))
            a = self.make(self.core.imp, 0, [ah, q.a])
            for h in q.hyps:
                if h != discharged.index:
                    hyps.append(h)
            self.locals_of(ah, locals)
        else:
            hyps = q.hyps.copy()
            var lr = self.view.local(x)
            var tau = self.load(lr.type)
            if rule == RULE_FORALL_INTRO:
                a = self.forall(tau, self.abstract(q.a, UInt64(x.index), 0))
            else:
                var st = self.eq_parts(q.a)
                if not st:
                    return False
                var v = st.value()
                a = self.eq(self.arrow(tau, v[0]), self.lam(tau, self.abstract(v[1], UInt64(x.index), 0)),
                            self.lam(tau, self.abstract(v[2], UInt64(x.index), 0)))
        self.no_sorted([q.a, a])
        self.locals_of(a, locals)
        if rule != RULE_IMP_INTRO:
            var kept = List[UInt32]()
            for l in locals:
                if l != x.index:
                    kept.append(l)
            locals = kept^
        var home = self.vector(q.home)
        self.join_into(home, self.vector(TheoryId(self.core.root)))
        self.home_with(home, [a], List[UInt32]())
        return self.nd_finish(row, a, hyps, locals, q.decls, home, site)

    def nd_elim(mut self, row: ProofId, rule: UInt8) raises -> Bool:
        # imp_elim(p, q) (`JJ`): A_p = B → C with B = A_q by identity; C. forall_elim(p, t) (`JR`): A_p = forall[τ](f)
        # and t of type τ; app(f, t), with β. eq_refl(Γ, t) (`CR`): t = t at t's type. Placement and summary are the
        # common case (Definitions LC-9, LC-10), t an introduced term.
        var p = self.view.proof(row)
        if p.ops_count != 2:
            return False
        if rule == RULE_IMP_ELIM:
            var qs = self.nd_premises(row, [0, 1])
            var bc = self.binary(qs[0].a, self.core.imp)
            if not bc or bc.value()[0] != qs[1].a:
                return False
            return self.nd_common(row, qs, List[Int](), bc.value()[1])
        var t = self.operand(self.view.proof_operand(row, 1))
        if t < 0 or self.is_type(t):
            return False
        if rule == RULE_EQ_REFL:
            return self.nd_common(row, List[_NdClaim](), [t], self.eq(self.closed_type(t), t, t),
                                  [CtxId(self.view.proof_operand(row, 0))])
        var qs = self.nd_premises(row, [0])
        var a = qs[0].a
        if self.head[a] != self.core.forall_ or self.count[a] != 2:
            return False
        if self.closed_type(t) != self.kid(a, 0):
            return False
        return self.nd_common(row, qs, [t], self.apply(self.kid(a, 1), [t]))

    def unfold_u(mut self, t: Int, us: List[UInt32], mut memo: Dict[Int, Int]) raises -> Int:
        # unfold_U of a normal term (Theorem C-8, Corollary C-8a): an occurrence c[τ̄](ā) of a definition c of U
        # becomes unfold_U(b_c)[ᾱ_c := τ̄] applied to unfold_U(ā), β-reduced; every other form is unfolded
        # homomorphically, and types, bound variables, locals and other constants are fixed. Each result is normal,
        # so D_U = N ∘ unfold_U needs no further pass; bodies mention only earlier declarations, so this terminates.
        var hit = memo.get(t)
        if hit:
            return hit.value()
        self.tick()
        self.enter()
        var k = self.cls(t)
        var r: Int
        if k == _BVAR or k == _LOCAL or k == _TVAR or k == _TCON or k == _CLASS:
            r = t
        elif k == _LAM:
            r = self.lam(self.kid(t, 0), self.unfold_u(self.kid(t, 1), us, memo))
        elif k == _CONST:
            var np = self.nparams(t)
            var args = List[Int]()
            for q in range(np, self.count[t]):
                args.append(self.unfold_u(self.kid(t, q), us, memo))
            var hr = self.view.head(HeadId(self.head[t]))
            if hr.part == 0 and hr.decl != NONE and _contains(us, hr.decl):
                var d = DeclId(hr.decl)
                var params = List[Int]()
                for i in range(Int(self.view.decl(d).params)):
                    params.append(self.load(self.view.decl_param(d, i)))
                var taus = List[Int]()
                for q in range(np):
                    taus.append(self.kid(t, q))
                if len(taus) != len(params):
                    raise Error("INTERNAL: a definition's occurrence with another number of type arguments")
                var body = self.unfold_u(self.norm(self.load(NodeId(self.view.decl_operand(d, 2)))), us, memo)
                r = self.apply(self.norm(self.type_subst(body, params, taus)), args)
            else:
                var ks = List[Int]()
                for q in range(np):
                    ks.append(self.kid(t, q))
                for a in args:
                    ks.append(a)
                r = self.make(self.head[t], self.payload[t], ks)
        else:
            var args = List[Int]()
            for q in range(1, self.count[t]):
                args.append(self.unfold_u(self.kid(t, q), us, memo))
            r = self.apply(self.unfold_u(self.kid(t, 0), us, memo), args)
        self.leave()
        memo[t] = r
        return r

    def nd_convert(mut self, row: ProofId) raises -> Bool:
        # convert(p, Q, U) (`JR*D;`; LC-11, K1.8): Q a proposition; U lists transparent definitions (declaration
        # flag bit 4), visible in T_r, which the home check decides (after(d) ⊑ h_r ⊑ T_r); D_U(A_p) and D_U(Q) one
        # node (Corollary C-8a). Conclusion Q; summary the common case, with U among the declarations and after(d)
        # in the home (Definition LC-10).
        var p = self.view.proof(row)
        var n = Int(p.ops_count)
        if n < 3 or n != 3 + Int(self.view.proof_operand(row, 2)):
            return False
        var qs = self.nd_premises(row, [0])
        var big_q = self.prop_operand(self.view.proof_operand(row, 1))
        if big_q < 0:
            return False
        var us = List[UInt32]()
        for i in range(3, n):
            var d = DeclId(self.view.proof_operand(row, i))
            if self.view.decl_kind(d) != DECL_DEFINITION or (self.view.decl_flags(d) & 0x10) == 0:
                return False
            _insert_sorted(us, d.index)
        self.no_sorted([qs[0].a, big_q])
        var memo = Dict[Int, Int]()
        if self.unfold_u(qs[0].a, us, memo) != self.unfold_u(big_q, us, memo):
            return False
        return self.nd_common(row, qs, [big_q], big_q, used=us)
    def of_class_term(mut self, c: UInt32, tau: Int) raises -> Int:
        # of_class_c(TYPE[τ]): the class's predicate (part 1) at τ, applied to TYPE[τ] (Definition Y-7).
        var pred = self.view.head_of(DeclId(c), 1)
        if not pred:
            raise Error("UNREADY: the class has no predicate head in the view")
        return self.make(pred.value().index, 0, [tau, self.make(self.core.type_, 0, [tau])])

    def nd_of_class(mut self, row: ProofId) raises -> Bool:
        # of_class(Γ, τ, c) (`CTD`; LC-11, Definition Y-14): τ a type, c a class, the membership τ : {c} in T_r with
        # its evidence; of_class_c(TYPE[τ]). U is c with the evidence (instances, class relations; LC-10).
        var p = self.view.proof(row)
        if p.ops_count != 3:
            return False
        var g = CtxId(self.view.proof_operand(row, 0))
        var tau = self.load(NodeId(self.view.proof_operand(row, 1)))
        var c = self.view.proof_operand(row, 2)
        if not self.is_type(tau) or self.view.decl_kind(DeclId(c)) != DECL_CLASS:
            return False
        var site = self.site([self.entry(g)], [self.view.context(g).theory])
        if not site:
            return False
        var ev = List[UInt32]()
        var s: List[UInt32] = [c]
        if not self.member(tau, s, self.vector(self.view.context(site.value()).theory), ev):
            return False
        var decls: List[UInt32] = [c]
        for d in ev:
            _insert_sorted(decls, d)
        var a = self.of_class_term(c, tau)
        var home = self.vector(TheoryId(self.core.root))
        self.home_with(home, [a, tau], decls)
        var locals = List[UInt32]()
        self.locals_of(a, locals)
        return self.nd_finish(row, a, List[UInt32](), locals, decls, home, site)

    def nd_unconstrain(mut self, row: ProofId) raises -> Bool:
        # unconstrain(p, α^S) (`JT`; LC-11, Definition Y-14): α^S a sorted type variable not among the sorted variables
        # of Γ_p; of_class_{c₁}(TYPE[α]) → … → of_class_{cₙ}(TYPE[α]) → A_p[α/α^S], α the variable of that name with
        # the empty sort and c₁ … cₙ the sort's classes in its atoms' (structural) order. The summary is p's, with no
        # sort recorded for α^S (LC-10); the home joins the conclusion's.
        var p = self.view.proof(row)
        if p.ops_count != 2:
            return False
        var q = self.nd_premise(ProofId(self.view.proof_operand(row, 0)))
        var sorted = self.load(NodeId(self.view.proof_operand(row, 1)))
        if self.cls(sorted) != _TVAR or self.count[sorted] == 0:
            return False
        var frame_vars = List[Int]()
        if len(self.nd_in_frames) > 0:
            self.frame_tvars(self.nd_in_frames[0], frame_vars)
        if _contains_int(frame_vars, sorted):
            return False
        var plain_var = self.make(self.core.tvar, self.payload[sorted], List[Int]())
        var a = self.norm(self.type_subst(q.a, [sorted], [plain_var]))
        var classes = self.sort_atoms(sorted)
        for i in range(len(classes) - 1, -1, -1):
            a = self.make(self.core.imp, 0, [self.of_class_term(classes[i], plain_var), a])
        self.nd_exempt.append(sorted)
        self.no_sorted([q.a])
        var home = self.vector(q.home)
        self.join_into(home, self.vector(TheoryId(self.core.root)))
        self.home_with(home, [a], List[UInt32]())
        var locals = q.locals.copy()
        self.locals_of(a, locals)
        return self.nd_finish(row, a, q.hyps, locals, q.decls, home, self.site([q.entry], [q.theory]))

    def check(mut self, row: ProofId) raises -> Bool:
        var p = self.view.proof(row)
        var rule = p.rule
        if rule >= 0x40:
            self.plain()
            self.nd_inputs.clear()
            self.nd_in_frames.clear()
            self.nd_in_sorts.clear()
            self.nd_exempt.clear()
            if rule == RULE_USE:
                return self.nd_use(row)
            if rule == RULE_EXPORT:
                return self.nd_export(row)
            if rule == RULE_TRANSPORT:
                return self.nd_transport(row)
            if rule == RULE_ND_LIFT:
                return self.nd_lift(row)
            if rule == RULE_ND_OF_CLASS:
                return self.nd_of_class(row)
            if rule == RULE_UNCONSTRAIN:
                return self.nd_unconstrain(row)
            if rule == RULE_EQ_SYM or rule == RULE_EQ_TRANS or rule == RULE_EQ_APPLY or rule == RULE_EQ_SUBST:
                return self.nd_eq(row, rule)
            if rule == RULE_HYPOTHESIS or rule == RULE_TRUTH or (rule >= RULE_AND_INTRO and rule <= RULE_FALSE_ELIM):
                return self.nd_logic(row, rule)
            if rule == RULE_IMP_INTRO or rule == RULE_FORALL_INTRO or rule == RULE_EQ_ABSTRACT:
                return self.nd_binder(row, rule)
            if rule == RULE_IMP_ELIM or rule == RULE_FORALL_ELIM or rule == RULE_EQ_REFL:
                return self.nd_elim(row, rule)
            if rule == RULE_CONVERT:
                return self.nd_convert(row)
            raise _unsupported("a natural-deduction row of this kind")
        self.plain()
        var e = _Expected()
        if rule == RULE_REFL or rule == RULE_BETA_CONV or rule == RULE_ASSUME:
            if p.ops_count != 1:
                return False
            var t = self.operand(self.view.proof_operand(row, 0))
            if t < 0:
                return False
            var ty = self.closed_type(t)
            self.locals_of(t, e.required)
            e.operands.append(t)
            if rule == RULE_ASSUME:
                if ty != self.prop():
                    return False
                e.conclusion = t
                e.hyps.append(t)
            else:
                e.conclusion = self.eq(ty, t, t)
            return self.finish(row, e)
        if rule == RULE_SYM:
            if p.ops_count != 1:
                return False
            var q = self.premise(row, 0)
            e.required = q.locals.copy()
            e.decls = q.decls.copy()
            self.add_hyps(e, q.hyps, NodeId(NONE))
            self.resolve_hyps(e)
            e.premises.append(q.copy())
            var phi = self.load(q.conclusion)
            if self.is_false(phi):
                return self.any_prop(row, e)
            if self.is_true(phi):
                e.conclusion = phi
                return self.finish(row, e)
            if not self.is_eq(phi):
                return False
            e.conclusion = self.eq(self.kid(phi, 0), self.kid(phi, 2), self.kid(phi, 1))
            return self.finish(row, e)
        if rule == RULE_TRANS or rule == RULE_EQ_MP or rule == RULE_DEDUCT_ANTISYM or rule == RULE_PROVE_HYP:
            if p.ops_count != 2:
                return False
            self.two(row, e)
            var q1 = e.premises[0].copy()
            var q2 = e.premises[1].copy()
            var phi1 = self.load(q1.conclusion)
            var phi2 = self.load(q2.conclusion)
            if rule == RULE_DEDUCT_ANTISYM:
                self.add_hyps(e, q1.hyps, q2.conclusion)
                self.add_hyps(e, q2.hyps, q1.conclusion)
                self.resolve_hyps(e)
                e.add_extra(self.core.propext)
                e.conclusion = self.eq(self.prop(), phi1, phi2)
                return self.finish(row, e)
            if rule == RULE_PROVE_HYP:
                self.add_hyps(e, q1.hyps, NodeId(NONE))
                self.add_hyps(e, q2.hyps, q1.conclusion)
                self.resolve_hyps(e)
                e.conclusion = phi2
                return self.finish(row, e)
            self.add_hyps(e, q1.hyps, NodeId(NONE))
            self.add_hyps(e, q2.hyps, NodeId(NONE))
            self.resolve_hyps(e)
            if rule == RULE_TRANS:
                if self.is_false(phi1) or self.is_false(phi2):
                    return self.any_prop(row, e)
                if self.is_true(phi1):
                    e.conclusion = phi2
                    return self.finish(row, e)
                if self.is_true(phi2):
                    e.conclusion = phi1
                    return self.finish(row, e)
                if not self.is_eq(phi1) or not self.is_eq(phi2):
                    return False
                if self.kid(phi1, 2) != self.kid(phi2, 1):
                    return False
                e.conclusion = self.eq(self.kid(phi1, 0), self.kid(phi1, 1), self.kid(phi2, 2))
                return self.finish(row, e)
            # eqMp: only the first premise is read as an equation.
            if self.is_false(phi1):
                return self.any_prop(row, e)
            if self.is_true(phi1):
                e.conclusion = phi2
                return self.finish(row, e)
            if not self.is_eq(phi1) or self.kid(phi1, 0) != self.prop():
                return False
            if self.kid(phi1, 1) != phi2:
                return False
            e.conclusion = self.kid(phi1, 2)
            return self.finish(row, e)
        if rule == RULE_APP_THM:
            return self.app_thm(row, e)
        if rule == RULE_ABS_THM:
            if p.ops_count != 2:
                return False
            var v = LocalId(self.view.proof_operand(row, 0))
            var local = self.view.local(v)
            var q = self.premise(row, 1)
            e.decls = q.decls.copy()
            for l in q.locals:
                if l != v.index:
                    e.required.append(l)
            self.add_hyps(e, q.hyps, NodeId(NONE))
            self.resolve_hyps(e)
            e.premises.append(q.copy())
            e.operand_locals.append(v.index)
            # The eigenvariable condition: v occurs in no hypothesis.
            for h in e.hyps:
                var ls = List[UInt32]()
                self.locals_of(h, ls)
                if _contains(ls, v.index):
                    return False
            var tv = self.load(local.type)
            if not self.is_type(tv):
                return False
            var phi = self.load(q.conclusion)
            if self.is_false(phi):
                return self.any_prop(row, e)
            if self.is_true(phi):
                # Definition Q-16: the conclusion is Eq(u, u) with u = λ:τ_v. a for a literal a; there is none here.
                return False
            if not self.is_eq(phi):
                return False
            var s = self.lam(tv, self.abstract(self.kid(phi, 1), UInt64(v.index), 0))
            var t = self.lam(tv, self.abstract(self.kid(phi, 2), UInt64(v.index), 0))
            e.conclusion = self.eq(self.arrow(tv, self.kid(phi, 0)), s, t)
            return self.finish(row, e)
        if rule == RULE_SUBST:
            return self.inst(row, e)
        if rule == RULE_AXIOM or rule == RULE_DEFINE_CONST:
            if p.ops_count != 2:
                return False
            var d = DeclId(self.view.proof_operand(row, 0))
            var part = self.view.proof_operand(row, 1)
            var k = self.view.decl_kind(d)
            var stmt: Int
            if rule == RULE_AXIOM:
                if k != DECL_AXIOM and k != DECL_PROVEN:
                    return False
                if part != 0:
                    return False
                stmt = self.load(NodeId(self.view.decl_operand(d, 1)))
            elif k == DECL_CLASS:
                # The class predicate's definition (Definition Y-8), part 1 of the class (Definition I-1).
                if part != 1:
                    return False
                var got = self.class_equation(d)
                if not got:
                    return False
                stmt = got.value()
            else:
                if k != DECL_DEFINITION:
                    raise _unsupported(String("defineConst of a declaration of kind ", k))
                if part != 0:
                    return False
                # Eq(c[ᾱ], t): the definition's head at its own parameters, and its body.
                var h = self.view.head_of(d, 0)
                if not h:
                    raise Error("UNREADY: the definition has no head in the view")
                var ps = List[Int]()
                for q in range(Int(self.view.decl(d).params)):
                    ps.append(self.load(self.view.decl_param(d, q)))
                var c = self.make(h.value().index, 0, ps)
                stmt = self.eq(self.load(NodeId(self.view.decl_operand(d, 1))), c,
                               self.load(NodeId(self.view.decl_operand(d, 2))))
            return self.use(row, d, stmt, e)
        if rule == RULE_DEFINE_CONST_LIST or rule == RULE_DEFINE_TYPE_OP or rule == RULE_DEFINE_SORTED_TYPE_OP or rule == RULE_DEFINE_INSTANCE:
            # `use` of the statement of part N of d at ᾱ_d (Definitions Q-12 and Q-17), d of the form the kind names.
            if p.ops_count != 2:
                return False
            var d = DeclId(self.view.proof_operand(row, 0))
            var part = self.view.proof_operand(row, 1)
            var k = self.view.decl_kind(d)
            var got: Optional[Int]
            if rule == RULE_DEFINE_CONST_LIST:
                if k != DECL_SPECIFICATION:
                    return False
                got = self.specification_fact(d, part)
            elif rule == RULE_DEFINE_INSTANCE:
                if k != DECL_INSTANCE_DEFINITION or part != 0:
                    return False
                got = self.instance_equation(d)
            else:
                if k != DECL_TYPE_DEFINITION:
                    return False
                got = self.type_definition_fact(d, part)
            if not got:
                return False
            return self.use(row, d, got.value(), e)
        if rule == RULE_THM:
            if p.ops_count != 2:
                return False
            var d = DeclId(self.view.proof_operand(row, 1))
            if self.view.decl_kind(d) != DECL_PROVEN:
                return False
            var dr = self.view.decl(d)
            if self.view.decl_operand(d, Int(dr.ops_count) - 1) != self.view.proof_operand(row, 0):
                return False
            # `use` of d at ᾱ_d with V = Γ = ∅ (Definition Q-17).
            e.conclusion = self.load(NodeId(self.view.decl_operand(d, 1)))
            e.exact_locals = True
            e.add_extra(d.index)
            return self.finish(row, e)
        if rule == RULE_OF_CLASS:
            return self.of_class(row, e)
        raise _unsupported(String("proof node kind ", rule))

    def of_class(mut self, row: ProofId, mut e: _Expected) raises -> Bool:
        # `ofClass` τ c (layout `TD`; Definition Q-17, read as `of_class`, Definition Y-14): the membership τ : {c}
        # in the row's theory, with its evidence among the declarations E beside c; the conclusion
        # of_class_c(TYPE[τ]); no hypothesis and no free local.
        var p = self.view.proof(row)
        if p.ops_count != 2:
            return False
        var tau = self.load(NodeId(self.view.proof_operand(row, 0)))
        if not self.is_type(tau):
            return False
        var c = self.view.proof_operand(row, 1)
        if self.view.decl_kind(DeclId(c)) != DECL_CLASS:
            return False
        var ev = List[UInt32]()
        var theory = self.vector(self.view.context(p.context).theory)
        var s: List[UInt32] = [c]
        if not self.member(tau, s, theory, ev):
            return False
        e.add_extra(c)
        for d in ev:
            e.add_extra(d)
        var pred = self.view.head_of(DeclId(c), 1)
        if not pred:
            raise Error("UNREADY: the class has no predicate head in the view")
        var type_tau = self.make(self.core.type_, 0, [tau])
        e.conclusion = self.make(pred.value().index, 0, [tau, type_tau])
        e.operands.append(tau)
        e.exact_locals = True
        return self.finish(row, e)

    def app_thm(mut self, row: ProofId, mut e: _Expected) raises -> Bool:
        # Definitions Q-7 and Q-16. Layout `JJ?R;`: a flag, then the operand x exactly when the flag is 1.
        var p = self.view.proof(row)
        if p.ops_count < 3:
            return False
        var flag = self.view.proof_operand(row, 2)
        if flag > 1 or p.ops_count != 3 + flag:
            return False
        self.two(row, e)
        var q1 = e.premises[0].copy()
        var q2 = e.premises[1].copy()
        self.add_hyps(e, q1.hyps, NodeId(NONE))
        self.add_hyps(e, q2.hyps, NodeId(NONE))
        self.resolve_hyps(e)
        var fg = self.load(q1.conclusion)
        var xy = self.load(q2.conclusion)
        # The flag says exactly whether the second premise is True (TD1.8).
        if self.is_true(xy) != (flag == 1):
            return False
        if not self.is_eq(fg):
            return False
        var fty = self.kid(fg, 0)
        if self.head[fty] != self.core.arrow or self.count[fty] != 2:
            return False
        if self.is_false(xy):
            return self.any_prop(row, e)
        if flag == 1:
            # Definition Q-16: x is a literal of type σ. Loading it raises for a literal head, and the supported
            # banks have no literal kind, so no operand x qualifies and the row is no instance of the rule.
            _ = self.load(NodeId(self.view.proof_operand(row, 3)))
            return False
        if not self.is_eq(xy) or self.kid(xy, 0) != self.kid(fty, 0):
            return False
        var fx = self.norm(self.make(self.core.app, 0, [self.kid(fg, 1), self.kid(xy, 1)]))
        var gy = self.norm(self.make(self.core.app, 0, [self.kid(fg, 2), self.kid(xy, 2)]))
        e.conclusion = self.eq(self.kid(fty, 1), fx, gy)
        return self.finish(row, e)

    # ------------------------------------------------------------------ the statements of declaration parts

    def part_constant(mut self, d: DeclId, k: UInt8, part: UInt32) raises -> Int:
        # The constant naming part `part` of d at d's own type variables: its head applied to the variables of its
        # generic type, in first-occurrence order (Definition S-3), as `classify` reads a part head.
        var h = self.view.head_of(d, UInt16(part))
        if not h:
            raise Error(String("UNREADY: part ", part, " of a declaration has no head in the view"))
        var vars = self.tvars_first(self.part_generic(d, k, part))
        return self.make(h.value().index, 0, vars)

    def app(mut self, f: Int, x: Int) raises -> Int:
        return self.make(self.core.app, 0, [f, x])

    def forall(mut self, ty: Int, body: Int) raises -> Int:
        # ∀x:τ. body, `body` with x as #0: forall[τ](λx:τ. body).
        return self.make(self.core.forall_, 0, [ty, self.lam(ty, body)])

    def type_definition_fact(mut self, d: DeclId, part: UInt32) raises -> Optional[Int]:
        # Parts 3 and 4 of `TypeDefinition(κ, abs, rep, ᾱ, P, w)` (layout `SSS*T;RD`; Definition Y-1, Q-12):
        #   3: ∀a:κ(ᾱ). Eq(abs(rep a), a)
        #   4: ∀r:σ. Eq(N(P r), Eq(rep(abs r), r)),   σ the domain of P.
        # Normalised (N); a `use` row peels the quantifier at its free local.
        if part != 3 and part != 4:
            return None
        var n = Int(self.view.decl_operand(d, 3))
        var params = List[Int]()
        for i in range(n):
            params.append(self.load(NodeId(self.view.decl_operand(d, 4 + i))))
        var kappa = self.view.head_of(d, 0)
        if not kappa:
            raise Error("UNREADY: a type definition has no type constructor head in the view")
        var kt = self.make(kappa.value().index, 0, params)
        var abs_ = self.part_constant(d, DECL_TYPE_DEFINITION, 1)
        var rep = self.part_constant(d, DECL_TYPE_DEFINITION, 2)
        var x = self.bvar(0)
        if part == 3:
            return self.norm(self.forall(kt, self.eq(kt, self.app(abs_, self.app(rep, x)), x)))
        var pred = self.load(NodeId(self.view.decl_operand(d, 4 + n)))
        var pt = self.closed_type(pred)
        if pt < 0 or self.head[pt] != self.core.arrow or self.count[pt] != 2 or self.kid(pt, 1) != self.prop():
            return None
        var sigma = self.kid(pt, 0)
        var round = self.eq(sigma, self.app(rep, self.app(abs_, x)), x)
        return self.norm(self.forall(sigma, self.eq(self.prop(), self.app(pred, x), round)))

    def specification_fact(mut self, d: DeclId, part: UInt32) raises -> Optional[Int]:
        # The fact of `Specification(c̄, w)` (layout `*S;D`; Definition Y-2, Q-12), part k + 1 for k constants:
        # N(φ[c̄/v̄]), where w states ∀v₁…v_k. Eq(v₁, t₁) → … → Eq(v_k, t_k) → φ in the command's order.
        var k = Int(self.view.decl_operand(d, 0))
        if Int(part) != k + 1:
            return None
        var w = DeclId(self.view.decl_operand(d, 1 + k))
        # A `Proven` (Definition Q-12), or the `Axiom` that stands for an imported one (ST9.8).
        if self.view.decl_kind(w) != DECL_PROVEN and self.view.decl_kind(w) != DECL_AXIOM:
            return None
        var x = self.load(NodeId(self.view.decl_operand(w, 1)))
        # The k quantifiers: v₁ outermost, so v_k is #0 in the matrix.
        for _ in range(k):
            if self.head[x] != self.core.forall_ or self.count[x] != 2 or self.cls(self.kid(x, 1)) != _LAM:
                return None
            x = self.kid(self.kid(x, 1), 1)
        # The k hypotheses Eq(v_i, t_i), in order.
        for i in range(k):
            if self.head[x] != self.core.imp or self.count[x] != 2:
                return None
            var h = self.kid(x, 0)
            if not self.is_eq(h) or self.kid(h, 1) != self.bvar(k - 1 - i):
                return None
            x = self.kid(x, 1)
        # φ[c̄/v̄]: v_k (#0) first, so each later v_i is #0 in turn; the constants are closed.
        for i in range(k, 0, -1):
            x = self.instantiate(x, 0, self.part_constant(d, DECL_SPECIFICATION, UInt32(i)))
        return self.norm(x)

    def instance_equation(mut self, d: DeclId) raises -> Optional[Int]:
        # `InstanceDefinition(c, τ̄, t)` (layout `D*T;R`; Definition Y-3): Eq(c[τ̄], t) at σ_c[τ̄/ᾱ_c], c an
        # overloaded constant (layout `ST*T;`).
        var c = DeclId(self.view.decl_operand(d, 0))
        if self.view.decl_kind(c) != DECL_OVERLOADED_CONSTANT:
            return None
        var n = Int(self.view.decl_operand(d, 1))
        var args = List[Int]()
        for i in range(n):
            args.append(self.load(NodeId(self.view.decl_operand(d, 2 + i))))
        var body = self.load(NodeId(self.view.decl_operand(d, 2 + n)))
        var np = Int(self.view.decl_operand(c, 2))
        if np != n:
            return None
        var vars = List[Int]()
        for i in range(np):
            vars.append(self.load(NodeId(self.view.decl_operand(c, 3 + i))))
        var sigma = self.type_subst(self.load(NodeId(self.view.decl_operand(c, 1))), vars, args)
        if self.closed_type(body) != sigma:
            return None
        var h = self.view.head_of(c, 0)
        if not h:
            raise Error("UNREADY: an overloaded constant has no head in the view")
        return self.norm(self.eq(sigma, self.make(h.value().index, 0, args), body))

    def class_equation(mut self, d: DeclId) raises -> Optional[Int]:
        # The class predicate's definition (Definition Y-8), for `Class(c, c̄, ō, A)` (layout `S*D;*D;R`):
        #   Eq(of_class_c[α], λ_:itself(α). of_class_{c₁}(TYPE[α]) ∧ … ∧ of_class_{c_m}(TYPE[α]) ∧ A(α)),
        # α the only type variable of A and of the parameters' schemes (the predicate's own variable when they have
        # none), the conjunction nested to the right and just A(α) with no superclass.
        var m = Int(self.view.decl_operand(d, 1))
        var np = Int(self.view.decl_operand(d, 2 + m))
        var axiom = self.load(NodeId(self.view.decl_operand(d, 3 + m + np)))
        # α: the one type variable of A and of the parameters' schemes (overloaded constants, layout `ST*T;`).
        var tvs = self.tvars_first(axiom)
        for q in range(np):
            var o = DeclId(self.view.decl_operand(d, 3 + m + q))
            if self.view.decl_kind(o) != DECL_OVERLOADED_CONSTANT:
                return None
            for t in self.tvars_first(self.load(NodeId(self.view.decl_operand(o, 1)))):
                if t not in tvs:
                    tvs.append(t)
        var alpha: Int
        if len(tvs) == 1:
            alpha = tvs[0]
        elif len(tvs) == 0:
            # Neither mentions α: the predicate's own variable, that of `itself(α)`, the type of TYPE
            # (Definition Y-7), as `part_generic` types the predicate.
            var generic = self.tvars_first(self.part_generic(d, DECL_CLASS, 1))
            if len(generic) != 1:
                return None
            alpha = generic[0]
        else:
            return None
        var type_alpha = self.make(self.core.type_, 0, [alpha])
        var itself = self.closed_type(type_alpha)
        if itself < 0:
            return None
        var body = axiom
        for i in range(m - 1, -1, -1):
            var sup = DeclId(self.view.decl_operand(d, 2 + i))
            if self.view.decl_kind(sup) != DECL_CLASS:
                return None
            var sp = self.view.head_of(sup, 1)
            if not sp:
                raise Error("UNREADY: a superclass has no predicate head in the view")
            var of_class = self.make(sp.value().index, 0, [alpha, type_alpha])
            body = self.make(self.core.and_, 0, [of_class, body])
        var pred = self.view.head_of(d, 1)
        if not pred:
            raise Error("UNREADY: the class has no predicate head in the view")
        var lhs = self.make(pred.value().index, 0, [alpha])
        var ty = self.arrow(itself, self.prop())
        # λ_ binds nothing: the body is closed, so no index needs shifting.
        return self.norm(self.eq(ty, lhs, self.lam(itself, body)))

    def use(mut self, row: ProofId, d: DeclId, stmt: Int, mut e: _Expected) raises -> Bool:
        # `use` d at ᾱ_d accepts the row's sequent s when the statement is cl_{π_b,σ}(s) for some hypothesis order σ
        # (acceptance, Definition Q-2): peel it at the row's free locals in binding order and at its hypothesis count
        # (Lemma Q-2(4)).
        var p = self.view.proof(row)
        var decls = List[UInt32]()
        var locals = List[UInt32]()
        if not self.deps(p.deps, decls, locals):
            return False
        # The free locals in binding order.
        var order = self.binding_order(locals)
        var x = stmt
        for l in order:
            var tl = self.load(self.view.local(LocalId(l)).type)
            if self.head[x] != self.core.forall_ or self.count[x] != 2 or self.kid(x, 0) != tl:
                return False
            var f = self.kid(x, 1)
            if self.head[f] != self.core.lam or self.count[f] != 2 or self.kid(f, 0) != tl:
                return False
            x = self.norm(self.instantiate(self.kid(f, 1), 0, self.local_node(LocalId(l))))
        var n = self.view.hset_count(p.hyps)
        for _ in range(n):
            if self.head[x] != self.core.imp or self.count[x] != 2:
                return False
            e.hyps.append(self.kid(x, 0))
            x = self.kid(x, 1)
        e.conclusion = x
        e.required = locals.copy()
        e.exact_locals = True
        e.add_extra(d.index)
        # The cited statement at its type arguments counts as a premise's for its sorted variables (Definition Y-13).
        e.premise_terms.append(stmt)
        # Acceptance (Definition Q-2, Proposition Q-3c): the antecedents in any order; `finish` compares them with Γ as a set.
        return self.finish(row, e)

    def inst(mut self, row: ProofId, mut e: _Expected) raises -> Bool:
        # `inst θ μ` (Definition Q-8). Layout `J*TT;*LR;`.
        var p = self.view.proof(row)
        var count = Int(p.ops_count)
        if count < 3:
            return False
        var q = self.premise(row, 0)
        var nt = Int(self.view.proof_operand(row, 1))
        if 2 + 2 * nt >= count:
            return False
        var nm = Int(self.view.proof_operand(row, 2 + 2 * nt))
        if 3 + 2 * nt + 2 * nm != count:
            return False
        var vars = List[Int]()
        var values = List[Int]()
        var admissible = List[UInt32]()
        for i in range(nt):
            var a = self.load(NodeId(self.view.proof_operand(row, 2 + 2 * i)))
            var t = self.load(NodeId(self.view.proof_operand(row, 3 + 2 * i)))
            if self.cls(a) != _TVAR or not self.is_type(t):
                return False
            for b in vars:
                if b == a:
                    return False
            # Admissible (Definition Y-11): θ(α^S) : S in the row's theory, its evidence among the declarations E
            # (added below, once D starts from the premise's).
            var theory = self.vector(self.view.context(p.context).theory)
            if not self.member(t, self.sort_classes(a), theory, admissible):
                return False
            vars.append(a)
            values.append(t)
            e.operands.append(t)
            e.inst_dom.append(a)
            e.inst_vals.append(t)
        var local_ids = List[UInt64]()
        var terms = List[Int]()
        var listed = List[UInt32]()
        for i in range(nm):
            var l = LocalId(self.view.proof_operand(row, 3 + 2 * nt + 2 * i))
            if not _contains(q.locals, l.index) or _contains(listed, l.index):
                return False
            var u = self.operand(self.view.proof_operand(row, 4 + 2 * nt + 2 * i))
            if u < 0:
                return False
            var want = self.type_subst(self.load(self.view.local(l).type), vars, values)
            if self.closed_type(u) != want:
                return False
            listed.append(l.index)
            local_ids.append(UInt64(l.index))
            terms.append(u)
            e.operands.append(u)
            e.inst_terms.append(u)
            self.locals_of(u, e.required)
        for l in q.locals:
            if _contains(listed, l):
                continue
            # An unlisted local stays itself, so θ must not move its type.
            var tl = self.load(self.view.local(LocalId(l)).type)
            if self.type_subst(tl, vars, values) != tl:
                return False
            _insert_sorted(e.required, l)
        e.decls = q.decls.copy()
        for d in admissible:
            e.add_extra(d)
        e.premises.append(q.copy())
        e.is_inst = True
        for h in q.hyps:
            var a = self.load(NodeId(h))
            e.hyps.append(self.norm(self.replace_locals(self.type_subst(a, vars, values), local_ids, terms)))
        var phi = self.load(q.conclusion)
        e.conclusion = self.norm(self.replace_locals(self.type_subst(phi, vars, values), local_ids, terms))
        return self.finish(row, e)


def reference_proven(view: DagView, d: DeclId) raises -> Bool:
    """Check a `Proven` declaration as the theory pass does (K1.3's `Proven`, Proposition Q-3c, Definition Q-3d),
    independently of it.

    Within the reference checker's plain scope (no ACU operator, no literal
    kind), it decides:

    - the proof's signature is the root theory, the plain signature of
      every theory (K1.3);
    - the proof's home is before `d`: included in `d`'s parent with `d`'s
      segment counted up to the position before it;
    - the proof's free locals lie on one chain: their frames pairwise on
      one chain (Definition Q-4 (R1)) and, there, at distinct depths;
    - each of the proof's sort hypotheses is witnessed in `d`'s parent
      (Definitions Y-12a and Y-13); on a plain signature reading the
      statement in the parent loses no sorted variable;
    - the statement is `K` of the proof's own sequent, computed by
      `reference_closure` (the search of Definition Q-3d), and the type
      parameters are `K`'s type variables in first-occurrence order.

    A natural-deduction proof row is read as its conclusion and must have
    no hypothesis and no local (Definition LC-21(2)). It does not decide
    what the theory pass decides of every declaration (the name, the
    segment, visibility of the parameters' sorts) or the published closure.

    Args:
        view: A view of the bank that holds the declaration.
        d: The declaration.

    Returns:
        True when every condition above holds; False when one does not or
        `d` is not a `Proven`.

    Raises:
        Error: `UNSUPPORTED: …` for a bank with an ACU operator or a literal
            kind, `LIMIT: …` when the step budget is exhausted, and the view's
            errors.
    """
    if view.decl_kind(d) != DECL_PROVEN:
        return False
    reference_plain(view)
    var dr = view.decl(d)
    var stmt = NodeId(view.decl_operand(d, 1))
    var proof = ProofId(view.decl_operand(d, Int(dr.ops_count) - 1))
    var p = view.proof(proof)
    var r = _Ref(view)
    if p.signature.index != r.core.root:
        return False
    if not r.included(r.vector(p.home), r.before(d)):
        return False
    var hyps = List[UInt32]()
    var locals = List[UInt32]()
    var decls = List[UInt32]()
    var sorts = List[UInt32]()
    if p.rule >= 0x40:
        r.nd_items(p.deps, hyps, locals, decls, sorts)
        if len(hyps) != 0 or len(locals) != 0:
            return False
    else:
        if not r.deps_sorts(p.deps, decls, locals, sorts):
            return False
        hyps = r.hyps(p.hyps)
    for i in range(len(locals)):
        var fi = view.local_frame(LocalId(locals[i]))
        if not fi:
            raise Error("UNREADY: a local's frame is not in the view")
        for j in range(i):
            var fj = view.local_frame(LocalId(locals[j]))
            if not fj:
                raise Error("UNREADY: a local's frame is not in the view")
            if not r.on_chain(fi.value(), fj.value()) and not r.on_chain(fj.value(), fi.value()):
                return False
    var parent = r.vector(dr.parent)
    for sn in sorts:
        var ev = List[UInt32]()
        if not r.witnessed(r.sort_classes(r.load(NodeId(sn))), parent, ev):
            return False
    var before = r.vt.t.steps
    var atoms = List[Int]()
    for l in locals:
        atoms.append(r.vt.local(LocalId(l)))
    var parts = List[Int]()
    for h in hyps:
        parts.append(r.vt.load(NodeId(h)))
    var phi = r.vt.load(p.conclusion)
    try:
        var k = canonical_closure(r.vt.t, atoms, parts, phi)
        r.charge_store(before)
        if k.key != r.vt.load(stmt):
            return False
        # Its type parameters are K's type variables in first-occurrence order (Definition Q-3d(7), Definition S-3).
        var tv = r.vt.t.tvars(k.key)
        if Int(dr.params) != len(tv):
            return False
        for q in range(len(tv)):
            if r.vt.load(view.decl_param(d, q)) != tv[q]:
                return False
        return True
    except e:
        var why = String(e)
        if why.startswith("SCOPE") or why.startswith("MISMATCH"):
            return False
        raise e^


def reference_check(view: DagView, row: ProofId) raises -> Bool:
    """Check a sequent row again, independently of the checker (G16).

    The check reads the row and its operand rows through `view` alone and
    recomputes what the row's rule yields (Definitions Q-7, Q-8, Q-16 and
    Q-17): its conclusion, hypotheses, declarations and required free
    locals, with the side conditions; and its record (Definition Q-4): the
    signature `sig(T)`, the placement (R1) of its premises and of its free
    and operand locals, and the home (R3) exactly, included in the theory
    `T` of its context, which decides the visibility in `T` of every
    constant, type constructor and cited declaration (see the module
    docstring).

    Args:
        view: A view of the bank that holds the row.
        row: The proof row.

    Returns:
        True when the stored fields and record are exactly what the rule
        licenses; False when the check has decided that they are not.

    Raises:
        Error: `UNSUPPORTED: …` for a row, premise or term outside the
            supported scope, `LIMIT: …` when the arena, the step budget or
            the depth bound is exhausted, and the view's errors; the check
            never answers for what it does not support.
    """
    _pin_codes()
    var r = _Ref(view)
    try:
        return r.check(row)
    except e:
        if String(e).startswith("REFUSED: "):
            return False
        raise e^


struct ReferenceChecker(Movable):
    """`reference_check` over many rows of one view, sharing what does not depend on the row (G16).

    One arena, with its hash-consing, its loads from the view and its
    memos of types, normal forms and maps (all keyed by arena or view
    content, so the same for every row), serves every row checked; the
    view's plainness is established once. Each row starts with a fresh
    step budget and depth, and its own expectations, exactly as
    `reference_check` does. When the arena passes half its bound, or a
    row stops at a `LIMIT`, the arena is replaced by a fresh one and the
    row is checked again there, so a row's verdict never depends on the
    rows checked before it: it is `reference_check`'s.

    Like `reference_check`, it shares nothing with the checker.
    """

    var _view: DagView
    var _r: _Ref

    def __init__(out self, view: DagView):
        """A checker over `view`.

        Args:
            view: A view of the bank whose rows are checked.
        """
        _pin_codes()
        self._view = view.copy()
        self._r = _Ref(view)

    def _fresh(mut self):
        var plain = self._r.plain_known
        self._r = _Ref(self._view)
        self._r.plain_known = plain

    def _decide(mut self, row: ProofId) raises -> Bool:
        self._r.steps = 0
        self._r.depth = 0
        try:
            return self._r.check(row)
        except e:
            if String(e).startswith("REFUSED: "):
                return False
            raise e^

    def check(mut self, row: ProofId) raises -> Bool:
        """Check a sequent row again, as `reference_check(view, row)` does.

        Args:
            row: A proof row of the view.

        Returns:
            `reference_check`'s answer.

        Raises:
            Error: What `reference_check` raises.
        """
        if len(self._r.head) > _MAX_NODES // 2:
            self._fresh()
        try:
            return self._decide(row)
        except e:
            if not String(e).startswith("LIMIT"):
                raise e^
        # A bound reached with an arena shared with earlier rows: the row alone, on a fresh one.
        self._fresh()
        return self._decide(row)

    def proven(mut self, d: DeclId) raises -> Bool:
        """Check a `Proven` declaration's statement and parameters, as `reference_proven(view, d)` does.

        Args:
            d: A declaration of the view.

        Returns:
            `reference_proven`'s answer.

        Raises:
            Error: What `reference_proven` raises.
        """
        return reference_proven(self._view, d)


def reference_plain(view: DagView) raises:
    """Establish once what every row check requires of the bank: a plain signature (no ACU operator, no literal kind).

    A batch caller (`br_verdict(..., plain_known=True)`) calls it once per view instead of once per row.

    Args:
        view: The bank's view.

    Raises:
        Error: `UNSUPPORTED: …` for a bank with an ACU operator or a literal kind, as a row check would.
    """
    var r = _Ref(view)
    r.plain()
