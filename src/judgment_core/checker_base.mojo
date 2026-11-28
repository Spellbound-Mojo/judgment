"""Values shared by the stateless checker (KC1.x): references, codes, refusals, facts and chunks.

The checker reads an immutable view of `termbank.dag` (DAG storage, TD1)
and writes only its scratch and its returned values. Every value in this
module is a fixed-width scalar record (KC1.13, item 3): no `List`, `String`
or `Dict` sits in a per-node value.

A *reference* (`Ref`) names a term or type node either in the view, by its
`NodeId`, or in the scratch, by an index tagged with `SCRATCH_BIT`
(KC1.3, item 4). A scratch node is created only when its content is not a
node of the view below the checked row, so two references are equal
exactly when their terms are (KC1.8, G15).
"""
from termbank.dag import (
    DECL_ACU_OPERATOR, DECL_AXIOM, DECL_CLASS, DECL_CLASS_RELATION, DECL_CONSTANT, DECL_DEFINITION, DECL_FACT,
    DECL_INSTANCE, DECL_INSTANCE_DEFINITION, DECL_LITERAL_KIND, DECL_OVERLOADED_CONSTANT, DECL_PROVEN,
    DECL_SPECIFICATION, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DEP_DECL, DEP_HYP, DEP_LOCAL, DEP_SORT, DEP_TVAR,
    ENTRY_ASSUME, ENTRY_FIX, ENTRY_NONE, K_APPLY, K_BOUND, K_CLASS, K_CONSTANT, K_FOREIGN, K_LAMBDA, K_LET, K_LITERAL,
    K_LOCAL, K_TVAR, K_TYPE_CONSTRUCTOR, LOCAL_FLAG, NONE, PAYLOAD_IMMEDIATE, PAYLOAD_NONE, PAYLOAD_POOLED,
    RULE_ABS_THM, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AND_RIGHT, RULE_APP_THM, RULE_ASSUME, RULE_AXIOM, RULE_BETA_CONV,
    RULE_CLASS_RELATION, RULE_CONVERT, RULE_DEDUCT_ANTISYM, RULE_DEFINE_CONST, RULE_DEFINE_CONST_LIST,
    RULE_DEFINE_INSTANCE, RULE_DEFINE_SORTED_TYPE_OP, RULE_DEFINE_TYPE_OP, RULE_EQ_ABSTRACT, RULE_EQ_APPLY, RULE_EQ_MP,
    RULE_EQ_REFL, RULE_EQ_SUBST, RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EXPORT, RULE_FALSE_ELIM, RULE_FIRST_AUTHORING,
    RULE_FIRST_DECLARATION, RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_ELIM, RULE_IMP_INTRO,
    RULE_INSTANCE, RULE_LAST_AUTHORING, RULE_LAST_DECLARATION, RULE_LIFT, RULE_ND_LIFT, RULE_ND_OF_CLASS,
    RULE_OF_CLASS, RULE_OR_ELIM, RULE_OR_LEFT, RULE_OR_RIGHT, RULE_PROVE_HYP, RULE_REFL, RULE_SUBST, RULE_SYM,
    RULE_THM, RULE_TRANS, RULE_TRANSPORT, RULE_TRUTH, RULE_UNCONSTRAIN, RULE_USE, TVAR_FLAG, T_CONTEXT, T_DECL,
    T_DSET, T_HEAD, T_HSET, T_LOCAL, T_NODE, T_POOL, T_PROOF, T_SEGMENT, T_THEORY,
)
from termbank.dag import LITERAL_OPS as OP_COUNT

comptime Ref = UInt64
"""A node reference: a `NodeId` of the view, or a scratch node tagged with `SCRATCH_BIT`."""

comptime SCRATCH_BIT: UInt64 = 1 << 63
"""The tag of a scratch reference (KC1.3, item 4)."""

comptime NO_REF: Ref = 0xFFFF_FFFF
"""No node."""


@always_inline
def is_scratch(r: Ref) -> Bool:
    """Decide whether a reference names a scratch node.

    Args:
        r: A reference.

    Returns:
        True for a scratch node.
    """
    return r & SCRATCH_BIT != 0


@always_inline
def scratch_ref(index: Int) -> Ref:
    """Tag a scratch index as a reference.

    Args:
        index: The scratch node's index.

    Returns:
        The reference.
    """
    return UInt64(index) | SCRATCH_BIT


@always_inline
def scratch_index(r: Ref) -> Int:
    """Read a scratch reference's index.

    Args:
        r: A scratch reference.

    Returns:
        The index.
    """
    return Int(r & ~SCRATCH_BIT)


# ------------------------------------------------------- dependency items (TD1.7)


@always_inline
def dep_item(tag: UInt64, id: UInt32) -> UInt64:
    """Pack a dependency item.

    Args:
        tag: Its tag.
        id: Its row.

    Returns:
        `tag << 32 | id`.
    """
    return (tag << 32) | UInt64(id)


@always_inline
def dep_tag(item: UInt64) -> UInt64:
    """Read a dependency item's tag.

    Args:
        item: The item.

    Returns:
        Its tag.
    """
    return item >> 32


@always_inline
def dep_id(item: UInt64) -> UInt32:
    """Read a dependency item's row.

    Args:
        item: The item.

    Returns:
        Its row.
    """
    return UInt32(item & 0xFFFF_FFFF)


# ------------------------------------------------------- literal operations (K2.1)

comptime OP_ZERO = 0
"""`LiteralOp.ZERO`."""
comptime OP_ONE = 1
"""`LiteralOp.ONE`."""
comptime OP_ADD = 2
"""`LiteralOp.ADD`."""
comptime OP_MUL = 3
"""`LiteralOp.MUL`."""
comptime OP_NEG = 4
"""`LiteralOp.NEG`."""
comptime OP_INV = 5
"""`LiteralOp.INV`."""
comptime OP_POW = 6
"""`LiteralOp.POW`."""
comptime OP_EXPONENT = 7
"""`LiteralOp.EXPONENT`."""
comptime OP_LT = 8
"""`LiteralOp.LT`."""
comptime OP_LE = 9
"""`LiteralOp.LE`."""
comptime OP_INDET = 10
"""`LiteralOp.INDET`."""
comptime OP_COEFF = 11
"""`LiteralOp.COEFF`."""
comptime OP_EQ = 12
"""Equality at a kind's carrier: bound implicitly to `eq[C]` (K1.3); not a `LiteralOp` code."""

# ------------------------------------------------------------------ refusals (KC1.5)


@fieldwise_init
struct RefusalKind(Equatable, ImplicitlyCopyable, TrivialRegisterPassable, Writable):
    """The kind of a refusal: a closed set."""

    var code: UInt8
    """The kind's number; compare kinds with `==`."""

    comptime MISMATCH = RefusalKind(1)
    """A stored field differs from what the rule computes."""
    comptime ILL_TYPED = RefusalKind(2)
    """A term the row introduces has the wrong type."""
    comptime SIDE_CONDITION = RefusalKind(3)
    """A side condition of the rule fails."""
    comptime SCOPE = RefusalKind(4)
    """A cited theory, declaration, local or hypothesis is not visible or usable."""
    comptime DECLARATION = RefusalKind(5)
    """A condition of a declaration form fails."""
    comptime NAME_CLASH = RefusalKind(6)
    """A name is declared twice in one theory."""
    comptime LIMIT = RefusalKind(7)
    """The budget ran out; undecided; stops the chunk."""
    comptime CAPACITY = RefusalKind(8)
    """A scratch area or a width limit would be exceeded; undecided; stops the chunk."""
    comptime STORAGE = RefusalKind(9)
    """A spilled block could not be read; undecided; stops the chunk."""
    comptime UNSUPPORTED = RefusalKind(10)
    """A row no admitted checker checks; undecided."""
    comptime UNREADY = RefusalKind(11)
    """The view does not yet hold what the row needs; undecided."""
    comptime INTERNAL = RefusalKind(12)
    """A broken invariant: a bug, never a property of the input; stops the chunk."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two kinds.

        Args:
            other: The other kind.

        Returns:
            True when they are the same.
        """
        return self.code == other.code

    def decided(self) -> Bool:
        """Decide whether the kind rejects the row (G16).

        Returns:
            True for the decided kinds, `MISMATCH` to `NAME_CLASH`.
        """
        return self.code >= 1 and self.code <= 6

    def stops(self) -> Bool:
        """Decide whether the kind stops a chunk (KC1.9, item 4).

        Returns:
            True for `LIMIT`, `CAPACITY`, `STORAGE` and `INTERNAL`.
        """
        return self.code == 7 or self.code == 8 or self.code == 9 or self.code == 12

    def write_to(self, mut writer: Some[Writer]):
        """Write the kind's name.

        Args:
            writer: The writer.
        """
        var names: List[StaticString] = [
            "UNKNOWN", "MISMATCH", "ILL_TYPED", "SIDE_CONDITION", "SCOPE", "DECLARATION", "NAME_CLASH", "LIMIT",
            "CAPACITY", "STORAGE", "UNSUPPORTED", "UNREADY", "INTERNAL",
        ]
        writer.write(names[Int(self.code)] if Int(self.code) < len(names) else "UNKNOWN")


comptime DETAIL_NONE: UInt16 = 0
"""No detail."""
comptime DETAIL_LOOKUP_MISS: UInt16 = 1
"""A rebuilt term or set is not in the view (KC1.8, item 5)."""
comptime DETAIL_LAYOUT: UInt16 = 2
"""The operands do not fit the kind's layout."""
comptime DETAIL_ROW_KIND: UInt16 = 3
"""The row is not of the kind the function checks."""
comptime DETAIL_CONCLUSION: UInt16 = 4
"""The stored conclusion differs."""
comptime DETAIL_HYPS: UInt16 = 5
"""The stored hypothesis set differs."""
comptime DETAIL_DEPS: UInt16 = 6
"""The stored declarations differ (R5)."""
comptime DETAIL_HOME: UInt16 = 7
"""The stored home differs (R3)."""
comptime DETAIL_SORTS: UInt16 = 8
"""The stored sort hypotheses differ (R4)."""
comptime DETAIL_CONTEXT: UInt16 = 9
"""The context does not extend a premise's, or does not fix a local of `V` (R1)."""
comptime DETAIL_SIGNATURE: UInt16 = 10
"""The stored signature is not the context's theory's, or a premise's differs."""
comptime DETAIL_PREMISE: UInt16 = 11
"""A premise is not a proof row below the row."""
comptime DETAIL_NOT_EQUATION: UInt16 = 12
"""An equational premise is not an equation (Definition Q-6(4))."""
comptime DETAIL_MIDDLE: UInt16 = 13
"""The middle terms of `trans` differ, or `eqMp`'s minor premise is not the left side."""
comptime DETAIL_TYPE: UInt16 = 14
"""A typing condition fails."""
comptime DETAIL_EIGENVARIABLE: UInt16 = 15
"""`absThm`'s local occurs in a hypothesis."""
comptime DETAIL_NOT_PROP: UInt16 = 16
"""A proposition does not have type `Prop`."""
comptime DETAIL_LOCALS: UInt16 = 17
"""The free locals do not contain the required set."""
comptime DETAIL_NOT_CANONICAL: UInt16 = 18
"""An operand is not canonical for the signature."""
comptime DETAIL_OPEN: UInt16 = 19
"""An operand is not bound-closed."""
comptime DETAIL_ADMISSIBLE: UInt16 = 20
"""A type substitution is not admissible (Definition Q-8)."""
comptime DETAIL_ANSWER: UInt16 = 21
"""The snapshot has no answer the row needs."""
comptime DETAIL_SCRATCH_ANSWER: UInt16 = 22
"""A snapshot question about a node that is not in the view."""
comptime DETAIL_ENCODING: UInt16 = 23
"""A stored literal's encoding is invalid."""
comptime DETAIL_RULE: UInt16 = 24
"""The rule has no local check in this phase."""
comptime DETAIL_VISIBLE: UInt16 = 25
"""A declaration is not visible in the theory, or a home is not included in it."""
comptime DETAIL_ILL_FORMED: UInt16 = 26
"""A term is ill-formed: a bound variable outside its binders, a type where a term is expected."""
comptime DETAIL_FREE_LOCALS: UInt16 = 27
"""The stored free locals differ from what the rule allows."""
comptime DETAIL_LIFT: UInt16 = 28
"""The premise's home is not included in LIFT's target, or the signature shrinks."""
comptime DETAIL_SUBST: UInt16 = 29
"""A substitution pair is malformed: a key repeated, or a value of the wrong type."""
comptime DETAIL_CHUNK: UInt16 = 30
"""The chunk is out of the view's range."""
comptime DETAIL_SCRATCH: UInt16 = 31
"""A scratch area would exceed its limit."""
comptime DETAIL_BUDGET: UInt16 = 32
"""The budget ran out."""
comptime DETAIL_BROKEN: UInt16 = 33
"""A checker or storage invariant is broken."""
comptime DETAIL_DECL_FORM: UInt16 = 34
"""A declaration kind's declaration is not of the form the kind names, or its part does not exist (Definition Q-17)."""
comptime DETAIL_PART: UInt16 = 35
"""No longer raised: `ofClass` is checked (Definition Q-9). Kept so that refusal codes do not move."""
comptime DETAIL_UNFOLD: UInt16 = 36
"""An unfolding set names a declaration that is not a transparent definition visible in the row's theory."""
comptime DETAIL_CONVERT: UInt16 = 37
"""The unfoldings of a `convert` row's premise and conclusion are different nodes."""

comptime NO_OPERAND: UInt32 = 0xFFFF_FFFF
"""A refusal that concerns no particular operand."""


@fieldwise_init
struct CheckFail(ImplicitlyCopyable, TrivialRegisterPassable, Writable):
    """The error raised inside a check; the row boundary turns it into a `Refusal`."""

    var kind: RefusalKind
    """The refusal's kind."""
    var detail: UInt16
    """The refusal's detail code."""
    var operand: UInt32
    """The operand position concerned, or `NO_OPERAND`."""

    def write_to(self, mut writer: Some[Writer]):
        """Write the failure.

        Args:
            writer: The writer.
        """
        writer.write(self.kind, "/", self.detail, "@", self.operand)


@always_inline
def fail(kind: RefusalKind, detail: UInt16, operand: UInt32 = NO_OPERAND) -> CheckFail:
    """Make a check failure.

    Args:
        kind: Its kind.
        detail: Its detail code.
        operand: The operand concerned.

    Returns:
        The failure.
    """
    return CheckFail(kind, detail, operand)


@fieldwise_init
struct Refusal(ImplicitlyCopyable, TrivialRegisterPassable, Writable):
    """A refused row: owns no heap memory."""

    var kind: RefusalKind
    """What went wrong."""
    var row: UInt64
    """The row refused."""
    var tag: UInt16
    """Its rule or declaration tag."""
    var detail: UInt16
    """A detail code (`DETAIL_*`)."""
    var operand: UInt32
    """The operand position concerned, or `NO_OPERAND`."""

    def write_to(self, mut writer: Some[Writer]):
        """Write the refusal.

        Args:
            writer: The writer.
        """
        writer.write("Refusal(", self.kind, ", row ", self.row, ", tag ", self.tag, ", detail ", self.detail, ", operand ", self.operand, ")")


# -------------------------------------------------------------------- facts (KC1.4)

comptime FACT_CANONICAL: UInt8 = 1
"""A fact's flag: the node is canonical for the signature."""
comptime FACT_TYPE: UInt8 = 2
"""A fact's flag: the node is a type."""
comptime FACT_PROP: UInt8 = 4
"""A fact's flag: the node has type `Prop`."""


@fieldwise_init
struct FactKey(Equatable, ImplicitlyCopyable, TrivialRegisterPassable):
    """A verified fact's key: a node and a signature theory."""

    var node: UInt32
    """The node."""
    var signature: UInt32
    """The signature theory."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two keys.

        Args:
            other: The other key.

        Returns:
            True when they are the same.
        """
        return self.node == other.node and self.signature == other.signature


@fieldwise_init
struct Fact(ImplicitlyCopyable, TrivialRegisterPassable):
    """A verified fact about a bound-closed node for a signature (KC1.4, Requirement Q-R1).

    Every id is a row of the view below `origin`. `weight` is what
    establishing the fact charges when no fact is cached, so a check that
    reads the fact charges the same (KC1.10).
    """

    var key: FactKey
    """The node and signature."""
    var origin: UInt64
    """The row whose check established it."""
    var type: UInt32
    """The node's type; `NONE` for a type node."""
    var home: UInt32
    """Its home theory for the signature."""
    var scope: UInt32
    """The innermost frame that fixes one of its locals, or `NONE`."""
    var sorts: UInt32
    """A `DSET` of its sorted type variables (tag `DEP_TVAR`)."""
    var locals: UInt32
    """A `DSET` of its locals (tag `DEP_LOCAL`)."""
    var flags: UInt8
    """`FACT_CANONICAL`, `FACT_TYPE` and `FACT_PROP`."""
    var weight: UInt64
    """Its weight: the recursive tree weight every read of it charges (Definition LC-18)."""


@fieldwise_init
struct Facts(ImplicitlyCopyable, TrivialRegisterPassable):
    """The runs of the scratch's fact and answer logs that one check established (KC1.4, item 4)."""

    var fact_start: UInt32
    """The fact run's first entry."""
    var fact_count: UInt32
    """Its length."""
    var answer_start: UInt32
    """The answer run's first entry."""
    var answer_count: UInt32
    """Its length."""


@fieldwise_init
struct SortAnswer(ImplicitlyCopyable, TrivialRegisterPassable):
    """A published `MEMBER`, `WITNESS` or `ENTAILS` answer as a check reads it (TD1.6, Definition LC-13)."""

    var holds: Bool
    """Its verdict: bit 0 of the row's flags."""
    var value: UInt32
    """The `DSET` of the declarations it used."""
    var weight: UInt64
    """The units its computation charged, which a check that reads it charges (Definition LC-18, KC1.10)."""


@fieldwise_init
struct Answer(ImplicitlyCopyable, TrivialRegisterPassable):
    """A per-type snapshot answer a proof check established: membership or witnessing (Definition LC-13; TD1.6)."""

    var kind: UInt8
    """The answer kind."""
    var a: UInt32
    """The key's first part."""
    var b: UInt32
    """The key's second part, or `NONE`."""
    var c: UInt32
    """The key's third part, or `NONE`."""
    var value: UInt32
    """The answer: a `DSET` for `MEMBER` and `WITNESS`, or `NONE`."""
    var flags: UInt8
    """Bit 0: the answer of a yes/no question."""
    var weight: UInt64
    """Its weight (Definition LC-18)."""


@fieldwise_init
struct Chunk(ImplicitlyCopyable, TrivialRegisterPassable):
    """A half-open range of rows that one call of `check_chunk` checks."""

    var start: UInt64
    """The first row."""
    var end: UInt64
    """The row after the last."""


@fieldwise_init
struct Info(ImplicitlyCopyable, TrivialRegisterPassable):
    """What the checker knows of a node for a signature, in scratch: a fact whose parts may be scratch rows (KC1.4, item 3).

    `type` is a reference; `home` is a theory reference (`THEORY` row, or a
    scratch vector tagged with `SCRATCH_BIT`); `sorts` and `locals` are set
    references (`DSET` row, or a scratch set). Only an `Info` whose parts
    are all rows of the view becomes a published `Fact`.
    """

    var type: Ref
    """The node's type; `NO_REF` for a type node."""
    var home: UInt64
    """Its home theory for the signature."""
    var scope: UInt32
    """The innermost frame that fixes one of its locals, or `NONE`."""
    var sorts: UInt64
    """Its sorted type variables."""
    var locals: UInt64
    """Its locals."""
    var flags: UInt8
    """`FACT_CANONICAL`, `FACT_TYPE` and `FACT_PROP`."""
    var weight: UInt64
    """Its weight (Definition LC-18)."""


comptime TAG_INFO: UInt64 = 8 << 56
"""Row-memo keys of infos: `TAG_INFO | signature`, node; the value is an index of `Scratch.infos`."""


@always_inline
def add_weight(a: UInt64, b: UInt64) -> UInt64:
    """Add two weights, saturating at `UInt64.MAX` (Definition LC-18).

    Args:
        a: A weight.
        b: Another.

    Returns:
        Their sum, or `UInt64.MAX`.
    """
    return UInt64.MAX if a > UInt64.MAX - b else a + b
