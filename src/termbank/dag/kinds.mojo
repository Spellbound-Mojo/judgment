"""The codes storage shares with its clients: proof node kinds and their operand layouts (TD1.8), declaration
forms, dependency item tags, frame entries, head payloads, flags and kinds, and answer kinds.

A layout is a string of operand letters: `J` a premise [`PROOF`], `R` a
term and `T` a type [`NODE`], `D` a declaration [`DECL`], `L` a local
[`LOCAL`], `C` a context and `H` a hypothesis, an assume frame
[`CONTEXT`], `N` an immediate `UInt32`, and `*` a count `n` after which
the letters up to the next `;` occur `n` times; `?` a flag of 0 or 1, after which they occur that many times.
"""
from std.collections import Array as InlineArray

from .ids import T_CONTEXT, T_DECL, T_LOCAL, T_NODE, T_POOL, T_PROOF


comptime RULE_REFL: UInt8 = 0x00
"""`refl t`: `R`."""
comptime RULE_SYM: UInt8 = 0x01
"""`sym`: `J`."""
comptime RULE_TRANS: UInt8 = 0x02
"""`trans`: `JJ`."""
comptime RULE_APP_THM: UInt8 = 0x03
"""`appThm`: `JJ?R;`."""
comptime RULE_ABS_THM: UInt8 = 0x04
"""`absThm v`: `LJ`."""
comptime RULE_BETA_CONV: UInt8 = 0x05
"""`betaConv c`: `R`."""
comptime RULE_ASSUME: UInt8 = 0x06
"""`assume φ`: `R`."""
comptime RULE_EQ_MP: UInt8 = 0x07
"""`eqMp`: `JJ`."""
comptime RULE_DEDUCT_ANTISYM: UInt8 = 0x08
"""`deductAntisym`: `JJ`."""
comptime RULE_PROVE_HYP: UInt8 = 0x09
"""`proveHyp`: `JJ`."""
comptime RULE_SUBST: UInt8 = 0x0A
"""`subst`, the one `inst` row of OpenTheory's `subst` (Definition Q-8): `J*TT;*LR;`."""
comptime RULE_LIFT: UInt8 = 0x20
"""The sequent LIFT (Definition Q-10): `J`; the target signature is the row's `signature`."""
comptime RULE_AXIOM: UInt8 = 0x10
"""`axiom`: `use` of part `N` of an axiom (Definition Q-17): `DN`."""
comptime RULE_THM: UInt8 = 0x11
"""`thm`: `use` of a `Proven` declaration whose proof is the premise: `JD`."""
comptime RULE_DEFINE_CONST: UInt8 = 0x12
"""`defineConst`: `use` of a definition's equation."""
comptime RULE_DEFINE_CONST_LIST: UInt8 = 0x13
"""`defineConstList`: `use` of a specification's fact."""
comptime RULE_DEFINE_TYPE_OP: UInt8 = 0x14
"""`defineTypeOp`: `use` of a type definition's fact."""
comptime RULE_DEFINE_SORTED_TYPE_OP: UInt8 = 0x15
"""`defineSortedTypeOp`: `use` of a sorted type definition's fact."""
comptime RULE_DEFINE_INSTANCE: UInt8 = 0x16
"""`defineInstance`: `use` of an instance definition's equation."""
comptime RULE_OF_CLASS: UInt8 = 0x17
"""`ofClass τ c`."""
comptime RULE_INSTANCE: UInt8 = 0x18
"""`instance`: `use` of an instance's witness."""
comptime RULE_CLASS_RELATION: UInt8 = 0x19
"""`classRelation`: `use` of a class relation's witness."""
comptime RULE_FIRST_DECLARATION: UInt8 = 0x10
"""The first declaration kind's code."""
comptime RULE_LAST_DECLARATION: UInt8 = 0x19
"""The last declaration kind's code."""
comptime RULE_HYPOTHESIS: UInt8 = 0x40
"""`hypothesis(Γ, h)`: layout `CH` (Hyp; K1.8)."""
comptime RULE_IMP_INTRO: UInt8 = 0x43
"""`imp_intro(h, p)`: layout `HJ` (→I)."""
comptime RULE_IMP_ELIM: UInt8 = 0x44
"""`imp_elim(p, q)`: layout `JJ` (→E)."""
comptime RULE_TRUTH: UInt8 = 0x42
"""`truth(Γ)`: layout `C` (⊤I)."""
comptime RULE_AND_INTRO: UInt8 = 0x45
"""`and_intro(p, q)`: layout `JJ` (∧I)."""
comptime RULE_AND_LEFT: UInt8 = 0x46
"""`and_left(p)`: layout `J` (∧E₁)."""
comptime RULE_AND_RIGHT: UInt8 = 0x47
"""`and_right(p)`: layout `J` (∧E₂)."""
comptime RULE_OR_LEFT: UInt8 = 0x48
"""`or_left(p, B)`: layout `JR` (∨I₁)."""
comptime RULE_OR_RIGHT: UInt8 = 0x49
"""`or_right(A, p)`: layout `RJ` (∨I₂)."""
comptime RULE_OR_ELIM: UInt8 = 0x4A
"""`or_elim(d, l, r)`: layout `JJJ` (∨E, with the cases as implications)."""
comptime RULE_FALSE_ELIM: UInt8 = 0x4B
"""`false_elim(p, Q)`: layout `JR` (⊥E)."""
comptime RULE_FORALL_INTRO: UInt8 = 0x4C
"""`forall_intro(x, p)`: layout `LJ` (∀I)."""
comptime RULE_FORALL_ELIM: UInt8 = 0x4D
"""`forall_elim(p, t)`: layout `JR` (∀E)."""
comptime RULE_EQ_SUBST: UInt8 = 0x53
"""`eq_subst(P, p, q)`: layout `RJJ` (Subst)."""
comptime RULE_CONVERT: UInt8 = 0x54
"""`convert(p, Q, U)`: layout `JR*D;` (Conv; Corollary C-8a)."""
comptime RULE_USE: UInt8 = 0x41
"""`use(Γ, d, τ̄, t̄)`: layout `CD*T;*R;` (Use, then ∀E at each term)."""
comptime RULE_EQ_REFL: UInt8 = 0x4E
"""`eq_refl(Γ, t)`: layout `CR` (Refl)."""
comptime RULE_EQ_SYM: UInt8 = 0x4F
"""`eq_sym(p)`: layout `J` (Sym)."""
comptime RULE_EQ_TRANS: UInt8 = 0x50
"""`eq_trans(p, q)`: layout `JJ` (Trans)."""
comptime RULE_EQ_APPLY: UInt8 = 0x51
"""`eq_apply(p, q̄)`: layout `J*J;` (Cong)."""
comptime RULE_EQ_ABSTRACT: UInt8 = 0x52
"""`eq_abstract(x, p)`: layout `LJ` (ξ)."""
comptime RULE_TRANSPORT: UInt8 = 0x55
"""`transport(p, m)`: layout `JC*LR;*HJ;` (Theorem D-5, K1.12)."""
comptime RULE_EXPORT: UInt8 = 0x57
"""`export(p, Γ_o)`: layout `JC` (Theorem D-4, K1.9)."""
comptime RULE_ND_OF_CLASS: UInt8 = 0x5A
"""The natural-deduction `of_class(Γ, τ, c)`: layout `CTD` (Definition Y-14)."""
comptime RULE_UNCONSTRAIN: UInt8 = 0x5B
"""`unconstrain(p, α)`: layout `JT` (Definition Y-14)."""
comptime RULE_ND_LIFT: UInt8 = 0x58
"""The natural-deduction LIFT(p): layout `J`, to the row's own theory (Theorem D-7)."""
comptime RULE_FIRST_AUTHORING: UInt8 = 0x40
"""The first authoring kind's code: 0x40 + the `RuleTag` code."""
comptime RULE_LAST_AUTHORING: UInt8 = 0x5B
"""The last authoring kind's code (`unconstrain`)."""


def proof_layout(rule: UInt8) -> StaticString:
    """Give the operand layout of a proof node kind.

    Authoring kinds (0x40 + c) take the layout of `RuleTag` code c, which
    `judgment_core.rule_layout` reads from here; `CERTIFICATE` and `SEALED`
    are not admitted.

    Args:
        rule: The node kind's code.

    Returns:
        The layout, or the empty string for an unassigned, unadmitted or invalid code.
    """
    if rule == 0x00 or rule == 0x05 or rule == 0x06:
        return "R"
    if rule == 0x01 or rule == 0x20:
        return "J"
    if rule == 0x03:
        return "JJ?R;"
    if rule == 0x02 or rule == 0x07 or rule == 0x08 or rule == 0x09:
        return "JJ"
    if rule == 0x04:
        return "LJ"
    if rule == 0x0A:
        return "J*TT;*LR;"
    if rule == 0x10 or rule == 0x12 or rule == 0x13 or rule == 0x14 or rule == 0x15 or rule == 0x16 or rule == 0x18 or rule == 0x19:
        return "DN"
    if rule == 0x11:
        return "JD"
    if rule == 0x17:
        return "TD"
    if rule >= RULE_FIRST_AUTHORING and Int(rule) < Int(RULE_FIRST_AUTHORING) + AUTHORING_RULES:
        return _authoring_layout(Int(rule - RULE_FIRST_AUTHORING))
    return ""


comptime AUTHORING_RULES = 28
"""The authoring kinds: codes 0x40 to 0x40 + 27, one per `judgment_core.RuleTag` code."""

comptime _AUTHORING_LAYOUTS: InlineArray[StaticString, AUTHORING_RULES] = [
    "CH",  # hypothesis
    "CD*T;*R;",  # use
    "C",  # truth
    "HJ",  # imp_intro
    "JJ",  # imp_elim
    "JJ",  # and_intro
    "J",  # and_left
    "J",  # and_right
    "JR",  # or_left
    "RJ",  # or_right
    "JJJ",  # or_elim
    "JR",  # false_elim
    "LJ",  # forall_intro
    "JR",  # forall_elim
    "CR",  # eq_refl
    "J",  # eq_sym
    "JJ",  # eq_trans
    "J*J;",  # eq_apply
    "LJ",  # eq_abstract
    "RJJ",  # eq_subst
    "JR*D;",  # convert
    "JC*LR;*HJ;",  # transport
    "",  # certificate: no checker is admitted
    "JC",  # export
    "J",  # lift
    "",  # sealed: a sealed leaf carries no proof to store
    "CTD",  # of_class
    "JT",  # unconstrain
]
"""The authoring layouts by `RuleTag` code (TD1.8), which storage checks and `judgment_core.rule_layout` returns."""


@always_inline
def _authoring_layout(c: Int) -> StaticString:
    # Unrolled at compile time: each branch returns its constant, so a lookup never copies the table (this runs for
    # every authoring proof row).
    comptime for i in range(AUTHORING_RULES):
        comptime layout = _AUTHORING_LAYOUTS[i]
        if c == i:
            return layout
    return ""


comptime DECL_TYPE_CONSTRUCTOR: UInt8 = 0
"""`DeclKind` code of a type constructor."""
comptime DECL_CONSTANT: UInt8 = 1
"""`DeclKind` code of a constant."""
comptime DECL_DEFINITION: UInt8 = 2
"""`DeclKind` code of a definition."""
comptime DECL_AXIOM: UInt8 = 3
"""`DeclKind` code of an axiom."""
comptime DECL_PROVEN: UInt8 = 4
"""`DeclKind` code of a `Proven` declaration."""
comptime DECL_ACU_OPERATOR: UInt8 = 5
"""`DeclKind` code of an ACU operator."""
comptime DECL_LITERAL_KIND: UInt8 = 6
"""`DeclKind` code of a literal kind."""
comptime DECL_TYPE_DEFINITION: UInt8 = 7
"""`DeclKind` code of a type definition."""
comptime DECL_SPECIFICATION: UInt8 = 8
"""`DeclKind` code of a specification."""
comptime DECL_FACT: UInt8 = 9
"""`DeclKind` code of a fact: a part of another declaration, never committed as a row."""
comptime DECL_OVERLOADED_CONSTANT: UInt8 = 10
"""`DeclKind` code of an overloaded constant."""
comptime DECL_INSTANCE_DEFINITION: UInt8 = 11
"""`DeclKind` code of an instance definition."""
comptime DECL_CLASS: UInt8 = 12
"""`DeclKind` code of a class."""
comptime DECL_INSTANCE: UInt8 = 13
"""`DeclKind` code of an instance."""
comptime DECL_CLASS_RELATION: UInt8 = 14
"""`DeclKind` code of a class relation."""

comptime LITERAL_OPS = 12
"""`LiteralOp` codes: 0 to 11."""
comptime LITERAL_LAWS = 32
"""`LiteralLaw` codes: 0 to 31."""


def decl_layout(kind: UInt8) -> StaticString:
    """Give the operand grammar of a declaration form, in ST1.4's field order.

    Letters: `S` a name [`POOL`], `N` an immediate code, flag or count, `T` a
    type and `R` a term [`NODE`], `D` a declaration, law, class or witness
    [`DECL`], `J` a proof node [`PROOF`]; `*` a list, as in proof layouts;
    `?` an optional: a flag of 0 or 1, after which the letters up to the next
    `;` occur that many times. An instance's
    argument sorts are sort nodes (`T`). A `Proven` declaration ends with its
    proof node, which has no ST1.4 counterpart.

    Args:
        kind: The `DeclKind` code.

    Returns:
        The grammar, or the empty string for `FACT` and unknown codes.
    """
    if kind == DECL_TYPE_CONSTRUCTOR:
        return "SN"
    if kind == DECL_CONSTANT or kind == DECL_OVERLOADED_CONSTANT:
        return "ST*T;"
    if kind == DECL_DEFINITION:
        return "STRN*T;"
    if kind == DECL_AXIOM:
        return "SR*T;"
    if kind == DECL_PROVEN:
        return "SR*T;J"
    if kind == DECL_ACU_OPERATOR:
        return "D*T;?R;DD?D;"
    if kind == DECL_LITERAL_KIND:
        return "SNT?T;*NR;*ND;?D;"
    if kind == DECL_TYPE_DEFINITION:
        return "SSS*T;RD"
    if kind == DECL_SPECIFICATION:
        return "*S;D"
    if kind == DECL_INSTANCE_DEFINITION:
        return "D*T;R"
    if kind == DECL_CLASS:
        return "S*D;*D;R"
    if kind == DECL_INSTANCE:
        return "D*T;DD"
    if kind == DECL_CLASS_RELATION:
        return "DDD"
    return ""


comptime ANSWER_SIGNATURE: UInt8 = 1
"""`a` theory → `value` its signature theory."""
comptime ANSWER_AFTER: UInt8 = 2
"""`a` declaration → `value` the theory just after it."""
comptime ANSWER_JOIN: UInt8 = 3
"""`a`, `b` theories → `value` their join."""
comptime ANSWER_INCLUDES: UInt8 = 4
"""`a`, `b` theories → `flags` bit 0: `a` includes `b`."""
comptime ANSWER_CLOSURE: UInt8 = 5
"""`a` a `Proven` declaration → `value` the `DSET` of its transitive dependencies."""
comptime ANSWER_MEMBER: UInt8 = 6
"""`a` theory, `b` type, `c` sort → `flags` bit 0 and `value` the `DSET` of declarations used."""
comptime ANSWER_WITNESS: UInt8 = 7
"""`a` theory, `b` sort → `flags` bit 0 and `value` the `DSET` of the witness's instance declarations."""
comptime ANSWER_ACU_OPERATORS: UInt8 = 8
"""`a` signature, `b` constant → `value` the `DSET` (tag 1) of its ACU operator declarations, in order."""
comptime ANSWER_BINDING: UInt8 = 9
"""`a` signature, `b` instance node → `value` the literal operation bound to it, `kind << 4 | op`, or `NONE`."""
comptime ANSWER_CARRIER: UInt8 = 10
"""`a` signature, `b` type node → `value` the literal kind whose carrier it is, or `NONE`."""
comptime ANSWER_ENTAILS: UInt8 = 11
"""`a` theory, `b`, `c` sort nodes → `flags` bit 0: `b` entails `c` there; `value` the `DSET` of the class relations used."""
comptime ANSWER_KINDS = 11
"""The largest answer kind; a new kind is a format change."""


# ------------------------------------------------------- dependency items (TD1.7)

comptime DEP_DECL: UInt64 = 1
"""A declaration item of a `DSET`."""
comptime DEP_SORT: UInt64 = 2
"""A sort hypothesis, as its sort node."""
comptime DEP_LOCAL: UInt64 = 3
"""A local: a free local of a sequent."""
comptime DEP_HYP: UInt64 = 4
"""A hypothesis, as its assume frame."""
comptime DEP_TVAR: UInt64 = 6
"""A sorted type variable, in a fact's `sorts`."""


def dependency_tag_table(tag: UInt64) -> Int:
    """Give the table a dependency item's row is in, by the item's tag.

    Args:
        tag: The tag, an item's high word.

    Returns:
        `T_DECL` for `DEP_DECL`, `T_LOCAL` for `DEP_LOCAL`, `T_CONTEXT` for `DEP_HYP`, and `T_NODE` otherwise.
    """
    if tag == DEP_DECL:
        return T_DECL
    if tag == DEP_LOCAL:
        return T_LOCAL
    if tag == DEP_HYP:
        return T_CONTEXT
    return T_NODE


# ------------------------------------------------------------ layout operands (TD1.8)


def layout_letter_table(letter: Int) -> Int:
    """Give the table a layout letter references.

    Args:
        letter: The letter's byte.

    Returns:
        `T_PROOF` for `J`, `T_NODE` for `R` and `T`, `T_DECL` for `D`, `T_LOCAL` for `L`, `T_POOL` for `S`,
        `T_CONTEXT` for `C` and `H`, and -1 for a raw value.
    """
    if letter == ord("J"):
        return T_PROOF
    if letter == ord("R") or letter == ord("T"):
        return T_NODE
    if letter == ord("D"):
        return T_DECL
    if letter == ord("L"):
        return T_LOCAL
    if letter == ord("S"):
        return T_POOL
    if letter == ord("C") or letter == ord("H"):
        return T_CONTEXT
    return -1


def operand_tables[dtype: DType](layout: StaticString, ops: List[Scalar[dtype]]) -> List[Int]:
    """Give each operand's table under a layout.

    The operands are not checked against the layout: a count reads the
    operand at its place, operands past the layout's end are raw, and a
    layout longer than the operands stops at their end.

    Parameters:
        dtype: The operands' type.

    Args:
        layout: The layout.
        ops: The operands.

    Returns:
        One entry per operand: its table, or -1 for a raw value, counts and flags included.
    """
    var tables = List[Int](capacity=len(ops))
    var text = layout.as_bytes()
    var at = 0
    var i = 0
    while i < len(text) and at < len(ops):
        var letter = Int(text[i])
        if letter == ord("*") or letter == ord("?"):
            var n = Int(ops[at])
            tables.append(-1)
            at += 1
            var group = i + 1
            var stop = group
            while stop < len(text) and Int(text[stop]) != ord(";"):
                stop += 1
            for _ in range(n):
                for j in range(group, stop):
                    tables.append(layout_letter_table(Int(text[j])))
                    at += 1
            i = stop + 1
            continue
        tables.append(layout_letter_table(letter))
        at += 1
        i += 1
    while len(tables) < len(ops):
        tables.append(-1)
    return tables^


# ------------------------------------------------------------- frames and heads (TD1.7)

comptime ENTRY_NONE: UInt8 = 0
"""A frame without an entry: a rebase."""
comptime ENTRY_FIX: UInt8 = 1
"""A frame that fixes a local."""
comptime ENTRY_ASSUME: UInt8 = 2
"""A frame that assumes a proposition."""

comptime PAYLOAD_NONE: UInt8 = 0
"""A head whose nodes carry no payload."""
comptime PAYLOAD_IMMEDIATE: UInt8 = 1
"""A head whose nodes carry an immediate value."""
comptime PAYLOAD_POOLED: UInt8 = 2
"""A head whose nodes carry a pooled string's id."""


comptime LOCAL_FLAG: UInt8 = 1
"""The `local` head's flag, propagated to every node above."""
comptime TVAR_FLAG: UInt8 = 2
"""The `tvar` head's flag."""

# ---------------------------------------------------------- head kinds (C1.1)

comptime K_BOUND: UInt8 = 0
"""A bound variable."""
comptime K_LOCAL: UInt8 = 1
"""A local."""
comptime K_LAMBDA: UInt8 = 2
"""A λ."""
comptime K_LET: UInt8 = 3
"""A let."""
comptime K_APPLY: UInt8 = 4
"""An application whose function is not a constant."""
comptime K_TVAR: UInt8 = 5
"""A type variable."""
comptime K_CONSTANT: UInt8 = 6
"""A constant's spine."""
comptime K_TYPE_CONSTRUCTOR: UInt8 = 7
"""A type built by a type constructor, the arrow among them."""
comptime K_LITERAL: UInt8 = 8
"""A literal atom."""
comptime K_CLASS: UInt8 = 9
"""A class atom."""
comptime K_FOREIGN: UInt8 = 10
"""A head the kernel has not registered, or a declaration's that names no syntax."""
