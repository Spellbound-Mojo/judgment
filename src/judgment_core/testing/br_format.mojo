"""The interchange format of the bridge-rule gate (KC1.14; sequents page, Definition Q-13).

The expansion generator writes one `Macro` per checked sequent or
declaration row: a bounded list of rule instances of the deduction page
over the unified judgment `E ⊩ φ` (Definition Q-18). The independent
reference checker reads it. This module holds data only: the structs,
the rule and case codes, the bound table, and a textual dump. It imports
nothing, so the generator and the
reference checker share no checking code (G16). Each imports this module
and neither imports the other.

**Terms.** A `TermRef` names a node of the bank, read through `DagView`,
a fresh node of the macro (`fresh_nodes`), or a fresh local of the macro
used as a term (`REF_LOCAL`). A fresh node is raw syntax:
a head of the bank, a payload, and children that are earlier fresh nodes
or bank nodes. It claims no canonical form, and the reference certifies
and normalizes it itself. Types and terms are both nodes, as in the bank.

**Locals.** A `LocalRef` is a local of the bank (its `LocalId`) or a fresh
local of the macro, `fresh_locals[k]`, given by its type. A fresh local
has no bank row. The reference names it within its own arena. As a term,
anywhere a `TermRef` goes (a fresh node's child included), it is
`TermRef(REF_LOCAL, k)`. A fresh node of the bank's local head always
names a bank local by its `LOCAL` row id.

**Entries.** An `EntryRef` is a local or a hypothesis proposition. An
entry set is a list of entries. Order and repetition carry no meaning, and
the reference compares entry sets as sets.

**Judgments.** A `JRef` is the judgment of an earlier step of the same
macro (`STEP`, index below the citing step) or of a premise row (`ROW`,
its `ProofId`, as the citing row's operands name it). A premise row is read as its stored
`E(s) ⊩ φ` (a sequent row) or as its claim (a natural-deduction row,
Definition LC-21(2)). It is never re-expanded.

**Claims.** Each step carries the generator's expectation of its
judgment. A claim is untrusted: the reference computes each step's
judgment from the rule, the premises and the operands, and only compares
it with the claim, so a mismatch shows which side is wrong.

**Operand layouts**, by rule (`terms`, `entries`, `premises`):

| Rule | premises | terms | entries |
|---|---|---|---|
| `HYP` | none | the proposition | the entry set it is read in |
| `USE` | none | type arguments, then term arguments | the entry set; `decls` = [the declaration, its part number (Definition Q-17), the number of type arguments]; no type arguments means at the declaration's own parameters |
| `TRUE_I` | none | none | the entry set |
| `FALSE_E` | one | the concluded proposition | none |
| `IMP_I` | one | the discharged proposition | none |
| `IMP_E` | two: the implication, the antecedent | none | none |
| `AND_I`, `AND_E1`, `AND_E2` | two, one, one | none | none |
| `OR_I1`, `OR_I2` | one | the other disjunct | none |
| `OR_E` | three | none | none |
| `FORALL_I`, `XI` | one | none | the generalized local, alone |
| `FORALL_E` | one | the instance term | none |
| `REFL` | none | the term | the entry set |
| `SYM`, `TRANS`, `CONG` | one, two, two or more | none | none |
| `SUBST` | two: the equation, the instance at its left side | the motive | none |
| `CONV` | one | the target proposition | none; the unfolding set is `decls` |
| `WEAK_E` | one | none | the target entry set |
| `TRANSPORT` | the judgment moved | the images of its locals, in increasing local order | the target entry set; each hypothesis of the premise maps to its image, which must be an entry of the target |
| `INST_TYPE` | one | pairs (type variable, type) | the target entry set (the renamed locals and instantiated hypotheses) |
| `OF_CLASS` | none | the type | the entry set; the class is `decl` |
| `UNCONSTRAIN` | one | the sorted type variable | none |

A fresh local the macro introduces appears as a local entry in the target
of the `WEAK_E` that brings it in.

**The final obligation** (the reference's): the last step's judgment is
the row's `E(s) ⊩ φ`, compared by identity, with `E(s)` read from the
row's stored free locals and hypothesis set and `φ` its stored
conclusion. Its records satisfy Theorem Q-25: declarations within the
row's, home within the row's, and each sort hypothesis in the row's or
redundant for it. The step count is at most `bound(line, peel)`.
"""
# The proof-node kind codes of TD1.8 that the cases name (termbank.dag's `kinds.mojo` holds the same values).
comptime _REFL: UInt8 = 0x00
comptime _SYM: UInt8 = 0x01
comptime _TRANS: UInt8 = 0x02
comptime _APP_THM: UInt8 = 0x03
comptime _ABS_THM: UInt8 = 0x04
comptime _BETA_CONV: UInt8 = 0x05
comptime _ASSUME: UInt8 = 0x06
comptime _EQ_MP: UInt8 = 0x07
comptime _DEDUCT_ANTISYM: UInt8 = 0x08
comptime _PROVE_HYP: UInt8 = 0x09
comptime _SUBST: UInt8 = 0x0A
comptime _AXIOM: UInt8 = 0x10
comptime _THM: UInt8 = 0x11
comptime _OF_CLASS_KIND: UInt8 = 0x17
comptime _LIFT: UInt8 = 0x20

# ------------------------------------------------------------------------------------------------- rule codes

comptime BR_HYP: UInt8 = 1
"""(Hyp)."""
comptime BR_USE: UInt8 = 2
"""(Use), with K1.8's term arguments."""
comptime BR_TRUE_I: UInt8 = 3
"""(⊤I)."""
comptime BR_FALSE_E: UInt8 = 4
"""(⊥E)."""
comptime BR_IMP_I: UInt8 = 5
"""(→I)."""
comptime BR_IMP_E: UInt8 = 6
"""(→E)."""
comptime BR_AND_I: UInt8 = 7
"""(∧I)."""
comptime BR_AND_E1: UInt8 = 8
"""(∧E₁)."""
comptime BR_AND_E2: UInt8 = 9
"""(∧E₂)."""
comptime BR_OR_I1: UInt8 = 10
"""(∨I₁)."""
comptime BR_OR_I2: UInt8 = 11
"""(∨I₂)."""
comptime BR_OR_E: UInt8 = 12
"""(∨E)."""
comptime BR_FORALL_I: UInt8 = 13
"""(∀I)."""
comptime BR_FORALL_E: UInt8 = 14
"""(∀E)."""
comptime BR_REFL: UInt8 = 15
"""(Refl)."""
comptime BR_SYM: UInt8 = 16
"""(Sym)."""
comptime BR_TRANS: UInt8 = 17
"""(Trans)."""
comptime BR_CONG: UInt8 = 18
"""(Cong)."""
comptime BR_XI: UInt8 = 19
"""(ξ)."""
comptime BR_SUBST: UInt8 = 20
"""(Subst)."""
comptime BR_CONV: UInt8 = 21
"""(Conv)."""
comptime BR_WEAK_E: UInt8 = 22
"""(Weak), by inclusion of entries."""
comptime BR_TRANSPORT: UInt8 = 23
"""(Transport)."""
comptime BR_INST_TYPE: UInt8 = 24
"""(InstType)."""
comptime BR_OF_CLASS: UInt8 = 25
"""`of_class` (Definition Y-14)."""
comptime BR_UNCONSTRAIN: UInt8 = 26
"""`unconstrain` (Definition Y-14)."""


# ------------------------------------------------------------------------------------------------- cases

comptime CASE_REFL: UInt8 = 1
"""`refl`, `betaConv`: (Refl)."""
comptime CASE_ASSUME: UInt8 = 2
"""`assume`: (Hyp)."""
comptime CASE_SYM: UInt8 = 3
"""`sym` of an equation."""
comptime CASE_SYM_TRUE: UInt8 = 4
"""`sym` of `True`."""
comptime CASE_SYM_FALSE: UInt8 = 5
"""`sym` of `False`."""
comptime CASE_TRANS: UInt8 = 6
"""`trans` of two equations."""
comptime CASE_TRANS_TRUE: UInt8 = 7
"""`trans` with a `True` premise."""
comptime CASE_TRANS_FALSE: UInt8 = 8
"""`trans` with a `False` premise."""
comptime CASE_APP: UInt8 = 9
"""`appThm` of two equations."""
comptime CASE_APP_TRUE: UInt8 = 10
"""`appThm` with a `True` second premise and its operand."""
comptime CASE_APP_FALSE: UInt8 = 11
"""`appThm` with a `False` second premise."""
comptime CASE_ABS: UInt8 = 12
"""`absThm` of an equation."""
comptime CASE_ABS_TRUE: UInt8 = 13
"""`absThm` of `True`."""
comptime CASE_ABS_FALSE: UInt8 = 14
"""`absThm` of `False`: the abstractions' equation."""
comptime CASE_EQ_MP: UInt8 = 15
"""`eqMp` of an equation."""
comptime CASE_EQ_MP_TRUE: UInt8 = 16
"""`eqMp` with a `True` first premise."""
comptime CASE_EQ_MP_FALSE: UInt8 = 17
"""`eqMp` with a `False` first premise."""
comptime CASE_DEDUCT: UInt8 = 18
"""`deductAntisym`."""
comptime CASE_PROVE_HYP: UInt8 = 19
"""`proveHyp`."""
comptime CASE_SUBST: UInt8 = 20
"""`inst` with no type substitution: (Transport)."""
comptime CASE_INST: UInt8 = 21
"""`inst` with a type substitution: (InstType), (Transport)."""
comptime CASE_USE: UInt8 = 22
"""`use`, and the declaration kinds read as it (Definition Q-17)."""
comptime CASE_OF_CLASS: UInt8 = 23
"""`ofClass`, and the declaration kind read as it."""
comptime CASE_LIFT: UInt8 = 24
"""LIFT: (Transport)."""
comptime CASES: UInt8 = 24
"""The largest case code."""


def bound(line: UInt8, peel: Int) -> Int:
    """The most rule instances a row of case `line` expands to (Definition Q-13).

    Args:
        line: The row's case.
        peel: For `CASE_USE`, the antecedents the row peels, `|Γ|`; ignored otherwise.

    Returns:
        The bound, or -1 for an unknown case.
    """
    if line == CASE_REFL or line == CASE_ASSUME or line == CASE_SYM_TRUE or line == CASE_TRANS_TRUE:
        return 1
    if line == CASE_ABS_TRUE or line == CASE_EQ_MP_TRUE or line == CASE_SUBST or line == CASE_OF_CLASS:
        return 1
    if line == CASE_LIFT:
        return 1
    if line == CASE_SYM or line == CASE_SYM_FALSE or line == CASE_TRANS_FALSE or line == CASE_APP_FALSE:
        return 2
    if line == CASE_EQ_MP_FALSE or line == CASE_INST:
        return 2
    if line == CASE_TRANS or line == CASE_APP or line == CASE_APP_TRUE or line == CASE_ABS or line == CASE_EQ_MP:
        return 3
    if line == CASE_PROVE_HYP:
        return 4
    if line == CASE_DEDUCT:
        return 9
    if line == CASE_ABS_FALSE:
        return 8
    if line == CASE_USE:
        return 1 + 2 * peel
    return -1


def case_fits(line: UInt8, row_rule: UInt8) -> Bool:
    """Whether a row of TD1.8 kind `row_rule` may have case `line` (the reference's check of the generator's claim).

    Args:
        line: The claimed case.
        row_rule: The row's kind code (TD1.8).

    Returns:
        Whether the pair is one of Definition Q-13's lines.
    """
    if line == CASE_REFL:
        return row_rule == _REFL or row_rule == _BETA_CONV
    if line == CASE_ASSUME:
        return row_rule == _ASSUME
    if line >= CASE_SYM and line <= CASE_SYM_FALSE:
        return row_rule == _SYM
    if line >= CASE_TRANS and line <= CASE_TRANS_FALSE:
        return row_rule == _TRANS
    if line >= CASE_APP and line <= CASE_APP_FALSE:
        return row_rule == _APP_THM
    if line >= CASE_ABS and line <= CASE_ABS_FALSE:
        return row_rule == _ABS_THM
    if line >= CASE_EQ_MP and line <= CASE_EQ_MP_FALSE:
        return row_rule == _EQ_MP
    if line == CASE_DEDUCT:
        return row_rule == _DEDUCT_ANTISYM
    if line == CASE_PROVE_HYP:
        return row_rule == _PROVE_HYP
    if line == CASE_SUBST or line == CASE_INST:
        return row_rule == _SUBST
    if line == CASE_LIFT:
        return row_rule == _LIFT
    if line == CASE_USE:
        # axiom, thm, the definitional kinds, instance and classRelation (Definition Q-17); not ofClass (0x17).
        return row_rule == _AXIOM or row_rule == _THM or (row_rule >= 0x12 and row_rule <= 0x19 and row_rule != _OF_CLASS_KIND)
    if line == CASE_OF_CLASS:
        return row_rule == _OF_CLASS_KIND
    return False


# ------------------------------------------------------------------------------------------------- data

comptime REF_BANK: UInt8 = 0
"""A node, or a local, of the bank."""
comptime REF_FRESH: UInt8 = 1
"""A fresh node, or a fresh local, of the macro."""
comptime REF_LOCAL: UInt8 = 2
"""In a `TermRef` only: a fresh local of the macro as a term, `fresh_locals[index]`."""


@fieldwise_init
struct TermRef(Equatable, ImplicitlyCopyable, Movable):
    """A term or type: a bank node, a fresh node of the macro, or a fresh local of the macro as a term."""

    var kind: UInt8
    """`REF_BANK`, `REF_FRESH` or `REF_LOCAL`."""
    var index: UInt32
    """The bank's `NodeId`, the index into `Macro.fresh_nodes`, or the index into `Macro.fresh_locals`."""

    @staticmethod
    def bank(id: UInt32) -> TermRef:
        """A bank node.

        Args:
            id: Its `NodeId` index.

        Returns:
            The reference.
        """
        return TermRef(REF_BANK, id)

    @staticmethod
    def fresh(k: Int) -> TermRef:
        """A fresh node of the macro.

        Args:
            k: Its index in `fresh_nodes`.

        Returns:
            The reference.
        """
        return TermRef(REF_FRESH, UInt32(k))


@fieldwise_init
struct RawNode(Copyable, Movable):
    """A fresh node: raw syntax, in the bank's node encoding (TD1.2). The reference certifies it."""

    var head: UInt32
    """A head of the bank (`HeadId` index)."""
    var payload: UInt64
    """The payload, as the head's payload kind reads it."""
    var children: List[TermRef]
    """Its children, each a bank node or an earlier fresh node."""


@fieldwise_init
struct LocalRef(Equatable, ImplicitlyCopyable, Movable):
    """A local: one of the bank, or a fresh local of the macro."""

    var kind: UInt8
    """`REF_BANK` or `REF_FRESH`."""
    var index: UInt32
    """The bank's `LocalId` index, or the index into `Macro.fresh_locals`."""


comptime ENTRY_LOCAL: UInt8 = 0
"""A local entry."""
comptime ENTRY_HYP: UInt8 = 1
"""A hypothesis entry: a proposition."""


@fieldwise_init
struct EntryRef(ImplicitlyCopyable, Movable):
    """An entry of an entry set."""

    var kind: UInt8
    """`ENTRY_LOCAL` or `ENTRY_HYP`."""
    var local: LocalRef
    """The local, for `ENTRY_LOCAL`."""
    var prop: TermRef
    """The proposition, for `ENTRY_HYP`."""

    @staticmethod
    def of_local(l: LocalRef) -> EntryRef:
        """A local entry.

        Args:
            l: The local.

        Returns:
            The entry.
        """
        return EntryRef(ENTRY_LOCAL, l, TermRef(REF_BANK, 0))

    @staticmethod
    def of_hyp(p: TermRef) -> EntryRef:
        """A hypothesis entry.

        Args:
            p: The proposition.

        Returns:
            The entry.
        """
        return EntryRef(ENTRY_HYP, LocalRef(REF_BANK, 0), p)


comptime J_STEP: UInt8 = 0
"""An earlier step of the macro."""
comptime J_ROW: UInt8 = 1
"""A premise row, by sequence number."""


@fieldwise_init
struct JRef(ImplicitlyCopyable, Movable):
    """A judgment a step cites."""

    var kind: UInt8
    """`J_STEP` or `J_ROW`."""
    var index: UInt64
    """The step's index, or the premise row's `ProofId` index."""


@fieldwise_init
struct Claim(Copyable, Movable):
    """The generator's expectation of a step's judgment: untrusted, compared only."""

    var entries: List[EntryRef]
    """The entry set."""
    var conclusion: TermRef
    """The proposition."""


@fieldwise_init
struct Step(Copyable, Movable):
    """One rule instance."""

    var rule: UInt8
    """A `BR_*` code."""
    var premises: List[JRef]
    """Its premises, in the rule's layout."""
    var terms: List[TermRef]
    """Its term and type operands, in the rule's layout."""
    var entries: List[EntryRef]
    """Its entry operands, in the rule's layout."""
    var decls: List[UInt32]
    """Its declaration operands (`USE`'s declaration, `OF_CLASS`'s class, `CONV`'s unfolding set), `DeclId` indices."""
    var claim: Claim
    """The judgment the generator expects."""


struct Macro(Movable):
    """A row's expansion (Definition Q-13)."""

    var row: UInt64
    """The row's sequence number."""
    var line: UInt8
    """Its case: a `CASE_*` line of Definition Q-13."""
    var peel: Int
    """For `CASE_USE`, the antecedents peeled; 0 otherwise."""
    var fresh_nodes: List[RawNode]
    """Fresh types and terms, children before parents."""
    var fresh_locals: List[TermRef]
    """Fresh locals, by type."""
    var steps: List[Step]
    """The rule instances, in order."""

    def __init__(out self, row: UInt64, line: UInt8):
        """An empty expansion of a row.

        Args:
            row: The row's sequence number.
            line: Its case.
        """
        self.row = row
        self.line = line
        self.peel = 0
        self.fresh_nodes = List[RawNode]()
        self.fresh_locals = List[TermRef]()
        self.steps = List[Step]()


# ------------------------------------------------------------------------------------------------- dump


def _term(t: TermRef) -> String:
    if t.kind == REF_LOCAL:
        return String("v", t.index)
    return String("n", t.index) if t.kind == REF_BANK else String("f", t.index)


def _local(l: LocalRef) -> String:
    return String("l", l.index) if l.kind == REF_BANK else String("v", l.index)


def _entries(es: List[EntryRef]) -> String:
    var out = String("{")
    for i in range(len(es)):
        if i > 0:
            out += ", "
        out += _local(es[i].local) if es[i].kind == ENTRY_LOCAL else String("h:", _term(es[i].prop))
    return out + "}"


def dump(m: Macro) -> String:
    """A macro as text, one item per line, for failure reports.

    Args:
        m: The macro.

    Returns:
        The text.
    """
    var out = String("row ", m.row, " case ", Int(m.line), " peel ", m.peel, "\n")
    for k in range(len(m.fresh_nodes)):
        out += String("  f", k, " = head ", m.fresh_nodes[k].head, " payload ", m.fresh_nodes[k].payload, " (")
        for c in range(len(m.fresh_nodes[k].children)):
            if c > 0:
                out += " "
            out += _term(m.fresh_nodes[k].children[c])
        out += ")\n"
    for k in range(len(m.fresh_locals)):
        out += String("  v", k, " : ", _term(m.fresh_locals[k]), "\n")
    for i in range(len(m.steps)):
        ref s = m.steps[i]
        out += String("  ", i, ": rule ", Int(s.rule), " [")
        for p in range(len(s.premises)):
            if p > 0:
                out += " "
            out += String("s", s.premises[p].index) if s.premises[p].kind == J_STEP else String("r", s.premises[p].index)
        out += "] terms ("
        for t in range(len(s.terms)):
            if t > 0:
                out += " "
            out += _term(s.terms[t])
        out += String(") entries ", _entries(s.entries), " decls (")
        for d in range(len(s.decls)):
            if d > 0:
                out += " "
            out += String(s.decls[d])
        out += String(") ⊢ ", _entries(s.claim.entries), " ⊩ ", _term(s.claim.conclusion), "\n")
    return out
