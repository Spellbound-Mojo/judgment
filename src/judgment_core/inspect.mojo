"""The kernel's value types.

These are plain values that clients pass to the kernel or read from it:
the names of the logic core's declarations, the operations and laws of
literal kinds, and the rules of proof nodes.
"""
from std.collections import Array as InlineArray


@fieldwise_init
struct CoreName(Equatable, ImplicitlyCopyable, Writable):
    """A declaration of the logic core."""

    var code: UInt8
    """The declaration's position in the logic core."""

    comptime PROP = CoreName(0)
    """`core.Prop`, the type constructor of propositions."""
    comptime TRUE = CoreName(1)
    """`core.True: Prop`."""
    comptime FALSE = CoreName(2)
    """`core.False: Prop`."""
    comptime AND = CoreName(3)
    """`core.and: Prop → Prop → Prop`."""
    comptime OR = CoreName(4)
    """`core.or: Prop → Prop → Prop`."""
    comptime IMP = CoreName(5)
    """`core.imp: Prop → Prop → Prop`."""
    comptime FORALL = CoreName(6)
    """`core.forall[α]: (α → Prop) → Prop`."""
    comptime EQ = CoreName(7)
    """`core.eq[α]: α → α → Prop`, the kernel equality."""
    comptime NOT = CoreName(8)
    """`core.not:= λP. imp(P, False)`, transparent."""
    comptime IFF = CoreName(9)
    """`core.iff:= λP Q. and(imp(P, Q), imp(Q, P))`, transparent."""
    comptime EXISTS = CoreName(10)
    """`core.exists[α]:= λP. forall[Prop](λQ. imp(forall[α](λx. imp(P(x), Q)), Q))`, transparent."""
    comptime PROPEXT = CoreName(11)
    """`core.propext: ∀P Q:Prop. imp(imp(P, Q), imp(imp(Q, P), eq[Prop](P, Q)))`, the axiom of propositional extensionality."""
    comptime ITSELF = CoreName(12)
    """`core.itself`, the type constructor of arity 1 whose predicates are properties of types (Definition Y-7, K2.8)."""
    comptime TYPE = CoreName(13)
    """`core.TYPE[α]: itself(α)` (Definition Y-7, K2.8)."""
    comptime ARROW = CoreName(14)
    """`core.arrow`, the intrinsic binary function constructor with its existing structural head."""

    comptime COUNT = 15
    """How many declarations the logic core has."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two names.

        Args:
            other: The name to compare with.

        Returns:
            True when they name the same declaration.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the declaration's qualified name.

        Args:
            writer: The writer to write to.
        """
        writer.write(core_name(Int(self.code)))


comptime _CORE_NAMED = 14
"""The number of logic-core positions before `core.arrow`."""
comptime _CORE_NAMES: InlineArray[StaticString, _CORE_NAMED] = [
    "core.Prop", "core.True", "core.False", "core.and", "core.or", "core.imp", "core.forall",
    "core.eq", "core.not", "core.iff", "core.exists", "core.propext", "core.itself", "core.TYPE",
]
"""The logic-core declaration names by position; every other position names `core.arrow`."""


def core_name(code: Int) -> String:
    """Give a logic-core declaration's qualified name.

    Args:
        code: The declaration's position.

    Returns:
        Its name, such as `core.Prop`.
    """
    if code < 0 or code >= _CORE_NAMED:
        return "core.arrow"
    return materialize[_CORE_NAMES]()[code]


@fieldwise_init
struct LiteralOp(Equatable, ImplicitlyCopyable, Writable):
    """An operation a literal kind binds."""

    var code: UInt8
    """The operation's number; compare with `==`."""

    comptime ZERO = LiteralOp(0)
    """The value 0."""
    comptime ONE = LiteralOp(1)
    """The value 1."""
    comptime ADD = LiteralOp(2)
    """Addition."""
    comptime MUL = LiteralOp(3)
    """Multiplication."""
    comptime NEG = LiteralOp(4)
    """Negation."""
    comptime INV = LiteralOp(5)
    """Inverse."""
    comptime POW = LiteralOp(6)
    """Power."""
    comptime EXPONENT = LiteralOp(7)
    """The predicate of integer exponents."""
    comptime LT = LiteralOp(8)
    """Strict order."""
    comptime LE = LiteralOp(9)
    """Order."""
    comptime INDET = LiteralOp(10)
    """The indeterminates of a polynomial kind, from its base kind's integers."""
    comptime COEFF = LiteralOp(11)
    """The constant polynomials, from its base kind's values."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two operations.

        Args:
            other: The operation to compare with.

        Returns:
            True when they are the same.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the operation's name.

        Args:
            writer: The writer to write to.
        """
        var names: List[StaticString] = ["ZERO", "ONE", "ADD", "MUL", "NEG", "INV", "POW", "EXPONENT", "LT", "LE", "INDET", "COEFF"]
        writer.write(names[Int(self.code)] if Int(self.code) < len(names) else "UNKNOWN")


@fieldwise_init
struct LiteralLaw(Equatable, ImplicitlyCopyable, Writable):
    """A literal law of Definition C-5, or of Definition C-5P for a polynomial kind, that a literal kind cites."""

    var family: UInt8
    """0 for R (ring), 1 for O (order), 2 for F (field), 3 for E (exponent), 4 for P (power), 5 for Q (polynomial)."""
    var number: UInt8
    """The law's number within its family, from 1."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two laws.

        Args:
            other: The law to compare with.

        Returns:
            True when they are the same law.
        """
        return self.family == other.family and self.number == other.number

    def write_to(self, mut writer: Some[Writer]):
        """Write the law's name, such as `R3`.

        Args:
            writer: The writer to write to.
        """
        var families: List[StaticString] = ["R", "O", "F", "E", "P", "Q"]
        writer.write(families[Int(self.family)] if Int(self.family) < len(families) else "?", self.number)


@fieldwise_init
struct RuleTag(Equatable, ImplicitlyCopyable, Writable):
    """The rule of a proof node: one per method of K1.8, and `EXPORT`, `LIFT`, `SEALED`."""

    var code: UInt8
    """The tag's number; compare with `==`."""

    comptime HYPOTHESIS = RuleTag(0)
    """`hypothesis(Γ, h)`: operands Context, Hyp."""
    comptime USE = RuleTag(1)
    """`use(Γ, d, τ̄, t̄)`: Context, Decl, Count, Type…, Count, Term…."""
    comptime TRUTH = RuleTag(2)
    """`truth(Γ)`: Context."""
    comptime IMP_INTRO = RuleTag(3)
    """`imp_intro(h, p)`: Hyp, Judgment."""
    comptime IMP_ELIM = RuleTag(4)
    """`imp_elim(p, q)`: Judgment, Judgment."""
    comptime AND_INTRO = RuleTag(5)
    """`and_intro(p, q)`: Judgment, Judgment."""
    comptime AND_LEFT = RuleTag(6)
    """`and_left(p)`: Judgment."""
    comptime AND_RIGHT = RuleTag(7)
    """`and_right(p)`: Judgment."""
    comptime OR_LEFT = RuleTag(8)
    """`or_left(p, B)`: Judgment, Term."""
    comptime OR_RIGHT = RuleTag(9)
    """`or_right(A, p)`: Term, Judgment."""
    comptime OR_ELIM = RuleTag(10)
    """`or_elim(d, l, r)`: Judgment, Judgment, Judgment."""
    comptime FALSE_ELIM = RuleTag(11)
    """`false_elim(p, Q)`: Judgment, Term."""
    comptime FORALL_INTRO = RuleTag(12)
    """`forall_intro(x, p)`: Local, Judgment."""
    comptime FORALL_ELIM = RuleTag(13)
    """`forall_elim(p, t)`: Judgment, Term."""
    comptime EQ_REFL = RuleTag(14)
    """`eq_refl(Γ, t)`: Context, Term."""
    comptime EQ_SYM = RuleTag(15)
    """`eq_sym(p)`: Judgment."""
    comptime EQ_TRANS = RuleTag(16)
    """`eq_trans(p, q)`: Judgment, Judgment."""
    comptime EQ_APPLY = RuleTag(17)
    """`eq_apply(p, q̄)`: Judgment, Count, Judgment…."""
    comptime EQ_ABSTRACT = RuleTag(18)
    """`eq_abstract(x, p)`: Local, Judgment."""
    comptime EQ_SUBST = RuleTag(19)
    """`eq_subst(P, p, q)`: Term, Judgment, Judgment."""
    comptime CONVERT = RuleTag(20)
    """`convert(p, Q, U)`: Judgment, Term, Count, Decl…."""
    comptime TRANSPORT = RuleTag(21)
    """`transport(p, m)`: Judgment, Context, Count, (Local, Term)…, Count, (Hyp, Judgment)…."""
    comptime CERTIFICATE = RuleTag(22)
    """A certificate step; no checker is implemented."""
    comptime EXPORT = RuleTag(23)
    """`export(p, outer)`: Judgment, Context."""
    comptime LIFT = RuleTag(24)
    """A premise lifted to a larger canonical signature: Judgment."""
    comptime SEALED = RuleTag(25)
    """The leaf of a judgment whose proof is not kept: no operands."""
    comptime OF_CLASS = RuleTag(26)
    """`of_class(Γ, τ, c)`: Context, Type, Decl (Definition Y-14, K2.8)."""
    comptime UNCONSTRAIN = RuleTag(27)
    """`unconstrain(p, α)`: Judgment, Type (Definition Y-14, K2.8)."""

    comptime COUNT = 28
    """How many tags there are."""

    def __eq__(self, other: Self) -> Bool:
        """Compare two tags.

        Args:
            other: The tag to compare with.

        Returns:
            True when they are the same.
        """
        return self.code == other.code

    def write_to(self, mut writer: Some[Writer]):
        """Write the tag's name.

        Args:
            writer: The writer to write to.
        """
        var names: List[StaticString] = [
            "HYPOTHESIS", "USE", "TRUTH", "IMP_INTRO", "IMP_ELIM", "AND_INTRO", "AND_LEFT", "AND_RIGHT", "OR_LEFT",
            "OR_RIGHT", "OR_ELIM", "FALSE_ELIM", "FORALL_INTRO", "FORALL_ELIM", "EQ_REFL", "EQ_SYM", "EQ_TRANS",
            "EQ_APPLY", "EQ_ABSTRACT", "EQ_SUBST", "CONVERT", "TRANSPORT", "CERTIFICATE", "EXPORT", "LIFT", "SEALED",
            "OF_CLASS", "UNCONSTRAIN",
        ]
        writer.write(names[Int(self.code)] if Int(self.code) < len(names) else "UNKNOWN")
