"""Untrusted recipe data and bounded closedness over the bank session's fact graph.

`Recipe`, `RecipeStep`, `Operand`, `FactTable`, `ExpanderRegistry` and `EngineRegistry` (exported) work over a
`Session`. A persisted recipe maps onto the data model form by form: seven step forms (rule, theorem, cite,
stored, derived, certificate, search), in fixed order and codes, and ten operand kinds, in fixed order and codes. A
term is a `Expr`, a type a `TypeExpr`, a checked judgment a `Step`; a local, a hypothesis and a context are each
a `Frame` (a fix frame stands for its variable, an assume frame for its hypothesis, any frame for a context); a
declaration operand (`DECL`) is a `Fact` (a theorem, an axiom, a law), and a declaration list (`DECLS`, which only
conversion reads) is the defined constants to unfold, as `Expr`s.

A recipe is not evidence. Ownership is one session (`WRONG_KERNEL` otherwise); a handle's liveness is its own check
(`KERNEL` for a stale one). Closedness walks cited facts iteratively with cycle colours, charging a caller's
`Budget` (G3); registries record each expander's determinism and an optional version, which persistent execution
requires.
"""
from .errors import _charge as _charge_work

from std.collections import Dict
from std.memory import ArcPointer
from fp.adt import Cases, Choice, Data, Value
from judgment_core import RuleTag
from termbank import Budget
from termbank.dag import NONE

from .errors import LibError, LibErrorKind
from ._ws_state import _DagState
from ._ws_rows import TypeExpr, _same
from ._ws_handles import Class, Expr, Fact, Frame, Step
from .ws_session import Session


comptime _charge = _charge_work["recipe work: ", True]


@fieldwise_init
struct RecipeStepRef(ImplicitlyCopyable):
    """Name an earlier step in the same recipe; consumers validate its index."""

    var index: Int
    """The zero-based step position."""


@fieldwise_init
struct FactId(ImplicitlyCopyable):
    """Name a provisional fact in its originating session's `FactTable`."""

    var index: Int
    """The table-local slot; meaningful only with that fact table."""


@fieldwise_init
struct TermArg(ImplicitlyCopyable):
    """A `Operand` holding an expression."""

    var term: Expr
    """The handle; its owner and liveness are validated when the recipe is consumed."""


@fieldwise_init
struct TypeArg(ImplicitlyCopyable):
    """A `Operand` holding a type."""

    var type: TypeExpr
    """The handle; its owner and liveness are validated when the recipe is consumed."""


@fieldwise_init
struct DeclArg(ImplicitlyCopyable):
    """A `Operand` holding a fact: a theorem, an axiom or a law."""

    var fact: Fact
    """The handle; its owner and liveness are validated when the recipe is consumed."""


@fieldwise_init
struct LocalArg(ImplicitlyCopyable):
    """A `Operand` holding a fix frame, which stands for its variable."""

    var frame: Frame
    """The handle; its owner, liveness and kind are validated when the recipe is consumed."""


@fieldwise_init
struct HypArg(ImplicitlyCopyable):
    """A `Operand` holding an assume frame, which stands for its hypothesis."""

    var frame: Frame
    """The handle; its owner, liveness and kind are validated when the recipe is consumed."""


@fieldwise_init
struct ContextArg(ImplicitlyCopyable):
    """A `Operand` holding a frame as a context."""

    var frame: Frame
    """The handle; its owner and liveness are validated when the recipe is consumed."""


@fieldwise_init
struct DeclList(Copyable):
    """A `Operand` holding the defined constants a conversion unfolds."""

    var constants: List[Expr]
    """The constants, as expressions whose type arguments are ignored; validated when the recipe is consumed."""


@fieldwise_init
struct TermPath(Copyable):
    """A `Operand` holding one path through a term's argument slots, for derived rules."""

    var path: List[Int]
    """Argument indices; an empty path selects the whole term."""


@fieldwise_init
struct TermPaths(Copyable):
    """A `Operand` holding several nonoverlapping paths, for derived rewriting."""

    var paths: List[List[Int]]
    """Paths in the original term, checked on expansion."""


struct RecipeOperandForm(Data):
    """The forms of a `Operand`: a closed sum, in operand-code order."""

    comptime Layer[R: Value] = Cases[RecipeStepRef, TermArg, TypeArg, DeclArg, LocalArg, HypArg,
                                     ContextArg, DeclList, TermPath, TermPaths]
    """The constructors, in operand-code order.

    Parameters:
        R: The recursive position, unused: the type is not recursive.
    """


trait OperandVisitor:
    """A read of a recipe operand that tells its forms apart: one method per form, all required.

    The compiler admits a visitor only when it implements every method, so a
    read cannot omit a form; `visit_operand` runs it.
    """

    comptime Out: Movable & Deinitable
    """What each method returns."""
    comptime Err: Movable & Deinitable
    """What each method raises; `Never` for a read that does not raise."""

    def step(mut self, form: RecipeStepRef) raises Self.Err -> Self.Out:
        """Handle an earlier step.

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def term(mut self, form: TermArg) raises Self.Err -> Self.Out:
        """Handle a term.

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def type_(mut self, form: TypeArg) raises Self.Err -> Self.Out:
        """Handle a type.

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def decl(mut self, form: DeclArg) raises Self.Err -> Self.Out:
        """Handle a fact (the declaration operand).

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def local(mut self, form: LocalArg) raises Self.Err -> Self.Out:
        """Handle a fix frame (the local operand).

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def hyp(mut self, form: HypArg) raises Self.Err -> Self.Out:
        """Handle an assume frame (the hypothesis operand).

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def context(mut self, form: ContextArg) raises Self.Err -> Self.Out:
        """Handle a context.

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def decls(mut self, form: DeclList) raises Self.Err -> Self.Out:
        """Handle the defined constants a conversion unfolds.

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def position(mut self, form: TermPath) raises Self.Err -> Self.Out:
        """Handle one path through canonical term arguments.

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...

    def positions(mut self, form: TermPaths) raises Self.Err -> Self.Out:
        """Handle several nonoverlapping paths.

        Args:
            form: Its fields.

        Returns:
            The visitor's result.

        Raises:
            Whatever the visitor raises.
        """
        ...


@always_inline
def visit_operand[V: OperandVisitor](operand: Operand, mut visitor: V) raises V.Err -> V.Out:
    """Dispatch a recipe operand to a typed visitor.

    The arms test the forms in their declaration order, which compile-time
    assertions fix, so the last form needs no test and no form reaches
    another's method.

    Parameters:
        V: Visitor implementing `OperandVisitor`.

    Args:
        operand: Operand to inspect.
        visitor: Visitor receiving the unpacked variant.

    Returns:
        Visitor result.

    Raises:
        V.Err: Propagated from the visitor.
    """
    comptime L = Choice[RecipeOperandForm].Layer
    comptime assert L.count == 10, "a new form needs a dispatch arm and a method in every visitor"
    comptime assert L.Case[0] == RecipeStepRef and L.Case[1] == TermArg and L.Case[2] == TypeArg and L.Case[3] == DeclArg and L.Case[4] == LocalArg, "the arms follow the forms' order"
    comptime assert L.Case[5] == HypArg and L.Case[6] == ContextArg and L.Case[7] == DeclList and L.Case[8] == TermPath and L.Case[9] == TermPaths, "the arms follow the forms' order"
    ref form = operand._data
    if form.isa[RecipeStepRef]():
        return visitor.step(form[RecipeStepRef])
    if form.isa[TermArg]():
        return visitor.term(form[TermArg])
    if form.isa[TypeArg]():
        return visitor.type_(form[TypeArg])
    if form.isa[DeclArg]():
        return visitor.decl(form[DeclArg])
    if form.isa[LocalArg]():
        return visitor.local(form[LocalArg])
    if form.isa[HypArg]():
        return visitor.hyp(form[HypArg])
    if form.isa[ContextArg]():
        return visitor.context(form[ContextArg])
    if form.isa[DeclList]():
        return visitor.decls(form[DeclList])
    if form.isa[TermPath]():
        return visitor.position(form[TermPath])
    # The asserts above leave this form only.
    return visitor.positions(form[TermPaths])


def _form[C: AnyType, F: Data](ref v: Choice[F], what: StaticString) raises LibError -> ref[v._value] C:
    # Borrow the `C` form, or raise `SHAPE` with "Expected " and `what`.
    if not v.isa[C]():
        raise LibError(LibErrorKind.SHAPE, String("Expected ", what))
    return v[C]


@fieldwise_init
struct Operand(Copyable):
    """Carry one operand; handle ownership is validated by recipe consumers."""

    var _data: Choice[RecipeOperandForm]
    comptime STEP = UInt8(0)
    """The step operand tag."""
    comptime TERM = UInt8(1)
    """The term operand tag."""
    comptime TYPE = UInt8(2)
    """The type operand tag."""
    comptime DECL = UInt8(3)
    """The fact (declaration) operand tag."""
    comptime LOCAL = UInt8(4)
    """The fix-frame (local) operand tag."""
    comptime HYP = UInt8(5)
    """The assume-frame (hypothesis) operand tag."""
    comptime CONTEXT = UInt8(6)
    """The frame (context) operand tag."""
    comptime DECLS = UInt8(7)
    """The constants-to-unfold (declaration list) operand tag."""
    comptime POSITION = UInt8(8)
    """One path through a term's argument slots, for derived rules."""
    comptime POSITIONS = UInt8(9)
    """Several nonoverlapping paths, for derived rewriting."""

    def kind(self) -> UInt8:
        """Read the operand's tag, derived from its form.

        Returns:
            One of the named operand tags.
        """
        var read = _DagOperandTag()
        return visit_operand(self, read)

    def form(self) -> ref[self._data] Choice[RecipeOperandForm]:
        """Borrow the operand's form, for `isa` and `[C]`.

        Returns:
            The stored form, without copying it.
        """
        return self._data

    @staticmethod
    def step(value: RecipeStepRef) -> Self:
        """Make a step operand.

        Args:
            value: An earlier step; validated when the recipe is consumed.

        Returns:
            The operand.
        """
        return Self(Choice[RecipeOperandForm](value))

    @staticmethod
    def term(value: Expr) -> Self:
        """Make a term operand.

        Args:
            value: The expression.

        Returns:
            The operand.
        """
        return Self(Choice[RecipeOperandForm](TermArg(value)))

    @staticmethod
    def type_(value: TypeExpr) -> Self:
        """Make a type operand.

        Args:
            value: The type.

        Returns:
            The operand.
        """
        return Self(Choice[RecipeOperandForm](TypeArg(value)))

    @staticmethod
    def decl(value: Fact) -> Self:
        """Make a fact operand.

        Args:
            value: The fact.

        Returns:
            The operand.
        """
        return Self(Choice[RecipeOperandForm](DeclArg(value)))

    @staticmethod
    def local(value: Frame) -> Self:
        """Make a local operand: a fix frame standing for its variable.

        Args:
            value: The fix frame.

        Returns:
            The operand.
        """
        return Self(Choice[RecipeOperandForm](LocalArg(value)))

    @staticmethod
    def hyp(value: Frame) -> Self:
        """Make a hypothesis operand: an assume frame standing for its hypothesis.

        Args:
            value: The assume frame.

        Returns:
            The operand.
        """
        return Self(Choice[RecipeOperandForm](HypArg(value)))

    @staticmethod
    def context(value: Frame) -> Self:
        """Make a context operand.

        Args:
            value: The frame.

        Returns:
            The operand.
        """
        return Self(Choice[RecipeOperandForm](ContextArg(value)))

    @staticmethod
    def decls(var value: List[Expr]) -> Self:
        """Make a list of defined constants for a conversion to unfold.

        Args:
            value: The constants.

        Returns:
            The operand, taking ownership of the list.
        """
        return Self(Choice[RecipeOperandForm](DeclList(value^)))

    @staticmethod
    def position(var value: List[Int]) -> Self:
        """Make an argument path for a derived step.

        Args:
            value: Argument indices; an empty list selects the whole term.

        Returns:
            The operand, taking ownership of the path.
        """
        return Self(Choice[RecipeOperandForm](TermPath(value^)))

    @staticmethod
    def positions(var value: List[List[Int]]) -> Self:
        """Make a collection of paths for derived rewriting.

        Args:
            value: Paths in the original term, checked on expansion.

        Returns:
            The operand, taking ownership of the paths.
        """
        return Self(Choice[RecipeOperandForm](TermPaths(value^)))

    def as_step(self) raises LibError -> ref[self._data._value] RecipeStepRef:
        """Read a step operand.

        Returns:
            The borrowed payload.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[RecipeStepRef](self._data, "Operand.STEP")

    def as_term(self) raises LibError -> Expr:
        """Read a term operand.

        Returns:
            The expression.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[TermArg](self._data, "Operand.TERM").term

    def as_type_(self) raises LibError -> TypeExpr:
        """Read a type operand.

        Returns:
            The type.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[TypeArg](self._data, "Operand.TYPE").type

    @staticmethod
    def class_(value: Class) -> Self:
        """Make a class operand, in the declaration slot `OF_CLASS` reads.

        Args:
            value: The class.

        Returns:
            The operand: a declaration operand holding the class's declaration row.
        """
        return Self.decl(Fact(value._state, value._generation, value._decl, NONE))

    def as_decl(self) raises LibError -> Fact:
        """Read a fact operand.

        Returns:
            The fact.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[DeclArg](self._data, "Operand.DECL").fact

    def as_local(self) raises LibError -> Frame:
        """Read a local operand.

        Returns:
            The fix frame.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[LocalArg](self._data, "Operand.LOCAL").frame

    def as_hyp(self) raises LibError -> Frame:
        """Read a hypothesis operand.

        Returns:
            The assume frame.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[HypArg](self._data, "Operand.HYP").frame

    def as_context(self) raises LibError -> Frame:
        """Read a context operand.

        Returns:
            The frame.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[ContextArg](self._data, "Operand.CONTEXT").frame

    def as_decls(self) raises LibError -> ref[origin_of(self._data[DeclList].constants)] List[Expr]:
        """Borrow a list of constants to unfold.

        Returns:
            The list, without copying it.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[DeclList](self._data, "Operand.DECLS").constants

    def as_position(self) raises LibError -> ref[origin_of(self._data[TermPath].path)] List[Int]:
        """Borrow a position payload.

        Returns:
            The path, without copying it.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[TermPath](self._data, "Operand.POSITION").path

    def as_positions(self) raises LibError -> ref[origin_of(self._data[TermPaths].paths)] List[List[Int]]:
        """Borrow a collection of position paths.

        Returns:
            The paths, without copying them.

        Raises:
            LibError: `SHAPE` for another operand kind.
        """
        return _form[TermPaths](self._data, "Operand.POSITIONS").paths


struct _DagOperandTag(OperandVisitor):
    """An operand's tag."""

    comptime Out = UInt8
    comptime Err = Never

    def __init__(out self):
        pass

    def step(mut self, form: RecipeStepRef) -> UInt8:
        return Operand.STEP

    def term(mut self, form: TermArg) -> UInt8:
        return Operand.TERM

    def type_(mut self, form: TypeArg) -> UInt8:
        return Operand.TYPE

    def decl(mut self, form: DeclArg) -> UInt8:
        return Operand.DECL

    def local(mut self, form: LocalArg) -> UInt8:
        return Operand.LOCAL

    def hyp(mut self, form: HypArg) -> UInt8:
        return Operand.HYP

    def context(mut self, form: ContextArg) -> UInt8:
        return Operand.CONTEXT

    def decls(mut self, form: DeclList) -> UInt8:
        return Operand.DECLS

    def position(mut self, form: TermPath) -> UInt8:
        return Operand.POSITION

    def positions(mut self, form: TermPaths) -> UInt8:
        return Operand.POSITIONS


@fieldwise_init
struct RuleStep(Copyable):
    """A `RecipeStep` applying one checker rule, by its `RuleTag`, through the session's method for it."""

    var tag: RuleTag
    """The rule, validated by recipe consumers."""
    var operands: List[Operand]
    """The rule's operands in `rule_layout` order, validated by recipe consumers."""


@fieldwise_init
struct TheoremStep(Copyable):
    """A `RecipeStep` instantiating a fact (the session's `use`)."""

    var fact: Fact
    """The fact."""
    var type_args: List[TypeExpr]
    """The type arguments, in parameter order."""
    var terms: List[Expr]
    """The term arguments, outermost universal first."""
    var frame: Frame
    """The result frame."""


@fieldwise_init
struct CiteStep(Copyable):
    """A `RecipeStep` citing a provisional fact of the originating session."""

    var fact: FactId
    """The cited fact's table-local identity."""


@fieldwise_init
struct StoredStep(Copyable):
    """A `RecipeStep` reusing an existing checked step."""

    var step: Step
    """The step, of the recipe's session."""


@fieldwise_init
struct DerivedStep(Copyable):
    """A `RecipeStep` expanded by the registered derived-rule expander of its name."""

    var name: String
    """The exact derived-rule name."""
    var operands: List[Operand]
    """The operands passed to the expander."""


@fieldwise_init
struct CertificateStep(Copyable):
    """A `RecipeStep` expanded by a certificate expander, whose result must prove its stated claim."""

    var name: String
    """The exact certificate kind."""
    var certificate: List[UInt8]
    """The certificate's bytes, interpreted by the expander."""
    var proposition: Expr
    """The claimed proposition, checked against the expansion's result."""
    var frame: Frame
    """The claimed frame, checked against the expansion's result."""


@fieldwise_init
struct SearchStep(Copyable):
    """A `RecipeStep` asking a registered engine for a recipe; never closed or persistent."""

    var engine: String
    """The exact engine name."""
    var query: Expr
    """The proposition to search for, checked against the engine's result."""
    var frame: Frame
    """The query's frame."""


struct RecipeStepForm(Data):
    """The forms of a `RecipeStep`: a closed sum, in step-code order."""

    comptime Layer[R: Value] = Cases[RuleStep, TheoremStep, CiteStep, StoredStep, DerivedStep,
                                     CertificateStep, SearchStep]
    """The constructors, in step-code order.

    Parameters:
        R: The recursive position, unused: the type is not recursive.
    """


@fieldwise_init
struct RecipeStep(Copyable):
    """Carry one untrusted rule application, fact instance, citation, stored step, or expansion request."""

    var _data: Choice[RecipeStepForm]
    comptime RULE = UInt8(0)
    """The rule step tag."""
    comptime THEOREM = UInt8(1)
    """The theorem step tag."""
    comptime CITE = UInt8(2)
    """The cite step tag."""
    comptime STORED = UInt8(3)
    """The stored step tag."""
    comptime DERIVED = UInt8(4)
    """The derived step tag."""
    comptime CERTIFICATE = UInt8(5)
    """The certificate step tag."""
    comptime SEARCH = UInt8(6)
    """The search step tag."""

    def kind(self) -> UInt8:
        """Read this step's tag, derived from its form.

        Returns:
            One of the named step tags.
        """
        ref f = self._data
        if f.isa[RuleStep]():
            return Self.RULE
        if f.isa[TheoremStep]():
            return Self.THEOREM
        if f.isa[CiteStep]():
            return Self.CITE
        if f.isa[StoredStep]():
            return Self.STORED
        if f.isa[DerivedStep]():
            return Self.DERIVED
        if f.isa[CertificateStep]():
            return Self.CERTIFICATE
        return Self.SEARCH

    def form(self) -> ref[self._data] Choice[RecipeStepForm]:
        """Borrow the step's form, for `isa` and `[C]`.

        Returns:
            The stored form, without copying it.
        """
        return self._data

    @staticmethod
    def rule(tag: RuleTag, var operands: List[Operand]) -> Self:
        """Make a rule step.

        Args:
            tag: The rule, validated by recipe consumers.
            operands: Its operands, validated by recipe consumers.

        Returns:
            The step, taking ownership of the operands.
        """
        return Self(Choice[RecipeStepForm](RuleStep(tag, operands^)))

    @staticmethod
    def theorem(fact: Fact, var type_args: List[TypeExpr], var terms: List[Expr], frame: Frame) -> Self:
        """Make a theorem step.

        Args:
            fact: The fact.
            type_args: Its type arguments.
            terms: Its term arguments.
            frame: The result frame.

        Returns:
            The step, taking ownership of the lists.
        """
        return Self(Choice[RecipeStepForm](TheoremStep(fact, type_args^, terms^, frame)))

    @staticmethod
    def cite(fact: FactId) -> Self:
        """Make a cite step.

        Args:
            fact: The cited fact, validated by recipe consumers.

        Returns:
            The step.
        """
        return Self(Choice[RecipeStepForm](CiteStep(fact)))

    @staticmethod
    def stored(step: Step) -> Self:
        """Make a stored step.

        Args:
            step: The checked step, validated by recipe consumers.

        Returns:
            The step.
        """
        return Self(Choice[RecipeStepForm](StoredStep(step)))

    @staticmethod
    def derived(name: String, var operands: List[Operand]) -> Self:
        """Make a derived step.

        Args:
            name: The derived-rule name.
            operands: Its operands.

        Returns:
            The step, taking ownership of the operands.
        """
        return Self(Choice[RecipeStepForm](DerivedStep(name, operands^)))

    @staticmethod
    def certificate(kind: String, var data: List[UInt8], claim: Expr, frame: Frame) -> Self:
        """Make a certificate step.

        Args:
            kind: The certificate kind.
            data: The certificate's bytes.
            claim: The claimed proposition.
            frame: The claimed frame.

        Returns:
            The step, taking ownership of the bytes.
        """
        return Self(Choice[RecipeStepForm](CertificateStep(kind, data^, claim, frame)))

    @staticmethod
    def search(engine: String, query: Expr, frame: Frame) -> Self:
        """Make a search step.

        Args:
            engine: The engine name.
            query: The proposition to search for.
            frame: The query's frame.

        Returns:
            The step.
        """
        return Self(Choice[RecipeStepForm](SearchStep(engine, query, frame)))

    def as_rule(self) raises LibError -> ref[self._data._value] RuleStep:
        """Read the rule payload without copying it.

        Returns:
            The borrowed payload.

        Raises:
            LibError: `SHAPE` for another step form.
        """
        return _form[RuleStep](self._data, "RecipeStep.RULE")

    def as_theorem(self) raises LibError -> ref[self._data._value] TheoremStep:
        """Read the theorem payload without copying it.

        Returns:
            The borrowed payload.

        Raises:
            LibError: `SHAPE` for another step form.
        """
        return _form[TheoremStep](self._data, "RecipeStep.THEOREM")

    def as_cite(self) raises LibError -> FactId:
        """Read the cited fact.

        Returns:
            Its table-local identity.

        Raises:
            LibError: `SHAPE` for another step form.
        """
        return _form[CiteStep](self._data, "RecipeStep.CITE").fact

    def as_stored(self) raises LibError -> Step:
        """Read the stored step.

        Returns:
            The step.

        Raises:
            LibError: `SHAPE` for another step form.
        """
        return _form[StoredStep](self._data, "RecipeStep.STORED").step

    def as_derived(self) raises LibError -> ref[self._data._value] DerivedStep:
        """Read the derived payload without copying it.

        Returns:
            The borrowed payload.

        Raises:
            LibError: `SHAPE` for another step form.
        """
        return _form[DerivedStep](self._data, "RecipeStep.DERIVED")

    def as_certificate(self) raises LibError -> ref[self._data._value] CertificateStep:
        """Read the certificate payload without copying it.

        Returns:
            The borrowed payload.

        Raises:
            LibError: `SHAPE` for another step form.
        """
        return _form[CertificateStep](self._data, "RecipeStep.CERTIFICATE")

    def as_search(self) raises LibError -> ref[self._data._value] SearchStep:
        """Read the search payload without copying it.

        Returns:
            The borrowed payload.

        Raises:
            LibError: `SHAPE` for another step form.
        """
        return _form[SearchStep](self._data, "RecipeStep.SEARCH")


struct Recipe(Copyable):
    """Own untrusted steps of one session; its handles stay valid while their rows do (G6).

    A recipe is not evidence. Consumers check all references and owners.
    """

    var _state: ArcPointer[_DagState]
    var steps: List[RecipeStep]
    """Steps in execution order, including steps after the designated root."""
    var root: RecipeStepRef
    """The designated result, invalid until assigned by the caller."""

    def __init__(out self, session: Session):
        """Start an empty recipe for a session.

        Args:
            session: The owner of all handles the recipe will use.
        """
        self._state = session._state.copy()
        self.steps = List[RecipeStep]()
        self.root = RecipeStepRef(-1)

    def add(mut self, var step: RecipeStep) -> RecipeStepRef:
        """Append a step without claiming that it is well formed.

        Args:
            step: The step, moved into the recipe.

        Returns:
            Its reference; set `root` explicitly when selecting the result.
        """
        var result = RecipeStepRef(len(self.steps))
        self.steps.append(step^)
        return result

    def is_closed(self, facts: FactTable, expanders: ExpanderRegistry,
                  mut budget: Budget) raises LibError -> Bool:
        """Decide closedness by a bounded, iterative walk of cited facts.

        Args:
            facts: The originating session's fact table.
            expanders: The expander names and determinism declarations.
            budget: Shared work allowance, never reset by nested traversal.

        Returns:
            False for SEARCH or a nondeterministic expander; True otherwise.

        Raises:
            LibError: `FORMAT` for invalid roots, references, or citation cycles; `UNSUPPORTED` for an unknown
                expander; `WRONG_KERNEL` for mixed owners; `LIMIT` for exhausted work.
        """
        return _closed(self, facts, expanders, budget)


@fieldwise_init
struct FactSnapshot(Copyable):
    """Own a provisional fact's data. Inspection validates handles and references, not the advertised conclusion;
    only successful execution establishes it."""

    var frame: Frame
    """The advertised result frame."""
    var proposition: Expr
    """The advertised proposition, not evidence."""
    var recipe: Recipe
    """An independent copy of the untrusted recipe."""


struct FactTable(Movable):
    """Own session-local facts whose claimed conclusions are checked during execution."""

    var _state: ArcPointer[_DagState]
    var _facts: List[FactSnapshot]

    def __init__(out self, session: Session):
        """Start an empty fact table for one session.

        Args:
            session: The handles' owner.
        """
        self._state = session._state.copy()
        self._facts = List[FactSnapshot]()

    def add(mut self, frame: Frame, proposition: Expr, var recipe: Recipe) raises LibError -> FactId:
        """Store a provisional fact; execution must verify its advertised conclusion.

        Args:
            frame: The intended result frame.
            proposition: The intended proposition.
            recipe: The recipe, moved into the table.

        Returns:
            A stable table-local fact id.

        Raises:
            LibError: `WRONG_KERNEL` for mixed owners; `LIMIT` at the slot ceiling.
        """
        _same(self._state, frame._state)
        _same(self._state, proposition._state)
        _same(self._state, recipe._state)
        if len(self._facts) >= 4294967294:
            raise LibError(LibErrorKind.LIMIT, "the fact table is full")
        var id = FactId(len(self._facts))
        self._facts.append(FactSnapshot(frame, proposition, recipe^))
        return id

    def inspect(self, d: Session, fact: FactId, mut budget: Budget) raises LibError -> FactSnapshot:
        """Validate and copy one provisional fact without expanding citations.

        Args:
            d: The owning session.
            fact: A slot in this table.
            budget: Shared allowance for validation and payload copying.

        Returns:
            An owned snapshot; cited facts keep their table-local identities.

        Raises:
            LibError: `FORMAT` for missing facts or malformed references, `WRONG_KERNEL` for foreign owners, `LIMIT`
                on exhaustion, or `KERNEL` for a stale handle. Citation cycles are checked by closedness or
                execution, not by inspection.
        """
        _same(d._state, self._state)
        _charge(budget)
        ref entry = self._facts[self._get(fact)]
        entry.frame._check()
        entry.proposition._check()
        _root(entry.recipe, self._state)
        for i in range(len(entry.recipe.steps)):
            ref step = entry.recipe.steps[i]
            _step(step, i, self._state, budget)
            _live_step(step, budget)
            if step.kind() == RecipeStep.CITE:
                _ = self._get(step.as_cite())
        return entry.copy()

    def _get(self, fact: FactId) raises LibError -> Int:
        if fact.index < 0 or fact.index >= len(self._facts):
            raise LibError(LibErrorKind.FORMAT, "a citation names no fact in this table")
        return fact.index


comptime RecipeExpander = def(
    Session, RecipeStep, List[Step], mut Budget
) raises LibError thin -> Recipe
"""An expander receives the session, the step, earlier steps' results by `RecipeStepRef` index, and shared work."""
comptime RecipeEngine = def(Session, Expr, Frame, mut Budget) raises LibError thin -> Recipe
"""An engine callback returns an untrusted recipe for its query in its frame."""


@fieldwise_init
struct _Expander(Copyable):
    var callback: RecipeExpander
    var deterministic: Bool
    var version: String


@fieldwise_init
struct ExpanderInfo(Copyable):
    """Describe a registered callback without exposing executable code."""

    var name: String
    """The exact derived name or certificate kind."""
    var certificate: Bool
    """True for the certificate namespace; False for derived rules."""
    var version: String
    """The caller-declared version; empty for unversioned registrations."""
    var deterministic: Bool
    """Whether the callback declares deterministic expansion."""


struct ExpanderRegistry(Movable):
    """Map derived-rule names and certificate kinds to their declared expanders."""

    var _derived: Dict[String, Int]
    var _certificates: Dict[String, Int]
    var _entries: List[_Expander]

    def __init__(out self):
        """Start with no registered expanders."""
        self._derived = Dict[String, Int]()
        self._certificates = Dict[String, Int]()
        self._entries = List[_Expander]()

    def register_derived(mut self, name: String, callback: RecipeExpander, deterministic: Bool,
                         mut budget: Budget) raises LibError:
        """Register an unversioned derived-rule expander.

        Args:
            name: The exact step name.
            callback: The function producing a recipe, using only supplied premises.
            deterministic: Whether output depends only on operands and session answers.
            budget: Shared allowance charged for the name.

        Raises:
            LibError: `FORMAT` for a duplicate name; `LIMIT` for exhausted work.
        """
        _charge(budget, UInt64(name.byte_length()) + 1)
        if name in self._derived:
            raise LibError(LibErrorKind.FORMAT, "a derived expander is already registered")
        self._derived[name] = len(self._entries)
        self._entries.append(_Expander(callback, deterministic, ""))

    def register_certificate(mut self, kind: String, callback: RecipeExpander, deterministic: Bool,
                             mut budget: Budget) raises LibError:
        """Register an unversioned certificate expander whose result must prove its stated claim.

        Args:
            kind: The exact certificate kind.
            callback: The function producing a recipe for the claim and frame.
            deterministic: Whether expansion is deterministic.
            budget: Shared allowance charged for the name.

        Raises:
            LibError: `FORMAT` for a duplicate kind; `LIMIT` for exhausted work.
        """
        _charge(budget, UInt64(kind.byte_length()) + 1)
        if kind in self._certificates:
            raise LibError(LibErrorKind.FORMAT, "a certificate expander is already registered")
        self._certificates[kind] = len(self._entries)
        self._entries.append(_Expander(callback, deterministic, ""))

    def register_derived_versioned(mut self, name: String, version: String, callback: RecipeExpander,
                                   deterministic: Bool, mut budget: Budget) raises LibError:
        """Register a derived expander with an explicit persistence version.

        Args:
            name: The nonempty derived name.
            version: The nonempty version identifying callback behavior.
            callback: The recipe-producing callback, still checked on execution.
            deterministic: Whether expansion is deterministic.
            budget: Shared allowance for copying metadata.

        Raises:
            LibError: `FORMAT` for empty metadata or duplicate names; `LIMIT` on exhaustion. Failure leaves the
                registry unchanged.
        """
        self._versioned(name, version, callback, deterministic, False, budget)

    def register_certificate_versioned(mut self, kind: String, version: String, callback: RecipeExpander,
                                       deterministic: Bool, mut budget: Budget) raises LibError:
        """Register a certificate expander with an explicit persistence version.

        Args:
            kind: The nonempty certificate kind.
            version: The nonempty version identifying callback behavior.
            callback: The recipe-producing callback, still checked on execution.
            deterministic: Whether expansion is deterministic.
            budget: Shared allowance for copying metadata.

        Raises:
            LibError: `FORMAT` for empty metadata or duplicate kinds; `LIMIT` on exhaustion. Failure leaves the
                registry unchanged.
        """
        self._versioned(kind, version, callback, deterministic, True, budget)

    def inspect(self, name: String, certificate: Bool, mut budget: Budget) raises LibError -> ExpanderInfo:
        """Read public metadata for one exact name and namespace.

        Args:
            name: The derived name or certificate kind.
            certificate: Select the certificate namespace when True.
            budget: Shared allowance for lookup and metadata copying.

        Returns:
            An independent metadata value. Persistence consumers must reject an empty version or a nondeterministic
            callback.

        Raises:
            LibError: `UNSUPPORTED` for a missing name; `LIMIT` on exhaustion.
        """
        var entry = self._get(name, certificate, budget)
        _charge(budget, UInt64(entry.version.byte_length()))
        return ExpanderInfo(name, certificate, entry.version, entry.deterministic)

    def _versioned(mut self, name: String, version: String, callback: RecipeExpander, deterministic: Bool,
                   certificate: Bool, mut budget: Budget) raises LibError:
        _charge(budget, UInt64(name.byte_length()) + UInt64(version.byte_length()) + 1)
        if name.byte_length() == 0 or version.byte_length() == 0:
            raise LibError(LibErrorKind.FORMAT, "versioned expanders need nonempty names and versions")
        if (name in self._certificates) if certificate else (name in self._derived):
            raise LibError(LibErrorKind.FORMAT, "an expander is already registered")
        if certificate:
            self._certificates[name] = len(self._entries)
        else:
            self._derived[name] = len(self._entries)
        self._entries.append(_Expander(callback, deterministic, version))

    def _get(self, name: String, certificate: Bool, mut budget: Budget) raises LibError -> _Expander:
        _charge(budget, UInt64(name.byte_length()) + 1)
        var slot = self._certificates.get(name) if certificate else self._derived.get(name)
        if not slot:
            raise LibError(LibErrorKind.UNSUPPORTED, "no expander is registered for " + name)
        ref entry = self._entries[slot.value()]
        _charge(budget, UInt64(entry.version.byte_length()))
        return entry.copy()


struct EngineRegistry(Movable):
    """Map engine names to recipe-producing callbacks."""

    var _engines: Dict[String, RecipeEngine]

    def __init__(out self):
        """Start with no registered engines."""
        self._engines = Dict[String, RecipeEngine]()

    def register(mut self, name: String, callback: RecipeEngine, mut budget: Budget) raises LibError:
        """Register a recipe-producing engine callback.

        Args:
            name: The exact SEARCH name.
            callback: The function receiving the session, query, frame and budget.
            budget: Shared allowance charged for the name.

        Raises:
            LibError: `FORMAT` for a duplicate name; `LIMIT` for exhausted work.
        """
        _charge(budget, UInt64(name.byte_length()) + 1)
        if name in self._engines:
            raise LibError(LibErrorKind.FORMAT, "an engine is already registered")
        self._engines[name] = callback

    def _get(self, name: String, mut budget: Budget) raises LibError -> RecipeEngine:
        _charge(budget, UInt64(name.byte_length()) + 1)
        var engine = self._engines.get(name)
        if not engine:
            raise LibError(LibErrorKind.UNSUPPORTED, "no engine is registered for " + name)
        return engine.value()


def _root(recipe: Recipe, owner: ArcPointer[_DagState]) raises LibError:
    _same(owner, recipe._state)
    if recipe.root.index < 0 or recipe.root.index >= len(recipe.steps):
        raise LibError(LibErrorKind.FORMAT, "a recipe root is outside its steps")


def _operands(operands: List[Operand], before: Int, owner: ArcPointer[_DagState],
              mut budget: Budget) raises LibError:
    # Earlier-step references and handle owners, one unit per operand and per list entry.
    for o in operands:
        _charge(budget)
        ref f = o.form()
        if f.isa[RecipeStepRef]():
            var index = f[RecipeStepRef].index
            if index < 0 or index >= before:
                raise LibError(LibErrorKind.FORMAT, "a premise must refer to an earlier step")
        elif f.isa[TermArg]():
            _same(owner, f[TermArg].term._state)
        elif f.isa[TypeArg]():
            _same(owner, f[TypeArg].type._state)
        elif f.isa[DeclArg]():
            _same(owner, f[DeclArg].fact._state)
        elif f.isa[LocalArg]():
            _same(owner, f[LocalArg].frame._state)
        elif f.isa[HypArg]():
            _same(owner, f[HypArg].frame._state)
        elif f.isa[ContextArg]():
            _same(owner, f[ContextArg].frame._state)
        elif f.isa[DeclList]():
            for c in f[DeclList].constants:
                _charge(budget)
                _same(owner, c._state)
        elif f.isa[TermPath]():
            _charge(budget, UInt64(len(f[TermPath].path)))
        else:
            for path in f[TermPaths].paths:
                _charge(budget, UInt64(len(path)) + 1)


def _step(step: RecipeStep, before: Int, owner: ArcPointer[_DagState], mut budget: Budget) raises LibError:
    # A step's shape: earlier references and one owner, charged per step.
    _charge(budget)
    ref f = step.form()
    if f.isa[RuleStep]():
        _operands(f[RuleStep].operands, before, owner, budget)
    elif f.isa[TheoremStep]():
        ref s = f[TheoremStep]
        _same(owner, s.fact._state)
        _same(owner, s.frame._state)
        for ty in s.type_args:
            _charge(budget)
            _same(owner, ty._state)
        for t in s.terms:
            _charge(budget)
            _same(owner, t._state)
    elif f.isa[CiteStep]():
        pass
    elif f.isa[StoredStep]():
        _same(owner, f[StoredStep].step._state)
    elif f.isa[DerivedStep]():
        ref s = f[DerivedStep]
        _charge(budget, UInt64(s.name.byte_length()))
        _operands(s.operands, before, owner, budget)
    elif f.isa[CertificateStep]():
        ref s = f[CertificateStep]
        _charge(budget, UInt64(s.name.byte_length()) + UInt64(len(s.certificate)))
        _same(owner, s.proposition._state)
        _same(owner, s.frame._state)
    else:
        ref s = f[SearchStep]
        _charge(budget, UInt64(s.engine.byte_length()))
        _same(owner, s.query._state)
        _same(owner, s.frame._state)


def _live_operands(operands: List[Operand], mut budget: Budget) raises LibError:
    # Each handle's own liveness check (`KERNEL` for a stale one).
    for o in operands:
        _charge(budget)
        ref f = o.form()
        if f.isa[TermArg]():
            f[TermArg].term._check()
        elif f.isa[TypeArg]():
            f[TypeArg].type._check()
        elif f.isa[DeclArg]():
            f[DeclArg].fact._check()
        elif f.isa[LocalArg]():
            f[LocalArg].frame._check()
        elif f.isa[HypArg]():
            f[HypArg].frame._check()
        elif f.isa[ContextArg]():
            f[ContextArg].frame._check()
        elif f.isa[DeclList]():
            for c in f[DeclList].constants:
                _charge(budget)
                c._check()


def _live_step(step: RecipeStep, mut budget: Budget) raises LibError:
    _charge(budget)
    ref f = step.form()
    if f.isa[RuleStep]():
        _live_operands(f[RuleStep].operands, budget)
    elif f.isa[TheoremStep]():
        ref s = f[TheoremStep]
        s.fact._check()
        s.frame._check()
        for ty in s.type_args:
            _charge(budget)
            ty._check()
        for t in s.terms:
            _charge(budget)
            t._check()
    elif f.isa[StoredStep]():
        f[StoredStep].step._check()
    elif f.isa[DerivedStep]():
        _live_operands(f[DerivedStep].operands, budget)
    elif f.isa[CertificateStep]():
        f[CertificateStep].proposition._check()
        f[CertificateStep].frame._check()
    elif f.isa[SearchStep]():
        f[SearchStep].query._check()
        f[SearchStep].frame._check()


def _closed_next(recipe: Recipe, slot: Int, facts: FactTable, expanders: ExpanderRegistry,
                 mut stack: List[Tuple[Int, Int]], mut colors: Dict[Int, UInt8],
                 mut budget: Budget) raises LibError -> Bool:
    _root(recipe, facts._state)
    var pos = stack[len(stack) - 1][1]
    if pos == len(recipe.steps):
        _ = stack.pop()
        if slot >= 0:
            colors[slot] = 2
        return True
    stack[len(stack) - 1] = (slot, pos + 1)
    ref step = recipe.steps[pos]
    _step(step, pos, facts._state, budget)
    var kind = step.kind()
    if kind == RecipeStep.SEARCH:
        return False
    if kind == RecipeStep.DERIVED:
        return expanders._get(step.as_derived().name, False, budget).deterministic
    if kind == RecipeStep.CERTIFICATE:
        return expanders._get(step.as_certificate().name, True, budget).deterministic
    if kind == RecipeStep.CITE:
        var next = facts._get(step.as_cite())
        var color = colors.get(next, 0)
        if color == 1:
            raise LibError(LibErrorKind.FORMAT, "a citation cycle")
        if color == 0:
            colors[next] = 1
            stack.append((next, 0))
    return True


def _closed(root: Recipe, facts: FactTable, expanders: ExpanderRegistry,
            mut budget: Budget) raises LibError -> Bool:
    _charge(budget)
    _root(root, facts._state)
    # A frame is (fact slot, next step); -1 denotes the supplied root recipe.
    var stack: List[Tuple[Int, Int]] = [(-1, 0)]
    var colors = Dict[Int, UInt8]()
    var closed = True
    while len(stack):
        _charge(budget)
        var slot = stack[len(stack) - 1][0]
        if slot < 0:
            closed = _closed_next(root, slot, facts, expanders, stack, colors, budget) and closed
        else:
            closed = _closed_next(facts._facts[slot].recipe, slot, facts, expanders, stack, colors, budget) and closed
    return closed
