"""Plain-data tactic programs, expressions, types, goal descriptions, and candidates.

These values hold no session reference: they are owned, immutable trees shared
by an atomic reference count, so producers can build them without a kernel and
pass them between threads. `Proof.compile` turns a program into a tactic, and
names are resolved in each goal when a step runs (library/spec/authoring.md).
"""

from std.memory import ArcPointer
from fp.adt import Cases, Choice, Data, FoldHandler, Indirect, InductiveUnion, Value, bottom_up_fold
from fp.matching import `match` as _match


@fieldwise_init
struct _TypeName(Movable):
    var name: String


@fieldwise_init
struct _TypeArrow(Movable):
    var domain: Indirect[_TypeNode]
    var codomain: Indirect[_TypeNode]


@fieldwise_init
struct _TypeProp(Movable):
    pass


struct _TypeNode(InductiveUnion, Movable):
    comptime Cases = Cases[_TypeName, _TypeArrow, _TypeProp]
    comptime Child = Indirect[Self]
    var _value: Self.Cases.Subject

    @always_inline
    def __init__[C: Value](out self, var value: C):
        self._value = Self.Cases.Subject(value^)

    @always_inline
    def tag(self) -> Int:
        return Self.Cases.tag(self._value)

    @always_inline
    def get[o: ImmOrigin, //, i: Int](ref[o] self) -> ref[o] Self.Cases.Case[i]:
        return Self.Cases.project[i](self)


struct _TypeFormatFold(FoldHandler, Movable):
    comptime Result = Tuple[String, Bool]

    def __init__(out self):
        pass

    @always_inline
    def fold[C: Value](mut self, ref payload: C, children: Span[Tuple[String, Bool], _]) -> Tuple[String, Bool]:
        comptime if C == _TypeName:
            return (rebind[_TypeName](payload).name.copy(), False)
        elif C == _TypeProp:
            return (String("Prop"), False)
        else:
            if children[0][1]:
                return (String("(", children[0][0], ") → ", children[1][0]), True)
            return (String(children[0][0], " → ", children[1][0]), True)


struct TypeData(ImplicitlyCopyable, Movable, Deinitable):
    """An owned, immutable description of a type, with no session reference.

    A name is resolved when a data program runs: a type parameter of the
    selected goal's proof header, then a nullary type of the goal's theory.
    Values are shared by reference count and can cross threads.
    """

    var _node: Indirect[_TypeNode]

    def __init__(out self, var node: _TypeNode):
        """Internal constructor; use the static constructors.

        Args:
            node: The immutable node.
        """
        self._node = Indirect(node^)

    def __init__(out self, *, shared: Indirect[_TypeNode]):
        """Internal constructor sharing an existing node.

        Args:
            shared: The node.
        """
        self._node = shared

    @staticmethod
    def name(name: String) -> TypeData:
        """Describe a type by name.

        Args:
            name: A proof type parameter or a nullary type of the theory.

        Returns:
            The description; nothing is resolved yet.
        """
        return TypeData(_TypeNode(_TypeName(name.copy())))

    @staticmethod
    def arrow(domain: TypeData, codomain: TypeData) -> TypeData:
        """Describe a function type.

        Args:
            domain: The argument type.
            codomain: The result type.

        Returns:
            The description of domain → codomain.
        """
        return TypeData(_TypeNode(_TypeArrow(domain._node, codomain._node)))

    @staticmethod
    def prop() -> TypeData:
        """Describe the built-in proposition type.

        Returns:
            The description of Prop.
        """
        return TypeData(_TypeNode(_TypeProp()))

    def format(self) -> String:
        """Render the description, without resolving it.

        Returns:
            Names, Prop, and right-associated arrows with parentheses on the left.
        """
        return bottom_up_fold(self._node.deref(), _TypeFormatFold())[0]


@fieldwise_init
struct _ExprName(Movable):
    var name: String


@fieldwise_init
struct _ExprApp(Movable):
    var function: Indirect[_ExprNode]
    var args: List[Indirect[_ExprNode]]


@fieldwise_init
struct _ExprBinder(Movable):
    var symbol: String
    var variable: String
    var type: Indirect[_TypeNode]
    var body: Indirect[_ExprNode]


@fieldwise_init
struct _ExprInfix(Movable):
    var symbol: String
    var left: Indirect[_ExprNode]
    var right: Indirect[_ExprNode]


@fieldwise_init
struct _ExprPrefix(Movable):
    var symbol: String
    var operand: Indirect[_ExprNode]


@fieldwise_init
struct _ExprInt(Movable):
    var value: Int


@fieldwise_init
struct _ExprRational(Movable):
    var numerator: Int
    var denominator: Int


@fieldwise_init
struct _ExprPower(Movable):
    var base: Indirect[_ExprNode]
    var exponent: Int


struct _ExprNode(InductiveUnion, Movable):
    comptime Cases = Cases[
        _ExprName, _ExprApp, _ExprBinder, _ExprInfix, _ExprPrefix, _ExprInt, _ExprRational, _ExprPower
    ]
    comptime Child = Indirect[Self]
    var _value: Self.Cases.Subject

    @always_inline
    def __init__[C: Value](out self, var value: C):
        self._value = Self.Cases.Subject(value^)

    @always_inline
    def tag(self) -> Int:
        return Self.Cases.tag(self._value)

    @always_inline
    def get[o: ImmOrigin, //, i: Int](ref[o] self) -> ref[o] Self.Cases.Case[i]:
        return Self.Cases.project[i](self)


struct _ExprFormatFold(FoldHandler, Movable):
    comptime Result = String

    def __init__(out self):
        pass

    def fold[C: Value](mut self, ref payload: C, children: Span[String, _]) -> String:
        comptime if C == _ExprName:
            return rebind[_ExprName](payload).name.copy()
        elif C == _ExprInt:
            return String(rebind[_ExprInt](payload).value)
        elif C == _ExprRational:
            ref r = rebind[_ExprRational](payload)
            return String(r.numerator, "/", r.denominator)
        elif C == _ExprApp:
            var out = String(children[0], "(")
            for i in range(1, len(children)):
                if i > 1:
                    out += ", "
                out += children[i]
            out += ")"
            return out^
        elif C == _ExprBinder:
            ref b = rebind[_ExprBinder](payload)
            return String(b.symbol, b.variable, ":", TypeData(shared=b.type).format(), ". ", children[0])
        elif C == _ExprInfix:
            return String("(", children[0], " ", rebind[_ExprInfix](payload).symbol, " ", children[1], ")")
        elif C == _ExprPrefix:
            return String(rebind[_ExprPrefix](payload).symbol, children[0])
        else:
            return String("(", children[0], " ** ", rebind[_ExprPower](payload).exponent, ")")


struct ExprData(ImplicitlyCopyable, Movable, Deinitable):
    """An owned, immutable description of an expression, with no session reference.

    Nothing is parsed and display strings are never input. Names are resolved
    when a data program runs, in the selected goal: an enclosing binder of
    the description, then a visible local or header parameter of the goal,
    then a global of the goal's theory. Values are shared by reference count
    and can cross threads.
    """

    var _node: Indirect[_ExprNode]

    def __init__(out self, var node: _ExprNode):
        """Internal constructor; use the static constructors.

        Args:
            node: The immutable node.
        """
        self._node = Indirect(node^)

    def __init__(out self, *, shared: Indirect[_ExprNode]):
        """Internal constructor sharing an existing node.

        Args:
            shared: The node.
        """
        self._node = shared

    def _int_value(self) -> Int:
        return self._node.deref().get[5]().value

    @staticmethod
    def name(name: String) -> ExprData:
        """Describe a variable, parameter, or constant by name.

        Args:
            name: The name to resolve in each goal.

        Returns:
            The description.
        """
        return ExprData(_ExprNode(_ExprName(name.copy())))

    @staticmethod
    def app(function: ExprData, args: List[ExprData]) -> ExprData:
        """Describe a function applied to arguments.

        Args:
            function: The function.
            args: Its arguments, in order.

        Returns:
            The description.
        """
        var arg_nodes = List[Indirect[_ExprNode]](capacity=len(args))
        for arg in args:
            arg_nodes.append(arg._node)
        return ExprData(_ExprNode(_ExprApp(function._node, arg_nodes^)))

    @staticmethod
    def forall(variable: String, type: TypeData, body: ExprData) -> ExprData:
        """Describe a universal statement.

        Args:
            variable: The bound variable's name, visible in the body.
            type: Its type.
            body: The quantified proposition.

        Returns:
            The description of ∀variable:type. body.
        """
        return ExprData(_ExprNode(_ExprBinder(String("∀"), variable.copy(), type._node, body._node)))

    @staticmethod
    def exists(variable: String, type: TypeData, body: ExprData) -> ExprData:
        """Describe an existential statement.

        Args:
            variable: The bound variable's name, visible in the body.
            type: Its type.
            body: The quantified proposition.

        Returns:
            The description of ∃variable:type. body.
        """
        return ExprData(_ExprNode(_ExprBinder(String("∃"), variable.copy(), type._node, body._node)))

    @staticmethod
    def lambda_(variable: String, type: TypeData, body: ExprData) -> ExprData:
        """Describe a function by abstraction.

        Args:
            variable: The bound variable's name, visible in the body.
            type: Its type.
            body: The function's value.

        Returns:
            The description of λvariable:type. body.
        """
        return ExprData(_ExprNode(_ExprBinder(String("λ"), variable.copy(), type._node, body._node)))

    @staticmethod
    def infix(symbol: String, left: ExprData, right: ExprData) -> ExprData:
        """Describe an infix operation.

        Args:
            symbol: =, ∧, ∨, →, ↔ for the logical core, or +, *, - through
                the operands' arithmetic profile.
            left: The left operand.
            right: The right operand.

        Returns:
            The description.
        """
        return ExprData(_ExprNode(_ExprInfix(symbol.copy(), left._node, right._node)))

    @staticmethod
    def prefix(symbol: String, operand: ExprData) -> ExprData:
        """Describe a prefix operation.

        Args:
            symbol: ¬ for negation, or - through the operand's arithmetic profile.
            operand: The operand.

        Returns:
            The description.
        """
        return ExprData(_ExprNode(_ExprPrefix(symbol.copy(), operand._node)))

    @staticmethod
    def integer(value: Int) -> ExprData:
        """Describe an integer numeral, typed by the other operand of an infix operation.

        Args:
            value: The numeral.

        Returns:
            The description.
        """
        return ExprData(_ExprNode(_ExprInt(value)))

    @staticmethod
    def rational(numerator: Int, denominator: Int) -> ExprData:
        """Describe a rational numeral.

        Rational numerals describe goals faithfully; running one is not
        supported yet and raises UNSUPPORTED.

        Args:
            numerator: Its numerator.
            denominator: Its denominator.

        Returns:
            The description.
        """
        return ExprData(_ExprNode(_ExprRational(numerator, denominator)))

    @staticmethod
    def power(base: ExprData, exponent: Int) -> ExprData:
        """Describe a natural power through the base's arithmetic profile.

        Args:
            base: The base.
            exponent: A nonnegative exponent.

        Returns:
            The description of base ** exponent.
        """
        return ExprData(_ExprNode(_ExprPower(base._node, exponent)))

    def format(self) -> String:
        """Render the description, fully parenthesized, without resolving it.

        Returns:
            The text; it is display only and is never read back.
        """
        return bottom_up_fold(self._node.deref(), _ExprFormatFold())


# Each primitive carries exactly the operands its rule needs.
# Matching borrows these reusable, session-free payloads.


@fieldwise_init
struct _DataIntro(Movable):
    var name: String
    var fresh: Bool


@fieldwise_init
struct _DataIntroVar(Movable):
    var name: String
    var fresh: Bool


@fieldwise_init
struct _DataSplit(Movable):
    pass


@fieldwise_init
struct _DataLeft(Movable):
    pass


@fieldwise_init
struct _DataRight(Movable):
    pass


@fieldwise_init
struct _DataWitness(Movable):
    var value: ExprData


@fieldwise_init
struct _DataCases(Movable):
    var premise: String
    var left_name: String
    var right_name: String


@fieldwise_init
struct _DataObtain(Movable):
    var premise: String
    var name: String
    var property: String
    var fresh: Bool


@fieldwise_init
struct _DataHave(Movable):
    var name: String
    var value: ExprData


@fieldwise_init
struct _DataDefine(Movable):
    var name: String
    var value: ExprData


@fieldwise_init
struct _DataExact(Movable):
    var premise: String


@fieldwise_init
struct _DataApply(Movable):
    var theorem: String
    var type_args: List[TypeData]
    var terms: List[ExprData]
    var using: List[String]


@fieldwise_init
struct _DataRfl(Movable):
    pass


@fieldwise_init
struct _DataAssumption(Movable):
    pass


@fieldwise_init
struct _DataRw(Movable):
    var premise: String


@fieldwise_init
struct _DataChange(Movable):
    var target: ExprData
    var unfold: List[String]


@fieldwise_init
struct _DataUnfold(Movable):
    var definition: String


@fieldwise_init
struct _DataSorry(Movable):
    pass


@fieldwise_init
struct _DataSkip(Movable):
    pass


# The pinned matcher accepts at most sixteen clauses. Operand-free rules form
# their own closed family, so both dispatch levels remain exhaustive.
struct _DataSimpleForm(Data):
    comptime Layer[R: Value] = Cases[
        _DataSplit,
        _DataLeft,
        _DataRight,
        _DataRfl,
        _DataAssumption,
        _DataSorry,
        _DataSkip,
    ]


@fieldwise_init
struct _DataSimple(Movable):
    var value: Choice[_DataSimpleForm]


struct _DataPrimitiveForm(Data):
    comptime Layer[R: Value] = Cases[
        _DataIntro,
        _DataIntroVar,
        _DataWitness,
        _DataCases,
        _DataObtain,
        _DataHave,
        _DataDefine,
        _DataExact,
        _DataApply,
        _DataRw,
        _DataChange,
        _DataUnfold,
        _DataSimple,
    ]


comptime _DataPrimitive = Choice[_DataPrimitiveForm]


def _data_primitive[C: Value](var payload: C) -> _DataPrimitive:
    comptime if C == _DataSplit or C == _DataLeft or C == _DataRight or C == _DataRfl or C == _DataAssumption or C == _DataSorry or C == _DataSkip:
        return _DataPrimitive(_DataSimple(Choice[_DataSimpleForm](payload^)))
    else:
        return _DataPrimitive(payload^)


def _data_weight_intro(p: _DataIntro) -> UInt64:
    return UInt64(p.name.byte_length())


def _data_weight_introvar(p: _DataIntroVar) -> UInt64:
    return UInt64(p.name.byte_length())


def _data_weight_split(p: _DataSplit) -> UInt64:
    return 0


def _data_weight_left(p: _DataLeft) -> UInt64:
    return 0


def _data_weight_right(p: _DataRight) -> UInt64:
    return 0


def _data_weight_witness(p: _DataWitness) -> UInt64:
    return 1


def _data_weight_cases(p: _DataCases) -> UInt64:
    return UInt64(p.premise.byte_length() + p.left_name.byte_length() + p.right_name.byte_length())


def _data_weight_obtain(p: _DataObtain) -> UInt64:
    return UInt64(p.premise.byte_length() + p.name.byte_length() + p.property.byte_length())


def _data_weight_have(p: _DataHave) -> UInt64:
    return UInt64(p.name.byte_length()) + 1


def _data_weight_define(p: _DataDefine) -> UInt64:
    return UInt64(p.name.byte_length()) + 1


def _data_weight_exact(p: _DataExact) -> UInt64:
    return UInt64(p.premise.byte_length())


def _data_weight_apply(p: _DataApply) -> UInt64:
    var weight = UInt64(p.theorem.byte_length()) + UInt64(len(p.type_args)) + UInt64(len(p.terms))
    for name in p.using:
        weight += UInt64(name.byte_length())
    return weight


def _data_weight_rfl(p: _DataRfl) -> UInt64:
    return 0


def _data_weight_assumption(p: _DataAssumption) -> UInt64:
    return 0


def _data_weight_rw(p: _DataRw) -> UInt64:
    return UInt64(p.premise.byte_length())


def _data_weight_change(p: _DataChange) -> UInt64:
    var weight = UInt64(1)
    for name in p.unfold:
        weight += UInt64(name.byte_length())
    return weight


def _data_weight_unfold(p: _DataUnfold) -> UInt64:
    return UInt64(p.definition.byte_length())


def _data_weight_sorry(p: _DataSorry) -> UInt64:
    return 0


def _data_weight_skip(p: _DataSkip) -> UInt64:
    return 0


def _data_weight_simple(p: _DataSimple) -> UInt64:
    return _match(p.value,
        _data_weight_split,
        _data_weight_left,
        _data_weight_right,
        _data_weight_rfl,
        _data_weight_assumption,
        _data_weight_sorry,
        _data_weight_skip,
    )


def _data_weight(primitive: _DataPrimitive) -> UInt64:
    # Preserve name-byte and expression/type operand charges.
    return _match(primitive,
        _data_weight_intro,
        _data_weight_introvar,
        _data_weight_witness,
        _data_weight_cases,
        _data_weight_obtain,
        _data_weight_have,
        _data_weight_define,
        _data_weight_exact,
        _data_weight_apply,
        _data_weight_rw,
        _data_weight_change,
        _data_weight_unfold,
        _data_weight_simple,
    )


@fieldwise_init
struct _TDStep(Movable):
    var primitive: ArcPointer[_DataPrimitive]


@fieldwise_init
struct _TDThen(Movable):
    var first: Indirect[_TacticDataNode]
    var second: Indirect[_TacticDataNode]


@fieldwise_init
struct _TDOrElse(Movable):
    var first: Indirect[_TacticDataNode]
    var alternative: Indirect[_TacticDataNode]


@fieldwise_init
struct _TDRepeat(Movable):
    var body: Indirect[_TacticDataNode]
    var bound: Int


@fieldwise_init
struct _TDAllGoals(Movable):
    var body: Indirect[_TacticDataNode]


@fieldwise_init
struct _TDRequireClosed(Movable):
    var body: Indirect[_TacticDataNode]


struct _TacticDataNode(InductiveUnion, Movable):
    comptime Cases = Cases[_TDStep, _TDThen, _TDOrElse, _TDRepeat, _TDAllGoals, _TDRequireClosed]
    comptime Child = Indirect[Self]
    var _value: Self.Cases.Subject

    @always_inline
    def __init__[C: Value](out self, var value: C):
        self._value = Self.Cases.Subject(value^)

    @always_inline
    def tag(self) -> Int:
        return Self.Cases.tag(self._value)

    @always_inline
    def get[o: ImmOrigin, //, i: Int](ref[o] self) -> ref[o] Self.Cases.Case[i]:
        return Self.Cases.project[i](self)


struct TacticData(ImplicitlyCopyable, Movable, Deinitable):
    """An owned, immutable tactic program with no session reference.

    It mirrors the Tactics steps and combinators with names, ExprData, and
    TypeData in place of session values. Proof.compile turns it into a
    Tactic; names are resolved when each step runs, in each selected goal.
    An absent name makes that step report no_match; ill-typed or ambiguous
    data raises a typed error. Data is never evidence: every step runs the
    checked step it describes. Values are shared by reference count and can
    cross threads.
    """

    var _node: Indirect[_TacticDataNode]

    def __init__(out self, var node: _TacticDataNode):
        """Internal constructor; use the static constructors.

        Args:
            node: The immutable node.
        """
        self._node = Indirect(node^)

    def __init__(out self, *, shared: Indirect[_TacticDataNode]):
        """Internal constructor sharing an existing node.

        Args:
            shared: The node.
        """
        self._node = shared

    @staticmethod
    def _step[C: Value](var payload: C) -> TacticData:
        var primitive = ArcPointer(_data_primitive(payload^))
        return TacticData(_TacticDataNode(_TDStep(primitive^)))

    @staticmethod
    def intro(name: String = "h", fresh: Bool = False) -> TacticData:
        """Describe Tactics.intro.

        Args:
            name: The premise name.
            fresh: Freshen the name in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DataIntro(name.copy(), fresh))

    @staticmethod
    def intro_var(name: String = "x", fresh: Bool = False) -> TacticData:
        """Describe Tactics.intro_var.

        Args:
            name: The variable name.
            fresh: Freshen the name in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DataIntroVar(name.copy(), fresh))

    @staticmethod
    def split() -> TacticData:
        """Describe Tactics.split.

        Returns:
            The step.
        """
        return TacticData._step(_DataSplit())

    @staticmethod
    def choose_left() -> TacticData:
        """Describe Tactics.choose_left.

        Returns:
            The step.
        """
        return TacticData._step(_DataLeft())

    @staticmethod
    def choose_right() -> TacticData:
        """Describe Tactics.choose_right.

        Returns:
            The step.
        """
        return TacticData._step(_DataRight())

    @staticmethod
    def witness(value: ExprData) -> TacticData:
        """Describe Tactics.witness.

        Args:
            value: The witness, resolved in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DataWitness(value))

    @staticmethod
    def cases(evidence: String, left_name: String = "left", right_name: String = "right") -> TacticData:
        """Describe Tactics.cases.

        Args:
            evidence: A premise name, else a registered theorem's name.
            left_name: The left branch's assumption name.
            right_name: The right branch's assumption name.

        Returns:
            The step.
        """
        return TacticData._step(_DataCases(evidence.copy(), left_name.copy(), right_name.copy()))

    @staticmethod
    def obtain(evidence: String, name: String = "w", property: String = "", fresh: Bool = False) -> TacticData:
        """Describe Tactics.obtain.

        Args:
            evidence: A premise name, else a registered theorem's name.
            name: The witness's name.
            property: The property's name, or empty.
            fresh: Freshen the names in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DataObtain(evidence.copy(), name.copy(), property.copy(), fresh))

    @staticmethod
    def have(name: String, proposition: ExprData) -> TacticData:
        """Describe Tactics.have.

        Args:
            name: The claim's name.
            proposition: The claim, resolved in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DataHave(name.copy(), proposition))

    @staticmethod
    def define(name: String, body: ExprData) -> TacticData:
        """Describe Tactics.define.

        Args:
            name: The local definition's name.
            body: Its body, resolved in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DataDefine(name.copy(), body))

    @staticmethod
    def exact(evidence: String) -> TacticData:
        """Describe Tactics.exact.

        Args:
            evidence: A premise name, else a registered theorem's name.

        Returns:
            The step.
        """
        return TacticData._step(_DataExact(evidence.copy()))

    @staticmethod
    def apply(theorem: String, type_args: List[TypeData] = List[TypeData](), terms: List[ExprData] = List[ExprData](), using: List[String] = List[String]()) -> TacticData:
        """Describe Tactics.apply.

        Args:
            theorem: A premise name, else a registered theorem's name.
            type_args: Explicit type arguments.
            terms: Explicit leading terms.
            using: Premise or theorem names discharging leading premises.

        Returns:
            The step.
        """
        return TacticData._step(_DataApply(theorem.copy(), type_args.copy(), terms.copy(), using.copy()))

    @staticmethod
    def rfl() -> TacticData:
        """Describe Tactics.rfl.

        Returns:
            The step.
        """
        return TacticData._step(_DataRfl())

    @staticmethod
    def assumption() -> TacticData:
        """Describe Tactics.assumption.

        Returns:
            The step.
        """
        return TacticData._step(_DataAssumption())

    @staticmethod
    def rw(equality: String) -> TacticData:
        """Describe Tactics.rw.

        Args:
            equality: A premise name, else a registered theorem's name.

        Returns:
            The step.
        """
        return TacticData._step(_DataRw(equality.copy()))

    @staticmethod
    def change(target: ExprData, unfold: List[String] = List[String]()) -> TacticData:
        """Describe Tactics.change.

        Args:
            target: The replacement goal, resolved in each goal.
            unfold: Names of global definitions conversion may expand.

        Returns:
            The step.
        """
        return TacticData._step(_DataChange(target, unfold.copy()))

    @staticmethod
    def unfold(definition: String) -> TacticData:
        """Describe Tactics.unfold.

        Args:
            definition: A local definition visible in the goal, else a global definition.

        Returns:
            The step.
        """
        return TacticData._step(_DataUnfold(definition.copy()))

    @staticmethod
    def sorry() -> TacticData:
        """Describe Tactics.sorry.

        Returns:
            The step.
        """
        return TacticData._step(_DataSorry())

    @staticmethod
    def skip() -> TacticData:
        """Describe Tactics.skip.

        Returns:
            The step.
        """
        return TacticData._step(_DataSkip())

    def then(self, next: TacticData) -> TacticData:
        """Describe Tactic.then.

        Args:
            next: The program for each goal this one leaves.

        Returns:
            The sequence.
        """
        return TacticData(_TacticDataNode(_TDThen(self._node, next._node)))

    def or_else(self, alternative: TacticData) -> TacticData:
        """Describe Tactic.or_else.

        Args:
            alternative: The program tried when this one does not match.

        Returns:
            The choice.
        """
        return TacticData(_TacticDataNode(_TDOrElse(self._node, alternative._node)))

    def repeat(self, max_steps: Int = 64) -> TacticData:
        """Describe Tactic.repeat.

        Args:
            max_steps: The bound; a negative one is refused when compiled.

        Returns:
            The repetition.
        """
        return TacticData(_TacticDataNode(_TDRepeat(self._node, max_steps)))

    def all_goals(self) -> TacticData:
        """Describe Tactic.all_goals.

        Returns:
            The program over every active goal.
        """
        return TacticData(_TacticDataNode(_TDAllGoals(self._node)))

    def require_closed(self) -> TacticData:
        """Describe Tactic.require_closed.

        Returns:
            The program that must close the whole draft.
        """
        return TacticData(_TacticDataNode(_TDRequireClosed(self._node)))


@fieldwise_init
struct _GoalFields(Movable):
    var path: List[String]
    var status: String
    var revision: UInt64
    var target: Indirect[_ExprNode]
    var type_params: List[String]
    var variables: List[String]
    var variable_types: List[Indirect[_TypeNode]]
    var premises: List[String]
    var statements: List[Indirect[_ExprNode]]


struct GoalData(ImplicitlyCopyable, Movable, Deinitable):
    """An owned, session-free description of an outstanding goal, for producers without kernel access.

    Variables and premises are listed in context order, outermost first.
    """

    var _fields: ArcPointer[_GoalFields]

    def __init__(out self, var path: List[String], var status: String, revision: UInt64, target: ExprData, var type_params: List[String], var variables: List[String], var variable_types: List[TypeData], var premises: List[String], var statements: List[ExprData]):
        """Internal constructor; use Goal.data.

        Args:
            path: The goal's path.
            status: "open" or "deferred".
            revision: The goal's revision token.
            target: Its target.
            type_params: The proof's type parameter names.
            variables: Visible variable names.
            variable_types: Their types.
            premises: Visible premise names, empty for an unnamed one.
            statements: Their statements.
        """
        var types = List[Indirect[_TypeNode]]()
        for type in variable_types:
            types.append(type._node)
        var exprs = List[Indirect[_ExprNode]]()
        for statement in statements:
            exprs.append(statement._node)
        self._fields = ArcPointer(_GoalFields(path^, status^, revision, target._node, type_params^, variables^, types^, premises^, exprs^))

    def path(self) -> List[String]:
        """Read the goal's path from the theorem root.

        Returns:
            Owned components; Candidate selects the goal by them.
        """
        return self._fields[].path.copy()

    def status(self) -> String:
        """Read whether the goal is open or deferred.

        Returns:
            "open" or "deferred".
        """
        return self._fields[].status.copy()

    def revision(self) -> UInt64:
        """Read the goal's revision token.

        Returns:
            An opaque token naming this goal at this revision; a Candidate
            carrying an older token is refused.
        """
        return self._fields[].revision

    def target(self) -> ExprData:
        """Read the target.

        Returns:
            Its description, with the names the goal displays.
        """
        return ExprData(shared=self._fields[].target)

    def type_params(self) -> List[String]:
        """Read the proof's type parameter names.

        Returns:
            Names, in header order.
        """
        return self._fields[].type_params.copy()

    def variables(self) -> List[String]:
        """Read the names of the visible variables.

        Returns:
            Names, outermost first.
        """
        return self._fields[].variables.copy()

    def variable_types(self) -> List[TypeData]:
        """Read the types of the visible variables.

        Returns:
            One description per variable, in the same order.
        """
        var result = List[TypeData]()
        for node in self._fields[].variable_types:
            result.append(TypeData(shared=node))
        return result^

    def premises(self) -> List[String]:
        """Read the names of the visible premises.

        Returns:
            Names, outermost first; empty for an unnamed premise.
        """
        return self._fields[].premises.copy()

    def statements(self) -> List[ExprData]:
        """Read the statements of the visible premises.

        Returns:
            One description per premise, in the same order.
        """
        var result = List[ExprData]()
        for node in self._fields[].statements:
            result.append(ExprData(shared=node))
        return result^


@fieldwise_init
struct _CandidateFields(Movable):
    var path: List[String]
    var revision: UInt64
    var tactic: Indirect[_TacticDataNode]


struct Candidate(ImplicitlyCopyable, Movable, Deinitable):
    """A tactic program for one goal at one revision, as a remote producer proposes it."""

    var _fields: ArcPointer[_CandidateFields]

    def __init__(out self, path: List[String], revision: UInt64, tactic: TacticData):
        """Bind a data program to a goal.

        Args:
            path: The goal's path, from GoalData.path.
            revision: Its revision token, from GoalData.revision.
            tactic: The program to run on it.
        """
        self._fields = ArcPointer(_CandidateFields(path.copy(), revision, tactic._node))

    def path(self) -> List[String]:
        """Read the goal's path.

        Returns:
            Owned components.
        """
        return self._fields[].path.copy()

    def revision(self) -> UInt64:
        """Read the revision token.

        Returns:
            The token the program was made for.
        """
        return self._fields[].revision

    def tactic(self) -> TacticData:
        """Read the program.

        Returns:
            The shared, immutable program.
        """
        return TacticData(shared=self._fields[].tactic)
