"""Plain-data tactic programs, expressions, types, goal descriptions, and candidates.

These values hold no session reference: they are owned, immutable trees shared
by an atomic reference count, so producers can build them without a kernel and
pass them between threads. `Proof.compile` turns a program into a tactic, and
names are resolved in each goal when a step runs (library/spec/authoring.md).
"""

from std.memory import ArcPointer


@fieldwise_init
struct _TypeNode(Movable):
    var kind: Int  # 0 a name, 1 an arrow, 2 Prop
    var name: String
    # Nodes hold nodes, never the public wrappers: a cycle through a wrapper's
    # conformances can stop the compiler proving the wrapper Deinitable.
    var children: List[ArcPointer[_TypeNode]]


struct TypeData(ImplicitlyCopyable, Movable, Deinitable):
    """An owned, immutable description of a type, with no session reference.

    A name is resolved when a data program runs: a type parameter of the
    selected goal's proof header, then a nullary type of the goal's theory.
    Values are shared by reference count and can cross threads.
    """

    var _node: ArcPointer[_TypeNode]

    def __init__(out self, var node: _TypeNode):
        """Internal constructor; use the static constructors.

        Args:
            node: The immutable node.
        """
        self._node = ArcPointer(node^)

    def __init__(out self, *, shared: ArcPointer[_TypeNode]):
        """Internal constructor sharing an existing node.

        Args:
            shared: The node.
        """
        self._node = shared

    def _child(self, i: Int) -> TypeData:
        return TypeData(shared=self._node[].children[i])

    @staticmethod
    def name(name: String) -> TypeData:
        """Describe a type by name.

        Args:
            name: A proof type parameter or a nullary type of the theory.

        Returns:
            The description; nothing is resolved yet.
        """
        return TypeData(_TypeNode(0, name.copy(), List[ArcPointer[_TypeNode]]()))

    @staticmethod
    def arrow(domain: TypeData, codomain: TypeData) -> TypeData:
        """Describe a function type.

        Args:
            domain: The argument type.
            codomain: The result type.

        Returns:
            The description of domain → codomain.
        """
        return TypeData(_TypeNode(1, String(), [domain._node, codomain._node]))

    @staticmethod
    def prop() -> TypeData:
        """Describe the built-in proposition type.

        Returns:
            The description of Prop.
        """
        return TypeData(_TypeNode(2, String(), List[ArcPointer[_TypeNode]]()))

    def format(self) -> String:
        """Render the description, without resolving it.

        Returns:
            Names, Prop, and right-associated arrows with parentheses on the left.
        """
        var result = String()
        var pending: List[Tuple[TypeData, Int]] = [(self, 0)]
        while len(pending):
            var item = pending.pop()
            if item[1] == 1:
                result += ")"
                continue
            if item[1] == 2:
                result += " → "
                continue
            ref node = item[0]._node[]
            if node.kind == 0:
                result += node.name
            elif node.kind == 2:
                result += "Prop"
            else:
                var left = item[0]._child(0)
                var nested = left._node[].kind == 1
                pending.append((item[0]._child(1), 0))
                pending.append((item[0], 2))
                if nested:
                    pending.append((item[0], 1))
                pending.append((left, 0))
                if nested:
                    result += "("
        return result^


@fieldwise_init
struct _ExprNode(Movable):
    # 0 a name, 1 an application, 2 a binder, 3 an infix symbol, 4 a prefix
    # symbol, 5 an integer numeral, 6 a rational numeral, 7 a power.
    var kind: Int
    var text: String  # the name, symbol, or binder name
    var symbol: String  # a binder's ∀, ∃, or λ
    var number: Int  # an integer, a numerator, or an exponent
    var denominator: Int
    var type: Optional[ArcPointer[_TypeNode]]
    var children: List[ArcPointer[_ExprNode]]


struct ExprData(ImplicitlyCopyable, Movable, Deinitable):
    """An owned, immutable description of an expression, with no session reference.

    Nothing is parsed and display strings are never input. Names are resolved
    when a data program runs, in the selected goal: an enclosing binder of
    the description, then a visible local or header parameter of the goal,
    then a global of the goal's theory. Values are shared by reference count
    and can cross threads.
    """

    var _node: ArcPointer[_ExprNode]

    def __init__(out self, var node: _ExprNode):
        """Internal constructor; use the static constructors.

        Args:
            node: The immutable node.
        """
        self._node = ArcPointer(node^)

    def __init__(out self, *, shared: ArcPointer[_ExprNode]):
        """Internal constructor sharing an existing node.

        Args:
            shared: The node.
        """
        self._node = shared

    def _child(self, i: Int) -> ExprData:
        return ExprData(shared=self._node[].children[i])

    def _type(self) -> TypeData:
        return TypeData(shared=self._node[].type.value())

    @staticmethod
    def _make(kind: Int, text: String, children: List[ExprData], number: Int = 0, symbol: String = "", type: Optional[TypeData] = None, denominator: Int = 1) -> ExprData:
        var nodes = List[ArcPointer[_ExprNode]]()
        for child in children:
            nodes.append(child._node)
        var kind_node: Optional[ArcPointer[_TypeNode]] = None
        if type:
            kind_node = type.value()._node
        return ExprData(_ExprNode(kind, text.copy(), symbol.copy(), number, denominator, kind_node, nodes^))

    @staticmethod
    def name(name: String) -> ExprData:
        """Describe a variable, parameter, or constant by name.

        Args:
            name: The name to resolve in each goal.

        Returns:
            The description.
        """
        return ExprData._make(0, name, List[ExprData]())

    @staticmethod
    def app(function: ExprData, args: List[ExprData]) -> ExprData:
        """Describe a function applied to arguments.

        Args:
            function: The function.
            args: Its arguments, in order.

        Returns:
            The description.
        """
        var children: List[ExprData] = [function]
        for arg in args:
            children.append(arg)
        return ExprData._make(1, String(), children)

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
        return ExprData._make(2, variable, [body], symbol="∀", type=type)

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
        return ExprData._make(2, variable, [body], symbol="∃", type=type)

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
        return ExprData._make(2, variable, [body], symbol="λ", type=type)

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
        return ExprData._make(3, symbol, [left, right])

    @staticmethod
    def prefix(symbol: String, operand: ExprData) -> ExprData:
        """Describe a prefix operation.

        Args:
            symbol: ¬ for negation, or - through the operand's arithmetic profile.
            operand: The operand.

        Returns:
            The description.
        """
        return ExprData._make(4, symbol, [operand])

    @staticmethod
    def integer(value: Int) -> ExprData:
        """Describe an integer numeral, typed by the other operand of an infix operation.

        Args:
            value: The numeral.

        Returns:
            The description.
        """
        return ExprData._make(5, String(), List[ExprData](), number=value)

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
        return ExprData._make(6, String(), List[ExprData](), number=numerator, denominator=denominator)

    @staticmethod
    def power(base: ExprData, exponent: Int) -> ExprData:
        """Describe a natural power through the base's arithmetic profile.

        Args:
            base: The base.
            exponent: A nonnegative exponent.

        Returns:
            The description of base ** exponent.
        """
        return ExprData._make(7, String(), [base], number=exponent)

    def format(self) -> String:
        """Render the description, fully parenthesized, without resolving it.

        Returns:
            The text; it is display only and is never read back.
        """
        var result = String()
        var pending: List[Tuple[ExprData, Int, String]] = [(self, 0, String())]
        while len(pending):
            var item = pending.pop()
            if item[1] == 1:
                result += item[2]
                continue
            ref node = item[0]._node[]
            if node.kind == 0:
                result += node.text
            elif node.kind == 5:
                result += String(node.number)
            elif node.kind == 6:
                result += String(node.number, "/", node.denominator)
            elif node.kind == 1:
                pending.append((item[0], 1, String(")")))
                for i in range(len(node.children) - 1, 0, -1):
                    pending.append((item[0]._child(i), 0, String()))
                    if i > 1:
                        pending.append((item[0], 1, String(", ")))
                pending.append((item[0], 1, String("(")))
                pending.append((item[0]._child(0), 0, String()))
            elif node.kind == 2:
                result += String(node.symbol, node.text, ":", item[0]._type().format(), ". ")
                pending.append((item[0]._child(0), 0, String()))
            elif node.kind == 3:
                pending.append((item[0], 1, String(")")))
                pending.append((item[0]._child(1), 0, String()))
                pending.append((item[0], 1, String(" ", node.text, " ")))
                pending.append((item[0]._child(0), 0, String()))
                result += "("
            elif node.kind == 4:
                result += node.text
                pending.append((item[0]._child(0), 0, String()))
            else:
                pending.append((item[0], 1, String(" ** ", node.number, ")")))
                pending.append((item[0]._child(0), 0, String()))
                result += "("
        return result^


comptime _DATA_INTRO = 0
comptime _DATA_INTRO_VAR = 1
comptime _DATA_SPLIT = 2
comptime _DATA_LEFT = 3
comptime _DATA_RIGHT = 4
comptime _DATA_WITNESS = 5
comptime _DATA_CASES = 6
comptime _DATA_OBTAIN = 7
comptime _DATA_HAVE = 8
comptime _DATA_DEFINE = 9
comptime _DATA_EXACT = 10
comptime _DATA_APPLY = 11
comptime _DATA_RFL = 12
comptime _DATA_ASSUMPTION = 13
comptime _DATA_RW = 14
comptime _DATA_CHANGE = 15
comptime _DATA_UNFOLD = 16
comptime _DATA_SORRY = 17
comptime _DATA_SKIP = 18


@fieldwise_init
struct _DataPrimitive(Movable):
    # One step as data: its code, names, expressions and types, in the order
    # the step's constructor documents, and whether new names are freshened.
    var code: Int
    var names: List[String]
    var exprs: List[ArcPointer[_ExprNode]]
    var types: List[ArcPointer[_TypeNode]]
    var fresh: Bool

    def expr(self, i: Int) -> ExprData:
        return ExprData(shared=self.exprs[i])

    def type(self, i: Int) -> TypeData:
        return TypeData(shared=self.types[i])


@fieldwise_init
struct _TacticDataNode(Movable):
    # 0 a step, 1 then, 2 or_else, 3 repeat (bound), 4 all_goals, 5 require_closed.
    var kind: Int
    var primitive: Optional[ArcPointer[_DataPrimitive]]
    var children: List[ArcPointer[_TacticDataNode]]
    var bound: Int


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

    var _node: ArcPointer[_TacticDataNode]

    def __init__(out self, var node: _TacticDataNode):
        """Internal constructor; use the static constructors.

        Args:
            node: The immutable node.
        """
        self._node = ArcPointer(node^)

    def __init__(out self, *, shared: ArcPointer[_TacticDataNode]):
        """Internal constructor sharing an existing node.

        Args:
            shared: The node.
        """
        self._node = shared

    def _child(self, i: Int) -> TacticData:
        return TacticData(shared=self._node[].children[i])

    @staticmethod
    def _step(code: Int, var names: List[String] = List[String](), var exprs: List[ExprData] = List[ExprData](), var types: List[TypeData] = List[TypeData](), fresh: Bool = False) -> TacticData:
        var expr_nodes = List[ArcPointer[_ExprNode]]()
        for expr in exprs:
            expr_nodes.append(expr._node)
        var type_nodes = List[ArcPointer[_TypeNode]]()
        for type in types:
            type_nodes.append(type._node)
        var primitive = ArcPointer(_DataPrimitive(code, names^, expr_nodes^, type_nodes^, fresh))
        return TacticData(_TacticDataNode(0, Optional(primitive^), List[ArcPointer[_TacticDataNode]](), 0))

    @staticmethod
    def intro(name: String = "h", fresh: Bool = False) -> TacticData:
        """Describe Tactics.intro.

        Args:
            name: The premise name.
            fresh: Freshen the name in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_INTRO, [name.copy()], fresh=fresh)

    @staticmethod
    def intro_var(name: String = "x", fresh: Bool = False) -> TacticData:
        """Describe Tactics.intro_var.

        Args:
            name: The variable name.
            fresh: Freshen the name in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_INTRO_VAR, [name.copy()], fresh=fresh)

    @staticmethod
    def split() -> TacticData:
        """Describe Tactics.split.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_SPLIT)

    @staticmethod
    def choose_left() -> TacticData:
        """Describe Tactics.choose_left.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_LEFT)

    @staticmethod
    def choose_right() -> TacticData:
        """Describe Tactics.choose_right.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_RIGHT)

    @staticmethod
    def witness(value: ExprData) -> TacticData:
        """Describe Tactics.witness.

        Args:
            value: The witness, resolved in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_WITNESS, exprs=[value])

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
        return TacticData._step(_DATA_CASES, [evidence.copy(), left_name.copy(), right_name.copy()])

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
        return TacticData._step(_DATA_OBTAIN, [evidence.copy(), name.copy(), property.copy()], fresh=fresh)

    @staticmethod
    def have(name: String, proposition: ExprData) -> TacticData:
        """Describe Tactics.have.

        Args:
            name: The claim's name.
            proposition: The claim, resolved in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_HAVE, [name.copy()], [proposition])

    @staticmethod
    def define(name: String, body: ExprData) -> TacticData:
        """Describe Tactics.define.

        Args:
            name: The local definition's name.
            body: Its body, resolved in each goal.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_DEFINE, [name.copy()], [body])

    @staticmethod
    def exact(evidence: String) -> TacticData:
        """Describe Tactics.exact.

        Args:
            evidence: A premise name, else a registered theorem's name.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_EXACT, [evidence.copy()])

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
        var names: List[String] = [theorem.copy()]
        for name in using:
            names.append(name.copy())
        return TacticData._step(_DATA_APPLY, names^, terms.copy(), type_args.copy())

    @staticmethod
    def rfl() -> TacticData:
        """Describe Tactics.rfl.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_RFL)

    @staticmethod
    def assumption() -> TacticData:
        """Describe Tactics.assumption.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_ASSUMPTION)

    @staticmethod
    def rw(equality: String) -> TacticData:
        """Describe Tactics.rw.

        Args:
            equality: A premise name, else a registered theorem's name.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_RW, [equality.copy()])

    @staticmethod
    def change(target: ExprData, unfold: List[String] = List[String]()) -> TacticData:
        """Describe Tactics.change.

        Args:
            target: The replacement goal, resolved in each goal.
            unfold: Names of global definitions conversion may expand.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_CHANGE, unfold.copy(), [target])

    @staticmethod
    def unfold(definition: String) -> TacticData:
        """Describe Tactics.unfold.

        Args:
            definition: A local definition visible in the goal, else a global definition.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_UNFOLD, [definition.copy()])

    @staticmethod
    def sorry() -> TacticData:
        """Describe Tactics.sorry.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_SORRY)

    @staticmethod
    def skip() -> TacticData:
        """Describe Tactics.skip.

        Returns:
            The step.
        """
        return TacticData._step(_DATA_SKIP)

    def then(self, next: TacticData) -> TacticData:
        """Describe Tactic.then.

        Args:
            next: The program for each goal this one leaves.

        Returns:
            The sequence.
        """
        return TacticData(_TacticDataNode(1, None, [self._node, next._node], 0))

    def or_else(self, alternative: TacticData) -> TacticData:
        """Describe Tactic.or_else.

        Args:
            alternative: The program tried when this one does not match.

        Returns:
            The choice.
        """
        return TacticData(_TacticDataNode(2, None, [self._node, alternative._node], 0))

    def repeat(self, max_steps: Int = 64) -> TacticData:
        """Describe Tactic.repeat.

        Args:
            max_steps: The bound; a negative one is refused when compiled.

        Returns:
            The repetition.
        """
        return TacticData(_TacticDataNode(3, None, [self._node], max_steps))

    def all_goals(self) -> TacticData:
        """Describe Tactic.all_goals.

        Returns:
            The program over every active goal.
        """
        return TacticData(_TacticDataNode(4, None, [self._node], 0))

    def require_closed(self) -> TacticData:
        """Describe Tactic.require_closed.

        Returns:
            The program that must close the whole draft.
        """
        return TacticData(_TacticDataNode(5, None, [self._node], 0))


@fieldwise_init
struct _GoalFields(Movable):
    var path: List[String]
    var status: String
    var revision: UInt64
    var target: ArcPointer[_ExprNode]
    var type_params: List[String]
    var variables: List[String]
    var variable_types: List[ArcPointer[_TypeNode]]
    var premises: List[String]
    var statements: List[ArcPointer[_ExprNode]]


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
        var types = List[ArcPointer[_TypeNode]]()
        for type in variable_types:
            types.append(type._node)
        var exprs = List[ArcPointer[_ExprNode]]()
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
    var tactic: ArcPointer[_TacticDataNode]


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
