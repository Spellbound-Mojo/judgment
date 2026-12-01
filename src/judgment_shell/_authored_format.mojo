"""Rendering authored syntax: the text of an expression or a type as its author built it.

A session keeps a table of authored syntax beside the kernel's terms: each row a form (atom, application, infix,
binder, power, prefix), a label, its arguments, and for a binder its variable and the variable's type. These
functions render a session's table, and charge every step to the session's allowance.
"""
from fp.adt import GraphFoldHandler, GraphView, dag_fold
from termbank import Budget

from .errors import LibError, LibErrorKind
from ._ws_state import _DagState, _DagSyntax, _DagTypeSyntax


@always_inline
def _fmt_charge(mut budget: Budget, amount: UInt64) raises LibError:
    try:
        budget.charge(amount)
    except e:
        raise LibError(LibErrorKind.LIMIT, String(e))


def _binder_form(form: Int) -> Bool:
    return form == 3 or form == 4 or form == 7


struct _TypeFormatGraphView[o: ImmOrigin](GraphView, Movable):
    comptime Node = Int
    comptime Error = Never
    var types: Pointer[List[_DagTypeSyntax], Self.o]

    @always_inline
    def __init__(out self, types: Pointer[List[_DagTypeSyntax], Self.o]):
        self.types = types

    @always_inline
    def node_key(self, node: Int) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: Int) -> Int:
        ref row = self.types[][node]
        if len(row.args):
            return len(row.args)
        if row.domain < 0:
            return 0
        return 2

    @always_inline
    def child(self, node: Int, index: Int) -> Int:
        ref row = self.types[][node]
        if len(row.args):
            return row.args[index]
        return row.domain if index == 0 else row.codomain


struct _TypeFormatFold[to: ImmOrigin, bo: MutOrigin, oo: MutOrigin](GraphFoldHandler, Movable):
    comptime Node = Int
    comptime Result = UInt8
    # State = (minimum, sep): sep 0 = none, 1 = " → ", 2 = ", ".
    comptime State = Tuple[Int, Int]
    comptime Error = LibError
    var types: Pointer[List[_DagTypeSyntax], Self.to]
    var budget: Pointer[Budget, Self.bo]
    var out: Pointer[String, Self.oo]

    def __init__(
        out self,
        types: Pointer[List[_DagTypeSyntax], Self.to],
        budget: Pointer[Budget, Self.bo],
        out_str: Pointer[String, Self.oo],
    ):
        self.types = types
        self.budget = budget
        self.out = out_str

    def enter(mut self, id: Int, state: Tuple[Int, Int]) raises LibError -> Optional[UInt8]:
        var sep = state[1]
        if sep == 1:
            _fmt_charge(self.budget[], 1)
            self.out[] += " → "
        elif sep == 2:
            _fmt_charge(self.budget[], 1)
            self.out[] += ", "
        _fmt_charge(self.budget[], 1)
        ref row = self.types[][id]
        if len(row.args):
            # An applied constructor κ(τ₁, …, τₖ): arguments are delimited, never grouped.
            _fmt_charge(self.budget[], UInt64(row.label.byte_length()) + UInt64(len(row.args)) + 1)
            self.out[] += row.label
            self.out[] += "("
            return None
        if row.domain < 0:
            _fmt_charge(self.budget[], UInt64(row.label.byte_length()))
            self.out[] += row.label
            return UInt8(0)
        if state[0] > 0:
            self.out[] += "("
        return None

    @always_inline
    def child_state(self, id: Int, state: Tuple[Int, Int], index: Int, child: Int) -> Tuple[Int, Int]:
        if len(self.types[][id].args):
            return (0, 0 if index == 0 else 2)
        return (1, 0) if index == 0 else (0, 1)

    @always_inline
    def fold(mut self, id: Int, state: Tuple[Int, Int], children: Span[UInt8, _]) raises LibError -> UInt8:
        if len(self.types[][id].args) or state[0] > 0:
            _fmt_charge(self.budget[], 1)
            self.out[] += ")"
        return UInt8(0)


def _format_type(types: List[_DagTypeSyntax], mut budget: Budget, type_id: Int, minimum: Int = 0) raises LibError -> String:
    var result = String()
    var graph = _TypeFormatGraphView(Pointer(to=types))
    var handler = _TypeFormatFold(Pointer(to=types), Pointer(to=budget), Pointer(to=result))
    _ = dag_fold(graph, type_id, handler, (minimum, 0))
    return result^


def format_type(mut t: _DagState, type_id: Int, minimum: Int = 0) raises LibError -> String:
    """Render a type row: arrows associate to the right, an applied constructor's arguments are delimited.


    Args:
        t: The session's state.
        type_id: The row.
        minimum: 1 to parenthesize an arrow, as a domain does.

    Returns:
        The text.

    Raises:
        LibError: For a stale row or an exhausted allowance.
    """
    return _format_type(t.types, t.budget, type_id, minimum)


def _non_atom_precedence(syntax: List[_DagSyntax], node: Int) -> Int:
    var form = syntax[node].form
    if _binder_form(form):
        return 0
    if form == 2:
        ref spelling = syntax[node].label
        if spelling == "↔":
            return 10
        if spelling == "→":
            return 20
        if spelling == "∨":
            return 30
        if spelling == "∧":
            return 40
        if spelling == "+" or spelling == "-":
            return 70
        if spelling == "*":
            return 80
        return 60  # Equality is nonassociative.
    if form == 6:
        return 90
    if form == 5:
        return 100
    if form == 1:
        return 110
    return 120


def _precedence(syntax: List[_DagSyntax], mut budget: Budget, node: Int) raises LibError -> Int:
    var form = syntax[node].form
    if form != 0:
        return _non_atom_precedence(syntax, node)
    # Numeric atoms include polynomial sums/products, even though they have
    # no authored children. Symbol names are never parsed as mathematics.
    if not syntax[node].numeric:
        return 120
    var result = 120
    var offset = 0
    ref label = syntax[node].label
    for byte in label.as_bytes():
        _fmt_charge(budget, 1)
        if byte == 45 and offset == 0:
            result = min(result, 90)
        elif byte == 47 or byte == 42:
            result = min(result, 80)
        elif byte == 43:
            result = min(result, 70)
        offset += 1
    return result


def precedence(mut t: _DagState, node: Int) raises LibError -> Int:
    """A syntax row's binding strength: binders 0, ↔ 10, → 20, ∨ 30, ∧ 40, = 60, + and - 70, * 80, prefix 90,
    power 100, application 110, atoms 120 (a numeral by the operators its label holds).


    Args:
        t: The session's state.
        node: The row.

    Returns:
        The precedence.

    Raises:
        LibError: For an exhausted allowance.
    """
    return _precedence(t.syntax, t.budget, node)


struct _SyntaxFormatGraphView[o: ImmOrigin](GraphView, Movable):
    comptime Node = Int
    comptime Error = Never
    var syntax: Pointer[List[_DagSyntax], Self.o]

    @always_inline
    def __init__(out self, syntax: Pointer[List[_DagSyntax], Self.o]):
        self.syntax = syntax

    @always_inline
    def node_key(self, node: Int) -> UInt64:
        return UInt64(node)

    @always_inline
    def child_count(self, node: Int) -> Int:
        ref row = self.syntax[][node]
        if row.form == 0:
            return 0
        if row.form == 2:
            return 2
        if _binder_form(row.form) or row.form == 5 or row.form == 6:
            return 1
        return 1 + len(row.args)

    @always_inline
    def child(self, node: Int, index: Int) -> Int:
        ref row = self.syntax[][node]
        if row.form == 2:
            return row.args[index]
        if _binder_form(row.form) or row.form == 5 or row.form == 6:
            return row.args[0]
        if index == 0:
            return row.function
        return row.args[index - 1]


struct _SyntaxFormatFold[so: ImmOrigin, to: ImmOrigin, bo: MutOrigin, oo: MutOrigin](GraphFoldHandler, Movable):
    comptime Node = Int
    comptime Result = UInt8
    # State = (min_prec, sep_kind, sep_parent): sep_kind 0 = none, 1 = "(", 2 = ", ", 3 = " <label> ".
    comptime State = Tuple[Int, Int, Int]
    comptime Error = LibError
    var syntax: Pointer[List[_DagSyntax], Self.so]
    var types: Pointer[List[_DagTypeSyntax], Self.to]
    var budget: Pointer[Budget, Self.bo]
    var out: Pointer[String, Self.oo]
    var close_parens: List[Bool]

    def __init__(
        out self,
        syntax: Pointer[List[_DagSyntax], Self.so],
        types: Pointer[List[_DagTypeSyntax], Self.to],
        budget: Pointer[Budget, Self.bo],
        out_str: Pointer[String, Self.oo],
    ):
        self.syntax = syntax
        self.types = types
        self.budget = budget
        self.out = out_str
        self.close_parens = List[Bool]()

    def enter(mut self, id: Int, state: Tuple[Int, Int, Int]) raises LibError -> Optional[UInt8]:
        var sep_kind = state[1]
        if sep_kind == 1:
            _fmt_charge(self.budget[], 1)
            self.out[] += "("
        elif sep_kind == 2:
            _fmt_charge(self.budget[], 1)
            self.out[] += ", "
        elif sep_kind == 3:
            ref lbl = self.syntax[][state[2]].label
            _fmt_charge(self.budget[], UInt64(lbl.byte_length()) + 3)
            self.out[] += String(" ", lbl, " ")
        _fmt_charge(self.budget[], 1)
        var p = _precedence(self.syntax[], self.budget[], id)
        var grouped = p < state[0]
        if grouped:
            self.out[] += "("
        ref row = self.syntax[][id]
        if row.form == 0:
            _fmt_charge(self.budget[], UInt64(row.label.byte_length()))
            self.out[] += row.label
            if grouped:
                _fmt_charge(self.budget[], 1)
                self.out[] += ")"
            return UInt8(0)
        self.close_parens.append(grouped)
        if _binder_form(row.form):
            _fmt_charge(self.budget[], 1)
            ref name = self.syntax[][row.binder].label
            _fmt_charge(self.budget[], UInt64(name.byte_length()))
            var kind = _format_type(self.types[], self.budget[], row.type_id, 1)
            self.out[] += String(row.label, name, ":", kind, ". ")
        elif row.form == 6:
            _fmt_charge(self.budget[], UInt64(row.label.byte_length()) + 1)
            self.out[] += row.label
        elif row.form != 2 and row.form != 5:
            _fmt_charge(self.budget[], UInt64(len(row.args)))
        return None

    def child_state(self, id: Int, state: Tuple[Int, Int, Int], index: Int, child: Int) -> Tuple[Int, Int, Int]:
        ref row = self.syntax[][id]
        var p = _non_atom_precedence(self.syntax[], id)
        if row.form == 2:
            var left = p
            var right = p + 1
            if row.label == "→":
                left += 1
                right -= 1
            elif row.label == "=" or row.label == "↔":
                left += 1
            return (left, 0, -1) if index == 0 else (right, 3, id)
        if _binder_form(row.form):
            return (0, 0, -1)
        if row.form == 5 or row.form == 6:
            return (p + 1, 0, -1)
        if index == 0:
            return (p, 0, -1)
        if index == 1:
            return (0, 1, -1)
        return (0, 2, -1)

    def fold(mut self, id: Int, state: Tuple[Int, Int, Int], children: Span[UInt8, _]) raises LibError -> UInt8:
        ref row = self.syntax[][id]
        if row.form == 5:
            _fmt_charge(self.budget[], UInt64(row.label.byte_length()) + 1)
            self.out[] += row.label
        elif row.form != 2 and not _binder_form(row.form) and row.form != 6:
            if len(row.args) == 0:
                _fmt_charge(self.budget[], 2)
                self.out[] += "()"
            else:
                _fmt_charge(self.budget[], 1)
                self.out[] += ")"
        if self.close_parens.pop():
            _fmt_charge(self.budget[], 1)
            self.out[] += ")"
        return UInt8(0)


def format_syntax(mut t: _DagState, node: Int) raises LibError -> String:
    """Render a syntax row with parentheses where precedence or authored grouping requires them.


    Args:
        t: The session's table; the caller checks that `node` is live.
        node: The row.

    Returns:
        The text; terms are not normalized or reassociated.

    Raises:
        LibError: For a stale type row or an exhausted allowance.
    """
    var result = String()
    var graph = _SyntaxFormatGraphView(Pointer(to=t.syntax))
    var handler = _SyntaxFormatFold(
        Pointer(to=t.syntax), Pointer(to=t.types), Pointer(to=t.budget), Pointer(to=result)
    )
    _ = dag_fold(graph, node, handler, (0, 0, -1))
    return result^
