"""Rendering authored syntax: the text of an expression or a type as its author built it.

A session keeps a table of authored syntax beside the kernel's terms: each row a form (atom, application, infix,
binder, power, prefix), a label, its arguments, and for a binder its variable and the variable's type. These
functions render a session's table, and charge every step to the session's allowance.
"""
from .errors import LibError
from ._ws_state import _DagState


def _binder_form(form: Int) -> Bool:
    return form == 3 or form == 4 or form == 7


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
    var pending: List[Tuple[Int, Int, Int]] = [(type_id, 0, minimum)]
    var result = String()
    while len(pending):
        t.fmt_charge(1)
        var event = pending.pop()
        var id = event[0]
        if event[1] == 1:
            result += "("
        elif event[1] == 2:
            result += ")"
        elif event[1] == 3:
            result += " → "
        elif event[1] == 4:
            result += ", "
        elif len(t.types[id].args):
            # An applied constructor κ(τ₁, …, τₖ): arguments are delimited, never grouped.
            var label = t.types[id].label
            var n = len(t.types[id].args)
            t.fmt_charge(UInt64(label.byte_length()) + UInt64(n))
            result += label
            pending.append((id, 2, 0))
            for offset in range(n):
                var slot = n - offset - 1
                pending.append((t.types[id].args[slot], 0, 0))
                if slot > 0:
                    pending.append((id, 4, 0))
            pending.append((id, 1, 0))
        elif t.types[id].domain < 0:
            var label = t.types[id].label
            t.fmt_charge(UInt64(label.byte_length()))
            result += label
        else:
            if event[2] > 0:
                result += "("
                pending.append((id, 2, 0))
            pending.append((t.types[id].codomain, 0, 0))
            pending.append((id, 3, 0))
            pending.append((t.types[id].domain, 0, 1))
    return result^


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
    var form = t.syntax[node].form
    if _binder_form(form):
        return 0
    if form == 2:
        var spelling = t.syntax[node].label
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
    # Numeric atoms include polynomial sums/products, even though they have
    # no authored children. Symbol names are never parsed as mathematics.
    if not t.syntax[node].numeric:
        return 120
    var result = 120
    var offset = 0
    var label = t.syntax[node].label
    for byte in label.as_bytes():
        t.fmt_charge(1)
        if byte == 45 and offset == 0:
            result = min(result, 90)
        elif byte == 47 or byte == 42:
            result = min(result, 80)
        elif byte == 43:
            result = min(result, 70)
        offset += 1
    return result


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
    # Explicit events avoid recursion, including on deeply nested syntax.
    # The third field is the minimum precedence accepted by the parent.
    var events: List[Tuple[Int, Int, Int]] = [(node, 0, 0)]
    var result = String()
    while len(events):
        t.fmt_charge(1)
        var event = events.pop()
        var id = event[0]
        var stage = event[1]
        if stage == 1:
            result += "("
        elif stage == 2:
            result += ")"
        elif stage == 3:
            var label = t.syntax[id].label
            t.fmt_charge(UInt64(label.byte_length()) + 2)
            result += String(" ", label, " ")
        elif stage == 4:
            result += ", "
        elif stage == 5:
            var variable = t.syntax[id].binder
            var name = t.syntax[variable].label
            t.fmt_charge(UInt64(name.byte_length()))
            var kind = format_type(t, t.syntax[id].type_id, 1)
            result += String(t.syntax[id].label, name, ":", kind, ". ")
        elif stage == 6:
            var label = t.syntax[id].label
            t.fmt_charge(UInt64(label.byte_length()))
            result += label
        else:
            var p = precedence(t, id)
            if p < event[2]:
                result += "("
                events.append((id, 2, 0))
            var form = t.syntax[id].form
            if form == 0:
                var label = t.syntax[id].label
                t.fmt_charge(UInt64(label.byte_length()))
                result += label
            elif form == 2:
                var left = p
                var right = p + 1
                var spelling = t.syntax[id].label
                if spelling == "→":
                    left += 1
                    right -= 1
                elif spelling == "=" or spelling == "↔":
                    left += 1
                events.append((t.syntax[id].args[1], 0, right))
                events.append((id, 3, 0))
                events.append((t.syntax[id].args[0], 0, left))
            elif _binder_form(form):
                events.append((t.syntax[id].args[0], 0, 0))
                events.append((id, 5, 0))
            elif form == 5:
                events.append((id, 6, 0))
                events.append((t.syntax[id].args[0], 0, p + 1))
            elif form == 6:
                events.append((t.syntax[id].args[0], 0, p + 1))
                events.append((id, 6, 0))
            else:
                var n = len(t.syntax[id].args)
                events.append((id, 2, 0))
                for offset in range(n):
                    t.fmt_charge(1)
                    var slot = n - offset - 1
                    events.append((t.syntax[id].args[slot], 0, 0))
                    if slot > 0:
                        events.append((id, 4, 0))
                events.append((id, 1, 0))
                events.append((t.syntax[id].function, 0, p))
    return result^
