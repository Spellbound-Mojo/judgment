"""A diagnostic renderer of bank nodes: the kernel-term printer behind `show`.

`_show_node` renders a node of a `termbank.dag` bank: the core's heads by their short names, `∧ ∨ → ↔ =` infix and
`¬` prefix, binders named `x0, x1, …` in traversal order, locals as `v` and a number, type variables by name with
their sort atoms in braces, arrows infix, constants with their type arguments in brackets and their term arguments in
parentheses, and an ellipsis at the node bound. A non-core declaration's suffix is `name#` and the bank's declaration
index. A local prints as `v<i>`, `i` the index of its first occurrence in the printout, counted from 0 left to right
(L1.5): the text depends on no name, row or depth, one local can print differently in two printouts, and two locals
never print alike in one. The renderer reads the view only and takes no lock. A literal prints its value, decoded from
the bank's encoding with judgment_core's `decode`. It is private: `show` is the public entry.
"""
from std.collections import Dict
from termbank import Budget
from termbank.dag import (
    DECL_CLASS, DECL_LITERAL_KIND, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DagView, HeadId, HeadRow, NodeId, NodeRow,
    PoolId,
)
from termbank.dag import DeclId as BankDeclId

from judgment_core import LiteralImpl, decode

from .errors import LibError, LibErrorKind, _kernel_error
from .errors import _charge


@fieldwise_init
struct _ShowTask(Copyable):
    var node: UInt32
    var env: Int
    var action: UInt8
    var start: Int
    var end: Int
    var text: String


def _emit(mut out: List[UInt8], text: String, mut budget: Budget) raises LibError:
    _charge(budget, UInt64(text.byte_length()))
    for byte in text.as_bytes():
        out.append(byte)


def _child(view: DagView, n: UInt32, i: Int) raises LibError -> UInt32:
    try:
        return view.child(NodeId(n), i).index
    except e:
        raise _kernel_error("reading the bank: ", e)


def _pool_text(view: DagView, p: PoolId, mut budget: Budget) raises LibError -> String:
    var bytes = List[UInt8]()
    try:
        view.append_bytes(p, bytes)
    except e:
        raise _kernel_error("reading the bank: ", e)
    _charge(budget, UInt64(len(bytes)))
    try:
        return String(from_utf8=Span(bytes))
    except:
        raise LibError(LibErrorKind.SHAPE, "a name is not valid UTF-8")


def _bare(name: String) -> String:
    # A head's name without its kind prefix (`const:`, `type:`, `class:`).
    var at = name.find(":")
    return String(name[byte=at + 1:]) if at >= 0 else name


comptime _CORE_DISPLAY: List[StaticString] = [
    "core.Prop", "Prop", "core.True", "True", "core.False", "False", "core.forall", "forall", "core.exists", "exists",
    "core.and", "and", "core.or", "or", "core.imp", "imp", "core.eq", "eq", "core.not", "not", "core.iff", "iff",
    "core.itself", "itself", "core.TYPE", "TYPE",
]
"""The core's declarations (K1.4) and the names `show` gives them."""


def _core_name(name: String) -> String:
    var pairs = materialize[_CORE_DISPLAY]()
    for i in range(0, len(pairs), 2):
        if name == pairs[i]:
            return String(pairs[i + 1])
    return String()


def _show_node(view: DagView, node: UInt32, mut budget: Budget, max_nodes: Int = 10000) raises LibError -> String:
    """Render a bank node for diagnostics, as `show` renders a checked term.

    Args:
        view: A view that holds the node; the caller keeps it valid for the call.
        node: The node.
        budget: Charged for the traversal, the names read and the text written.
        max_nodes: Maximum node occurrences displayed, types included; zero prints an ellipsis.

    Returns:
        The text.

    Raises:
        LibError: `LIMIT` on work exhaustion; `SHAPE` for a negative bound, a loose bound variable or a literal
            that does not decode; `KERNEL` when the bank refuses a read.
    """
    _charge(budget)
    if max_nodes < 0:
        raise LibError(LibErrorKind.SHAPE, "max_nodes must be nonnegative")
    var core = view.core()
    var tasks = List[_ShowTask]()
    var envs = List[Tuple[Int, String]]()
    # Each local's index of first occurrence, in printing order.
    var locals = Dict[Int, Int]()
    var out = List[UInt8]()
    var count = 0
    tasks.append(_ShowTask(node, -1, 0, 0, 0, ""))
    while len(tasks):
        _charge(budget)
        var task = tasks.pop()
        if task.action == 1:
            _emit(out, task.text, budget)
            continue
        if task.action == 2:
            # Children `start..end` of a node, separated by ", ", then `text`.
            if task.start == task.end:
                _emit(out, task.text, budget)
                continue
            if count == max_nodes:
                _emit(out, "…", budget)
                _emit(out, task.text, budget)
                continue
            tasks.append(_ShowTask(task.node, task.env, 2, task.start + 1, task.end, task.text))
            if task.start + 1 < task.end:
                tasks.append(_ShowTask(task.node, -1, 1, 0, 0, ", "))
            tasks.append(_ShowTask(_child(view, task.node, task.start), task.env, 0, 0, 0, ""))
            continue
        if count == max_nodes:
            _emit(out, "…", budget)
            continue
        count += 1
        var t = task.node
        var row: NodeRow
        try:
            row = view.node(NodeId(t))
        except e:
            raise _kernel_error("reading the bank: ", e)
        var h = row.head.index
        var n = Int(row.arity)
        if h == core.bvar:
            var env = task.env
            var depth = Int(row.payload)
            while depth > 0 and env >= 0:
                _charge(budget)
                env = envs[env][0]
                depth -= 1
            if env < 0:
                raise LibError(LibErrorKind.SHAPE, "a loose bound variable")
            _emit(out, envs[env][1], budget)
        elif h == core.local:
            var at = locals.get(Int(row.payload))
            if not at:
                locals[Int(row.payload)] = len(locals)
                at = locals.get(Int(row.payload))
            _emit(out, String("v", at.value()), budget)
        elif h == core.tvar:
            _emit(out, _pool_text(view, PoolId(UInt32(row.payload)), budget), budget)
            if n:
                _emit(out, "{", budget)
                tasks.append(_ShowTask(t, task.env, 2, 0, n, "}"))
        elif h == core.arrow:
            _emit(out, "(", budget)
            tasks.append(_ShowTask(t, -1, 1, 0, 0, ")"))
            tasks.append(_ShowTask(_child(view, t, 1), task.env, 0, 0, 0, ""))
            tasks.append(_ShowTask(t, -1, 1, 0, 0, " → "))
            tasks.append(_ShowTask(_child(view, t, 0), task.env, 0, 0, 0, ""))
        elif h == core.lam or h == core.let_:
            var name = String("x", len(envs))
            var env = len(envs)
            envs.append((task.env, name))
            _emit(out, "(λ" if h == core.lam else "(let ", budget)
            _emit(out, name, budget)
            _emit(out, ":", budget)
            tasks.append(_ShowTask(t, -1, 1, 0, 0, ")"))
            tasks.append(_ShowTask(_child(view, t, n - 1), env, 0, 0, 0, ""))
            tasks.append(_ShowTask(t, -1, 1, 0, 0, ". " if h == core.lam else " in "))
            if h == core.let_:
                tasks.append(_ShowTask(_child(view, t, 1), task.env, 0, 0, 0, ""))
                tasks.append(_ShowTask(t, -1, 1, 0, 0, " = "))
            tasks.append(_ShowTask(_child(view, t, 0), task.env, 0, 0, 0, ""))
        elif h == core.app:
            tasks.append(_ShowTask(t, task.env, 2, 1, n, ")"))
            tasks.append(_ShowTask(t, -1, 1, 0, 0, "("))
            tasks.append(_ShowTask(_child(view, t, 0), task.env, 0, 0, 0, ""))
        else:
            var head: HeadRow
            var kind: UInt8
            try:
                head = view.head(HeadId(h))
                kind = view.decl_kind(BankDeclId(head.decl))
            except e:
                raise _kernel_error("reading the bank: ", e)
            var d = head.decl
            if kind == DECL_LITERAL_KIND:
                # The literal kind's implementation code is its operand 1 (`SNT…`); the value is the node's pooled
                # bytes. apn's decimal conversion is quadratic in the encoding's size, as `show` charges it.
                var bytes = List[UInt8]()
                var impl: UInt32
                try:
                    impl = view.decl_operand(BankDeclId(d), 1)
                    view.append_bytes(PoolId(UInt32(row.payload)), bytes)
                except e:
                    raise _kernel_error("reading the bank: ", e)
                if impl > 255:
                    raise LibError(LibErrorKind.SHAPE, "a literal kind's implementation code is out of range")
                _charge(budget, UInt64(len(bytes)) * UInt64(len(bytes)) + 1)
                var text: String
                try:
                    text = String(decode(LiteralImpl(UInt8(impl)), Span(bytes)))
                except e:
                    raise LibError(LibErrorKind.SHAPE, String("a literal's value: ", e))
                _emit(out, text, budget)
                continue
            # A constant's leading children are its type arguments; a type constructor's (a type definition's part 0)
            # and a class atom's (a class's part 0) are all arguments, as `show` reads them.
            var whole = (kind == DECL_TYPE_CONSTRUCTOR or ((kind == DECL_TYPE_DEFINITION or kind == DECL_CLASS)
                                                           and head.part == 0))
            var types = 0 if whole else Int(head.arity)
            if types > n:
                types = n
            var name = _bare(_pool_text(view, head.name, budget))
            var short = _core_name(name)
            var symbol = String()
            if short == "and":
                symbol = " ∧ "
            elif short == "or":
                symbol = " ∨ "
            elif short == "imp":
                symbol = " → "
            elif short == "iff":
                symbol = " ↔ "
            elif short == "eq":
                symbol = " = "
            if symbol.byte_length() and n - types == 2:
                _emit(out, "(", budget)
                tasks.append(_ShowTask(t, -1, 1, 0, 0, ")"))
                tasks.append(_ShowTask(_child(view, t, types + 1), task.env, 0, 0, 0, ""))
                tasks.append(_ShowTask(t, -1, 1, 0, 0, symbol))
                tasks.append(_ShowTask(_child(view, t, types), task.env, 0, 0, 0, ""))
            elif short == "not" and n == 1:
                _emit(out, "(¬", budget)
                tasks.append(_ShowTask(t, -1, 1, 0, 0, ")"))
                tasks.append(_ShowTask(_child(view, t, 0), task.env, 0, 0, 0, ""))
            else:
                _emit(out, short if short.byte_length() else String(name, "#", d), budget)
                if n > types:
                    tasks.append(_ShowTask(t, task.env, 2, types, n, ")"))
                    tasks.append(_ShowTask(t, -1, 1, 0, 0, "("))
                if types:
                    tasks.append(_ShowTask(t, task.env, 2, 0, types, "]"))
                    tasks.append(_ShowTask(t, -1, 1, 0, 0, "["))
    _charge(budget, UInt64(len(out)))
    return String(unsafe_from_utf8=Span(out))
