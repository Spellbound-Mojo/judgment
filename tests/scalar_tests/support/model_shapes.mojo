"""The model's proved statements against the default profile's, independently of the model's builders (X8.2)."""
from std.collections import Dict
from termbank import Budget
from termbank.dag import NONE, NodeId
from judgment_core import LiteralOp
from judgment_shell import Expr, Session, literal_binding
from judgment_shell._ws_state import _pool_string
from judgment_shell.ws_session import Session
from judgment_shell._dag_views import K_APPLY, K_CONSTANT, K_LAMBDA, K_LITERAL

from library.support.dag_identity import NewReader, decl_name


struct ModelNumerals(Movable):
    """Compare ground arithmetic using the actual checked default profile's literal operations."""

    var reference: Session
    var values: Dict[String, Expr]
    var ops: Dict[String, Expr]

    def __init__(out self, d: Session, mut budget: Budget) raises:
        self.reference = Session(_state=d._state.copy())
        self.values = Dict[String, Expr]()
        self.ops = Dict[String, Expr]()
        var binding = literal_binding(d, d.literal_kind_named("scalar.rationals").declaration(), budget)
        var reader = NewReader(List[String]())
        for pair in binding.operations:
            var head = reader.term(d, pair[1].node(), budget)
            if pair[0] == Int(LiteralOp.ZERO.code) or pair[0] == Int(LiteralOp.ONE.code):
                self.values[head] = pair[1]
            else:
                self.ops[head] = pair[1]

    def literal(mut self, d: Session, node: UInt32, var text: String) raises -> String:
        if not text.startswith("LIT:scalar.rationals="):
            return text^
        if text == "LIT:scalar.rationals=0":
            return String("C:scalar.zero[]")
        if text == "LIT:scalar.rationals=1":
            return String("C:scalar.one[]")
        if text not in self.values:
            ref st = d._state[]
            var v = st.engine.literal_read(UInt64(node), st.work)
            if not v:
                raise Error("unreadable exact rational in the model comparison")
            self.values[text] = self.reference.literal(self.reference.literal_kind_named("scalar.rationals"),
                                                       v.value().value)
        return text^

    def fold(mut self, head: String, parts: List[String], mut budget: Budget) raises -> Optional[String]:
        var operation = self.ops.get(head)
        if not operation or not len(parts):
            return None
        var args = List[Expr]()
        for part in parts:
            budget.charge(1)
            var n = self.values.get(part)
            if not n:
                return None
            args.append(n.value())
        var result: Expr
        if _unit_of(head) and len(args) > 1:
            result = args[0]
            for i in range(1, len(args)):
                result = operation.value().apply([result, args[i]])
        else:
            result = operation.value().apply(args)
        ref st = self.reference._state[]
        var core = st.ws[][].view().core()
        if result.node() == core.true_ or result.node() == core.false_:
            var reader = NewReader(List[String]())
            return reader.term(self.reference, result.node(), budget)
        var n = st.engine.literal_read(UInt64(result.node()), st.work)
        if not n:
            return None
        var text = String("LIT:scalar.rationals=", n.value().value)
        if text == "LIT:scalar.rationals=0":
            return String("C:scalar.zero[]")
        if text == "LIT:scalar.rationals=1":
            return String("C:scalar.one[]")
        self.values[text] = result
        return text^


def _rename(text: String) -> String:
    return text.replace("scalar.model.", "scalar.")


def _unit_of(head: String) -> String:
    if head == "C:scalar.plus[]":
        return "C:scalar.zero[]"
    if head == "C:scalar.times[]":
        return "C:scalar.one[]"
    return String()


def _sorted(var parts: List[String]) -> List[String]:
    for i in range(1, len(parts)):
        var j = i
        while j > 0 and parts[j] < parts[j - 1]:
            parts.swap_elements(j, j - 1)
            j -= 1
    return parts^


def _split(d: Session, node: UInt32, mut numerals: ModelNumerals, mut shapes: Dict[UInt32, String], mut budget: Budget) raises -> Tuple[String, List[UInt32], Bool]:
    var reader = NewReader(List[String]())
    ref st = d._state[]
    var view = st.ws[][].view()
    var row = view.node(NodeId(node))
    var head = view.head(row.head)
    if head.bvar:
        return (String("B", row.payload), List[UInt32](), False)
    var c = view.head_class(row.head)
    if c == K_LAMBDA:
        var ty = _rename(reader.type_(d, view.child(NodeId(node), 0).index, budget))
        var body = model_shape(d, view.child(NodeId(node), 1).index, numerals, shapes, budget)
        return (String("L:", ty, ".", body), List[UInt32](), False)
    var head_text: String
    var first: Int
    if c == K_APPLY:
        head_text = model_shape(d, view.child(NodeId(node), 0).index, numerals, shapes, budget)
        first = 1
    elif c == K_CONSTANT:
        var n = Int(st.engine.instance_arity(UInt64(row.head.index), st.work))
        var name = decl_name(d, head.decl)
        if (not name or head.part != 0) and head.name.index != NONE:
            var full = _pool_string(view, head.name)
            name = String(full[byte=6:]) if full.startswith("const:") else full
        head_text = String("C:", _rename(name), "[")
        for i in range(n):
            head_text += _rename(reader.type_(d, view.child(NodeId(node), i).index, budget)) + ";"
        head_text += "]"
        if Int(row.arity) == n:
            return (head_text, List[UInt32](), False)
        first = n
    elif c == K_LITERAL:
        return (numerals.literal(d, node, _rename(reader.term(d, node, budget))), List[UInt32](), False)
    else:
        raise Error(String("a node of head class ", Int(c), " the reader does not read"))
    var arguments = List[UInt32]()
    for i in range(first, Int(row.arity)):
        arguments.append(view.child(NodeId(node), i).index)
    return (head_text, arguments^, True)


def _acu_parts(d: Session, head: String, unit: String, arguments: List[UInt32], mut parts: List[String],
               mut numerals: ModelNumerals, mut shapes: Dict[UInt32, String], mut budget: Budget) raises:
    for a in arguments:
        var inner = _split(d, a, numerals, shapes, budget)
        if inner[2] and inner[0] == head:
            _acu_parts(d, head, unit, inner[1], parts, numerals, shapes, budget)
            continue
        var text = model_shape(d, a, numerals, shapes, budget)
        if text != unit:
            parts.append(text)


def model_shape(d: Session, node: UInt32, mut numerals: ModelNumerals, mut shapes: Dict[UInt32, String], mut budget: Budget) raises -> String:
    budget.charge(1)
    var cached = shapes.get(node)
    if cached:
        return cached.value().copy()
    var text = _shape(d, node, numerals, shapes, budget)
    shapes[node] = text.copy()
    return text^


def _shape(d: Session, node: UInt32, mut numerals: ModelNumerals, mut shapes: Dict[UInt32, String],
           mut budget: Budget) raises -> String:
    var split = _split(d, node, numerals, shapes, budget)
    if not split[2]:
        return split[0]
    var head = split[0]
    var unit = _unit_of(head)
    var parts = List[String]()
    if unit:
        _acu_parts(d, head, unit, split[1], parts, numerals, shapes, budget)
        if len(parts) == 0:
            return unit
        if len(parts) == 1:
            return parts[0]
        parts = _sorted(parts^)
    else:
        for a in split[1]:
            parts.append(model_shape(d, a, numerals, shapes, budget))
    var folded = numerals.fold(head, parts, budget)
    if folded:
        return folded.take()
    var text = String("A(", head, " |")
    for part in parts:
        text += " " + part
    return text + ")"
