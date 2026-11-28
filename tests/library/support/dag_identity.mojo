"""Strict stored-node printer and declaration inspection helpers for proof-DAG session tests."""
from std.memory import ArcPointer

from termbank import Budget
from termbank.dag import DagBank, DagWriter, NONE, NodeId, T_DECL, DeclId as DagDecl
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell._ws_state import _DagTypeSyntax, _pool_string
from judgment_shell._ws_rows import TypeExpr
from judgment_shell.ws_session import Session
from judgment_shell._dag_views import K_APPLY, K_CONSTANT, K_LAMBDA, K_LITERAL, TypeView, dag_type_view


def checked_bank(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises:
    """The core prefix in `bank`, decided and checked."""
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    _ = bank.submit(tv^.take())
    var cv = bank.check_view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(cv), Chunk(0, top), Budget(UInt64.MAX), s)
    _ = bank.submit(rows_verdict(cv, verdict))


def _sorted(var parts: List[String]) -> List[String]:
    for i in range(1, len(parts)):
        var j = i
        while j > 0 and parts[j] < parts[j - 1]:
            parts.swap_elements(j, j - 1)
            j -= 1
    return parts^


def canonical(shape: String) -> String:
    """Type variables renamed by first occurrence (Definition I-5)."""
    var names = List[String]()
    var out = String()
    var bytes = shape.as_bytes()
    var i = 0
    while i < len(bytes):
        if bytes[i] == UInt8(ord("{")):
            var j = i + 1
            while bytes[j] != UInt8(ord("}")):
                j += 1
            var name = String(StringSlice(unsafe_from_utf8=bytes[i + 1:j]))
            var index = -1
            for k in range(len(names)):
                if names[k] == name:
                    index = k
            if index < 0:
                index = len(names)
                names.append(name)
            out += String("{t", index, "}")
            i = j + 1
            continue
        out += String(StringSlice(unsafe_from_utf8=bytes[i:i + 1]))
        i += 1
    return out^


def _spine(head: String, var parts: List[String], acu: List[String]) -> String:
    for h in acu:
        if head == String("C:", h, "[]"):
            parts = _sorted(parts^)
            break
    var text = String("A(", head, " |")
    for part in parts:
        text += " " + part
    return text + ")"


def decl_name(d: Session, decl: UInt32) raises -> String:
    """A session declaration's name, or the empty string for an unnamed one."""
    var v = d._state[].ws[][].view()
    var row = v.decl(DagDecl(decl))
    if row.name.index == NONE:
        return String()
    return _pool_string(v, row.name)


def decl_count(d: Session) raises -> Int:
    """The number of declarations the session's workspace holds."""
    var v = d._state[].ws[][].view()
    return Int(v.counts_at(v.top())[T_DECL])


def _type_handle(d: Session, node: UInt32) raises -> TypeExpr:
    ref st = d._state[]
    st.types.append(_DagTypeSyntax(node, String("…"), -1, -1, List[Int]()))
    return TypeExpr(d._state, st.epoch, len(st.types) - 1)


struct NewReader:
    """A session's stored nodes in the strict form: read from the bank as they are, building nothing."""

    var acu: List[String]

    def __init__(out self, var acu: List[String]):
        self.acu = acu^

    def type_(mut self, d: Session, node: UInt32, mut budget: Budget) raises -> String:
        return self._type(d, _type_handle(d, node), budget)

    def _type(mut self, d: Session, t: TypeExpr, mut budget: Budget) raises -> String:
        var v = dag_type_view(d, t, budget)
        if v.kind() == TypeView.VARIABLE:
            return String("'{", v.variable()[0], "}")
        if v.kind() == TypeView.ARROW:
            var a = v.arrow()[0]
            var c = v.arrow()[1]
            return String("(", self._type(d, a, budget), " -> ", self._type(d, c, budget), ")")
        var text = String(decl_name(d, v._constructor_id()), "[")
        var args = v.constructor()[1].copy()
        for a in args:
            text += self._type(d, a, budget) + ";"
        return text + "]"

    def term(mut self, d: Session, node: UInt32, mut budget: Budget) raises -> String:
        ref st = d._state[]
        var view = st.ws[][].view()
        var row = view.node(NodeId(node))
        var head = view.head(row.head)
        if head.bvar:
            return String("B", row.payload)
        var c = view.head_class(row.head)
        if c == K_LAMBDA:
            var ty = self.type_(d, view.child(NodeId(node), 0).index, budget)
            return String("L:", ty, ".", self.term(d, view.child(NodeId(node), 1).index, budget))
        var head_text: String
        var first: Int
        if c == K_APPLY:
            head_text = self.term(d, view.child(NodeId(node), 0).index, budget)
            first = 1
        elif c == K_CONSTANT:
            var n = Int(st.engine.instance_arity(UInt64(row.head.index), st.work))
            var name = decl_name(d, head.decl)
            if (not name or head.part != 0) and head.name.index != NONE:
                var full = _pool_string(view, head.name)
                name = String(full[byte=6:]) if full.startswith("const:") else full
            head_text = String("C:", name, "[")
            for i in range(n):
                head_text += self.type_(d, view.child(NodeId(node), i).index, budget) + ";"
            head_text += "]"
            if Int(row.arity) == n:
                return head_text
            first = n
        elif c == K_LITERAL:
            var text = String("LIT:", decl_name(d, head.decl), "=")
            var read = st.engine.literal_read(UInt64(node), st.work)
            if read:
                text += String(read.value().value)
            return text
        else:
            raise Error(String("a session node of head class ", Int(c), " the printer does not read"))
        var parts = List[String]()
        for i in range(first, Int(row.arity)):
            parts.append(self.term(d, view.child(NodeId(node), i).index, budget))
        return _spine(head_text, parts^, self.acu)
