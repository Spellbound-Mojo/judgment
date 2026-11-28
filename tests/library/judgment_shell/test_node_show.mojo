"""The bank-node printer renders connectives, binders, types, literals, and bounds."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from apn_mojo import Integer
from judgment_core import LiteralImpl, LiteralValue
from judgment_core.checker import Constructor, core_prefix
from judgment_core.checker_base import K_LITERAL
from judgment_core.checker_scratch import ScratchLimits
from judgment_core.literals import encode
from judgment_shell._node_show import _show_node
from judgment_shell.errors import LibErrorKind
from termbank import Budget
from termbank.dag import DECL_LITERAL_KIND, PAYLOAD_POOLED, DagBank, DagWriter, NodeId, TheoryId


def _name(mut w: ArcPointer[DagWriter], text: String) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return UInt64(w[].intern_bytes(text.as_bytes(), b).index)


def test_node_text() raises:
    var budget = Budget(10000000)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    var core = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var n_prop = UInt64(core.prop)
    var arr = c.type_operator(_name(w, "->"), b)
    var pp = c.type_application(arr, [n_prop, n_prop], b)
    var ppp = c.type_application(arr, [n_prop, pp], b)
    var n_true = UInt64(core.true_)
    var n_false = UInt64(core.false_)
    var n_not = c.constant_term(c.constant(_name(w, "Data.Bool.~"), b), pp, b)
    var n_imp = c.constant_term(c.constant(_name(w, "Data.Bool.==>"), b), ppp, b)
    var n_eq = c.constant_term(c.constant(_name(w, "="), b), ppp, b)
    var n1 = c.application(c.application(n_imp, n_true, b), c.application(n_not, n_false, b), b)
    var n2 = c.application(c.application(n_eq, n_true, b), n_false, b)
    var x0 = c.variable(_name(w, "v0"), n_prop, b)
    var x1 = c.variable(_name(w, "v1"), n_prop, b)
    var n3 = c.abstraction(x0, c.abstraction(x1, c.variable_term(x0, b), b), b)
    var px = c.type_application(arr, [pp, n_prop], b)
    var n_all = c.constant_term(c.constant(_name(w, "Data.Bool.!"), b), px, b)
    var xt = c.variable_term(x0, b)
    var n4 = c.application(n_all, c.abstraction(x0, c.application(c.application(n_imp, xt, b), xt, b), b), b)
    var ta = c.type_variable(_name(w, "a"), b)
    var f = c.variable(_name(w, "f"), c.type_application(arr, [ta, ta], b), b)
    var n5 = c.abstraction(f, c.variable_term(f, b), b)
    var view = w[].view()
    var news = [n1, n2, n3, n4, n5]
    var whats: List[String] = [
        "infix and prefix connectives", "equality at its type", "nested binders",
        "a quantifier with its type argument", "a type variable and an arrow",
    ]
    var texts: List[String] = [
        "(True → (¬False))",
        "(True = False)",
        "(λx0:Prop. (λx1:Prop. x0))",
        "forall[Prop]((λx0:Prop. (x0 → x0)))",
        "(λx0:(a → a). x0)",
    ]
    var bounded: List[String] = [
        "(True → …)",
        "(True = …)",
        "(λx0:Prop. …)",
        "forall[Prop](…)",
        "(λx0:(… → …). …)",
    ]
    for i in range(len(news)):
        assert_equal(_show_node(view, UInt32(news[i]), budget), texts[i], whats[i])
        assert_equal(_show_node(view, UInt32(news[i]), budget, 2), bounded[i], whats[i] + " (bound 2)")
    assert_equal(_show_node(view, UInt32(n1), budget, 0), "…", "zero node bound")

    var g = w[].new_segment(TheoryId(core.root))
    var lname = w[].intern_bytes(String("lit").as_bytes(), b)
    var lops = [lname.index, UInt32(1), core.prop, UInt32(0), UInt32(0), UInt32(0), UInt32(0)]
    var kind = w[].declare(DECL_LITERAL_KIND, g, TheoryId(core.root), Span(lops))
    var lit_h = w[].register_head(String("lit:test").as_bytes(), 0, False, PAYLOAD_POOLED, 0, False, 0, kind, b, kind=K_LITERAL)
    for v in [-2, 12345]:
        var bytes = encode(LiteralImpl.EXACT_INTEGER, LiteralValue(Integer(v)))
        var p = w[].intern_bytes(Span(bytes), b)
        var lit = w[].intern_node(lit_h, UInt64(p.index), Span(List[NodeId]()), b)
        assert_equal(_show_node(w[].view(), lit.index, budget), String(LiteralValue(Integer(v))), "a literal")
    var tiny = Budget(0)
    var raised = False
    try:
        _ = _show_node(view, UInt32(n1), tiny)
    except e:
        raised = e.kind == LibErrorKind.LIMIT
    assert_true(raised, "work exhaustion is LIMIT")
    raised = False
    try:
        _ = _show_node(view, UInt32(n1), budget, -1)
    except e:
        raised = e.kind == LibErrorKind.SHAPE
    assert_true(raised, "a negative bound is SHAPE")


def run() raises:
    """Run the test's checks."""
    test_node_text()
    print("test_node_show: ok")


def main() raises:
    run()
