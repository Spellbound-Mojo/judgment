"""Byte-bounded display labels for authored children of checked views (G3, G9)."""
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell import LibErrorKind
from judgment_shell._dag_views import open_binder, dag_type_view, dag_view
from judgment_shell._ws_handles import dag_arrow, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core


def run() raises:
    """Exercise both allowances and failure after an earlier child has been materialized."""
    var d = Session.open(_core())
    var long_name = String("β_variable_with_a_long_name")
    var label_bytes = UInt64(long_name.byte_length())
    var a = d.type_var(long_name)
    var t = d.declare_type("T")
    var arrow = dag_arrow(t, a)
    var types = len(d._state[].types)
    var short = Budget(3 + 1 + label_bytes - 1)
    var limited = False
    try:
        _ = dag_type_view(d, arrow, short)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "the second type child's full UTF-8 label must fit")
    assert_equal(len(d._state[].types), types)
    var exact = Budget(3 + 1 + label_bytes)
    var layer = dag_type_view(d, arrow, exact)
    assert_equal(exact.remaining, UInt64(0))
    assert_equal(layer.arrow()[1].format(), long_name)
    exact = Budget(1 + label_bytes)
    assert_equal(dag_type_view(d, a, exact).variable()[0], long_name)
    assert_equal(exact.remaining, UInt64(0))
    var f = d.symbol("f", dag_arrow(t, t))
    var label = String("long_term_argument")
    var p = d.symbol(label, t)
    var app = f(p)
    var terms = len(d._state[].syntax)
    short = Budget(2 + 1 + UInt64(label.byte_length()) - 1)
    limited = False
    try:
        _ = dag_view(d, app, short)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "a function head fitting does not pay for its argument's name")
    assert_equal(len(d._state[].syntax), terms)
    exact = Budget(2 + 1 + UInt64(label.byte_length()))
    var term = dag_view(d, app, exact)
    assert_equal(term.apply()[1][0].node(), p.node())
    assert_equal(exact.remaining, UInt64(0))
    var x = d.bound_var("x", t)
    var lam = dag_lambda(x, p)
    var frame = d.base()
    short = Budget(1 + 5 + 1)
    limited = False
    try:
        _ = open_binder(d, frame, lam, "retry", short)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "opening fails while reading its body")
    var enough = Budget(10000)
    assert_equal(open_binder(d, frame, lam, "retry", enough)[2].node(), p.node())
    d.spend(d.work_remaining() - (label_bytes - 1))
    limited = False
    try:
        _ = dag_type_view(d, a, enough)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "the separate session allowance also pays for the name")
    d.add_work(1000)
    assert_equal(dag_type_view(d, a, enough).variable()[0], long_name)
    print("PASS view name bytes: caller and session boundaries, partial reads and retry")


def main() raises:
    run()
