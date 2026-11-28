"""An instance authored as a view's atom that holds a fixed variable (P5.2; the checker's `forall_elim`).

A view authors a subterm as an atom (`…`) whose row names no local, though
its node may hold some. Instantiating the outer universal of `∀u. ∀v. P(u, v)`
at such an atom holding a fixed `x` keeps the inner binder `v`: a bound
variable made before a later declaration moved the engine's top, so its frame
is off `x`'s chain. The binder is made again on the instance's chain, as for
an instance whose rows name their locals, and the step concludes
`∀v. P(f(x), v)`; Scalar's X4 law 81 failed here (SCOPE). A session
variable inside such an atom is not a fixed one: lifting an atom holding `b`
beside a session variable `y` and a fixed `z` copies `y` onto `z`'s frame,
not `b`'s.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell._ws_terms import _lift
from judgment_shell._ws_handles import Expr, dag_arrow, forall
from judgment_shell.ws_session import Session
from judgment_shell._dag_views import _child_term
from library.support.dag_identity import checked_bank


def test_opaque_instance() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var f = d.symbol("f", dag_arrow(t, t))
    var p = d.symbol("P", dag_arrow(t, dag_arrow(t, d.prop_type())))
    var u = d.bound_var("u", t)
    var v = d.bound_var("v", t)
    var law = d.axiom("law", forall(u, forall(v, p(u, v))))
    # A later declaration moves the engine's top: `v`'s frame is off every later frame's chain.
    _ = d.symbol("k", t)
    var fx = d.fix(d.base(), "x", t)
    # f(x) as a view authors it: an atom whose row names no local.
    var applied = f(fx[1]).node()
    ref st = d._state[]
    var atom = Expr(d._state, st.epoch, _child_term(st, st.ws[][].view(), applied))
    assert_equal(atom.format(), "…", "a view's atom")
    var step = d.forall_elim(d.use(fx[0], law), atom)
    var inner = d.forall_elim(step, fx[1])
    assert_true(inner.statement().node() == p(f(fx[1]), fx[1]).node(), "the instance at f(x), then x")
    _ = d.forall_intro(fx[0], inner)
    _ = bank.committed()


def test_atom_with_session_variable() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var f = d.symbol("f", dag_arrow(t, t))
    var z = d.fix(d.base(), "z", t)
    var b = d.bound_var("b", t)
    var y = d.bound_var("y", t)
    var applied = f(b).node()
    ref st = d._state[]
    var atom = _child_term(st, st.ws[][].view(), applied)
    var rows: List[Int] = [atom, y._row, z[1]._row]
    var out = _lift(st, rows)
    assert_true(out[1] != y._row, "y is copied")
    assert_equal(out[2], z[1]._row, "z stays")
    var keys = 0
    for item in st.tables.rebound.items():
        keys += 1
        assert_equal(Int(item.key >> 32), Int(z[0]._context), "y's copy lies on z's frame, not b's")
    assert_equal(keys, 1, "one copy")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_opaque_instance()
    test_atom_with_session_variable()
    print("test_ws_session_opaque_instance: ok")


def main() raises:
    run()
