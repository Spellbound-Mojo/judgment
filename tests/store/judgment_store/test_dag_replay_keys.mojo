"""Replaying a theorem that cites a `Proven` puts the cited derivation in the form of its statement, K (Theorem Q-3b).

A `Proven` states the canonical closure K of its proof's sequent and cites the proof itself (Definition Q-3d), so
replaying a citation from the recorded derivation renames its type variables by θ* and, for an open sequent, orders
its quantifiers by π* before converting to the statement (`_key_form`), on the target's rows:

1. **Type variables.** A polymorphic theorem over two type variables, cited whole (an `axiom` row) and used at two
   types (a `use` row), each in a theorem replayed into another session: the replays state what the target proves
   itself.
2. **Locals.** A theorem from an open sequent with two locals, in either binding order, cited by a replayed theorem:
   the replay states the target's own statement.
"""
from std.testing import assert_equal
from termbank import Budget
from judgment_core.checker_base import RULE_REFL
from judgment_shell import Fact, Session, Snapshot, TypeExpr, arrow, lambda_
from judgment_shell._ws_state import _begin, _fact_key
from judgment_shell._ws_rows import _base_context, _pool, _settle
from judgment_shell._ws_replay import _Author, _author_term
from store.judgment_store.dag_interpret_fixture import _core
from judgment_store import reuse


def _poly(d: Session) raises -> Fact:
    # ⊢ (λy:B. λx:A. y) = (λy:B. λx:A. y), its type variables first occurring as B, then A.
    var a = d.type_var("rk.A")
    var b = d.type_var("rk.B")
    var y = d.bound_var("rk_y", b)
    var x = d.bound_var("rk_x", a)
    return d.prove_step("poly", d.refl(lambda_(y, lambda_(x, y))))


def test_type_variables() raises:
    var setup = Session.open(_core(), work=50_000_000)
    _ = setup.declare_type("rk.t")
    _ = setup.declare_type("rk.u")
    var base = setup.seal()
    var source = Session.open(base, work=50_000_000)
    var target = Session.open(base, work=50_000_000)
    var poly = _poly(source)
    var t = source.import_type("rk.t")
    var u = source.import_type("rk.u")
    var cites = source.prove_step("cites", source.cite(poly))
    var uses = source.prove_step("uses", source.use(source.base(), poly, [], [t, u]))
    var own = _poly(target)
    var tt = target.import_type("rk.t")
    var tu = target.import_type("rk.u")
    var work = Budget(100_000_000)
    var cited = reuse(source, target, base, cites, "cites", [], [], work)
    assert_equal(cited.statement_node(), own.statement_node(), "the whole citation")
    var used = reuse(source, target, base, uses, "uses", [], [], work)
    assert_equal(used.statement_node(), target.use(target.base(), own, [], [tt, tu]).statement().node(),
                 "the use at two types")


def _open(d: Session, name: String, swapped: Bool) raises -> Fact:
    # `prove` of ⊢ f(x, y) = f(x, y) over two locals of the engine's chain, x then y (y then x when `swapped`), its
    # statement authored as a snapshot's is so that it is citable.
    var f = d.import_symbol("rk.f")
    ref st = d._state[]
    _begin(st)
    # The locals extend the engine's chain only for this proof: the session's top is put back after it.
    var top = st.engine.top
    var anchor = st.engine.anchor
    var ty = UInt64(st.types[d.import_type("rk.t")._row].node)
    var outer = st.engine.variable(_pool(st, String(name, ".", "y" if swapped else "x")), ty, st.work)
    var inner = st.engine.variable(_pool(st, String(name, ".", "x" if swapped else "y")), ty, st.work)
    var x = st.engine.variable_term(inner if swapped else outer, st.work)
    var y = st.engine.variable_term(outer if swapped else inner, st.work)
    var head = UInt64(f.node())
    var term = st.engine.application(st.engine.application(head, x, st.work), y, st.work)
    var refl = st.engine.nd_row(RULE_REFL, [term], st.work)
    _settle(st)
    st.engine.top = top
    st.engine.anchor = anchor
    var fact = d.prove(name, UInt64(refl))
    var author = _Author(_base_context(st))
    st.tables.fact_rows[_fact_key(fact._decl, 0)] = _author_term(st, author, fact._statement)
    _settle(st)
    return fact


def test_locals() raises:
    var setup = Session.open(_core(), work=50_000_000)
    var t = setup.declare_type("rk.t")
    _ = setup.symbol("rk.f", arrow(t, arrow(t, t)))
    var base = setup.seal()
    for swapped in [False, True]:
        var source = Session.open(base, work=50_000_000)
        var target = Session.open(base, work=50_000_000)
        var name = String("open_", swapped)
        var theorem = _open(source, name, swapped)
        var cites = source.prove_step("cites_open", source.cite(theorem))
        var work = Budget(100_000_000)
        var replayed = reuse(source, target, base, cites, "cites_open", [], [], work)
        var own = _open(target, String(name, ".own"), swapped)
        assert_equal(replayed.statement_node(), own.statement_node(), String("the citation, swapped ", swapped))


def run() raises:
    """Run the test's checks."""
    test_type_variables()
    test_locals()
    print("test_dag_replay_keys: ok")


def main() raises:
    run()
