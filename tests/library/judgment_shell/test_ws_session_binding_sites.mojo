"""Variables as binding sites: names, recorded variables and the session's tables (L1.6; claims per frame and decider, L2.5).

1. **`fix` returns the variable it holds.** `fix(F, "x", T)` twice gives one frame and one expression; the same name
   at another type or frame is `SHAPE`, as is a reserved name (one that begins with `·`) for `fix`, `bound_var`,
   `fresh_name`, `open_binder` and the proof layer.
2. **Recorded variables stay apart.** A proof's syntax variable and its introduced variable of one name over one goal
   frame are two locals (`variant` primes the second); a proof variable fixed over a copy's tip under the copy's name
   is another local than the copy; a variable the session records and a fresh-named derivation variable of one label
   over one frame never share a local.
3. **Internal variables share.** Two runs of one derived rule over one frame fix their own variables under reserved
   names over the run's `H(F)`, so the runs build one proof row; the engine's cache gives `variant_e` a new local each
   time.
4. **Claims by frame and decider.** Two assumptions of one proposition over one frame are one frame; claims of two
   deciders on it are listed once each, in the order of the deciders' bytes, by `claims()` and by a claim table's
   `inspect`, and a snapshot restores; the same decider with another version is `FORMAT`.
5. **Least rows.** An assumption made again inside a transaction keeps the first assumption's row after the commit; an
   assumption both a fork and its parent make after the fork keeps the parent's (the least) row after the merge.
6. **Merges.** A fork's claim on a frame both sessions made after the fork that disagrees with the parent's refuses
   the merge (`FORMAT`); a variable the fork fixed that is the binding site of one the parent's proof introduced after
   the fork refuses it (`SHAPE`), and so does a copy two sibling forks both made, for the second. Each refusal closes
   the fork and leaves the parent's rows and tables as they were.

Expected values follow from the definitions: `variant(F, τ, n, A)` (D10) and the binding-site key (TD1.7).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, LocalId
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_claims import ClaimTable, export_claims
from judgment_shell._dag_derived import exists_intro, fresh_name
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._dag_proof_state import _fix_variable
from judgment_shell._dag_views import open_binder
from judgment_shell._dag_interpret_port import transport_fix
from judgment_shell._dag_matching import Pattern, match_terms
from judgment_shell._ws_rows import _variant_e
from judgment_shell._ws_terms import _copy_at
from judgment_shell._ws_handles import Expr, Frame, _FRAME_BASE, dag_arrow, dag_lambda, forall
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank
from library.support.dag_session_state import _EliminationState


def _session(bank: DagBank, w: ArcPointer[DagWriter]) raises -> Session:
    var view = w[].view()
    return Session._over(bank, view, 0, view.top())


def _local(e: Expr) -> UInt32:
    return e._state[].syntax[e._row].local


def _name(e: Expr) raises -> String:
    # The stored name of the variable's local, as the bank holds it.
    ref st = e._state[]
    var view = st.engine.w[].view()
    var bytes = List[UInt8]()
    view.append_bytes(view.local(LocalId(_local(e))).name, bytes)
    return String(from_utf8=Span(bytes))


def test_fix_returns_the_held_variable() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var u = d.declare_type("U")
    var g = d.fix(d.base(), "g", t)
    var first = d.fix(d.base(), "x", t)
    var top = d._state[].ws[][].view().top()
    var again = d.fix(d.base(), "x", t)
    assert_equal(again[0]._context, first[0]._context, "the same frame")
    assert_equal(again[1]._row, first[1]._row, "the same expression")
    assert_equal(d._state[].ws[][].view().top(), top, "no row")
    assert_equal(_name(first[1]), "x", "the name the caller gave")
    var kind = -1
    try:
        _ = d.fix(d.base(), "x", u)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "another type: SHAPE")
    kind = -1
    try:
        _ = d.fix(g[0], "x", t)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "another frame: SHAPE")
    _ = bank.committed()


def test_reserved_names() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var shape = Int(LibErrorKind.SHAPE.code)
    var kind = -1
    try:
        _ = d.fix(d.base(), "·x", t)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, shape, "fix")
    kind = -1
    try:
        _ = d.bound_var("·x", t)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, shape, "bound_var")
    kind = -1
    try:
        _ = fresh_name(d, "·x")
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, shape, "fresh_name")
    var v = d.bound_var("v", t)
    var budget = Budget(1_000_000)
    kind = -1
    try:
        _ = open_binder(d, d.base(), dag_lambda(v, v), "·y", budget)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, shape, "open_binder")
    var proof = dag_theorem(d, "reserved")
    kind = -1
    try:
        _ = proof.bound_var("·z", t)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, shape, "a proof's variable")
    # A name with `·` elsewhere is an ordinary name.
    _ = d.fix(d.base(), "x·1", t)
    _ = bank.committed()


def test_recorded_variables_stay_apart() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var p = d.symbol("P", dag_arrow(t, d.prop_type()))
    var v = d.bound_var("v", t)
    # A proof's syntax variable and its introduced variable of one name over the goal frame: two locals.
    var proof = dag_theorem(d, "apart")
    var bx = proof.bound_var("x", t)
    proof.goal(forall(v, p(v)))
    var ix = proof.intro_var("x")
    assert_true(_local(bx) != _local(ix), "two locals")
    assert_equal(_name(bx), "x", "the first takes the name")
    assert_equal(_name(ix), "x′", "the second its variant")
    assert_equal(ix.format(), "x", "the label stays the caller's")
    # A copy of v on x's chain, then a proof variable of the copy's name over the copy's tip: two locals.
    var fx = d.fix(d.base(), "y", t)
    var mixed = v == fx[1]
    var copy_row = -1
    for item in d._state[].tables.rebound.items():
        copy_row = item.value
    var copy = Expr(d._state, d._state[].epoch, copy_row)
    assert_equal(_name(copy), "v", "the copy's name")
    var tip = d._state[].engine.w[].view().local(LocalId(_local(copy))).parent.index
    var at = Frame(d._state, d._state[].epoch, tip, _FRAME_BASE, -1, True, True, "")
    var other = _fix_variable(d, at, "v", d._state[].types[t._row].node)
    assert_true(_local(other[1]) != _local(copy), "a proof variable apart from the copy")
    assert_equal(_name(other[1]), "v′", "under the variant")
    _ = mixed
    _ = bank.committed()


def test_internal_variables_share() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var p = d.symbol("P", dag_arrow(t, d.prop_type()))
    var a = d.symbol("a", t)
    var v = d.bound_var("v", t)
    var fy = d.fix(d.base(), "y", t)
    var h = d.assume(fy[0], p(a))
    var evidence = d.hypothesis(h)
    # Two runs of exists_intro over one frame: their own q and x are one local each, so the runs build one row. Their
    # labels are fresh (q, then q_1): labels enter no row.
    var first = exists_intro(d, h, v, p(v), a, evidence)
    var second = exists_intro(d, h, v, p(v), a, evidence)
    assert_equal(first.proof(), second.proof(), "two runs share their rows")
    assert_equal(fresh_name(d, "q"), "q_2", "each run took a label")
    # The engine's cache: `variant_e` names a new local each time.
    ref st = d._state[]
    var node = st.types[t._row].node
    var one = st.engine.variable(_variant_e(st, node, "·h"), UInt64(node), st.work)
    var two = st.engine.variable(_variant_e(st, node, "·h"), UInt64(node), st.work)
    assert_true(one != two, "two new locals")
    _ = bank.committed()


def test_claims_by_frame_and_decider() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var q = d.symbol("Q", dag_arrow(t, d.prop_type()))
    var x = d.fix(d.base(), "x", t)
    var h1 = d.assume(x[0], q(x[1]))
    var h2 = d.assume(x[0], q(x[1]))
    assert_equal(h1._context, h2._context, "one proposition over one frame is one frame")
    d.register_claim(h1, q(x[1]), "q1?", "z3", "1")
    d.register_claim(h2, q(x[1]), "q2?", "cvc5", "1")
    d.register_claim(h2, q(x[1]), "q2?", "cvc5", "1")
    var kind = -1
    try:
        d.register_claim(h1, q(x[1]), "q1?", "z3", "2")
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.FORMAT.code), "the same decider with another version")
    var step = d.hypothesis(h1)
    var open = step.claims()
    assert_equal(len(open), 2, "one claim per decider")
    assert_equal(open[0].decider, "cvc5", "deciders by their bytes")
    assert_equal(open[1].decider, "z3", "deciders by their bytes")
    assert_equal(open[0].position, open[1].position, "one hypothesis")
    var budget = Budget(1_000_000)
    var table = ClaimTable(d)
    var exported = export_claims(d, table, step, [h1, x[0]], budget)
    var snap = table.inspect(d, exported, budget)
    assert_equal(len(snap.guards), 2, "one guard occurrence per claim")
    assert_equal(snap.guards[0].decider, "cvc5", "in the deciders' order")
    assert_equal(snap.guards[1].decider, "z3", "in the deciders' order")
    assert_equal(snap.guards[0].position, snap.guards[1].position, "at one depth")
    table.restore(d, exported, snap, budget)
    _ = bank.committed()


def test_least_rows() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var p = d.symbol("P", d.prop_type())
    var q = d.symbol("Q", d.prop_type())
    var hp = d.assume(d.base(), p)
    var row = d._state[].tables.frame_rows[Int(hp._context)]
    var tx = d.transaction()
    var again = d.assume(d.base(), p)
    assert_equal(again._context, hp._context, "the transaction sees the frame")
    _ = tx.commit()
    assert_equal(d._state[].tables.frame_rows[Int(hp._context)], row, "the commit keeps the least row")
    # The parent and the fork assume Q after the fork; the merge keeps the parent's row, the least.
    var f = d.fork(work=1_000_000)
    var fq = q
    fq._state = f._state
    fq._generation = f._state[].epoch
    var fbase = f.base()
    var fh = f.assume(fbase, fq)
    var hq = d.assume(d.base(), q)
    var parent_row = d._state[].tables.frame_rows[Int(hq._context)]
    _ = fh
    d.merge(f)
    assert_equal(d._state[].tables.frame_rows[Int(hq._context)], parent_row, "the merge keeps the least row")
    _ = bank.committed()


def test_merge_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var p = d.symbol("P", d.prop_type())
    var r = d.symbol("R", dag_arrow(t, d.prop_type()))
    var v = d.bound_var("v", t)
    var goal = forall(v, r(v))
    # Claims of one decider that disagree, on a frame both sessions made after the fork.
    var f = d.fork(work=1_000_000)
    var fp = p
    fp._state = f._state
    fp._generation = f._state[].epoch
    var fh = f.assume(f.base(), fp)
    f.register_claim(fh, fp, "p?", "smt", "1")
    var h = d.assume(d.base(), p)
    d.register_claim(h, p, "p?", "smt", "2")
    var top = d._state[].ws[][].view().top()
    var before = _probe(d)
    var kind = -1
    try:
        d.merge(f)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.FORMAT.code), "disagreeing claims")
    assert_equal(d._state[].ws[][].view().top(), top, "the parent keeps its rows")
    before.unchanged(d)
    var claims = d.hypothesis(h).claims()
    assert_equal(len(claims), 1, "and its claim")
    assert_equal(claims[0].version, "2", "unchanged")
    assert_true(f._state[].merged, "the refusal closes the fork")
    # A variable the fork fixes at the binding site of one the parent's proof introduces after the fork.
    var proof = dag_theorem(d, "site")
    var g = proof._state[].goals[0].frame
    var f2 = d.fork(work=1_000_000)
    var fg = g
    fg._state = f2._state
    fg._generation = f2._state[].epoch
    var ft = t
    ft._state = f2._state
    ft._generation = f2._state[].epoch
    var fixed = f2.fix(fg, "x", ft)
    assert_equal(_name(fixed[1]), "x", "the fork's x")
    proof.goal(goal)
    var ix = proof.intro_var("x")
    assert_equal(_name(ix), "x", "the parent's x")
    var parent = _probe(d)
    kind = -1
    try:
        d.merge(f2)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "one binding site recorded in both")
    parent.unchanged(d)
    assert_true(f2._state[].merged, "the refusal closes the fork")
    assert_equal(d.fix(d.base(), "z", t)[1].format(), "z", "the parent stays usable")
    _ = bank.committed()


def _probe(d: Session) raises -> _EliminationState:
    # The parent's rows and tables, with every row its writer built published first.
    _ = d._state[].engine.w[].view()
    return _EliminationState(d)


def _copy_in(f: Session, v: Expr, x: Expr) raises:
    # The fork's copy of the parent's bound variable v on x's chain, as an expression mixing them makes it.
    var frame = f._state[].engine.w[].view().local_frame(LocalId(_local(x))).value().index
    _ = _copy_at(f._state[], v._row, frame)
    assert_equal(len(f._state[].tables.rebound), 1, "the fork's copy")


def test_sibling_copies() raises:
    # Two sibling forks make one copy of a variable (one binding site): the first merges; the second's copy maps onto
    # a variable the parent recorded after the second fork, so its merge is refused (SHAPE) and the parent unchanged.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var fx = d.fix(d.base(), "x", t)
    var v = d.bound_var("v", t)
    var one = d.fork(work=1_000_000)
    var two = d.fork(work=1_000_000)
    _copy_in(one, v, fx[1])
    _copy_in(two, v, fx[1])
    d.merge(one)
    assert_equal(len(d._state[].tables.rebound), 1, "the first fork's copy merges")
    var before = _probe(d)
    var kind = -1
    try:
        d.merge(two)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "the second sibling's copy is refused")
    before.unchanged(d)
    _ = bank.committed()


def test_fix_refuses_a_helper_variable() raises:
    # A derived rule's own variable is labelled with a session name, but its local is reserved and unrecorded: `fix`
    # of that label over the same frame and type is refused, never handed the helper's local (section 8, item 1).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var p = d.symbol("P", dag_arrow(t, d.prop_type()))
    var a = d.symbol("a", t)
    var v = d.bound_var("v", t)
    var h = d.assume(d.base(), p(a))
    _ = exists_intro(d, h, v, p(v), a, d.hypothesis(h))
    var kind = -1
    try:
        _ = d.fix(h, "q", d.prop_type())
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "a helper's label is not a held variable")
    _ = bank.committed()


def test_transport_fix_is_fresh() raises:
    # `transport_fix` opens a new binder at each call, as documented, under a counted reserved name.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var budget = Budget(1_000_000)
    var one = transport_fix(d, d.base(), t, budget)
    var two = transport_fix(d, d.base(), t, budget)
    assert_true(one[1].node() != two[1].node(), "two calls, two locals")
    assert_true(one[0].context() != two[0].context(), "and two frames")
    _ = bank.committed()


def test_rebuilt_binder_shares() raises:
    # forall over a bound variable and a fixed one re-makes the binder at the fixed variable's frame; rebuilding it
    # again shares that binder: one node, and no new recorded variable.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var fx = d.fix(d.base(), "x", t)
    var v = d.bound_var("v", t)
    var first = forall(v, v == fx[1])
    var recorded = len(d._state[].tables.recorded)
    var top = d._state[].engine.w[].view().top()
    for _ in range(3):
        assert_equal(forall(v, v == fx[1]).node(), first.node(), "one binder")
    assert_equal(len(d._state[].tables.recorded), recorded, "no new recorded variable")
    assert_equal(d._state[].engine.w[].view().top(), top, "no new row")
    _ = bank.committed()


def test_match_in_fork_and_parent() raises:
    # Matching makes its variables again at the target's type under reserved, unrecorded names: a fork and its parent
    # that run one match merge.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var alpha = d.type_var("alpha")
    var a0 = d.symbol("a0", t)
    var fx = d.fix(d.base(), "x", alpha)
    var pattern = fx[1] == fx[1]
    var target = a0 == a0
    var budget = Budget(100_000_000)
    var f = d.fork(work=100_000_000)
    var fp = pattern
    fp._state = f._state
    fp._generation = f._state[].epoch
    var fxx = fx[1]
    fxx._state = f._state
    fxx._generation = f._state[].epoch
    var ft = target
    ft._state = f._state
    ft._generation = f._state[].epoch
    assert_equal(len(match_terms(f, Pattern(fp, [fxx]), ft, budget)), 1, "the fork's match")
    assert_equal(len(match_terms(d, Pattern(pattern, [fx[1]]), target, budget)), 1, "the parent's match")
    d.merge(f)
    _ = bank.committed()


def test_claims_and_records_through_a_commit() raises:
    # A claim of another decider made inside a transaction on a frame of the session joins its claims at the commit;
    # a variable fixed inside keeps its least row in the recorded table, and `fix` returns it after the commit.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var d = _session(bank, w)
    var t = d.declare_type("T")
    var p = d.symbol("P", d.prop_type())
    var h = d.assume(d.base(), p)
    d.register_claim(h, p, "p?", "z3", "1")
    var tx = d.transaction()
    d.register_claim(h, p, "p?", "cvc5", "1")
    var fx = d.fix(d.base(), "x", t)
    var row = fx[1]._row
    _ = tx.commit()
    var claims = d.hypothesis(h).claims()
    assert_equal(len(claims), 2, "both deciders' claims")
    assert_equal(claims[0].decider, "cvc5", "in the deciders' order")
    var local = Int(d._state[].syntax[row].local)
    assert_equal(d._state[].tables.recorded[local], row, "the recorded row survives the commit")
    assert_equal(d.fix(d.base(), "x", t)[1]._row, row, "fix returns the variable made inside")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_fix_returns_the_held_variable()
    test_reserved_names()
    test_recorded_variables_stay_apart()
    test_internal_variables_share()
    test_claims_by_frame_and_decider()
    test_least_rows()
    test_merge_refusals()
    test_sibling_copies()
    test_fix_refuses_a_helper_variable()
    test_transport_fix_is_fresh()
    test_rebuilt_binder_shares()
    test_match_in_fork_and_parent()
    test_claims_and_records_through_a_commit()
    print("test_ws_session_binding_sites: ok")


def main() raises:
    run()
