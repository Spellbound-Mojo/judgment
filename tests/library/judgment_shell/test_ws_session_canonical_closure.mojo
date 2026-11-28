"""A `Proven`'s statement is the canonical closure `K(s)` of its proof's sequent (Definition Q-3d, Theorem Q-3a).

One sequent `{x, y : int}; {A, B} ⊢ A = B`, `A = lt(mul(x, y), y)` and `B = le(y, x)`, with `mul` an ACU operator,
is proved in several ways on the construction engine's chain of variables and declared as a theorem through it; every declaration states one
statement, one node of the session's bank, and the kernel accepts each:

- in the session, and again with the locals renamed;
- with the binding order swapped (`y` fixed before `x`): the `∀∀P #0 #1` and `∀∀P #1 #0` sources give one statement;
- after unrelated fixes, and over a context with an unrelated variable below the locals;
- inside a transaction (the statement deduplicates against the session's) that then commits, and in a fork.

A polymorphic `⊢ v = v` proved at a type variable `a` and at `b` gives one statement: `K` reads no type variable's
name. Expected values follow from Theorem Q-3a: `K` depends on the sequent's content only.
"""
from std.testing import assert_equal, assert_true

from termbank.dag import ProofId
from judgment_core.checker_base import RULE_ASSUME, RULE_DEDUCT_ANTISYM, RULE_REFL
from judgment_shell._ws_state import _begin, _fact_key
from judgment_shell._ws_rows import TypeExpr, _base_context, _pool, _settle
from judgment_shell._ws_replay import _Author, _author_term
from judgment_shell._ws_handles import Expr, Fact, Frame, implies
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.judgment_shell.ws_literal_fixture import _Int


def _declare(d: Session, proof: UInt32, hyps: List[UInt64]) raises -> UInt32:
    # The proof row's sequent declared as a theorem by the engine (K of the sequent), checked; its statement's node.
    ref st = d._state[]
    var conclusion = UInt64(st.engine.w[].view().proof(ProofId(proof)).conclusion.index)
    var thm = st.engine.theorem(UInt64(proof), Span(hyps), conclusion, st.work)
    var statement = st.engine.provided_statement(thm[0].index, st.work).index
    _settle(st)
    return statement


struct _Ops(Copyable):
    # The handles a sequent needs, in one session.
    var t: TypeExpr
    var lt: Expr
    var le: Expr
    var mul: Expr

    def __init__(out self, z: _Int):
        self.t = z.t
        self.lt = z.lt
        self.le = z.le
        self.mul = z.mul

    def __init__(out self, other: Self, f: Session):
        # The same rows, as the fork's handles.
        self.t = other.t
        self.t._state = f._state
        self.t._generation = f._state[].epoch
        self.lt = _in(other.lt, f)
        self.le = _in(other.le, f)
        self.mul = _in(other.mul, f)


def _in(e: Expr, f: Session) -> Expr:
    var out = e
    out._state = f._state
    out._generation = f._state[].epoch
    return out


@fieldwise_init
struct _Built(Copyable):
    var proof: UInt32
    var x: UInt64
    var y: UInt64
    var a: UInt64
    var b: UInt64


def _sequent(o: _Ops, d: Session, first: String, second: String, swapped: Bool, below: String = "") raises -> UInt32:
    var built = _build(o, d, first, second, swapped, below)
    var hyps: List[UInt64] = [built.a, built.b]
    return _declare(d, built.proof, hyps)


def _build(o: _Ops, d: Session, first: String, second: String, swapped: Bool, below: String = "") raises -> _Built:
    # {x, y}; {A, B} ⊢ A = B, A = lt(mul(x, y), y), B = le(y, x), on the engine's own chain of variables under the
    # given names, x shallower unless `swapped`, above an unrelated variable `below` when one is named.
    ref st = d._state[]
    _begin(st)
    var t = UInt64(st.types[o.t._row].node)
    if below.byte_length():
        _ = st.engine.variable(_pool(st, below), t, st.work)
    var outer = st.engine.variable(_pool(st, second if swapped else first), t, st.work)
    var inner = st.engine.variable(_pool(st, first if swapped else second), t, st.work)
    var x = st.engine.variable_term(inner if swapped else outer, st.work)
    var y = st.engine.variable_term(outer if swapped else inner, st.work)
    var lt = UInt64(o.lt.node())
    var le = UInt64(o.le.node())
    var mul = UInt64(o.mul.node())
    var xy = st.engine.application(st.engine.application(mul, x, st.work), y, st.work)
    var a = st.engine.application(st.engine.application(lt, xy, st.work), y, st.work)
    var b = st.engine.application(st.engine.application(le, y, st.work), x, st.work)
    var ra = st.engine.nd_row(RULE_ASSUME, [a], st.work)
    var rb = st.engine.nd_row(RULE_ASSUME, [b], st.work)
    var both = st.engine.nd_row(RULE_DEDUCT_ANTISYM, [UInt64(ra), UInt64(rb)], st.work)
    _settle(st)
    return _Built(both, inner if swapped else outer, outer if swapped else inner, a, b)


def test_one_statement() raises:
    var z = _Int(Session.open(_core(), work=100_000_000))
    var laws = z.acu_laws(z.mul, z.one, "mul")
    _ = z.d.acu_operator(z.mul, z.one, laws[0], laws[1], laws[2])
    var d = Session(_state=z.d._state.copy())
    var o = _Ops(z)
    var k = _sequent(o, d, "x1", "y1", False)
    assert_equal(_sequent(o, d, "p", "q", False), k, "renamed locals")
    assert_equal(_sequent(o, d, "x2", "y2", True), k, "the binding order swapped")
    _ = d.fix(d.base(), "unrelated", z.t)
    _ = d.fix(d.base(), "another", d.prop_type())
    assert_equal(_sequent(o, d, "x3", "y3", False), k, "after unrelated fixes")
    assert_equal(_sequent(o, d, "x4", "y4", False, "z4"), k, "over an extra entry below")
    var tx = d.transaction()
    assert_equal(_sequent(o, d, "x5", "y5", True), k, "in a transaction")
    _ = tx.commit()
    var f = d.fork(work=100_000_000)
    assert_equal(_sequent(_Ops(o, f), f, "x6", "y6", False), k, "in a fork")
    d.merge(f)


def test_renamed_type_variables() raises:
    var d = Session.open(_core(), work=100_000_000)
    var statements = List[UInt32]()
    for name in ["a", "b"]:
        var alpha = d.type_var(String("canonical.", name))
        ref st = d._state[]
        _begin(st)
        var v = st.engine.variable(_pool(st, String("v", name)), UInt64(st.types[alpha._row].node), st.work)
        var refl = st.engine.nd_row(RULE_REFL, [st.engine.variable_term(v, st.work)], st.work)
        _settle(st)
        statements.append(_declare(d, refl, List[UInt64]()))
    assert_equal(statements[0], statements[1], "K reads no type variable's name")


def test_positional_order() raises:
    # A theorem from an open sequent is instantiated positionally in K's order: `use` at terms t₀, t₁ binds the local
    # π*[i] to tᵢ and states the antecedents in σ*'s order (closure_local_order, Theorem Q-3b), for either binding
    # order of the sequent's locals.
    var z = _Int(Session.open(_core(), work=100_000_000))
    var laws = z.acu_laws(z.mul, z.one, "mul")
    _ = z.d.acu_operator(z.mul, z.one, laws[0], laws[1], laws[2])
    var d = Session(_state=z.d._state.copy())
    var o = _Ops(z)
    for swapped in [False, True]:
        var built = _build(o, d, String("u", swapped), String("w", swapped), swapped)
        ref st = d._state[]
        var order = st.engine.closure_local_order(UInt64(built.proof), st.work)
        var hyps: List[UInt64] = [built.a, built.b]
        var view = st.engine.w[].view()
        var conclusion = UInt64(view.proof(ProofId(built.proof)).conclusion.index)
        var thm = st.engine.theorem(UInt64(built.proof), Span(hyps), conclusion, st.work)
        var statement = st.engine.provided_statement(thm[0].index, st.work).index
        _settle(st)
        assert_equal(order.key, statement, "closure_local_order's key is the declared statement")
        assert_equal(len(order.locals), 2, "two binders")
        assert_equal(len(order.hyps), 2, "two antecedents")
        # Authored from the stored statement, as a snapshot's theorem is (`_ensure_authored`).
        var author = _Author(_base_context(st))
        st.tables.fact_rows[_fact_key(thm[0].index, 0)] = _author_term(st, author, statement)
        _settle(st)
        var fact = Fact(d._state, st.epoch, thm[0].index, statement)
        var used = d.use(d.base(), fact, [z.zero, z.one])
        var x_first = UInt64(order.locals[0]) == built.x
        var xe = z.zero if x_first else z.one
        var ye = z.one if x_first else z.zero
        var a = z.lt(z.mul(xe, ye), ye)
        var b = z.le(ye, xe)
        var a_first = UInt64(order.hyps[0]) == built.a
        var expected = implies(a if a_first else b, implies(b if a_first else a, a == b))
        assert_equal(used.statement().node(), expected.node(), String("use follows π* and σ*, swapped ", swapped))


def run() raises:
    """Run the test's checks."""
    test_one_statement()
    test_renamed_type_variables()
    test_positional_order()
    print("test_ws_session_canonical_closure: ok")


def main() raises:
    run()
