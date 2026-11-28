"""Integer and rational term builders preserve exact values and checked kind ownership (G3, G6, G9; C-5/K2.3)."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibError, LibErrorKind
from apn_mojo import Integer, Rational
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp
from judgment_shell._dag_builders import Terms
from judgment_shell._dag_views import dag_view
from judgment_shell._ws_handles import Declaration, Expr, Fact, dag_arrow, forall, dag_iff, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _acu(d: Session, op: Expr, unit: Expr, x: Expr, y: Expr, z: Expr,
         prefix: String) raises -> Declaration:
    var a = d.axiom(String(prefix, ".assoc"), forall(x, forall(y, forall(z,
                   op(op(x, y), z) == op(x, op(y, z))))))
    var c = d.axiom(String(prefix, ".comm"), forall(x, forall(y, op(x, y) == op(y, x))))
    var u = d.axiom(String(prefix, ".unit"), forall(x, op(unit, x) == x))
    return d.acu_operator(op, unit, a, c, u)


def _kind(d: Session, prefix: String, rational: Bool) raises -> Declaration:
    var t = d.declare_type(String(prefix, ".type"))
    var unary = dag_arrow(t, t)
    var binary = dag_arrow(t, unary)
    var relation = dag_arrow(t, dag_arrow(t, d.prop_type()))
    var zero = d.symbol(String(prefix, ".zero"), t)
    var one = d.symbol(String(prefix, ".one"), t)
    var add = d.symbol(String(prefix, ".add"), binary)
    var mul = d.symbol(String(prefix, ".mul"), binary)
    var neg = d.symbol(String(prefix, ".neg"), unary)
    var inv = d.symbol(String(prefix, ".inv"), unary)
    var lt = d.symbol(String(prefix, ".lt"), relation)
    var le = d.symbol(String(prefix, ".le"), relation)
    var x = d.bound_var(String(prefix, ".x"), t)
    var y = d.bound_var(String(prefix, ".y"), t)
    var z = d.bound_var(String(prefix, ".z"), t)
    var laws: List[Tuple[LiteralLaw, Expr]] = [
        (LiteralLaw(0, 6), forall(x, add(x, neg(x)) == zero)),
        (LiteralLaw(0, 7), forall(x, forall(y, forall(z,
            mul(x, add(y, z)) == add(mul(x, y), mul(x, z)))))),
        (LiteralLaw(1, 1), forall(x, ~lt(x, x))),
        (LiteralLaw(1, 2), forall(x, forall(y, forall(z,
            implies(lt(x, y), implies(lt(y, z), lt(x, z))))))),
        (LiteralLaw(1, 3), forall(x, forall(y, lt(x, y) | ((x == y) | lt(y, x))))),
        (LiteralLaw(1, 4), forall(x, forall(y, forall(z,
            implies(lt(x, y), lt(add(x, z), add(y, z))))))),
        (LiteralLaw(1, 5), forall(x, forall(y,
            implies(lt(zero, x), implies(lt(zero, y), lt(zero, mul(x, y))))))),
        (LiteralLaw(1, 6), lt(zero, one)),
        (LiteralLaw(1, 7), forall(x, forall(y, dag_iff(le(x, y), lt(x, y) | (x == y))))),
    ]
    if rational:
        laws.append((LiteralLaw(2, 2), forall(x, implies(~(x == zero), mul(x, inv(x)) == one))))
    var cited = List[Tuple[LiteralLaw, Fact]]()
    for i in range(len(laws)):
        cited.append((laws[i][0], d.axiom(String(prefix, ".law", i), laws[i][1])))
    _ = _acu(d, add, zero, x, y, z, String(prefix, ".add"))
    _ = _acu(d, mul, one, x, y, z, String(prefix, ".mul"))
    var bindings: List[Tuple[LiteralOp, Expr]] = [
        (LiteralOp.ZERO, zero), (LiteralOp.ONE, one), (LiteralOp.ADD, add), (LiteralOp.MUL, mul),
        (LiteralOp.NEG, neg), (LiteralOp.LT, lt), (LiteralOp.LE, le),
    ]
    if rational:
        bindings.append((LiteralOp.INV, inv))
    var implementation = LiteralImpl.EXACT_RATIONAL if rational else LiteralImpl.EXACT_INTEGER
    return d.literal_kind(prefix, implementation, t, None, bindings, cited)


def test_values_and_refusals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var integers = _kind(d, "ints", False)
    var rationals = _kind(d, "rats", True)
    var terms = Terms(d)
    var large = Integer("340282366920938463463374607431768211457")
    var fraction = Rational(large, Integer(7))
    var budget = Budget(UInt64.MAX)
    var n = terms.integer(integers, large)
    var inspected = dag_view(d, n, budget)
    assert_true(inspected.literal()[0].same_as(integers), "the integer kind")
    assert_true(inspected.literal()[1].value().integer() == large, "the complete 129-bit integer survives")
    assert_equal(n.format(), "340282366920938463463374607431768211457", "no machine-word narrowing")
    assert_equal(terms.integer("ints", large).node(), n.node(), "the named arbitrary-precision overload")
    assert_equal(terms.integer("ints", -19).format(), "-19", "the named Int overload")
    assert_equal(terms.integer(integers, -19).node(), terms.integer("ints", -19).node(), "the handle Int overload")
    var q = terms.rational(rationals, fraction)
    var read_q = dag_view(d, q, budget)
    assert_true(read_q.literal()[0].same_as(rationals), "the rational kind")
    assert_true(read_q.literal()[1].value().rational() == fraction, "the complete exact fraction survives")
    assert_equal(terms.rational("rats", fraction).node(), q.node(), "the named exact-rational overload")
    var promoted = dag_view(d, terms.integer(rationals, large), budget)
    assert_true(promoted.literal()[1].value().rational() == Rational(large), "integer promotion to a rational kind")
    var reduced = terms.rational("rats", 10, -12)
    var read_reduced = dag_view(d, reduced, budget)
    assert_true(read_reduced.literal()[1].value().rational() == Rational(Integer(-5), Integer(6)),
                "signed denominator and gcd normalization")
    assert_equal(terms.rational(rationals, -5, 6).node(), reduced.node(), "the handle Int fraction overload")
    assert_equal(terms.integer(integers, 0).node(), d.import_symbol("ints.zero").node(), "canonical integer zero")
    assert_equal(terms.integer("ints", 1).node(), d.import_symbol("ints.one").node(), "canonical integer one")
    assert_equal(terms.rational(rationals, Rational(0)).node(), d.import_symbol("rats.zero").node(), "rational zero")
    assert_equal(terms.rational("rats", 4, 4).node(), d.import_symbol("rats.one").node(), "rational one")
    var bank2 = DagBank()
    var w2 = ArcPointer(bank2.writer())
    checked_bank(bank2, w2)
    var view2 = w2[].view()
    var other = Session._over(bank2, view2, 0, view2.top())
    var foreign = Terms(other)
    var tx = d.transaction()
    var stale = _kind(d, "temporary", False)
    tx.discard()
    var fact = d.axiom("not_a_kind", d.true_())
    var wrong = Declaration(d._state, d._state[].epoch, fact.declaration())
    var half = Rational(Integer(1), Integer(2))
    for which in range(6):
        var top = d._state[].ws[][].view().top()
        var syntax = len(d._state[].syntax)
        var got = -1
        try:
            if which == 0:
                _ = terms.integer("missing", 2)
            elif which == 1:
                _ = terms.rational(integers, half)
            elif which == 2:
                _ = terms.integer(wrong, 2)
            elif which == 3:
                _ = terms.rational(rationals, 1, 0)
            elif which == 4:
                _ = foreign.integer(integers, large)
            else:
                _ = terms.integer(stale, 2)
        except e:
            got = Int(e.kind.code)
        var want = LibErrorKind.SHAPE
        if which == 0:
            want = LibErrorKind.NO_MATCH
        elif which == 4:
            want = LibErrorKind.WRONG_KERNEL
        elif which == 5:
            want = LibErrorKind.KERNEL
        assert_equal(got, Int(want.code), String("literal refusal ", which))
        assert_equal(d._state[].ws[][].view().top(), top, "a refused literal leaves no rows")
        assert_equal(len(d._state[].syntax), syntax, "a refused literal leaves no syntax")
    # Charge before copying a large APN value; session encoding and checked construction charge the remaining work.
    var allowances: List[UInt64] = [0, 1, 128, 130]
    for allowance in allowances:
        var top = d._state[].ws[][].view().top()
        var syntax = len(d._state[].syntax)
        d._state[].budget = Budget(allowance)
        var got = -1
        try:
            _ = terms.integer(integers, large)
        except e:
            got = Int(e.kind.code)
        d._state[].budget = Budget(UInt64.MAX)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "integer work is bounded")
        assert_equal(d._state[].ws[][].view().top(), top, "LIMIT leaves no rows")
        assert_equal(len(d._state[].syntax), syntax, "LIMIT leaves no syntax")
    d._state[].budget = Budget(0)
    var got = -1
    try:
        _ = terms.rational(rationals, fraction)
    except e:
        got = Int(e.kind.code)
    d._state[].budget = Budget(UInt64.MAX)
    assert_equal(got, Int(LibErrorKind.LIMIT.code), "rational work is bounded")
    assert_equal(terms.integer(integers, large).node(), n.node(), "integer builder remains usable")
    assert_equal(terms.rational(rationals, fraction).node(), q.node(), "rational builder remains usable")
    _ = bank.committed()
    _ = bank2.committed()


def run() raises:
    """Run exact-value and atomic refusal checks."""
    test_values_and_refusals()
    print("test_dag_builder_literals: ok")


def main() raises:
    run()
