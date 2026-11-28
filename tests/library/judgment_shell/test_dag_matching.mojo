"""First-order and ACU matching over the bank session (P5.2: `matching`).

The old `test_match`, `test_match_failures`, `test_match_generated` and
`test_match_types` cases: every returned assignment is rebuilt with the
session's own constructors and compared with the target; ACU
distributions are enumerated independently; results are ordered,
duplicate-free and limited; malformed, higher-order, foreign and stale
inputs are refused with their kinds; one budget is shared and exhaustion
returns nothing; sorted type variables bind only admissible types, and
literals are never split arithmetically.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from apn_mojo import Integer
from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp, LiteralValue, encoded_length
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_matching import Match, Pattern, match_terms, _bind_types, _retype, _Found, _found_hash, _duplicate, _State, _ordered, _Task, _next_partition
from judgment_shell._dag_views import dag_view
from judgment_shell._ws_rows import TypeExpr, _settle
from judgment_shell._ws_handles import Expr, Fact, dag_arrow, forall, dag_iff, implies, dag_lambda
from judgment_shell.ws_session import Session
from library.support.rng import SplitMix64
from library.support.dag_identity import checked_bank


def _expr(m: Match, x: Expr) raises -> Expr:
    for pair in m.assignment:
        if pair[0].node() == x.node():
            return pair[1]
    raise Error("Missing expected assignment")


def _value(m: Match, x: Expr) raises -> UInt32:
    return _expr(m, x).node()


def _acu_laws(d: Session, f: Expr, unit: Optional[Expr], kind: TypeExpr,
             tag: String) raises -> List[Fact]:
    var u = d.bound_var(String(tag, "_u"), kind)
    var v = d.bound_var(String(tag, "_v"), kind)
    var w = d.bound_var(String(tag, "_w"), kind)
    var law = f(f(u, v), w) == f(u, f(v, w))
    var assoc = d.axiom(String(tag, ".assoc"), forall(u, forall(v, forall(w, law))))
    var comm = d.axiom(String(tag, ".comm"), forall(u, forall(v, f(u, v) == f(v, u))))
    var out: List[Fact] = [assoc, comm]
    if unit:
        out.append(d.axiom(String(tag, ".unit"), forall(u, f(unit.value(), u) == u)))
    return out^


def test_match() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var zero = d.symbol("zero", t)
    var a = d.symbol("a", t)
    var b = d.symbol("b", t)
    var plus = d.symbol("plus", dag_arrow(t, dag_arrow(t, t)))
    var laws = _acu_laws(d, plus, zero, t, "plus")
    _ = d.acu_operator(plus, zero, laws[0], laws[1], laws[2])
    var f = d.symbol("f", dag_arrow(t, dag_arrow(t, t)))
    var fx = d.fix(d.base(), "x", t)
    var fy = d.fix(fx[0], "y", t)
    var x = fx[1]
    var y = fy[1]
    # The binder's variable is fixed on the pattern variables' chain: a bound variable and a fixed one cannot meet.
    var z = d.fix(fy[0], "z", t)[1]
    var budget = Budget(100_000_000)
    var simple = match_terms(d, Pattern(x, [x]), a, budget)
    assert_true(len(simple) == 1 and simple[0].assignment[0][0].node() == x.node()
                and simple[0].assignment[0][1].node() == a.node(), "a variable binds an identically typed target")
    var repeated = Pattern(f(x, x), [x])
    assert_equal(len(match_terms(d, repeated, f(a, a), budget)), 1,
                 "repeated rigid arguments share one assignment")
    assert_equal(len(match_terms(d, repeated, f(a, b), budget)), 0, "inconsistent repeated assignments")
    assert_equal(len(match_terms(d, Pattern(a, []), b, budget)), 0, "different rigid constants do not match")
    var pattern_term = plus(x, y)
    var target = plus(a, b)
    var all = match_terms(d, Pattern(pattern_term, [y, x]), target, budget, 100)
    assert_equal(len(all), 4, "two distinct atoms have exactly four distributions between two ACU variables")
    var expected_x: List[Expr] = [zero, a, b, target]
    var expected_y: List[Expr] = [target, b, a, zero]
    for wanted in range(4):
        var found = False
        for candidate in all:
            if _value(candidate, x) == expected_x[wanted].node() and _value(candidate, y) == expected_y[wanted].node():
                found = True
        assert_true(found, "every independently enumerated ACU distribution occurs")
    for candidate in all:
        assert_equal(plus(_expr(candidate, x), _expr(candidate, y)).node(), target.node(),
                     "every returned substitution rebuilds the target")
    var again = match_terms(d, Pattern(pattern_term, [x, y]), target, budget, 100)
    assert_equal(len(again), len(all), "variable input order does not change result count")
    for i in range(len(all)):
        assert_true(_value(all[i], x) == _value(again[i], x) and _value(all[i], y) == _value(again[i], y),
                    "search and assignment order are deterministic")
        assert_true(all[i].assignment[0][0].node() == x.node(), "assignments are ordered by local identity")
    var first = match_terms(d, Pattern(pattern_term, [x, y]), target, budget)
    assert_true(len(first) == 1 and _value(first[0], x) == _value(all[0], x), "the limit selects a stable prefix")
    assert_equal(len(match_terms(d, Pattern(pattern_term, [x, y]), a, budget, 100)), 2,
                 "a singleton target still matches an ACU spine through its unit")
    var doubled = match_terms(d, Pattern(plus(x, x), [x]), plus(a, a), budget, 100)
    assert_true(len(doubled) == 1 and _value(doubled[0], x) == a.node(),
                "repeated ACU variables and equal atoms produce no duplicate matches")
    var rigid = match_terms(d, Pattern(plus(f(x, a), y), [x, y]), plus(f(b, a), a), budget, 100)
    assert_true(len(rigid) == 1 and _value(rigid[0], x) == b.node() and _value(rigid[0], y) == a.node(),
                "rigid ACU children are matched before the remaining assignment is verified")
    var lambda_p = dag_lambda(z, f(x, z))
    var lambda_t = dag_lambda(z, f(a, z))
    var under = match_terms(d, Pattern(lambda_p, [x]), lambda_t, budget)
    assert_true(len(under) == 1 and _value(under[0], x) == a.node(),
                "binder matching preserves alpha identity and a bound-closed assignment")
    assert_equal(len(match_terms(d, Pattern(dag_lambda(z, x), [x]), dag_lambda(z, z), budget)), 0,
                 "a bound variable cannot escape in an assignment")
    # With a fork open, matching (ACU probe, binders) moves neither the engine's top nor the names: the fork merges.
    var fork = d.fork()
    _ = match_terms(d, Pattern(plus(x, y), [x, y]), plus(a, b), budget, 100)
    _ = match_terms(d, Pattern(lambda_p, [x]), lambda_t, budget)
    d.merge(fork)
    _ = bank.committed()


def test_failures() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var other_bank = DagBank()
    var ow = ArcPointer(other_bank.writer())
    checked_bank(other_bank, ow)
    var oview = ow[].view()
    var other = Session._over(other_bank, oview, 0, oview.top())
    var prop = d.prop_type()
    var p = d.symbol("failure.P", prop)
    var x = d.fix(d.base(), "x", prop)[1]
    var g = d.fix(d.base(), "g", dag_arrow(prop, prop))[1]
    var higher = Pattern(g(p), [g])
    var foreign = other.true_()
    var budget = Budget(1_000_000)
    for variant in range(7):
        var got = -1
        try:
            if variant == 0:
                _ = match_terms(d, Pattern(x, [x]), p, budget, -1)
            elif variant == 1:
                _ = match_terms(d, Pattern(x, [x, x]), p, budget)
            elif variant == 2:
                _ = match_terms(d, higher, p, budget)
            elif variant == 3:
                _ = match_terms(d, Pattern(foreign, []), p, budget)
            elif variant == 4:
                _ = match_terms(d, Pattern(p, []), foreign, budget)
            elif variant == 5:
                _ = match_terms(other, Pattern(p, []), p, budget)
            else:
                _ = match_terms(d, Pattern(p, [p]), p, budget)
        except e:
            got = Int(e.kind.code)
        var want = LibErrorKind.WRONG_KERNEL
        if variant < 2:
            want = LibErrorKind.FORMAT
        elif variant == 2:
            want = LibErrorKind.UNSUPPORTED
        elif variant == 6:
            want = LibErrorKind.SHAPE
        assert_equal(got, Int(want.code), String("variant ", variant, " has the specified library kind"))
    assert_equal(len(match_terms(d, Pattern(x, [x]), p, budget, 0)), 0,
                 "zero limit validates and returns none")
    var measured = Budget(1_000_000)
    _ = match_terms(d, Pattern(x, [x]), p, measured)
    var cost = 1_000_000 - measured.remaining
    for amount in range(Int(cost)):
        var short = Budget(UInt64(amount))
        var got = -1
        try:
            _ = match_terms(d, Pattern(x, [x]), p, short)
        except e:
            got = Int(e.kind.code)
        assert_equal(got, Int(LibErrorKind.LIMIT.code), "every traversal shares the caller's allowance")
    var exact = Budget(cost)
    assert_true(len(match_terms(d, Pattern(x, [x]), p, exact)) == 1 and exact.remaining == 0,
                "an exact measured allowance succeeds")
    var tx = d.transaction()
    var stale = d.symbol("temporary", prop)
    var local = d.fix(d.base(), "temporary_x", prop)[1]
    tx.discard()
    for variant in range(3):
        var got = -1
        var message = String()
        try:
            if variant == 0:
                _ = match_terms(d, Pattern(stale, []), p, budget)
            elif variant == 1:
                _ = match_terms(d, Pattern(p, []), stale, budget)
            else:
                _ = match_terms(d, Pattern(p, [local]), p, budget)
        except e:
            got = Int(e.kind.code)
            message = String(e)
        assert_equal(got, Int(LibErrorKind.KERNEL.code), "a stale handle is refused")
        assert_true("stale handle (G6)" in message, "as a stale handle")
    _ = bank.committed()
    _ = other_bank.committed()


def _generated_term(plus: Expr, f: Expr, args: List[Expr], wrap: Bool) raises -> Expr:
    var first = f(args[0]) if wrap else args[0]
    var out = plus(first, args[1])
    for i in range(2, len(args)):
        out = plus(out, args[i])
    return out


def test_generated() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var unit = d.symbol("unit", t)
    var atoms: List[Expr] = [unit, d.symbol("a", t), d.symbol("b", t)]
    var plus = d.symbol("plus", dag_arrow(t, dag_arrow(t, t)))
    var laws = _acu_laws(d, plus, unit, t, "plus")
    _ = d.acu_operator(plus, unit, laws[0], laws[1], laws[2])
    var f = d.symbol("f", dag_arrow(t, t))
    var join = d.symbol("join", dag_arrow(t, dag_arrow(t, t)))
    var join_laws = _acu_laws(d, join, None, t, "join")
    _ = d.acu_operator(join, None, join_laws[0], join_laws[1])
    var f0 = d.fix(d.base(), "x0", t)
    var f1 = d.fix(f0[0], "x1", t)
    var f2 = d.fix(f1[0], "x2", t)
    var xs: List[Expr] = [f0[1], f1[1], f2[1]]
    var budget = Budget(2_000_000_000)
    var rng = SplitMix64(117)
    for iteration in range(30):
        var count = 2 + rng.below(2)
        var variables = List[Expr]()
        var values = List[Expr]()
        for i in range(count):
            variables.append(xs[i])
            values.append(atoms[rng.below(len(atoms))])
        var wrap = iteration % 3 == 0
        var pattern = _generated_term(plus, f, variables, wrap)
        var target = _generated_term(plus, f, values, wrap)
        var found = match_terms(d, Pattern(pattern, variables.copy()), target, budget, 1000)
        var original = False
        for candidate in found:
            assert_equal(len(candidate.assignment), count, "every variable is assigned")
            var ordered = List[Expr]()
            var same = True
            for i in range(count):
                assert_equal(candidate.assignment[i][0].node(), variables[i].node(),
                             "assignment order is local identity order")
                ordered.append(candidate.assignment[i][1])
                same = same and values[i].node() == ordered[i].node()
            original = original or same
            assert_equal(_generated_term(plus, f, ordered, wrap).node(), target.node(),
                         "every generated result rebuilds to the independent target")
        assert_true(original, "the original generated assignment is among all matches")
    var two = join(xs[0], xs[1])
    var pair = join(atoms[1], atoms[2])
    var assignments = match_terms(d, Pattern(two, [xs[0], xs[1]]), pair, budget, 100)
    assert_equal(len(assignments), 2, "a nonunital AC operator has exactly two assignments for two distinct atoms")
    for candidate in assignments:
        assert_equal(join(candidate.assignment[0][1], candidate.assignment[1][1]).node(), pair.node(),
                     "nonunital AC matches reconstruct independently")
    assert_equal(len(match_terms(d, Pattern(two, [xs[0], xs[1]]), atoms[1], budget)), 0,
                 "without a unit, neither pattern variable can consume an empty partition")
    _ = bank.committed()


def test_types() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var cb = d.class_("C")
    _ = cb.type_var("c")
    var cls = cb.finish(d.true_())
    d.instance(t, cls, d.axiom("T_in_C", cls.membership(t)))
    var alpha = d.type_var("alpha", [cls])
    var a0 = d.symbol("a0", t)
    var a1 = d.symbol("a1", t)
    _ = d.symbol("poly.unit", alpha)
    _ = d.symbol("poly.plus", dag_arrow(alpha, dag_arrow(alpha, alpha)))
    var unit = d.import_symbol("poly.unit", [alpha])
    var plus = d.import_symbol("poly.plus", [alpha])
    var laws = _acu_laws(d, plus, unit, alpha, "polyop")
    _ = d.acu_operator(plus, unit, laws[0], laws[1], laws[2])
    var actual = d.import_symbol("poly.plus", [t])
    var actual_unit = d.import_symbol("poly.unit", [t])
    var ya = d.bound_var("ya", alpha)
    var sorted_theorem = d.axiom("sorted_refl", forall(ya, ya == ya))
    var fx = d.fix(d.base(), "x", alpha)
    var fy = d.fix(fx[0], "y", alpha)
    var x = fx[1]
    var y = fy[1]
    var eqp = x == x
    var eqt = a0 == a0
    var bad = d.true_() == d.true_()
    var budget = Budget(100_000_000)
    # A bound function is rigid syntax, not an ACU constant to specialize.
    var pf = d.bound_var("pf", dag_arrow(alpha, alpha))
    var px = d.bound_var("px", alpha)
    var tf = d.bound_var("tf", dag_arrow(t, t))
    var tx = d.bound_var("tx", t)
    var poly_lambda = dag_lambda(pf, dag_lambda(px, pf(px)))
    var actual_lambda = dag_lambda(tf, dag_lambda(tx, tf(tx)))
    assert_equal(len(match_terms(d, Pattern(poly_lambda, []), actual_lambda, budget)), 1,
                 "polymorphic bound functions match without specializing fixed locals")
    var matches = match_terms(d, Pattern(eqp, [x]), eqt, budget)
    assert_equal(len(matches), 1, "a class-sorted theorem pattern matches at a class instance")
    assert_true(len(matches[0].type_assignment) == 1 and matches[0].type_assignment[0][0].node() == alpha.node()
                and matches[0].type_assignment[0][1].node() == t.node(), "the admissible type substitution")
    assert_equal(d.use(d.base(), sorted_theorem, [a0], [t]).statement().node(), eqt.node(),
                 "the kernel independently accepts the returned class instantiation")
    assert_equal(len(match_terms(d, Pattern(eqp, [x]), bad, budget)), 0,
                 "a type without the class is refused")
    var spine = plus(x, y)
    var unit_matches = match_terms(d, Pattern(spine, [x, y]), actual_unit, budget, 100)
    assert_equal(len(unit_matches), 1, "polymorphic ACU units are instantiated at the target type")
    assert_true(unit_matches[0].assignment[0][1].node() == actual_unit.node()
                and unit_matches[0].assignment[1][1].node() == actual_unit.node(),
                "both empty groups receive the actual unit")
    assert_equal(len(match_terms(d, Pattern(spine, [x, y]), actual(a0, a1), budget, 100)), 4,
                 "class ACU laws apply at an admissible concrete instance")
    _ = bank.committed()


def test_literals() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("int")
    var unary = dag_arrow(t, t)
    var binary = dag_arrow(t, unary)
    var relation = dag_arrow(t, dag_arrow(t, d.prop_type()))
    var zero = d.symbol("zero", t)
    var one = d.symbol("one", t)
    var add = d.symbol("add", binary)
    var mul = d.symbol("mul", binary)
    var neg = d.symbol("neg", unary)
    var lt = d.symbol("lt", relation)
    var le = d.symbol("le", relation)
    var u = d.bound_var("u", t)
    var v = d.bound_var("v", t)
    var s = d.bound_var("s", t)
    var distrib = mul(u, add(v, s)) == add(mul(u, v), mul(u, s))
    var trans = implies(lt(u, v), implies(lt(v, s), lt(u, s)))
    var monotone = implies(lt(u, v), lt(add(u, s), add(v, s)))
    var positive = implies(lt(zero, u), implies(lt(zero, v), lt(zero, mul(u, v))))
    var stmts: List[Tuple[LiteralLaw, Expr]] = [
        (LiteralLaw(0, 6), forall(u, add(u, neg(u)) == zero)),
        (LiteralLaw(0, 7), forall(u, forall(v, forall(s, distrib)))),
        (LiteralLaw(1, 1), forall(u, ~lt(u, u))),
        (LiteralLaw(1, 2), forall(u, forall(v, forall(s, trans)))),
        (LiteralLaw(1, 3), forall(u, forall(v, lt(u, v) | ((u == v) | lt(v, u))))),
        (LiteralLaw(1, 4), forall(u, forall(v, forall(s, monotone)))),
        (LiteralLaw(1, 5), forall(u, forall(v, positive))),
        (LiteralLaw(1, 6), lt(zero, one)),
        (LiteralLaw(1, 7), forall(u, forall(v, dag_iff(le(u, v), lt(u, v) | (u == v))))),
    ]
    var literal_laws = List[Tuple[LiteralLaw, Fact]]()
    for i in range(len(stmts)):
        literal_laws.append((stmts[i][0], d.axiom(String("int.law", i), stmts[i][1])))
    var al = _acu_laws(d, add, zero, t, "add")
    var ml = _acu_laws(d, mul, one, t, "mul")
    _ = d.acu_operator(add, zero, al[0], al[1], al[2])
    _ = d.acu_operator(mul, one, ml[0], ml[1], ml[2])
    var binds: List[Tuple[LiteralOp, Expr]] = [
        (LiteralOp.ZERO, zero), (LiteralOp.ONE, one), (LiteralOp.ADD, add), (LiteralOp.MUL, mul),
        (LiteralOp.NEG, neg), (LiteralOp.LT, lt), (LiteralOp.LE, le),
    ]
    var kind = d.literal_kind("intlit", LiteralImpl.EXACT_INTEGER, t, None, binds, literal_laws)
    var two = d.literal(kind, LiteralValue(Integer(2)))
    var three = d.literal(kind, LiteralValue(Integer(3)))
    var five = d.literal(kind, LiteralValue(Integer(5)))
    var z = d.fix(d.base(), "z", t)[1]
    var budget = Budget(100_000_000)
    assert_equal(len(match_terms(d, Pattern(two, []), two, budget)), 1, "identical literal atoms match")
    assert_equal(len(match_terms(d, Pattern(two, []), five, budget)), 0,
                 "different literal atoms do not match")
    var arithmetic = add(two, z)
    assert_equal(add(two, three).node(), five.node(), "the session independently witnesses the arithmetic match")
    assert_equal(len(match_terms(d, Pattern(arithmetic, [z]), five, budget, 100)), 0,
                 "literal splitting is a documented missed opportunity")
    var integer = (Integer(1) << 4096) + 3
    var value = LiteralValue(integer)
    var large = d.literal(kind, value)
    var size = UInt64(encoded_length(LiteralImpl.EXACT_INTEGER, value))
    var short = Budget(size)
    var before = d.work_remaining()
    var limited = False
    try:
        _ = dag_view(d, large, short)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "the caller must cover the literal bytes and the view")
    assert_equal(d.work_remaining(), before)
    d.spend(d.work_remaining() - (size - 1))
    limited = False
    try:
        _ = dag_view(d, large, budget)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "the session must also cover decoding")
    d.add_work(100_000)
    var exact = Budget(size + 1)
    var layer = dag_view(d, large, exact)
    assert_equal(exact.remaining, UInt64(0))
    assert_true(layer.literal()[1].value().integer() == integer)
    _ = bank.committed()


def test_shared_type_dag_matching() raises:
    """`_match_type` memoizes `(pattern, target)` pairs so depth-28 shared type DAGs match in O(depth) budget."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("T")
    var u = d.declare_type("U")
    var pair = d.type_constructor("pair", 2)
    var alpha = d.type_var("alpha")
    var p_ty = alpha
    var t_ty = t
    var bad_ty = u
    for _ in range(28):
        p_ty = pair.apply([p_ty, p_ty])
        bad_ty = pair.apply([t_ty, bad_ty])
        t_ty = pair.apply([t_ty, t_ty])
    var x = d.fix(d.base(), "x", p_ty)[1]
    var a = d.symbol("a", t_ty)
    var b = d.symbol("b", bad_ty)
    # 2^28 paths would exhaust any finite budget without `(p, t)` memoization.
    var tight = Budget(10_000)
    var matches = match_terms(d, Pattern(x == x, [x]), a == a, tight)
    assert_equal(len(matches), 1, "shared diamond type matches with tight linear budget")
    assert_equal(matches[0].type_assignment[0][0].node(), alpha.node())
    assert_equal(matches[0].type_assignment[0][1].node(), t.node())
    assert_true(tight.remaining > 0, "linear budget remains positive")
    var tight_bad = Budget(10_000)
    assert_equal(len(match_terms(d, Pattern(x == x, [x]), b == b, tight_bad)), 0,
                 "mismatched diamond leaf is refused in linear budget")
    _ = bank.committed()


def test_acu_type_dag_helpers() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("IndexedT")
    var u = d.declare_type("IndexedU")
    var pair = d.type_constructor("IndexedPair", 2)
    var alpha = d.type_var("indexed_alpha")
    var pattern = alpha
    var expected = t
    var second = u
    for _ in range(24):
        pattern = pair.apply([pattern, pattern])
        expected = pair.apply([expected, expected])
        second = pair.apply([second, second])
    var pn = pattern.node()
    var tn = expected.node()
    var un = second.node()
    var an = alpha.node()
    var t0 = t.node()
    var u0 = u.node()
    ref st = d._state[]
    var saved = st.budget
    st.budget = Budget(10_000)
    var bindings = Dict[UInt32, UInt32]()
    var seen = Dict[UInt64, Bool]()
    assert_true(_bind_types(st, pn, tn, bindings, seen))
    assert_equal(bindings.get(an).value(), t0)
    assert_equal(len(seen), 25, "shared pairs are expanded once")
    assert_true(not _bind_types(st, pn, un, bindings, seen), "one variable cannot acquire a second binding")
    var memo = Dict[UInt32, UInt32]()
    assert_equal(_retype(st, pn, bindings, memo), tn)
    assert_equal(len(memo), 25)
    memo.clear()
    bindings[an] = u0
    assert_equal(_retype(st, pn, bindings, memo), un, "a new substitution uses its own memo")
    assert_true(st.budget.remaining > 0, "2^24 paths fit a linear allowance")
    st.budget = saved
    _settle(st)
    _ = bank.committed()


def test_result_index_collisions() raises:
    var budget = Budget(100_000)
    var a = _Found([(0, UInt32(10))], [(UInt32(3), UInt32(4))])
    var b = _Found([(0, UInt32(11))], [(UInt32(3), UInt32(4))])
    var c = _Found([(0, UInt32(10))], [(UInt32(3), UInt32(5))])
    var empty = _Found([], [])
    assert_equal(_found_hash(a, budget), _found_hash(a, budget))
    var found: List[_Found] = [a.copy(), b.copy()]
    # Force every result into one bucket independently of the build variant.
    var heads = Dict[UInt64, Int]()
    heads[7] = 1
    var next: List[Int] = [-1, 0]
    assert_true(_duplicate(a, found, heads, next, 7, budget))
    assert_true(_duplicate(b, found, heads, next, 7, budget))
    assert_true(not _duplicate(c, found, heads, next, 7, budget))
    assert_true(not _duplicate(empty, found, heads, next, 7, budget))
    assert_true(not _duplicate(a, found, heads, next, 8, budget))
    var exhausted = Budget(0)
    var refused = False
    try:
        _ = _duplicate(a, found, heads, next, 7, exhausted)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)


def test_large_assignment_order() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("order.T")
    var a = d.symbol("order.a", t)
    var b = d.symbol("order.b", t)
    var alpha = d.type_var("order.alpha")
    var state = _State()
    var locals = List[UInt32]()
    for i in range(128):
        locals.append(UInt32(127 - i))
        state.values.append((i, a if i % 2 == 0 else b))
        # Repeated keys exercise stable ordering without relying on a particular hash-based T1.6 order.
        state.types.append((alpha.node(), UInt32(i)))
    var budget = Budget(128 * 48)
    var result = _ordered(d, state, locals, budget)
    assert_equal(len(result.values), 128)
    for i in range(128):
        var key = 127 - i
        assert_equal(state.values[i][0], key, "the live state is sorted by local identity")
        assert_equal(result.values[i][0], key)
        assert_equal(result.values[i][1], a.node() if key % 2 == 0 else b.node())
        assert_equal(state.types[i][1], UInt32(i), "equal type keys retain their payload order")
    var exhausted = Budget(0)
    var refused = False
    try:
        _ = _ordered(d, state, locals, exhausted)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)


def test_shared_terms_and_partition_order() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("shared.T")
    var a = d.symbol("shared.a", t)
    var b = d.symbol("shared.b", t)
    var f = d.symbol("shared.f", dag_arrow(t, dag_arrow(t, t)))
    var fixed = d.fix(d.base(), "shared.x", t)
    var x = fixed[1]
    var p = x
    var target = a
    for _ in range(12):
        p = f(p, p)
        target = f(target, target)
    var small = Budget(20_000)
    assert_equal(len(match_terms(d, Pattern(p, [x]), target, small)), 1,
                 "shared term constraints are processed once per branch")
    var bad_budget = Budget(20_000)
    assert_equal(len(match_terms(d, Pattern(f(p, p), [x]), f(target, b), bad_budget)), 0,
                 "a different target pair must still be checked")

    # Independent exhaustive reference: first occurrence of every histogram in the old base-3 owner sequence.
    # Equal atoms are separated, so grouping adjacent runs alone would be wrong.
    var task = _Task(a, a, d.base(), d.base())
    task.children = [a, a, a]
    task.atoms = [a, b, a, a, b]
    task.owners = List[Int](length=5, fill=0)
    task.previous_equal = [-1, -1, 0, 2, 1]
    var seen = Dict[Tuple[Int, Int, Int, Int, Int, Int], Bool]()
    var enumeration = Budget(10_000)
    for code in range(243):
        var owners = List[Int](length=5, fill=0)
        var digits = code
        for i in range(4, -1, -1):
            owners[i] = digits % 3
            digits //= 3
        var counts = List[Int](length=6, fill=0)
        for i in range(5):
            counts[owners[i] + (3 if i == 1 or i == 4 else 0)] += 1
        var key = (counts[0], counts[1], counts[2], counts[3], counts[4], counts[5])
        if key in seen:
            continue
        seen[key] = True
        assert_true(_next_partition(task, enumeration))
        for i in range(5):
            assert_equal(task.owners[i], owners[i], "the earliest owner vector is retained exactly")
    assert_equal(len(seen), 60)
    assert_true(not _next_partition(task, enumeration))

    var zero = d.symbol("shared.zero", t)
    var plus = d.symbol("shared.plus", dag_arrow(t, dag_arrow(t, t)))
    var laws = _acu_laws(d, plus, zero, t, "shared.plus")
    _ = d.acu_operator(plus, zero, laws[0], laws[1], laws[2])
    var y = d.fix(fixed[0], "shared.y", t)[1]
    var sum = a
    for _ in range(11):
        sum = plus(sum, a)
    var partition_budget = Budget(100_000)
    var matches = match_terms(d, Pattern(plus(x, y), [x, y]), sum, partition_budget, 100)
    assert_equal(len(matches), 13, "twelve equal atoms have thirteen distinct two-way splits")
    var prefix_budget = Budget(100_000)
    var prefix = match_terms(d, Pattern(plus(x, y), [x, y]), sum, prefix_budget)
    assert_equal(_value(prefix[0], x), _value(matches[0], x))
    assert_equal(_value(prefix[0], y), _value(matches[0], y))


def run() raises:
    """Run the test's checks."""
    test_match()
    test_failures()
    test_generated()
    test_types()
    test_literals()
    test_shared_type_dag_matching()
    test_acu_type_dag_helpers()
    test_result_index_collisions()
    test_large_assignment_order()
    test_shared_terms_and_partition_order()
    print("test_dag_matching: ok")


def main() raises:
    run()
