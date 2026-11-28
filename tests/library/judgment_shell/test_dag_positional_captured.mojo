"""Captured positional reconstruction: checked S1 nodes beneath S2, scoped binders and finite retries.

The expected endpoints are constructed before S2, independently of the positional implementation. Public edited
BinderFocus/Transformation and whole-parent completion live in test_dag_binder_captured_target. No publication or
whole-component qualification is implied by these direct checked-step controls.
"""
from std.testing import TestSuite, assert_equal, assert_true

from apn_mojo import Integer
from termbank.dag import NodeId
from judgment_core import LiteralImpl, LiteralValue
from termbank import Budget
from judgment_shell import LibErrorKind
from judgment_shell._dag_views import view_at
from judgment_shell._dag_derived import congruence, move_to, _rewrite
from judgment_shell._ws_rows import TypeExpr, _atom_row
from judgment_shell._ws_details import _step_frames
from judgment_shell._ws_handles import Expr, Frame, Step, dag_arrow, forall, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core
from library.support.dag_session_state import _EliminationState
from library.judgment_shell.ws_literal_fixture import _Int, _binds


def _register(d: Session, op: Expr, unit: Expr, kind: TypeExpr, prefix: String) raises:
    var x = d.bound_var(prefix + ".x", kind)
    var y = d.bound_var(prefix + ".y", kind)
    var z = d.bound_var(prefix + ".z", kind)
    var assoc = d.axiom(prefix + ".assoc", forall(x, forall(y, forall(z,
        op(op(x, y), z) == op(x, op(y, z))))))
    var comm = d.axiom(prefix + ".comm", forall(x, forall(y, op(x, y) == op(y, x))))
    var neutral = d.axiom(prefix + ".unit", forall(x, op(unit, x) == x))
    _ = d.acu_operator(op, unit, assoc, comm, neutral)


@fieldwise_init
struct _Case(Movable):
    var d: Session
    var frame: Frame
    var equation: Step
    var premise: Step
    var term: Expr
    var target: Expr
    var position: List[Int]
    var axioms: List[String]


def _case(mode: Int) raises -> _Case:
    var d = Session.open(_core(), work=100000000)
    var T = d.declare_type("T")
    var binary = dag_arrow(T, dag_arrow(T, T))
    var first = d.symbol("first", binary)
    var first_unit = d.symbol("first_unit", T)
    var later = d.symbol("later", binary)
    var later_unit = d.symbol("later_unit", T)
    var a = d.symbol("a", T)
    var b = d.symbol("b", T)
    var predicate = d.symbol("P", dag_arrow(T, d.prop_type()))
    _register(d, first, first_unit, T, "S1")
    var frame: Frame
    var equation: Step
    var term: Expr
    var target: Expr
    var position: List[Int]
    if mode == 0:
        frame = d.assume(d.base(), a == b, "eq")
        equation = d.hypothesis(frame)
        term = predicate(later(later_unit, a))
        target = predicate(later(later_unit, b))
        position = [0, 1]
    elif mode == 1:
        # The session syntax binder is on another chain from the equality assumption. The old rule fixes its motive
        # at that assumption; it must not discard the assumption by following the binder's later numeric frame id.
        frame = d.assume(d.base(), a == b, "eq")
        equation = d.hypothesis(frame)
        var x = d.bound_var("separate.x", T)
        term = dag_lambda(x, later(a, x))
        target = dag_lambda(x, later(b, x))
        position = [1, 0]
    elif mode == 2:
        var fixed = d.fix(d.base(), "free", T)
        frame = d.assume(fixed[0], a == b, "eq")
        equation = d.hypothesis(frame)
        var x = d.fix(frame, "bound.x", T)
        var y = d.fix(x[0], "unused.y", T)
        # A checked opaque compound contains both the bound x and the genuine free local. Renaming must preserve
        # the free local and visit opaque canonical children, even though its authored row names no local itself.
        var compound = later(x[1], fixed[1])
        var row = _atom_row(d._state[], compound.node(), "opaque", signature=d._site_signature(frame))
        var opaque = Expr(d._state, d._state[].epoch, row)
        term = dag_lambda(x[1], forall(y[1], predicate(later(a, opaque))))
        target = dag_lambda(x[1], forall(y[1], predicate(later(b, opaque))))
        position = [1, 1, 1, 0, 0]
    elif mode == 3:
        var A = d.symbol("A", d.prop_type())
        var B = d.symbol("B", d.prop_type())
        var pair = d.symbol("pair", dag_arrow(d.prop_type(), dag_arrow(d.prop_type(), d.prop_type())))
        var many_type = d.prop_type()
        for _ in range(32):
            many_type = dag_arrow(d.prop_type(), many_type)
        var many = d.symbol("many", many_type)
        frame = d.assume(d.base(), A == B, "eq")
        equation = d.hypothesis(frame)
        var x = d.bound_var("wide.x", d.prop_type())
        var ignored = d.bound_var("ignored", d.prop_type())
        var erase = dag_lambda(ignored, d.true_())
        var shared = erase(x)
        for _ in range(12):
            shared = erase(shared & shared)
        assert_equal(shared.node(), d.true_().node(), "erasure does not erase the authored reconstruction work")
        var arguments = List[Expr]()
        for _ in range(32):
            arguments.append(shared)
        var wide = many.apply(arguments)
        term = dag_lambda(x, pair(A, wide))
        target = dag_lambda(x, pair(B, wide))
        position = [1, 0]
    else:
        var A = d.symbol("A", d.prop_type())
        var B = d.symbol("B", d.prop_type())
        var C = d.symbol("C", d.prop_type())
        if mode == 4:
            frame = d.assume(d.base(), A == B, "eq")
            equation = d.hypothesis(frame)
            term = A
            target = B
            position = List[Int]()
            for i in range(48):
                var x = d.bound_var(String("deep.", i), d.prop_type())
                term = dag_lambda(x, term)
                target = dag_lambda(x, target)
                position.append(1)
        elif mode == 5:
            var kind = d.prop_type()
            for _ in range(48):
                kind = dag_arrow(d.prop_type(), kind)
            var function = d.symbol("curried", kind)
            frame = d.assume(d.base(), A == B, "eq")
            equation = d.hypothesis(frame)
            term = function
            target = function
            # Forty-eight distinct authored APPLY rows, rather than one 48-argument call. A shallow raw position
            # forces the entire left function spine to be flattened and reconstructed without host recursion.
            for i in range(48):
                term = term(A if i == 0 else C)
                target = target(B if i == 0 else C)
            position = [0]
        else:
            frame = d.assume(d.base(), a == b, "eq")
            equation = d.hypothesis(frame)
            var x = d.bound_var("acu.x", T)
            term = dag_lambda(x, first(first(a, x), later_unit))
            target = dag_lambda(x, first(first(b, x), later_unit))
            position = [1, _raw_slot(d, term, a, True)]
    var premise = d.hypothesis(d.assume(frame, term == target, "premise"))
    var axioms = equation.axioms()
    _register(d, later, later_unit, T, "S2")
    if mode == 0:
        assert_true(term.node() != predicate(later(later_unit, a)).node(), "the captured input is genuinely S1")
        assert_true(target.node() != predicate(later(later_unit, b)).node(), "the independent expected target is S1")
    return _Case(d^, frame, equation, premise, term, target, position^, axioms^)


def _check(c: _Case, result: Step) raises:
    assert_equal(result.statement().node(), c.d.equal_at(c.frame, c.term, c.target).node())
    assert_equal(result.axioms(), c.axioms, "the later registration supplies no evidence")
    assert_equal(_step_frames(c.d._state[], result.proof()), [c.frame.context()], "exact original hypothesis identity")
    c.d._require_step_scope(result, c.frame)


def test_substantive_captured_congruence() raises:
    for mode in range(7):
        var c = _case(mode)
        var result = congruence(c.d, c.equation, c.term, c.position)
        _check(c, result)
        assert_true(c.term.node() != c.target.node(), "every mode makes a substantive edit")


def test_captured_rewrite_and_root_position() raises:
    var c = _case(0)
    var path: List[Int] = [1]
    path.extend(c.position.copy())
    var paths: List[List[Int]] = [path^]
    var changed = _rewrite(c.d, c.equation, c.premise, paths)
    assert_equal(changed.statement().node(), c.d.equal_at(c.frame, c.target, c.target).node())
    assert_equal(changed.axioms(), c.axioms)
    var expected: List[UInt32] = [c.frame.context()]
    expected.extend(_step_frames(c.d._state[], c.premise.proof()))
    assert_equal(_step_frames(c.d._state[], changed.proof()), expected, "both original hypothesis frame ids survive")
    var truth = c.d.truth(c.frame)
    var eq = c.d.eq_refl(c.frame, truth.statement())
    var root: List[List[Int]] = [List[Int]()]
    var result = _rewrite(c.d, eq, truth, root)
    assert_equal(result.statement().node(), truth.statement().node())
    assert_equal(c.d._premise_row(result).signature, c.d._premise_row(truth).signature)
    assert_equal(len(result.hypotheses()), 0, "an ambient assumption is not an invented dependency")
    assert_equal(result.axioms(), truth.axioms())


def test_refusals_are_atomic_and_original_inputs_retry() raises:
    var c = _case(0)
    var other = Session.open(_core())
    var foreign = other.eq_refl(other.base(), other.true_())
    var tx = c.d.transaction()
    var dead = c.d.eq_refl(c.frame, c.term)
    tx.discard()
    var late = c.d.symbol("late", c.d.prop_type())
    var sibling = c.d.assume(c.d.base(), c.d.true_(), "sibling")
    var sibling_eq = c.d.eq_refl(sibling, c.d.true_())
    var before = _EliminationState(c.d)
    for action in range(5):
        var refused = False
        try:
            if action == 0:
                _ = congruence(c.d, foreign, c.term, c.position)
            elif action == 1:
                _ = congruence(c.d, dead, c.term, c.position)
            elif action == 2:
                _ = congruence(c.d, c.equation, late, List[Int]())
            elif action == 3:
                _ = _rewrite(c.d, sibling_eq, c.premise, List[List[Int]]())
            else:
                _ = congruence(c.d, c.equation, c.term, [99])
        except e:
            var kind = LibErrorKind.WRONG_KERNEL if action == 0 else (LibErrorKind.KERNEL if action == 1 or action == 3 else LibErrorKind.SHAPE)
            assert_equal(e.kind, kind, e.message)
            refused = True
        assert_true(refused)
        before.unchanged(c.d)
    _check(c, congruence(c.d, c.equation, c.term, c.position))


def test_bound_open_occurrence_cannot_match_a_free_equation_side() raises:
    # The lambda's selected body has a de Bruijn variable, whereas the equation side holds the fixed free local.
    # Equal-looking authored text does not authorize this replacement.
    var d = Session.open(_core())
    var dt = d.declare_type("T")
    var df = d.symbol("f", dag_arrow(dt, dt))
    var db = d.symbol("b", dt)
    var dx = d.fix(d.base(), "x", dt)
    var dh = d.assume(dx[0], df(dx[1]) == db, "eq")
    var deq = d.hypothesis(dh)
    var dlambda = dag_lambda(dx[1], df(dx[1]))
    var before = _EliminationState(d)
    var refused = False
    try:
        _ = congruence(d, deq, dlambda, [1])
    except e:
        assert_equal(e.kind, LibErrorKind.SHAPE, e.message)
        refused = True
    assert_true(refused)
    before.unchanged(d)
    var retry = congruence(d, deq, df(dx[1]), List[Int]())
    assert_equal(retry.statement().node(), (df(dx[1]) == db).node())
    assert_equal(_step_frames(d._state[], retry.proof()), [dh.context()])


def _raw_slot(d: Session, term: Expr, needle: Expr, under_lambda: Bool = False) raises -> Int:
    var view = d._state[].ws[][].verified_view()
    var children = List[NodeId]()
    view.children(NodeId(term.node()), children)
    if under_lambda:
        assert_equal(len(children), 2)
        var body = children[1]
        children = List[NodeId]()
        view.children(body, children)
    var found = -1
    for i in range(len(children)):
        if children[i].index == needle.node():
            assert_equal(found, -1, "this slot oracle requires a unique occurrence")
            found = i
    assert_true(found >= 0, "the original closed canonical node contains the selected constant")
    return found


def test_original_canonical_acu_slots_are_independent_of_authored_order() raises:
    var z = _Int(Session.open(_core(), work=100000000))
    var laws = z.acu_laws(z.add, z.zero, "add")
    _ = z.d.acu_operator(z.add, z.zero, laws[0], laws[1], laws[2])
    var da = z.d.symbol("a", z.t)
    var db = z.d.symbol("b", z.t)
    var dc = z.d.symbol("c", z.t)
    var predicate = z.d.symbol("P", dag_arrow(z.t, z.d.prop_type()))
    var f = z.d.symbol("f", dag_arrow(z.t, dag_arrow(z.t, z.t)))
    var frame = z.d.assume(z.d.base(), da == dc, "eq")
    var equation = z.d.hypothesis(frame)
    var left = z.add(da, db)
    var right = z.add(db, da)
    assert_equal(left.node(), right.node())
    var raw_slot = _raw_slot(z.d, left, da)
    var target = z.add(dc, db)
    for term in [left, right]:
        var result = congruence(z.d, equation, term, [raw_slot])
        assert_equal(result.statement().node(), (term == target).node())
        assert_equal(_step_frames(z.d._state[], result.proof()), [frame.context()])
        assert_equal(result.axioms(), equation.axioms())
        var before = _EliminationState(z.d)
        var refused = False
        try:
            _ = congruence(z.d, equation, term, [1 - raw_slot])
        except e:
            assert_equal(e.kind, LibErrorKind.SHAPE)
            refused = True
        assert_true(refused)
        before.unchanged(z.d)
    var x = z.d.bound_var("binder.x", z.t)
    var lambda_term = dag_lambda(x, z.add(da, x))
    var lambda_target = dag_lambda(x, z.add(dc, x))
    var lambda_slot = _raw_slot(z.d, lambda_term, da, True)
    var lambda_result = congruence(z.d, equation, lambda_term, [1, lambda_slot])
    assert_equal(lambda_result.statement().node(), (lambda_term == lambda_target).node())
    assert_equal(_step_frames(z.d._state[], lambda_result.proof()), [frame.context()])
    var binder_refused = False
    try:
        _ = congruence(z.d, equation, lambda_term, [1, 1 - lambda_slot])
    except e:
        assert_equal(e.kind, LibErrorKind.SHAPE)
        binder_refused = True
    assert_true(binder_refused)

    # Flattening keeps multiplicity: two equal canonical children can share one authored row, yet selecting both
    # occurrences must replace both edges, rather than deduplicating by authored row identity.
    var duplicated = z.add(z.add(da, db), da)
    var h = z.d.assume(frame, predicate(duplicated), "premise")
    var premise = z.d.hypothesis(h)
    var children = List[NodeId]()
    z.d._state[].ws[][].verified_view().children(NodeId(duplicated.node()), children)
    var paths = List[List[Int]]()
    for i in range(len(children)):
        if children[i].index == da.node():
            paths.append([0, i])
    assert_equal(len(paths), 2)
    var both = _rewrite(z.d, equation, premise, paths)
    assert_equal(both.statement().node(), predicate(z.add(z.add(dc, db), dc)).node())
    assert_equal(_step_frames(z.d._state[], both.proof()), [frame.context(), h.context()])
    var collapsed = z.add(z.zero, f(da, db))
    assert_equal(collapsed.node(), f(da, db).node())
    var collapsed_result = congruence(z.d, equation, collapsed, [0])
    assert_equal(collapsed_result.statement().node(), (collapsed == f(dc, db)).node())
    var g = z.d.fix(frame, "g", dag_arrow(z.t, dag_arrow(z.t, z.t)))
    var local_input = z.add(z.zero, g[1](da, db))
    assert_equal(local_input.node(), g[1](da, db).node())
    var local_equation = move_to(z.d, equation, g[0])
    var local_answer = congruence(z.d, local_equation, local_input, [1])
    assert_equal(local_answer.statement().node(), (local_input == g[1](dc, db)).node())
    assert_equal(_step_frames(z.d._state[], local_answer.proof()), [frame.context()])



def test_folded_canonical_child_preserves_old_positional_acceptance() raises:
    # 3 is a canonical child of the input, although no authored child contains 3. Mapping only to existing authored
    # occurrences is insufficient.
    var z = _Int(Session.open(_core(), work=100000000))
    var laws = z.literal_laws()
    var plus = z.acu_laws(z.add, z.zero, "add")
    var times = z.acu_laws(z.mul, z.one, "mul")
    _ = z.d.acu_operator(z.add, z.zero, plus[0], plus[1], plus[2])
    _ = z.d.acu_operator(z.mul, z.one, times[0], times[1], times[2])
    var kind = z.d.literal_kind("intlit", LiteralImpl.EXACT_INTEGER, z.t, None, _binds(z), laws)
    var done = z.d.literal(kind, LiteralValue(Integer(1)))
    var dtwo = z.d.literal(kind, LiteralValue(Integer(2)))
    var dthree = z.d.literal(kind, LiteralValue(Integer(3)))
    var dx = z.d.symbol("x", z.t)
    var dc = z.d.symbol("c", z.t)
    var input = z.add(z.add(done, dx), dtwo)
    var target = z.add(dc, dx)
    var dslot = _raw_slot(z.d, input, dthree)
    var dh = z.d.assume(z.d.base(), dthree == dc, "folded")
    var deq = z.d.hypothesis(dh)
    var answer = congruence(z.d, deq, input, [dslot])
    assert_equal(answer.statement().node(), (input == target).node())
    assert_equal(_step_frames(z.d._state[], answer.proof()), [dh.context()])


def test_public_opaque_child_preserves_old_positional_acceptance() raises:
    # A public one-layer view legitimately returns a checked opaque compound child. Its original canonical slots
    # remain usable with provenance.
    var budget = Budget(1000000)
    var d = Session.open(_core())
    var dt = d.declare_type("T")
    var df = d.symbol("f", dag_arrow(dt, dt))
    var wrapper = d.symbol("wrapper", dag_arrow(dt, dt))
    var da = d.symbol("a", dt)
    var db = d.symbol("b", dt)
    var frame = d.assume(d.base(), da == db, "eq")
    var viewed = view_at(d, frame, wrapper(df(da)), budget)
    var child = viewed.apply()[1][0]
    assert_equal(child.node(), df(da).node())
    assert_equal(d._state[].syntax[child._row].form, 0, "the child comes from the checked public view")
    var result = congruence(d, d.hypothesis(frame), child, [0])
    assert_equal(result.statement().node(), (df(da) == df(db)).node())
    assert_equal(_step_frames(d._state[], result.proof()), [frame.context()])


def _trial(mode: Int, grant: Optional[UInt64] = None) raises -> UInt64:
    var c = _case(mode)
    # The enclosing transaction belongs to this caller. Failure must not close it or consume its original handles.
    var tx = c.d.transaction()
    var before = _EliminationState(c.d)
    var saved = c.d.work_remaining()
    var withheld: UInt64 = 0
    if grant:
        assert_true(grant.value() < saved)
        withheld = saved - grant.value()
        c.d.spend(withheld)
    var start = c.d.work_remaining()
    var succeeded = False
    var result = Optional[Step]()
    try:
        result = congruence(c.d, c.equation, c.term, c.position)
        succeeded = True
    except e:
        assert_equal(e.kind, LibErrorKind.LIMIT, e.message)
    var spent = start - c.d.work_remaining()
    c.d.add_work(withheld)
    if grant:
        assert_true(not succeeded, "independently measured insufficient work must refuse")
        before.unchanged(c.d)
        _check(c, congruence(c.d, c.equation, c.term, c.position))
    else:
        assert_true(succeeded)
        _check(c, result.value())
    tx.discard()
    _check(c, congruence(c.d, c.equation, c.term, c.position))
    return spent


def test_measured_limits_preserve_caller_transaction_and_retry() raises:
    for mode in range(7):
        var cost = _trial(mode)
        assert_true(cost > 2 and cost < 10000000)
        var grants: List[UInt64] = [0, cost // 2, cost - 1]
        for grant in grants:
            _ = _trial(mode, Optional(grant))


def test_congruence_over_an_erased_case() raises:
    var c = _case(3)
    _check(c, congruence(c.d, c.equation, c.term, c.position))


def test_replace_positions_at_direct_contract() raises:
    var z = _Int(Session.open(_core(), work=100000000))
    var laws = z.literal_laws()
    var plus = z.acu_laws(z.add, z.zero, "add")
    var times = z.acu_laws(z.mul, z.one, "mul")
    _ = z.d.acu_operator(z.add, z.zero, plus[0], plus[1], plus[2])
    _ = z.d.acu_operator(z.mul, z.one, times[0], times[1], times[2])
    var kind = z.d.literal_kind("intlit", LiteralImpl.EXACT_INTEGER, z.t, None, _binds(z), laws)
    var done = z.d.literal(kind, LiteralValue(Integer(1)))
    var dtwo = z.d.literal(kind, LiteralValue(Integer(2)))
    var dthree = z.d.literal(kind, LiteralValue(Integer(3)))
    var dx = z.d.symbol("x", z.t)
    var dc = z.d.symbol("c", z.t)
    var f = z.d.symbol("f", dag_arrow(z.t, dag_arrow(z.t, z.t)))
    var folded = z.add(z.add(done, dx), dtwo)
    var dslot = _raw_slot(z.d, folded, dthree)
    var replaced_folded = z.d.replace_positions_at(z.d.base(), folded, dthree, dc, [[dslot]])
    assert_equal(replaced_folded.node(), z.add(dc, dx).node(), "folded literal child replaced directly")
    # Distinct occurrences of a shared node.
    var shared = f(dx, dx)
    var only_left = z.d.replace_positions_at(z.d.base(), shared, dx, dc, [[0]])
    assert_equal(only_left.node(), f(dc, dx).node())
    var only_right = z.d.replace_positions_at(z.d.base(), shared, dx, dc, [[1]])
    assert_equal(only_right.node(), f(dx, dc).node())
    var both_sides = z.d.replace_positions_at(z.d.base(), shared, dx, dc, [[0], [1]])
    assert_equal(both_sides.node(), f(dc, dc).node())
    # Nested lambda with unselected sibling lambda mentioning outer bound variable.
    var h_lam = z.d.symbol("h_lam", dag_arrow(z.t, dag_arrow(dag_arrow(z.t, z.t), z.t)))
    var vx = z.d.bound_var("rx", z.t)
    var vy = z.d.bound_var("ry", z.t)
    var nested = dag_lambda(vx, h_lam(dx, dag_lambda(vy, f(vx, vy))))
    var nested_out = z.d.replace_positions_at(z.d.base(), nested, dx, dc, [[1, 0]])
    var nested_exp = dag_lambda(vx, h_lam(dc, dag_lambda(vy, f(vx, vy))))
    assert_equal(nested_out.node(), nested_exp.node())
    # Hidden type parameter provenance preserved across opaque replacement and checked after rollback.
    var alpha = z.d.type_var("alpha")
    var hidden_hdr: List[TypeExpr] = [alpha]
    var hidden_def = z.d.define("hidden_const", dx, header_params=Optional(hidden_hdr^))
    var tx_hidden = z.d.transaction()
    var temp_ty = z.d.declare_type("TempTy")
    var with_hidden = f(hidden_def.symbol([temp_ty]), dx)
    var with_hidden_replaced = z.d.replace_positions_at(z.d.base(), with_hidden, dx, dc, [[1]])
    assert_equal(with_hidden_replaced.node(), f(hidden_def.symbol([z.t]), dc).node())
    assert_true(z.d._state[].syntax[with_hidden_replaced._row].definition_dependencies,
                "replaced opaque expression retains hidden definition-argument provenance")
    tx_hidden.discard()
    var stale_hidden = False
    try:
        _ = with_hidden_replaced.node()
    except e:
        stale_hidden = e.kind == LibErrorKind.KERNEL
    assert_true(stale_hidden, "erased hidden type parameter invalidates replaced expression after discard")
    # Refusals: type mismatch, lexical scope, overlapping/duplicate/type-slot, foreign, and budget retry.
    var other = Session.open(_core())
    var foreign_e = other.true_()
    var fixed = z.d.fix(z.d.base(), "local_only", z.t)
    var before = _EliminationState(z.d)
    var bad_cases = 0
    for which in range(6):
        var refused = False
        try:
            if which == 0:
                _ = z.d.replace_positions_at(z.d.base(), shared, dx, z.d.true_(), [[0]])
            elif which == 1:
                _ = z.d.replace_positions_at(z.d.base(), shared, dx, fixed[1], [[0]])
            elif which == 2:
                _ = z.d.replace_positions_at(z.d.base(), shared, dx, dc, [[0], [0]])
            elif which == 3:
                _ = z.d.replace_positions_at(z.d.base(), nested, dx, dc, [[0]])
            elif which == 4:
                _ = z.d.replace_positions_at(z.d.base(), foreign_e, dx, dc, [[0]])
            else:
                _ = z.d.replace_positions_at(z.d.base(), shared, dx, dc, [[], [0]])
        except e:
            var want = LibErrorKind.WRONG_KERNEL if which == 4 else (
                LibErrorKind.KERNEL if which == 0 or which == 1 else LibErrorKind.SHAPE
            )
            assert_equal(e.kind, want, e.message)
            refused = True
        assert_true(refused)
        before.unchanged(z.d)
        bad_cases += 1
    assert_equal(bad_cases, 6)
    # Bounded work and retry inside an open caller transaction.
    var caller_tx = z.d.transaction()
    var tx_before = _EliminationState(z.d)
    var saved = z.d.work_remaining()
    z.d.spend(saved)
    var limited = False
    try:
        _ = z.d.replace_positions_at(z.d.base(), folded, dthree, dc, [[dslot]])
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited)
    z.d.add_work(saved)
    tx_before.unchanged(z.d)
    assert_equal(z.d.replace_positions_at(z.d.base(), folded, dthree, dc, [[dslot]]).node(), z.add(dc, dx).node())
    caller_tx.discard()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
