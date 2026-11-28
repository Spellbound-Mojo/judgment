"""Deep authored walks preserve substitution, readback and signature semantics without recursion (G2, G15)."""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import NodeId, NONE
from judgment_shell.ws_session import Session
from judgment_shell._ws_state import _DagTypeSyntax, _OP_NOT, _start, _rollback
from judgment_shell._ws_rows import _base_context
from judgment_shell._ws_terms import _build_expr, _rebuild_syntax, _substitute_all, _subst_type_row, _substitute_types, _type_substitution, _subst_row, _SubstMemo, _substitute_at
from judgment_shell._ws_replay import _Author, _author_type, _author_term, _rebuilt
from judgment_shell._ws_handles import forall
from judgment_shell.errors import LibErrorKind, _is_limit
from library.judgment_shell.ws_session_fixture import _core


def test_deep_types() raises:
    var d = Session.open(_core(), work=1 << 40)
    var alpha = d.type_var("a")
    var concrete = d.declare_type("N")
    var box = d.type_constructor("box", 1)
    var first = box.apply([alpha])
    ref st = d._state[]
    var head = st.engine.w[].view().node_head(NodeId(first.node()))
    var generic_row = alpha._row
    var generic_node = alpha.node()
    var concrete_node = concrete.node()
    # Two independent constructions of box^4096(N): direct and substitution into box^4096(a).
    for _ in range(4096):
        generic_node = UInt32(st.engine.type_application(UInt64(head.index), Span([UInt64(generic_node)]), st.work))
        concrete_node = UInt32(st.engine.type_application(UInt64(head.index), Span([UInt64(concrete_node)]), st.work))
        st.types.append(_DagTypeSyntax(generic_node, "box", -1, -1, [generic_row]))
        generic_row = len(st.types) - 1
    var sub = _type_substitution([alpha.node()], [concrete._row], st.budget)
    var changed = _subst_type_row(st, generic_row, sub)
    assert_equal(st.types[changed].node, concrete_node)
    assert_equal(len(sub.type_rows), 4097, "one visit per distinct authored type")
    var reader = _Author(_base_context(st))
    var readback = _author_type(st, reader, concrete_node)
    assert_equal(st.types[readback].node, concrete_node)
    for _ in range(4096):
        assert_equal(st.types[readback].label, String("box"))
        assert_equal(len(st.types[readback].args), 1)
        readback = st.types[readback].args[0]
    assert_equal(st.types[readback].node, concrete.node())


def test_deep_expressions() raises:
    var d = Session.open(_core(), work=1 << 40)
    var x = d.bound_var("x", d.prop_type())
    var truth = d.true_()
    ref st = d._state[]
    var generic = x._row
    var expected = truth._row
    for _ in range(2048):
        generic = _build_expr(st, _OP_NOT, generic, List[Int](), "¬", -1)
        expected = _build_expr(st, _OP_NOT, expected, List[Int](), "¬", -1)
    var memo = Dict[Int, Int]()
    var changed = _substitute_all(st, generic, [st.syntax[x._row].local], [truth._row], memo)
    assert_equal(st.syntax[changed].node, st.syntax[expected].node)
    assert_equal(_substitute_types(st, generic, List[UInt32](), List[Int]()), generic, "unchanged syntax is shared")
    var rebase_memo = Dict[Int, Int]()
    var rebased = _rebuilt(st, expected, rebase_memo, st.engine.sig)
    assert_equal(st.syntax[rebased].node, st.syntax[expected].node)
    var reader = _Author(_base_context(st))
    var readback = _author_term(st, reader, st.syntax[expected].node)
    assert_equal(st.syntax[readback].node, st.syntax[expected].node)


def test_binder_limit_unwinds() raises:
    var snapshot = _core()
    var observed = False
    for allowance in range(8, 513, 8):
        var d = Session.open(snapshot, work=1 << 30)
        var alpha = d.type_var("a")
        var concrete = d.declare_type("N")
        var x = d.bound_var("x", alpha)
        var y = d.bound_var("y", alpha)
        var statement = forall(x, forall(y, x == y))
        ref st = d._state[]
        var sub = _type_substitution([alpha.node()], [concrete._row], st.budget)
        var marks = _start(st)
        st.budget = Budget(UInt64(allowance))
        try:
            _ = _subst_row(st, statement._row, sub)
        except error:
            assert_true(_is_limit(error), String(error))
            assert_equal(sub.env, 0)
            assert_equal(len(sub.locals), 0, "all pending binder exits run on failure")
            observed = sub.next_env >= 2
            _rollback(st, marks)
            if observed:
                st.budget = Budget(1 << 30)
                st.work = Budget(UInt64.MAX)
                var retry = _substitute_types(st, statement._row, [alpha.node()], [concrete._row])
                var u = d.bound_var("u", concrete)
                var v = d.bound_var("v", concrete)
                var expected = forall(u, forall(v, u == v))
                assert_equal(st.syntax[retry].node, expected.node(), "a fresh substitution succeeds after refusal")
                break
    assert_true(observed, "exercise exhaustion after entering both binder environments")


def test_sibling_mapping_reuse() raises:
    var snapshot = _core()
    for fixed in [False, True]:
        var d = Session.open(snapshot, work=1 << 30)
        var x = d.bound_var("x", d.prop_type())
        var y = d.bound_var("y", d.prop_type())
        var replacement = d.true_()
        if fixed:
            replacement = d.fix(d.base(), "z", d.prop_type())[1]
        var other = d.false_()
        var source = forall(y, x & y) & forall(y, x | y)
        var expected = forall(y, replacement & y) & forall(y, replacement | y)
        ref st = d._state[]
        var mappings = _SubstMemo(NONE)
        var actual = _substitute_at(st, source._row, [st.syntax[x._row].local, st.syntax[y._row].local],
                                    [replacement._row, other._row], mappings, 0)
        assert_equal(st.syntax[actual].node, expected.node(), "both uncached sibling bodies use their environment")
        assert_equal(len(mappings.rows), 2, "the siblings share one child mapping")
        assert_equal(len(mappings.locals[1]), 0, "finished scopes release copied substitution vectors")
        assert_equal(len(mappings.bys[1]), 0)


def test_unknown_form_refused() raises:
    var d = Session.open(_core())
    var truth = d.true_()
    ref st = d._state[]
    var unknown = st.syntax[truth._row].copy()
    unknown.form = 99
    st.syntax.append(unknown^)
    var refused = False
    try:
        _ = _rebuild_syntax(st, len(st.syntax) - 1, List[Int](), NONE)
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    assert_true(refused, "an unknown form must fail even when its operands are unchanged")


def run() raises:
    test_deep_types()
    test_deep_expressions()
    test_binder_limit_unwinds()
    test_sibling_mapping_reuse()
    test_unknown_form_refused()


def main() raises:
    run()
