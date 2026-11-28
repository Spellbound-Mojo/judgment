"""Captured proof construction, matching and equality transport at their public boundaries (G2, G6, G9)."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import CtxId
from judgment_shell import LibErrorKind
from judgment_shell._dag_builders import Props
from judgment_shell._dag_equalities import read_equality, substitute
from judgment_shell._dag_interpret_port import transport_fix
from judgment_shell._dag_matching import _acu_declarations
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._dag_transport import replace_definitions
from judgment_shell._ws_handles import implies, dag_lambda
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_literal_fixture import _Int
from library.judgment_shell.ws_session_fixture import _core


def _refresh_name(name: String) raises -> UInt64:
    var d = Session.open(_core(), 10_000_000)
    var p = d.symbol("P", d.prop_type())
    var draft = dag_theorem(d, "identity", implies(p, p))
    var h = draft.intro(name)
    var before = d.work_remaining()
    draft.refresh()
    var cost = before - d.work_remaining()
    var revision = draft._state[].goals[1].revision
    var root = draft._state[].root.context()
    d.spend(d.work_remaining() - cost + 1)
    var refused = False
    try:
        draft.refresh()
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    assert_equal(draft._state[].root.context(), root)
    assert_equal(draft._state[].goals[1].revision, revision)
    d.add_work(10_000_000)
    draft.refresh()
    assert_equal(draft._state[].goals[1].frame._name, name)
    draft.exact(h)
    assert_equal(len(draft.finish().axioms()), 0)
    return cost


def _truth_and_matching() raises:
    var z = _Int(Session.open(_core(), 100_000_000))
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    var frame = z.d.base()
    var theory = z.d._state[].ws[][].verified_view().context(CtxId(frame.context())).theory.index
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    var measure = Budget(1_000_000)
    _ = _acu_declarations(z.d, measure)
    var scan = UInt64(1_000_000) - measure.remaining
    var short = Budget(scan)
    var refused = False
    try:
        _ = _acu_declarations(z.d, short, theory)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    var retry = Budget(1_000_000)
    assert_equal(len(_acu_declarations(z.d, retry, theory)), 1)
    var props = Props(z.d, frame)
    var types = len(z.d._state[].types)
    var syntax = len(z.d._state[].syntax)
    z.d.spend(z.d.work_remaining() - 6)
    refused = False
    try:
        _ = props.true_()
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    assert_equal(len(z.d._state[].types), types)
    assert_equal(len(z.d._state[].syntax), syntax)
    z.d.add_work(100_000)
    assert_equal(props.true_().node(), z.d.true_().node())


def _transported_equation() raises:
    var d = Session.open(_core(), 50_000_000)
    var alias = d.define("alias", d.true_(), transparent=False)
    var frame = d.base()
    var step = d.use(frame, alias.equation())
    var direct = read_equality(step)
    var budget = Budget(1_000_000)
    var equality = replace_definitions(d, frame, step.statement(), [], budget)
    var fix = transport_fix(d, frame, d.prop_type(), budget)
    var transported = substitute(d, dag_lambda(fix[1], fix[1]), equality, step)
    var named = d.prove_step("image", transported)
    var image = read_equality(d.use(d.base(), named))
    assert_equal(image.left.node(), direct.left.node())
    assert_equal(image.right.node(), direct.right.node())
    assert_equal(d.eq_sym(image.proof).statement().node(), (direct.right == direct.left).node())
    assert_equal(len(named.axioms()), 0)


def run() raises:
    assert_equal(_refresh_name("h"), _refresh_name(String("long_") + String("λ") * 128))
    _truth_and_matching()
    _transported_equation()
    print("test_dag_captured_operations: ok")


def main() raises:
    run()
