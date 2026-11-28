"""Refresh a declared draft over ordinary extensions at every surviving goal (LG6, G6/G9)."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind, Session, implies
from judgment_shell._dag_proof import dag_proof, dag_theorem
from judgment_shell._ws_handles import implies
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_literal_fixture import _Int
from library.judgment_shell.ws_session_fixture import _core


def _old() raises -> String:
    var s = Session(work=10000000)
    var p = s.symbol("P", s.prop_type())
    var q = s.symbol("Q", s.prop_type())
    var draft = s.theorem("refreshed", implies(p, p & q))
    var h = draft.intro("h")
    var parts = draft.split()
    var late = s.axiom("late", q)
    parts[1].refresh()
    parts[0].exact(h)
    parts[1].exact(late)
    return draft.finish().format()


def _ordinary_extension() raises:
    var d = Session.open(_core(), work=10000000)
    var p = d.symbol("P", d.prop_type())
    var q = d.symbol("Q", d.prop_type())
    var draft = dag_theorem(d, "refreshed", implies(p, p & q))
    var h = draft.intro("h")
    var parts = draft.split()
    var focus = parts[1].focus()
    var late = d.axiom("late", q)
    var refused = False
    try:
        parts[1].exact(late)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    var frames = List[UInt32]()
    var revisions = List[UInt64]()
    for goal in draft._state[].goals:
        frames.append(goal.frame.context())
        revisions.append(goal.revision)
    var root = draft._state[].root.context()
    var count = len(revisions)
    # A failure at the last sibling occurs after earlier frame rows have been staged.
    draft._state[].goals[count - 1].revision = UInt64.MAX
    var before = d._state[].ws[][].view().top()
    refused = False
    try:
        parts[1].refresh()
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    assert_equal(d._state[].ws[][].view().top(), before)
    assert_equal(draft._state[].root.context(), root)
    for i in range(count):
        assert_equal(draft._state[].goals[i].frame.context(), frames[i])
        if i < count - 1:
            assert_equal(draft._state[].goals[i].revision, revisions[i])
    draft._state[].goals[count - 1].revision = revisions[count - 1]
    parts[1].refresh()
    for i in range(count):
        assert_equal(draft._state[].goals[i].revision, revisions[i] + 1)
    refused = False
    try:
        _ = focus.expression()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    parts[0].exact(h)
    parts[1].exact(late)
    assert_equal(draft.finish().format(), _old())
    refused = False
    try:
        draft.refresh()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)


def _signature_and_lifetime() raises:
    var z = _Int(Session.open(_core(), work=50000000))
    var laws = z.acu_laws(z.mul, z.one, "mul")
    var theorem = dag_theorem(z.d, "earlier", z.zero == z.zero)
    var checkpoint = theorem.checkpoint()
    var scope = z.d.transaction()
    _ = theorem.have("temporary", z.zero == z.zero)
    theorem.restore(checkpoint)
    scope.discard()
    _ = z.d.axiom("ordinary", z.d.true_())
    theorem.refresh()
    var frame = theorem._state[].root.context()
    var revision = theorem._state[].goals[0].revision
    _ = z.d.acu_operator(z.mul, z.one, laws[0], laws[1], laws[2])
    var before = z.d._state[].ws[][].view().top()
    var refused = False
    try:
        theorem.refresh()
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused)
    assert_equal(z.d._state[].ws[][].view().top(), before)
    assert_equal(theorem._state[].root.context(), frame)
    assert_equal(theorem._state[].goals[0].revision, revision)
    theorem.rfl()
    assert_equal(len(theorem.finish().axioms()), 0)
    var forward = dag_proof(z.d)
    var header = dag_theorem(z.d, "header")
    for i in range(2):
        refused = False
        try:
            if i == 0:
                forward.refresh()
            else:
                header.refresh()
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused)


def run() raises:
    _ordinary_extension()
    _signature_and_lifetime()
    print("test_dag_proof_refresh: ok")


def main() raises:
    run()
