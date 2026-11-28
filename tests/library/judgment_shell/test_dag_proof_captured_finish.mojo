"""Named monomorphic proof results and their independently checked publication (G6/G9, D-7)."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind, Session, arrow, forall
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._ws_handles import Fact
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_literal_fixture import _Int
from library.judgment_shell.ws_session_fixture import _core


def _old_result() raises -> String:
    var s = Session(work=10000000)
    var t = s.declare_type("int")
    var mul = s.symbol("mul", arrow(t, arrow(t, t)))
    var zero = s.symbol("zero", t)
    var one = s.symbol("one", t)
    var vars = s.proof()
    var x = vars.bound_var("x", t)
    var y = vars.bound_var("y", t)
    var z = vars.bound_var("z", t)
    var assoc = s.axiom("mul.assoc", forall(x, forall(y, forall(z, mul(mul(x, y), z) == mul(x, mul(y, z))))))
    var comm = s.axiom("mul.comm", forall(x, forall(y, mul(x, y) == mul(y, x))))
    var unit = s.axiom("mul.unit", forall(x, mul(one, x) == x))
    var term = mul(one, zero)
    var basis = s.axiom("basis", term == term)
    var p = s.theorem("captured", term == term)
    p.exact(basis)
    _ = s.acu_operator(mul, one, assoc, comm, unit)
    return p.finish().format()


def _check_views(fact: Fact, old_node: UInt32, published_node: UInt32, expected: String) raises:
    assert_equal(fact.statement_node(), old_node)
    assert_equal(fact.format(), expected)
    assert_equal(fact.axioms(), [String("basis")])
    var declared = fact.as_declared()
    assert_equal(declared.declaration(), fact.declaration())
    assert_equal(declared.statement_node(), published_node)
    assert_equal(declared.axioms(), [String("mul.assoc"), String("mul.comm"), String("mul.unit"), String("basis")])
    var earlier = fact.dependencies()
    var later = declared.dependencies()
    assert_true(len(later) > len(earlier))
    for dep in earlier:
        assert_true(dep.declaration != fact.declaration())


def run() raises:
    var expected = _old_result()
    var z = _Int(Session.open(_core(), work=50000000))
    var laws = z.acu_laws(z.mul, z.one, "mul")
    var term = z.mul(z.one, z.zero)
    var early = term == term
    var basis = z.d.axiom("basis", early)
    var draft = dag_theorem(z.d, "captured", early)
    var consumer = dag_theorem(z.d, "consumer", early)
    draft.exact(basis)
    _ = z.d.acu_operator(z.mul, z.one, laws[0], laws[1], laws[2])
    var current = z.zero == z.zero
    assert_true(early.node() != current.node())
    var outer = z.d.transaction()
    var inner = z.d.transaction()
    var before = z.d._state[].ws[][].view().top()
    z.d.spend(z.d.work_remaining())
    var limited = False
    try:
        _ = draft.finish()
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited)
    assert_equal(z.d._state[].ws[][].view().top(), before)
    z.d.add_work(50000000)
    var original = draft.finish()
    _check_views(original, early.node(), current.node(), expected)
    var inner_result = inner.commit(facts=[original, original.as_declared()])
    var retained = outer.commit(facts=inner_result.facts())
    _check_views(retained.facts()[0], early.node(), current.node(), expected)
    assert_equal(retained.facts()[1].statement_node(), current.node())
    var found = z.d.fact("captured")
    _check_views(found, early.node(), current.node(), expected)
    var used = consumer.use(found)
    assert_equal(used.statement().node(), early.node())
    consumer.exact(found)
    _check_views(consumer.finish(), early.node(), current.node(), expected)
    var branch = z.d.fork(10000000)
    _check_views(branch.fact("captured"), early.node(), current.node(), expected)
    z.d.merge(branch)
    _check_views(z.d.fact("captured"), early.node(), current.node(), expected)
    var published_node = current.node()
    var reopened = Session.open(z.d.seal(), work=50000000)
    var published = reopened.fact("captured")
    assert_equal(published.statement_node(), published_node)
    assert_true("mul.unit" in published.axioms())
    print("test_dag_proof_captured_finish: ok")


def main() raises:
    run()
