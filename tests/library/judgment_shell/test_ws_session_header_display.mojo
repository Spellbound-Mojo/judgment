"""Proof parameter display names follow the lifetime of their checked type node (G6, G9)."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind
from judgment_shell._dag_proof import dag_proof
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Fact
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core


def _fact(d: Session, name: String, t: TypeExpr) raises -> Fact:
    var header: List[TypeExpr] = [t]
    return d.axiom(name, d.false_(), header_params=Optional(header^))


def run() raises:
    var d = Session.open(_core(), work=50000000)
    _ = d.false_()
    var scope = d.transaction()
    var p = dag_proof(d)
    var dropped = p.type_var("Dropped")
    var node = dropped.node()
    var gone = _fact(d, "temporary", dropped)
    var decl = gone.declaration()
    assert_equal(gone.type_params()[0].format(), "Dropped")
    scope.discard()

    var baseline = d.snapshot()
    var q = dag_proof(d)
    var replacement = q.type_var("Replacement")
    assert_equal(replacement.node(), node)
    var live = _fact(d, "temporary", replacement)
    assert_equal(live.declaration(), decl)
    assert_equal(live.type_params()[0].format(), "Replacement")
    var refused = False
    try:
        _ = gone.type_params()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the discarded declaration is still stale after reuse")

    d.checkout(baseline)
    var plain = d.type_var("_authoring_type_probe_0")
    assert_equal(plain.node(), node)
    var plain_fact = _fact(d, "temporary", plain)
    assert_equal(plain_fact.declaration(), decl)
    assert_equal(plain_fact.type_params()[0].format(), "_authoring_type_probe_0")

    var outer = d.transaction()
    var inner = d.transaction()
    var r = dag_proof(d)
    var kept = _fact(d, "nested", r.type_var("Nested"))
    var inside = inner.commit(facts=[kept])
    var retained = outer.commit(facts=inside.facts())
    assert_equal(retained.facts()[0].type_params()[0].format(), "Nested")

    var child = d.fork()
    var s = dag_proof(child)
    _ = _fact(child, "branch", s.type_var("Branch"))
    # Readback in the parent creates authored type rows after the fork prefix.
    _ = retained.facts()[0].type_params()
    d.merge(child)
    assert_equal(retained.facts()[0].type_params()[0].format(), "Nested")
    var adopted = d.fact("branch")
    var before = d.work_remaining()
    _ = adopted.type_params()
    var cost = before - d.work_remaining()
    assert_true(cost > 1)
    var rows = len(d._state[].types)
    d.spend(d.work_remaining() - (cost - 1))
    refused = False
    try:
        _ = adopted.type_params()
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    assert_equal(len(d._state[].types), rows)
    d.add_work(cost + 100)
    assert_equal(adopted.type_params()[0].format(), "Branch")
    print("test_ws_session_header_display: ok")


def main() raises:
    run()
