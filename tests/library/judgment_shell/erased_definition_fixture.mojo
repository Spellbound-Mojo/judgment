"""Shared operations for the lifetime and history tests of erased type arguments."""
from std.testing import assert_equal
from judgment_shell import LibErrorKind
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Definition, Expr
from judgment_shell.ws_session import Session


def _definition(session: Session, name: String = "erase") raises -> Definition:
    var unused = session.type_var(String("Unused_", name))
    var header: List[TypeExpr] = [unused]
    return session.define(name, session.true_(), header_params=Optional(header^))


def _stale(expression: Expr) raises:
    var code = -1
    try:
        _ = expression.node()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "a dropped explicit argument stays stale")
    code = -1
    try:
        _ = expression.format()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "formatting also authenticates hidden arguments")


def _unfold(session: Session, definition: Definition, expression: Expr, name: String) raises:
    var proof = dag_theorem(session, name, expression == session.true_())
    _ = proof.lhs().unfold(definition)
    proof.rfl()
    assert_equal(len(proof.finish().axioms()), 0)
