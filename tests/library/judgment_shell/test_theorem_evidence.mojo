"""Public evidence paths preserve checking order, work and rollback (G1/G6/G9, LG6)."""
from std.testing import assert_equal, assert_true
from judgment_shell import Expr, Fact, LibErrorKind, Proof, Session, Step, TypeExpr


def exercise[T: Copyable](session: Session, mut proof: Proof, source: T, operation: Int,
                         type_args: List[TypeExpr], terms: List[Expr], index: Int) raises:
    var before = proof.format()
    var rows = session._state[].ws[][].view().top()
    var remaining = proof.work_remaining()
    var evidence = Optional[Step]()
    var count = -1
    # Mojo 1.2 does not narrow generic T for overload resolution; rebind only after exact type equality.
    comptime if T == Fact:
        var typed = rebind[Fact](source)
        if operation == 0:
            evidence = proof.use(typed, type_args=type_args, terms=terms)
        elif operation == 1:
            var children = proof.apply(typed, type_args=type_args, terms=terms)
            count = len(children)
        else:
            _ = proof.lhs().rw(typed, type_args=type_args, terms=terms)
    else:
        comptime assert T == Step
        var typed = rebind[Step](source)
        if operation == 0:
            evidence = proof.use(typed, type_args=type_args, terms=terms)
        elif operation == 1:
            var children = proof.apply(typed, type_args=type_args, terms=terms)
            count = len(children)
        else:
            _ = proof.lhs().rw(typed, type_args=type_args, terms=terms)
    var spent = remaining - proof.work_remaining()
    var added = session._state[].ws[][].view().top() - rows
    # Captured before the evidence representation changed, with the pinned compiler and FP revision.
    var costs: List[UInt64] = [67, 125, 192, 41, 99, 166, 46, 104, 176, 189, 332, 373]
    var row_deltas: List[UInt64] = [4, 4, 12, 0, 0, 8, 0, 0, 8, 20, 20, 28]
    assert_equal(spent, costs[index], String("evidence work, case ", index))
    assert_equal(added, row_deltas[index], String("evidence rows, case ", index))
    if operation != 1:
        assert_equal(proof.format(), before, "use and reflexive rewriting preserve the displayed goal")
    if operation == 0:
        assert_true(evidence.value().statement().same_as(proof.current_goal().target()))
        proof.exact(evidence.value())
    elif operation == 1:
        assert_equal(count, 0)
    else:
        proof.rfl()
    var result = proof.finish()
    assert_equal(len(result.axioms()), 0)
    assert_equal(len(result.admissions()), 0)


def test_source_matrix() raises:
    for origin in range(4):
        for operation in range(3):
            var session = Session(work=UInt64(1) << 40)
            var P = session.prop("P")
            var named = session.theorem("named", P == P)
            named.rfl()
            var fact = named.finish()
            var forward = session.proof()
            var monomorphic = forward.finish(forward.refl(P))
            var generic = session.proof()
            var A = generic.type_var("A")
            var x = generic.var("x", A)
            var polymorphic = generic.finish(generic.refl(x))
            var proof = session.theorem("consumer", P == P)
            var local = proof.refl(P)
            var types = List[TypeExpr]()
            var terms = List[Expr]()
            var index = origin * 3 + operation
            if origin == 0:
                exercise(session, proof, fact, operation, types, terms, index)
            elif origin == 1:
                exercise(session, proof, local, operation, types, terms, index)
            elif origin == 2:
                exercise(session, proof, monomorphic, operation, types, terms, index)
            else:
                types.append(session.prop_type())
                terms.append(P)
                exercise(session, proof, polymorphic, operation, types, terms, index)


def refuse[T: Copyable](session: Session, mut proof: Proof, source: T, kind: LibErrorKind, index: Int) raises:
    var before = proof.format()
    var rows = session._state[].ws[][].view().top()
    var remaining = proof.work_remaining()
    var raised = False
    try:
        comptime if T == Fact:
            _ = proof.apply(rebind[Fact](source))
        else:
            comptime assert T == Step
            _ = proof.apply(rebind[Step](source))
    except error:
        raised = True
        assert_equal(error.kind, kind, "bad evidence is refused before a conclusion mismatch")
    var spent = remaining - proof.work_remaining()
    var costs: List[UInt64] = [1, 1, 0, 0]
    assert_equal(spent, costs[index], String("evidence refusal work, case ", index))
    assert_true(raised)
    assert_equal(proof.format(), before)
    assert_equal(session._state[].ws[][].view().top(), rows)


def test_foreign_and_stale_evidence() raises:
    for stale in range(2):
        var session = Session(work=UInt64(1) << 40)
        var foreign = Session(work=UInt64(1) << 40)
        var Q = session.prop("Q")
        var P = session.prop("P") if stale else foreign.prop("P")
        var snapshot = session.snapshot()
        var named = session.theorem("gone", P == P) if stale else foreign.theorem("foreign", P == P)
        named.rfl()
        var fact = named.finish()
        var forward = session.proof() if stale else foreign.proof()
        var step = forward.refl(P)
        if stale:
            session.checkout(snapshot)
        var proof = session.theorem("mismatch", Q)
        var kind = LibErrorKind.KERNEL if stale else LibErrorKind.WRONG_KERNEL
        refuse(session, proof, fact, kind, stale * 2)
        refuse(session, proof, step, kind, stale * 2 + 1)


def main() raises:
    test_source_matrix()
    test_foreign_and_stale_evidence()
