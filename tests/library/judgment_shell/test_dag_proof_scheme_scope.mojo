"""Generic named and forward schemes preserve unused parameters, captured visibility and atomic work limits.

A hidden type in an unused header position is refused by both use and apply. Positive instances are checked lambda
reflexivity or universal reflexivity; transaction retention must preserve parameter metadata while expiring child handles.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Fact, Step, dag_arrow, forall, dag_lambda
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import _DagProof, dag_proof, dag_theorem
from judgment_shell._dag_proof_rules import _exhausted
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _schemes(d: Session) raises -> Tuple[Fact, Step]:
    var named = dag_theorem(d, "named_scheme")
    _ = named.type_var("Unused")
    var used = named.type_var("Used")
    var x = d.bound_var("named_x", used)
    var identity = dag_lambda(x, x)
    named.goal(identity == identity)
    named.exact(named.refl(identity))
    var declared = named.finish()
    var forward = dag_proof(d)
    _ = forward.type_var("Unused")
    used = forward.type_var("Used")
    x = d.bound_var("forward_x", used)
    identity = dag_lambda(x, x)
    return (declared, forward.finish(forward.refl(identity)))


def test_unused_type_arguments_capture_theory() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var schemes = _schemes(d)
    var z = d.bound_var("at_prop", d.prop_type())
    var identity = dag_lambda(z, z)
    var target = dag_theorem(d, "instance", identity == identity)
    var d_hidden = d.declare_type("Hidden")
    var before = target.format()
    var revision = target._state[].goals[target._goal].revision
    for form in range(2):
        for nested in range(2):
            var d_actual = dag_arrow(d_hidden, d.prop_type()) if nested else d_hidden
            # Type construction is separate from the refused proof operation.
            var rows = _rows(d)
            for operation in range(2):
                var refused = False
                try:
                    if form == 0:
                        if operation == 0:
                            _ = target.use(schemes[0], type_args=[d_actual, d.prop_type()])
                        else:
                            _ = target.apply(schemes[0], type_args=[d_actual, d.prop_type()])
                    else:
                        if operation == 0:
                            _ = target.use(schemes[1], type_args=[d_actual, d.prop_type()])
                        else:
                            _ = target.apply(schemes[1], type_args=[d_actual, d.prop_type()])
                except e:
                    refused = e.kind == LibErrorKind.KERNEL
                assert_true(refused, "use and apply both reject hidden types in unused header positions")
                assert_equal(_rows(d), rows)
                assert_equal(target.format(), before)
                assert_equal(target._state[].goals[target._goal].revision, revision)
    var visible = target.use(schemes[1], type_args=[d.prop_type(), d.prop_type()])
    assert_equal(visible.statement().node(), (identity == identity).node())
    target.exact(visible)
    _ = target.finish()
    _ = bank.committed()


def test_scheme_use_limits() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var schemes = _schemes(d)
    var nested = dag_arrow(d.prop_type(), d.prop_type())
    for form in range(2):
        var proof = dag_proof(d)
        _ = d.declare_type(String("unrelated", form))
        var rows = _rows(d)
        var revision = proof._state[].goals[proof._goal].revision
        var result = Optional[Step]()
        for allowance in range(4096):
            d._state[].work.remaining = UInt64(1) << 40
            d._state[].budget.remaining = UInt64(allowance)
            var exhausted = False
            try:
                if form == 0:
                    result = proof.use(schemes[0], type_args=[nested, d.prop_type()])
                else:
                    result = proof.use(schemes[1], type_args=[nested, d.prop_type()])
            except e:
                exhausted = _exhausted(e)
            d._state[].budget.remaining = 10000000
            if result:
                assert_true(allowance > 0)
                break
            assert_true(exhausted, "parameter copying, scope traversal and specialization retain typed LIMIT")
            assert_equal(_rows(d), rows)
            assert_equal(proof._state[].goals[proof._goal].revision, revision)
        assert_true(Bool(result), "specialization completes within its finite allowance sweep")
        var x = d.bound_var(String("expected", form), d.prop_type())
        var identity = dag_lambda(x, x)
        assert_equal(result.value().statement().node(), (identity == identity).node())
    _ = bank.committed()


def test_scheme_finish_limits() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    for form in range(2):
        var proof: _DagProof
        if form == 0:
            proof = dag_theorem(d, "bounded_named")
        else:
            proof = dag_proof(d)
        var arguments = List[TypeExpr]()
        for i in range(8):
            _ = proof.type_var(String("Unused", i))
            arguments.append(d.prop_type())
        var used = proof.type_var("Used")
        arguments.append(d.prop_type())
        var x = proof.var("x", used)
        if form == 0:
            proof.goal(x == x)
        var premise = proof.refl(x)
        if form == 0:
            proof.exact(premise)
        var rows = _rows(d)
        var params = len(d._state[].tables.header_params._rows)
        var names = len(d._state[].tables.names)
        var result = Optional[Step]()
        var declared = Optional[Fact]()
        for allowance in range(4096):
            d._state[].work.remaining = UInt64(1) << 40
            d._state[].budget.remaining = UInt64(allowance)
            var exhausted = False
            try:
                if form == 0:
                    declared = proof.finish()
                else:
                    result = proof.finish(premise)
            except e:
                exhausted = _exhausted(e)
            d._state[].budget.remaining = 10000000
            if Bool(declared) or Bool(result):
                assert_true(allowance > 0)
                break
            assert_true(exhausted, "unfinished scheme publication retains typed LIMIT")
            assert_true(not proof._state[].finished)
            assert_equal(_rows(d), rows)
            assert_equal(len(d._state[].tables.header_params._rows), params)
            assert_equal(len(d._state[].tables.names), names)
        assert_true(Bool(declared) or Bool(result), "scheme completion must fit the finite sweep")
        assert_equal(len(d._state[].tables.header_params._rows), params + 1)
        var consumer = dag_proof(d)
        var instance: Step
        if form == 0:
            instance = consumer.use(declared.value(), type_args=arguments)
        else:
            instance = consumer.use(result.value(), type_args=arguments)
        var z = d.bound_var(String("expected", form), d.prop_type())
        assert_equal(instance.statement().node(), forall(z, z == z).node())
    _ = bank.committed()


def test_unused_scheme_retention_and_expiry() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var tx = d.transaction()
    var forward = dag_proof(d)
    _ = forward.type_var("Unused")
    var original = forward.finish(forward.truth())
    var retained = tx.commit(steps=[original]).steps()[0]
    var consumer = dag_theorem(d, "retained", d.true_())
    var refused = False
    try:
        _ = original.statement()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "commit expires the original step and its scheme")
    refused = False
    try:
        consumer.exact(retained)
    except e:
        refused = e.kind == LibErrorKind.UNSUPPORTED
    assert_true(refused, "an entirely unused type header still requires specialization")
    var params = len(d._state[].tables.header_params._rows)
    var names = len(d._state[].tables.names)
    tx = d.transaction()
    var discarded = dag_proof(d)
    _ = discarded.type_var("Unused")
    var expired = discarded.finish(discarded.truth())
    tx.discard()
    assert_equal(len(d._state[].tables.header_params._rows), params)
    assert_equal(len(d._state[].tables.names), names)
    refused = False
    try:
        _ = consumer.use(expired, type_args=[d.prop_type()])
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "discard expires a scheme even when its underlying True proof can be shared")
    var instance = consumer.use(retained, type_args=[d.prop_type()])
    assert_equal(instance.statement().node(), d.true_().node())
    consumer.exact(instance)
    _ = consumer.finish()
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
