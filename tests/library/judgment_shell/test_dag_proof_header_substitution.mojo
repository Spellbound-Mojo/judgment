"""Proof use instantiates every authored header slot, including erased Definition actuals (G3/G9, LG6)."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import Fact, LibErrorKind, Session, Step
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_terms import _first_tvars
from judgment_shell._ws_handles import Fact, Step, _definition_type
from judgment_shell.ws_session import Session
from judgment_shell._dag_proof import dag_proof, dag_theorem
from library.support.dag_identity import checked_bank


def _rows(d: Session) raises -> UInt64:
    return d._state[].ws[][].view().top()


def _actuals(d: Session, step: Step, expected: List[TypeExpr]) raises:
    # The independent expected vector is in Definition order, not theorem-header or kernel occurrence order.
    # These private authored rows are necessary to observe unused arguments; the checked node erases them.
    var expression = step.statement()
    var equation = expression._row
    assert_equal(d._state[].syntax[equation].form, 2)
    for operand in d._state[].syntax[equation].args:
        var actual = d._state[].syntax[operand].definition_args.copy()
        assert_true(Bool(actual), "specialization must preserve the explicit Definition occurrence")
        assert_equal(len(actual.value()[]), len(expected))
        for i in range(len(expected)):
            assert_equal(_definition_type(d._state, actual.value()[][i]).node(), expected[i].node(),
                         "each authored actual takes its full-header substitution")


def test_named_and_forward_hidden_header_substitution() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var point = s.declare_type("Point")
    var dpoint = d.declare_type("Point")
    var builder = s.definition("hidden")
    var dheader = dag_proof(d)
    var declared = List[TypeExpr]()
    for i in range(3):
        _ = builder.type_var(String("Unused", i))
        declared.append(dheader.type_var(String("Unused", i)))
    var hidden = builder.finish(s.true_())
    var dhidden = d.define("hidden", d.true_(), header_params=Optional(declared^))
    for forward in range(2):
        var old = s.proof() if forward else s.theorem(String("scheme", forward))
        var producer = dag_proof(d) if forward else dag_theorem(d, String("scheme", forward))
        var b = old.type_var("B")
        var a = old.type_var("A")
        var db = producer.type_var("B")
        var da = producer.type_var("A")
        var symbol = hidden.symbol([a, b, a])
        var dsymbol = dhidden.symbol([da, db, da])
        # The unused Definition actuals disappear from the checked constant, not from authored metadata.
        # Reflexive equality of an opaque constant is still an equality; it does not canonicalize to True.
        assert_true(symbol.same_as(hidden.symbol([b, a, b])))
        assert_equal(dsymbol.node(), dhidden.symbol([db, da, db]).node())
        assert_equal(len(_first_tvars(d._state[], dsymbol.node())), 0)
        var concrete = hidden.symbol([s.prop_type(), point, s.prop_type()])
        var dconcrete = dhidden.symbol([d.prop_type(), dpoint, d.prop_type()])
        var early = s.theorem(String("before_publication", forward), concrete == concrete)
        var dearly = dag_theorem(d, String("before_publication", forward), dconcrete == dconcrete)
        var old_declared_scheme = Optional[Fact]()
        var old_forward_scheme = Optional[Step]()
        var declared_scheme = Optional[Fact]()
        var forward_scheme = Optional[Step]()
        if forward:
            var refl = old.refl(symbol)
            var drefl = producer.refl(dsymbol)
            old_forward_scheme = old.finish(refl)
            forward_scheme = producer.finish(drefl)
        else:
            old.goal(symbol == symbol)
            producer.goal(dsymbol == dsymbol)
            old.rfl()
            producer.rfl()
            old_declared_scheme = old.finish()
            declared_scheme = producer.finish()
        var prop = s.prop_type()
        var dprop = d.prop_type()
        var refused = False
        try:
            if forward:
                _ = early.use(old_forward_scheme.value(), type_args=[point, prop])
            else:
                _ = early.use(old_declared_scheme.value(), type_args=[point, prop])
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "old generic USE requires its published provider in the captured theory")
        var rows = _rows(d)
        var before = dearly.format()
        var revision = dearly._state[].goals[0].revision
        refused = False
        try:
            if forward:
                _ = dearly.use(forward_scheme.value(), type_args=[dpoint, dprop])
            else:
                _ = dearly.use(declared_scheme.value(), type_args=[dpoint, dprop])
        except e:
            refused = e.kind == LibErrorKind.KERNEL
        assert_true(refused, "the new generic USE preserves the before-publication refusal")
        assert_equal(_rows(d), rows)
        assert_equal(dearly.format(), before)
        assert_equal(dearly._state[].goals[0].revision, revision)

        var destination = s.theorem(String("instance", forward), concrete == concrete)
        var consumer = dag_theorem(d, String("instance", forward), dconcrete == dconcrete)
        var expected: Step
        if forward:
            expected = destination.use(old_forward_scheme.value(), type_args=[point, prop])
        else:
            expected = destination.use(old_declared_scheme.value(), type_args=[point, prop])
        var actual: Step
        if forward:
            actual = consumer.use(forward_scheme.value(), type_args=[dpoint, dprop])
        else:
            actual = consumer.use(declared_scheme.value(), type_args=[dpoint, dprop])
        _actuals(d, actual, [d.prop_type(), dpoint, d.prop_type()])
        assert_equal(actual.statement().format(), expected.statement().format())
        assert_true(expected.statement().same_as(concrete == concrete))
        assert_true(not expected.statement().same_as(s.true_()))
        assert_equal(actual.statement().node(), (dconcrete == dconcrete).node())
        assert_true(actual.statement().node() != d.true_().node())

        # The specialized statement is usable in a different proof and still supports checked unfolding.
        var opened = s.theorem(String("opened", forward), expected.statement())
        var dopened = dag_theorem(d, String("opened", forward), actual.statement())
        _ = opened.lhs().unfold(hidden)
        _ = dopened.lhs().unfold(dhidden)
        _ = opened.rhs().unfold(hidden)
        _ = dopened.rhs().unfold(dhidden)
        opened.rfl()
        dopened.rfl()
        assert_equal(dopened.finish().format(), opened.finish().format())
        destination.exact(expected)
        consumer.exact(actual)
        assert_equal(consumer.finish().format(), destination.finish().format())
    _ = bank.committed()


def test_occurring_and_hidden_header_slots_specialize_together() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var point = s.declare_type("Point")
    var dpoint = d.declare_type("Point")
    var value = s.symbol("value", point)
    var dvalue = d.symbol("value", dpoint)
    var definition = s.definition("mixed_hidden")
    _ = definition.type_var("Unused")
    var hidden = definition.finish(s.true_())
    var header = dag_proof(d)
    var unused = header.type_var("Unused")
    var declared: List[TypeExpr] = [unused]
    var dhidden = d.define("mixed_hidden", d.true_(), header_params=Optional(declared^))
    var old = s.theorem("mixed_scheme")
    var producer = dag_theorem(d, "mixed_scheme")
    var b = old.type_var("B")
    var a = old.type_var("A")
    var db = producer.type_var("B")
    var da = producer.type_var("A")
    _ = old.var("x", a)
    _ = producer.var("x", da)
    var symbol = hidden.symbol([b])
    var dsymbol = dhidden.symbol([db])
    assert_true(symbol.same_as(hidden.symbol([a])))
    assert_equal(dsymbol.node(), dhidden.symbol([da]).node())
    assert_equal(len(_first_tvars(d._state[], dsymbol.node())), 0)
    old.goal(symbol == symbol)
    producer.goal(dsymbol == dsymbol)
    old.rfl()
    producer.rfl()
    var scheme = old.finish()
    var dscheme = producer.finish()
    var concrete = hidden.symbol([s.prop_type()])
    var dconcrete = dhidden.symbol([d.prop_type()])
    var destination = s.theorem("mixed_instance", concrete == concrete)
    var consumer = dag_theorem(d, "mixed_instance", dconcrete == dconcrete)
    var expected = destination.use(scheme, type_args=[s.prop_type(), point], terms=[value])
    var actual = consumer.use(dscheme, type_args=[d.prop_type(), dpoint], terms=[dvalue])
    _actuals(d, actual, [d.prop_type()])
    assert_equal(actual.statement().format(), expected.statement().format())
    assert_true(expected.statement().same_as(concrete == concrete))
    assert_equal(actual.statement().node(), (dconcrete == dconcrete).node())
    destination.exact(expected)
    consumer.exact(actual)
    assert_equal(consumer.finish().format(), destination.finish().format())
    _ = bank.committed()


def test_full_header_use_failure_and_retention() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var point = d.declare_type("Point")
    var header = dag_proof(d)
    var first = header.type_var("First")
    var second = header.type_var("Second")
    var declared: List[TypeExpr] = [first, second]
    var hidden = d.define("retained_hidden", d.true_(), header_params=Optional(declared^))
    var producer = dag_theorem(d, "retained_scheme")
    var b = producer.type_var("B")
    var a = producer.type_var("A")
    var symbol = hidden.symbol([a, b])
    producer.goal(symbol == symbol)
    producer.rfl()
    var scheme = producer.finish()
    var prop = d.prop_type()
    var concrete = hidden.symbol([prop, point])
    var consumer = dag_theorem(d, "retained_instance", concrete == concrete)
    var extra = d.true_()
    var rows = _rows(d)
    var theory = d._state[].engine.theory
    var names = len(d._state[].tables.names)
    var headers = len(d._state[].tables.header_params._rows)
    var before = consumer.format()
    var refused = False
    try:
        _ = consumer.use(scheme, type_args=[point, prop], terms=[extra])
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "a surplus term refuses after full authored specialization")
    assert_equal(_rows(d), rows)
    assert_equal(d._state[].engine.theory, theory)
    assert_equal(len(d._state[].tables.names), names)
    assert_equal(len(d._state[].tables.header_params._rows), headers)
    assert_equal(consumer.format(), before)
    var transaction = d.transaction()
    var original = consumer.use(scheme, type_args=[point, prop])
    var kept = transaction.commit(steps=[original]).steps()[0]
    _actuals(d, kept, [prop, point])
    refused = False
    try:
        _ = original.statement().node()
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "the retained Step replaces the closed transaction's original handle")
    consumer.exact(kept)
    _ = consumer.finish()
    _ = bank.committed()


def _limited_use_trial(allowance: Optional[UInt64] = None, late: Bool = False) raises -> UInt64:
    # A fresh setup gives every cutoff the same successful trace. Repeated rollbacks add truncation history that
    # each explicit Definition argument must check, so an old fixed ceiling does not bound later attempts.
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var point = d.declare_type("Point")
    var header = dag_proof(d)
    var unused = header.type_var("Unused")
    var declared: List[TypeExpr] = [unused]
    var hidden = d.define("bounded_hidden", d.true_(), header_params=Optional(declared^))
    var producer = dag_theorem(d, "bounded_scheme")
    var a = producer.type_var("A")
    var symbol = hidden.symbol([a])
    producer.goal(symbol == symbol)
    producer.rfl()
    var scheme = producer.finish()
    var concrete = hidden.symbol([point])
    var target = concrete == concrete
    var consumer = dag_theorem(d, "bounded_instance", target)
    var before = consumer.format()
    var rows = _rows(d)
    var theory = d._state[].engine.theory
    var names = len(d._state[].tables.names)
    var headers = len(d._state[].tables.header_params._rows)
    var revision = consumer._state[].goals[0].revision
    var generation = d._state[].epoch
    var available = d.work_remaining()
    if allowance:
        assert_true(allowance.value() <= available)
        d.spend(available - allowance.value())
    var start = d.work_remaining()
    var actual = Optional[Step]()
    var exhausted = False
    try:
        actual = consumer.use(scheme, type_args=[point])
    except e:
        if not allowance:
            raise e
        exhausted = e.kind == LibErrorKind.LIMIT
    var cost = start - d.work_remaining()
    if allowance:
        # Restore only the withheld reserve; work consumed by the refused call stays spent.
        d.add_work(available - allowance.value())
        assert_true(exhausted and not actual, "every measured short allowance keeps direct LIMIT")
        assert_equal(_rows(d), rows)
        assert_equal(d._state[].engine.theory, theory)
        assert_equal(len(d._state[].tables.names), names)
        assert_equal(len(d._state[].tables.header_params._rows), headers)
        if late:
            assert_true(d._state[].epoch > generation, "cost-minus-one reaches the owned rollback boundary")
    else:
        assert_true(Bool(actual))
        assert_true(cost > 1)
        assert_true(_rows(d) > rows, "the measured successful use publishes checked rows")
    assert_equal(consumer.format(), before)
    assert_equal(consumer._state[].goals[0].revision, revision)
    if allowance:
        actual = consumer.use(scheme, type_args=[point])
    _actuals(d, actual.value(), [point])
    assert_equal(actual.value().statement().node(), target.node())
    consumer.exact(actual.value())
    _ = consumer.finish()
    _ = bank.committed()
    return cost


def test_full_header_use_limits_are_atomic() raises:
    var cost = _limited_use_trial()
    _ = _limited_use_trial(Optional(UInt64(0)))
    _ = _limited_use_trial(Optional(cost // 2))
    _ = _limited_use_trial(Optional(cost - 1), late=True)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
