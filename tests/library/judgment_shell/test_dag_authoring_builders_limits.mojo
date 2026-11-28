"""Finite refusal sweeps cover authored checks, parameter closure and publication, with same-header retry (G9).

Mixed used/unused headers and all-unused headers exhaust the session's cumulative allowance. No refused
completion may publish a declaration/header vector or consume the editable builder. Typed Definition retention
also preserves its open transaction and usable headers at measured insufficient allowances.
"""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell import Session
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_handles import Definition, Expr, Fact
from judgment_shell.ws_session import Session
from judgment_shell._dag_authoring_builders import dag_axiom, dag_definition
from judgment_shell._dag_proof import dag_proof, dag_theorem
from library.support.dag_identity import checked_bank


def test_definition_finish_limits() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    for phase in range(2):
        var header = dag_definition(d, String("definition", phase))
        _ = header.type_var("Unused")
        var A = header.type_var("A")
        var parameters = List[Expr]()
        var body = d.true_()
        if phase == 0:
            parameters = header.vars("x y", A)
            body = parameters[0]
        var rows = d._state[].ws[][].view().top()
        var theory = d._state[].engine.theory
        var names = len(d._state[].tables.names)
        var metadata = d._state[].tables.header_params.size()
        var frame = header._header._state[].goals[0].frame.context()
        var result = Optional[Definition]()
        var refusals = 0
        for allowance in range(8192):
            d._state[].budget.remaining = UInt64(allowance)
            var exhausted = False
            try:
                result = header.finish(body)
            except e:
                exhausted = e.kind == LibErrorKind.LIMIT
            d._state[].budget.remaining = 10000000
            if result:
                break
            refusals += 1
            assert_true(exhausted, "every unsuccessful definition completion reports typed exhaustion")
            assert_equal(d._state[].ws[][].view().top(), rows)
            assert_equal(d._state[].engine.theory, theory)
            assert_equal(len(d._state[].tables.names), names)
            assert_equal(d._state[].tables.header_params.size(), metadata)
            assert_true(not header._header._state[].finished)
            assert_equal(len(header._header._state[].header), len(parameters))
            assert_equal(len(header._header._state[].params), 2)
            assert_equal(header._header._state[].goals[0].frame.context(), frame)
            for parameter in parameters:
                _ = parameter.node()
        assert_true(refusals > 0)
        assert_true(Bool(result), "the same definition header eventually completes within the finite bound")
        var definition = result.value()
        assert_equal(definition.equation().type_params()[0].format(), "Unused")
        assert_equal(definition.equation().type_params()[1].format(), "A")
        if phase == 0:
            assert_true("λx:A. λy:A. x" in definition.equation().format())
        var proof = dag_proof(d)
        var instance = proof.use(definition.equation(), type_args=[d.prop_type(), d.prop_type()])
        assert_equal(len(instance.axioms()), 0)
    _ = bank.committed()


def test_axiom_finish_limits() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    for phase in range(2):
        var name = String("axiom", phase)
        var header = dag_axiom(d, name)
        _ = header.type_var("Unused")
        var A = header.type_var("A")
        var parameters = List[Expr]()
        var body = d.true_()
        if phase == 0:
            parameters = header.vars("x y", A)
            body = parameters[0] == parameters[0]
        var rows = d._state[].ws[][].view().top()
        var theory = d._state[].engine.theory
        var names = len(d._state[].tables.names)
        var metadata = d._state[].tables.header_params.size()
        var frame = header._header._state[].goals[0].frame.context()
        var result = Optional[Fact]()
        var refusals = 0
        for allowance in range(8192):
            d._state[].budget.remaining = UInt64(allowance)
            var exhausted = False
            try:
                result = header.finish(body)
            except e:
                exhausted = e.kind == LibErrorKind.LIMIT
            d._state[].budget.remaining = 10000000
            if result:
                break
            refusals += 1
            assert_true(exhausted, "every unsuccessful axiom completion reports typed exhaustion")
            assert_equal(d._state[].ws[][].view().top(), rows)
            assert_equal(d._state[].engine.theory, theory)
            assert_equal(len(d._state[].tables.names), names)
            assert_equal(d._state[].tables.header_params.size(), metadata)
            assert_true(not header._header._state[].finished)
            assert_equal(len(header._header._state[].header), len(parameters))
            assert_equal(len(header._header._state[].params), 2)
            assert_equal(header._header._state[].goals[0].frame.context(), frame)
            for parameter in parameters:
                _ = parameter.node()
        assert_true(refusals > 0)
        assert_true(Bool(result), "the same axiom header eventually completes within the finite bound")
        var axiom = result.value()
        assert_equal(axiom.type_params()[0].format(), "Unused")
        assert_equal(axiom.type_params()[1].format(), "A")
        if phase == 0:
            assert_true("∀x:A. ∀y:A. x = x" in axiom.format())
        assert_equal(axiom.axioms()[0], name)
        var proof = dag_proof(d)
        var arguments = List[Expr]()
        if phase == 0:
            arguments = [d.true_(), d.false_()]
        var instance = proof.use(axiom, type_args=[d.prop_type(), d.prop_type()], terms=arguments)
        assert_equal(instance.statement().node(), (d.true_() == d.true_()).node() if phase == 0 else d.true_().node())
        assert_equal(instance.axioms()[0], name)
    _ = bank.committed()


def test_definition_direct_call_measured_limits() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var prop = d.prop_type()
    var p = d.symbol("P", prop)
    var q = d.symbol("Q", prop)
    var r = d.symbol("R", prop)
    var s = d.symbol("S", prop)
    var t = d.symbol("T", prop)
    var header = dag_definition(d, "five")
    var variables = header.props("u v w x y")
    var definition = header.finish(variables[0] & (variables[1] & (variables[2] & (variables[3] & variables[4]))))
    var parent_rows = d._state[].ws[][].view().top()
    # Calibrate a new checked application in a disposable scope. The declaration and arguments live in the
    # parent; discarding this scope prevents a cached successful application from replacing the refusal path.
    var calibration = d.transaction()
    var before = d.work_remaining()
    var measured = definition(p, q, r, s, t)
    var spent = before - d.work_remaining()
    assert_true(spent > 1 and spent < 8192, "the measured call has a positive finite allowance")
    assert_equal(measured.format(), "five(P, Q, R, S, T)")
    calibration.discard()
    assert_equal(d._state[].ws[][].view().top(), parent_rows)
    var cutoffs: List[UInt64] = [0, spent // 2, spent - 1]
    for cutoff in cutoffs:
        var scope = d.transaction()
        var rows = d._state[].ws[][].view().top()
        var theory = d._state[].engine.theory
        var names = len(d._state[].tables.names)
        var metadata = d._state[].tables.header_params.size()
        d._state[].budget.remaining = cutoff
        var exhausted = False
        try:
            _ = definition(p, q, r, s, t)
        except e:
            exhausted = e.kind == LibErrorKind.LIMIT
        var remaining = d.work_remaining()
        d._state[].budget.remaining = 10000000
        assert_true(exhausted, "direct calls preserve LIMIT at measured insufficient allowances")
        assert_true(remaining <= cutoff, "refusal never refunds or resets the caller's allowance")
        assert_equal(d._state[].ws[][].view().top(), rows)
        assert_equal(d._state[].engine.theory, theory)
        assert_equal(len(d._state[].tables.names), names)
        assert_equal(d._state[].tables.header_params.size(), metadata)
        before = d.work_remaining()
        var retry = definition(p, q, r, s, t)
        assert_true(d.work_remaining() < before, "the same definition and arguments retry with charged work")
        assert_equal(retry.format(), "five(P, Q, R, S, T)")
        scope.discard()
        assert_equal(d._state[].ws[][].view().top(), parent_rows)
    _ = bank.committed()


def _definition_retention_limit_attempt(allowances: Optional[Tuple[UInt64, UInt64]] = None) raises -> Tuple[UInt64, UInt64]:
    # Each attempt creates independent old/new sessions. Calibration therefore cannot populate the trial's
    # caches or retain its definitions. Measure only commit, not accessors, formatting or the checked consumer.
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var s = Session(work=10000000)
    var P = s.prop("P")
    var dp = d.symbol("P", d.prop_type())
    var transaction = s.transaction()
    var dtransaction = d.transaction()
    var old = s.definition("choose", transparent=False)
    var new = dag_definition(d, "choose", transparent=False)
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    var A = old.type_var("A")
    var a = new.type_var("A")
    var variables = old.vars("x ignored", A)
    var dvariables = new.vars("x ignored", a)
    var choose = old.finish(variables[0])
    var dchoose = new.finish(dvariables[0])
    old = s.definition("truth", transparent=False)
    new = dag_definition(d, "truth", transparent=False)
    _ = old.type_var("Unused")
    _ = new.type_var("Unused")
    var truth = old.finish(s.true_())
    var dtruth = new.finish(d.true_())
    var old_before = s.work_remaining()
    var before = d.work_remaining()
    if allowances:
        var old_cutoff = allowances.value()[0]
        var cutoff = allowances.value()[1]
        assert_true(old_cutoff < old_before and cutoff < before)
        var old_rows = s._state[].ws[][].view().top()
        var old_theory = s._state[].engine.theory
        var old_epoch = s._state[].epoch
        var old_names = len(s._state[].tables.names)
        var old_metadata = s._state[].tables.header_params.size()
        var rows = d._state[].ws[][].view().top()
        var theory = d._state[].engine.theory
        var epoch = d._state[].epoch
        var names = len(d._state[].tables.names)
        var metadata = d._state[].tables.header_params.size()
        s.spend(old_before - old_cutoff)
        d.spend(before - cutoff)
        var refused = False
        try:
            _ = transaction.commit(definitions=[truth, choose])
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused, "old retention reports LIMIT without closing the transaction")
        refused = False
        try:
            _ = dtransaction.commit(definitions=[dtruth, dchoose])
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        assert_true(refused, "typed retention preserves the direct LIMIT kind")
        assert_true(s.work_remaining() <= old_cutoff and d.work_remaining() <= cutoff,
                    "refusal never refunds or resets the caller's allowance")
        assert_equal(s._state[].ws[][].view().top(), old_rows)
        assert_equal(s._state[].engine.theory, old_theory)
        assert_equal(s._state[].epoch, old_epoch)
        assert_equal(len(s._state[].tables.names), old_names)
        assert_equal(s._state[].tables.header_params.size(), old_metadata)
        assert_equal(len(s._state[].scopes), 1)
        assert_equal(d._state[].ws[][].view().top(), rows)
        assert_equal(d._state[].engine.theory, theory)
        assert_equal(d._state[].epoch, epoch)
        assert_equal(len(d._state[].tables.names), names)
        assert_equal(d._state[].tables.header_params.size(), metadata)
        assert_equal(len(d._state[].scopes), 1)
        # Grant new allowance through the session API, then retry the same transactions and exact handles.
        # The low allowance also increases the new session's conservative adoption bound; these are refusal
        # probes below measured successful cost, not an assertion about a shared exact threshold.
        s.add_work(old_before - s.work_remaining())
        d.add_work(before - d.work_remaining())
    old_before = s.work_remaining()
    var retained = transaction.commit(definitions=[truth, choose])
    var old_spent = old_before - s.work_remaining()
    before = d.work_remaining()
    var dretained = dtransaction.commit(definitions=[dtruth, dchoose])
    var spent = before - d.work_remaining()
    assert_true(old_spent > 1 and spent > 1 and old_spent < 1000000 and spent < 1000000,
                "both commits have positive finite measured costs")
    var kept = retained.definitions()
    var dkept = dretained.definitions().copy()
    assert_equal(len(kept), 2)
    assert_equal(len(dkept), 2)
    assert_equal(dkept[1].equation().type_params()[0].format(), "Unused")
    assert_equal(dkept[1].equation().type_params()[1].format(), "A")
    assert_equal(dkept[0].equation().type_params()[0].format(), "Unused")
    var proof = s.theorem("retained_choose", kept[1].symbol([s.prop_type(), s.prop_type()])(P)(s.false_()) == P)
    var dproof = dag_theorem(d, "retained_choose",
                             dkept[1].symbol([d.prop_type(), d.prop_type()])(dp)(d.false_()) == dp)
    _ = proof.lhs().unfold(kept[1])
    _ = dproof.lhs().unfold(dkept[1])
    proof.rfl()
    dproof.rfl()
    assert_equal(dproof.finish().format(), proof.finish().format())
    proof = s.theorem("retained_truth", kept[0].symbol([s.prop_type()]) == s.true_())
    dproof = dag_theorem(d, "retained_truth", dkept[0].symbol([d.prop_type()]) == d.true_())
    _ = proof.lhs().unfold(kept[0])
    _ = dproof.lhs().unfold(dkept[0])
    proof.rfl()
    dproof.rfl()
    assert_equal(dproof.finish().format(), proof.finish().format())
    _ = bank.committed()
    return (old_spent, spent)


def test_definition_retention_measured_limits() raises:
    var measured = _definition_retention_limit_attempt()
    var cutoffs: List[Tuple[UInt64, UInt64]] = [(UInt64(0), UInt64(0)), (measured[0] // 2, measured[1] // 2),
                                               (measured[0] - 1, measured[1] - 1)]
    for cutoff in cutoffs:
        _ = _definition_retention_limit_attempt(Optional(cutoff))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
