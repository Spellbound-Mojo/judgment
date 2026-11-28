"""Bounded metadata refusals leave constant headers open and instances atomic, then permit same-name retry."""
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank.dag import DagBank
from judgment_shell._ws_handles import Expr, dag_arrow
from judgment_shell.ws_session import Session
from judgment_shell._dag_constants import Constant, dag_constant
from judgment_shell._dag_interpret_port import expr_type
from judgment_shell._dag_proof_rules import _exhausted
from library.support.dag_identity import checked_bank


def test_constant_finish_and_instance_limits() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top(), work=10000000)
    var prop = d.prop_type()
    var value = d.declare_type("Value")
    for form in range(2):
        var name = String("bounded", form)
        var builder = dag_constant(d, name, overloaded=Bool(form))
        var A = builder.type_var("A")
        var B = builder.type_var("B")
        var kind = dag_arrow(B, A)
        var rows = d._state[].ws[][].view().top()
        var entries = len(builder._header._state[].params)
        var names = len(builder._header._state[].tables.names)
        var result = Optional[Constant]()
        for allowance in range(4096):
            d._state[].work.remaining = UInt64(1) << 40
            d._state[].budget.remaining = UInt64(allowance)
            var exhausted = False
            try:
                result = builder.finish(kind)
            except e:
                exhausted = _exhausted(e)
            d._state[].budget.remaining = 10000000
            if result:
                assert_true(allowance > 0)
                break
            assert_true(exhausted, "every unsuccessful finish retains the budget failure kind")
            assert_equal(d._state[].ws[][].view().top(), rows)
            assert_equal(len(builder._header._state[].params), entries)
            assert_equal(len(builder._header._state[].tables.names), names)
            assert_true(not builder._header._state[].finished)
            assert_equal(builder._header._state[].params[0].node(), A.node())
            assert_equal(builder._header._state[].params[1].node(), B.node())
        assert_true(Bool(result), "the same open header and name eventually finish")
        var constant = result.value()
        assert_equal(constant.is_overloaded(), Bool(form))
        var declaration = constant._data[].pinned.constant()[0]
        rows = d._state[].ws[][].view().top()
        var instance = Optional[Expr]()
        for allowance in range(4096):
            d._state[].work.remaining = UInt64(1) << 40
            d._state[].budget.remaining = UInt64(allowance)
            var exhausted = False
            try:
                instance = constant.symbol([value, prop])
            except e:
                exhausted = _exhausted(e)
            d._state[].budget.remaining = 10000000
            if instance:
                assert_true(allowance > 0)
                break
            assert_true(exhausted, "every unsuccessful instance retains the budget failure kind")
            assert_equal(d._state[].ws[][].view().top(), rows)
            assert_true(constant._data[].pinned.constant()[0].same_as(declaration))
        assert_true(Bool(instance), "a retained constant retries after every metadata refusal")
        assert_equal(instance.value().format(), name)
        var allowance_owner = d._state.copy()
        assert_equal(expr_type(d, instance.value(), allowance_owner[].budget).node(), dag_arrow(prop, value).node())
        assert_equal(constant.symbol([value, prop]).node(), instance.value().node())
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
