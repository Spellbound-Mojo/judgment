"""Multiple checked import providers preserve requested order and roll back a late missing provider (G6, G9).

The tiny source declares True then False, independently of the request order. Both are explicit statement-only
stand-ins; no class-layer trust is requested. The failure occurs after valid rows have been checked and adopted.
"""
from judgment_shell import LibError, LibErrorKind
from std.memory import ArcPointer
from std.testing import TestSuite, assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_AXIOM, NONE, DagBank, DagWriter, TheoryId
from judgment_shell import LibErrorKind
from judgment_shell._ws_snapshots import ImportBase, ImportedLayer, TheoremIdentity, TheoremSource
from judgment_shell._ws_handles import Fact
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank
from library.judgment_shell.ws_import_fixture import _Fake, _GOOD, _id
from library.support.dag_session_state import _LiveState, _stale


struct _TwoProviders(TheoremSource):
    var omit_second: Bool
    var written: ArcPointer[List[UInt32]]

    def __init__(out self, omit_second: Bool = False):
        self.omit_second = omit_second
        self.written = ArcPointer(List[UInt32]())

    def resolve(self, names: List[String], mut budget: Budget) raises LibError -> List[TheoremIdentity]:
        var wanted = List[TheoremIdentity]()
        for name in names:
            budget.charge(UInt64(name.byte_length()) + 1)
            if name == "many.true":
                wanted.append(_id(0x81))
            elif name == "many.false":
                wanted.append(_id(0x82))
            else:
                raise LibError(LibErrorKind.KERNEL, String("not exported: ", name))
        return wanted^

    def declare(self, wanted: List[TheoremIdentity], mut writer: DagWriter, base: ImportBase,
                mut budget: Budget) raises LibError -> ImportedLayer:
        if len(wanted) != 2:
            raise LibError(LibErrorKind.KERNEL, "the fixture expects two requested providers")
        var root = TheoryId(base.theory)
        var prefix = List[UInt32]()
        for i in range(base.view.theory_count(root)):
            budget.charge(1)
            var entry = base.view.theory_entry(root, i)
            prefix.append(entry[0].index)
            prefix.append(entry[1])
        var segment = writer.new_segment(root)
        var layer = ImportedLayer(_id(0x70), "many")
        for i in range(2):
            budget.charge(1)
            var parent = root
            if i == 1:
                prefix.append(segment.index)
                prefix.append(1)
                parent = writer.intern_theory(Span(prefix), 0, TheoryId(NONE), budget)
            var name = String("many.true") if i == 0 else String("many.false")
            var statement = base.view.core().true_ if i == 0 else base.view.core().false_
            var pool = writer.intern_bytes(name.as_bytes(), budget)
            var operands: List[UInt32] = [pool.index, statement, 0]
            var declaration = writer.declare(DECL_AXIOM, segment, parent, Span(operands))
            self.written[].append(declaration.index)
            var identity = _id(UInt8(0x71 + i))
            var provider = _id(UInt8(0x81 + i))
            layer.decls.append(declaration.index)
            layer.identities.append(identity)
            layer.standins[identity] = declaration.index
            if not self.omit_second or provider != wanted[1]:
                layer.providers[provider] = declaration.index
        layer.segment = Optional((segment.index, UInt32(2)))
        layer.whole_layer_in_order = False
        return layer^


def test_requested_order_and_late_provider_rollback() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    checked_bank(bank, writer)
    var view = writer[].view()
    var d = Session._over(bank, view, 0, view.top())
    var previous = d.import_theorem(_Fake(_GOOD), "lib.t")
    var previous_id = previous.declaration()
    var previous_source = previous.imported().value().copy()
    var before = _LiveState(d)
    var generation = d._state[].epoch
    var broken = _TwoProviders(omit_second=True)
    var names: List[String] = ["many.false", "many.true"]
    var refused = False
    try:
        _ = d.import_theorems(broken, names)
    except e:
        refused = e.kind == LibErrorKind.KERNEL and "no provider of many.true" in e.message
    assert_true(refused, "the second requested provider is checked after the valid declaration layer")
    assert_equal(len(broken.written[]), 2, "both valid stand-in rows were written before refusal")
    before.unchanged(d)
    assert_equal(previous.declaration(), previous_id, "earlier evidence remains live")
    assert_equal(previous.imported().value(), previous_source, "earlier provenance remains exact")
    assert_equal(previous.statement_node(), view.core().true_)
    for name in names:
        var absent = False
        try:
            _ = d.fact(name)
        except e:
            absent = e.kind == LibErrorKind.NO_MATCH
        assert_true(absent, "neither requested name was registered")
    var dropped_true = Fact(d._state, generation, broken.written[][0], view.core().true_)
    var dropped_false = Fact(d._state, generation, broken.written[][1], view.core().false_)
    assert_true(_stale(dropped_true) and _stale(dropped_false), "both refused providers are stale")
    var good = _TwoProviders()
    var facts = d.import_theorems(good, names)
    assert_equal(len(facts), 2)
    assert_equal(facts[0].declaration(), good.written[][1], "the first request is the second declaration")
    assert_equal(facts[1].declaration(), good.written[][0], "the second request is the first declaration")
    assert_equal(facts[0].statement_node(), view.core().false_)
    assert_equal(facts[1].statement_node(), view.core().true_)
    assert_equal(facts[0].imported().value(), String("many|", _id(0x70), "|", _id(0x72)))
    assert_equal(facts[1].imported().value(), String("many|", _id(0x70), "|", _id(0x71)))
    for i in range(2):
        assert_equal(d.fact(names[i]).declaration(), facts[i].declaration(), "each request binds its own provider")
        assert_equal(good.written[][i], broken.written[][i], "retry reuses the rolled-back declaration ids")
        assert_true(not facts[i].trusted_class_layer(), "class-layer trust stays off")
    assert_true(_stale(dropped_true) and _stale(dropped_false), "id reuse does not revive refused providers")
    assert_equal(previous.declaration(), previous_id)
    assert_equal(previous.imported().value(), previous_source)
    assert_equal(d._state[].tables.imports, 2, "only the prior import and successful batch are registered")
    assert_equal(len(d._state[].tables.trusted_layers), 0)
    _ = bank.committed()


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
