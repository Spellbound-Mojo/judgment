"""The Isabelle and classical foundations on a proof DAG (ST1.4, Definition I-2).

The DAG builder declares the Isabelle profile (53 declarations above the core)
and the classical profile (22 declarations above the core) through the
construction engine; each DECL row's identity comes from
`_dag_declaration_bytes`. Both banks pass the theory pass and the row check,
declaration identities are deterministic, the classical profile's 22
declarations match the Isabelle profile's by name and identity, and the
profile is closed so an article's first declaration opens a new segment.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DeclId, T_DECL
from judgment_core import ScratchLimits
from judgment_store._identity_types import Identity, identity
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE, _foundation_engine
from judgment_store._st9_decls import _DeclIds, _dag_declaration_bytes, _key_scratch
from store.support.st9_bank import Core
from store.support.st9_slice import verify


def collect_identities(mut bank: DagBank, core: Core) raises -> Dict[String, Identity]:
    """Verify the bank and collect every declaration's identity after the core, by name."""
    _ = verify(bank, 2, "foundation")
    var budget = Budget(UInt64.MAX)
    var view = bank.check_view()
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var keys = _key_scratch()
    var out = Dict[String, Identity]()
    var name = List[UInt8]()
    for d in range(len(core.decls), Int(view.count[T_DECL]())):
        var bytes = _dag_declaration_bytes(view, DeclId(UInt32(d)), ids, keys, budget)
        var id = identity(bytes)
        ids.set(UInt32(d), id)
        name.clear()
        var named = view.decl(DeclId(UInt32(d))).name
        if named.index != UInt32.MAX:
            view.append_bytes(named, name)
        var text = String(unsafe_from_utf8=name)
        assert_true(text not in out, String("unique declaration name ", text))
        out[text] = id
    return out^


def run() raises:
    """Run the test's checks."""
    var budget = Budget(UInt64.MAX)
    # The Isabelle profile: 53 declarations above the core.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    _ = _foundation_engine(w, ScratchLimits(1 << 16, 1 << 28), PROFILE_ISABELLE, budget)
    var isabelle = collect_identities(bank, core)
    assert_equal(len(isabelle), 53, "the Isabelle profile's 53 declarations above the core")

    # Deterministic rebuild produces identical declaration identities (G1).
    var bank2 = DagBank()
    var w2 = ArcPointer(bank2.writer())
    var core2 = Core(bank2, w2[])
    _ = _foundation_engine(w2, ScratchLimits(1 << 16, 1 << 28), PROFILE_ISABELLE, budget)
    var isabelle2 = collect_identities(bank2, core2)
    assert_equal(len(isabelle2), 53)
    for item in isabelle.items():
        var want = isabelle2.get(item.key)
        assert_true(Bool(want) and want.value() == item.value, String("deterministic identity for ", item.key))

    # The classical profile: 22 declarations above the core, matching Isabelle's by name and identity.
    var classical = DagBank()
    var cw = ArcPointer(classical.writer())
    var ccore = Core(classical, cw[])
    var engine = _foundation_engine(cw, ScratchLimits(1 << 16, 1 << 28), PROFILE_CLASSICAL, budget)
    var classical_ids = collect_identities(classical, ccore)
    assert_equal(len(classical_ids), 22, "the classical profile's 22 declarations")
    for item in classical_ids.items():
        var want = isabelle.get(item.key)
        assert_true(Bool(want), String("classical declaration in Isabelle profile: ", item.key))
        assert_true(want.value() == item.value, String(item.key, "'s identity matches Isabelle profile"))

    # The profile is closed: an article's first declaration opens a new segment.
    var view = classical.check_view()
    var last = DeclId(UInt32(Int(view.count[T_DECL]()) - 1))
    var prop = engine.type_application(engine.type_operator(UInt64(cw[].intern_bytes("bool".as_bytes(), budget).index), budget),
                                       Span(List[UInt64]()), budget)
    var truth = engine.constant_term(engine.constant(UInt64(cw[].intern_bytes("Data.Bool.T".as_bytes(), budget).index), budget),
                                     prop, budget)
    var own = engine.engine.axiom_named(UInt64(cw[].intern_bytes("test.own".as_bytes(), budget).index), truth, budget)
    _ = cw[].publish()
    view = classical.check_view()
    assert_true(view.decl(own).segment != view.decl(last).segment, "the article's declaration is in a new segment")


def main() raises:
    run()
    print("isabelle foundation dag: all 53 declarations verified; the classical profile's 22 match too")
