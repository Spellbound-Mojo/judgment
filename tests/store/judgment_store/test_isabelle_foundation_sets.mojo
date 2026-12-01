"""The Isabelle foundation's set type and natural representation on a proof DAG have the old kernel's identities.

Over the foundation `_Foundation` declares so far, the DAG declares the
infinity witness, `Set.set` with its witness, `Set.member`, the naturals'
specification with its witness, and the four laws as the old profile names
them (`judgment_store.isabelle.foundation.…`), the set laws guarded. Every
declaration's identity (ST1.4, Definition I-2) matches the old profile's
of the same name, and every row passes the theory pass and the checker.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, DeclId, T_DECL, TheoryId
from judgment_core import ScratchLimits, Scratch, DagCheckView, check_dag_chunk, Chunk
from judgment_core.checker.theory import check_theory
from judgment_store._identity_types import identity
from judgment_store._isabelle_foundation_dag import _Foundation
from judgment_store._isabelle_foundation_proofs import _Nd, guard, member
from judgment_store._isabelle_foundation_sets import (
    define_set, define_member, set_parameter, set_law, infinity_witness, specify_naturals, natural_law,
)
from judgment_store._isabelle_foundation_build import PROFILE_ISABELLE, _foundation_engine
from judgment_store._st9_decls import _CoreHeads, _DeclIds, _dag_declaration_bytes, _key_scratch, _rebuild_declaration
from judgment_store._isabelle_foundation_dag import _Terms
from judgment_store._construction_dag import _DagConstruction
from judgment_store._construction_types import Derivations
from store.support.st9_bank import Core
from test_isabelle_foundation_dag import collect_identities
from test_st9_load import after as theory_after


def run() raises:
    """Run the test's checks."""
    var ref_budget = Budget(UInt64.MAX)
    var ref_bank = DagBank()
    var ref_w = ArcPointer(ref_bank.writer())
    var ref_core = Core(ref_bank, ref_w[])
    _ = _foundation_engine(ref_w, ScratchLimits(1 << 16, 1 << 28), PROFILE_ISABELLE, ref_budget)
    var old = collect_identities(ref_bank, ref_core)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    var budget = Budget(UInt64.MAX)
    var f = _Foundation(w, ScratchLimits(1 << 16, 1 << 28), budget)
    f.classical(budget)
    f.definitions(budget)
    f.isabelle_definitions(budget)
    f.definition_equations(budget)
    var n = _Nd()
    n.funext_decl = UInt32(f.decls["classical.funext"])
    var infinity = f.decls["classical.infinity"]
    var choice = f.decls["classical.choice"]
    f.proven("judgment_mathlib.infinity_witness", infinity_witness(f.e, f.t, infinity, budget), budget)
    var witness = f.decls["judgment_mathlib.infinity_witness"]
    var set_decl = define_set(f.e, f.t, budget)
    var member_decl = define_member(f.e, f.t, budget)
    var spec = specify_naturals(f.e, f.t, witness, choice, budget)
    var alpha = set_parameter(f.e, set_decl)
    for abstraction in [True, False]:
        var law = set_law(n, f.e, f.t, set_decl, member_decl, abstraction, budget)
        var guards: List[UInt64] = [member(f.e, f.t, alpha, budget)]
        var guarded = guard(f.e, guards, UInt32(law), budget)
        if abstraction:
            f.proven("judgment_store.isabelle.foundation.Set.Collect_mem_eq", guarded, budget)
        else:
            f.proven("judgment_store.isabelle.foundation.Set.mem_Collect_eq", guarded, budget)
    f.proven("judgment_store.isabelle.foundation.Nat.Suc_Rep_inject", natural_law(f.e, spec, True, budget), budget)
    f.proven("judgment_store.isabelle.foundation.Nat.Suc_Rep_not_Zero_Rep", natural_law(f.e, spec, False, budget), budget)
    _ = w[].publish()
    # Every row passes the theory pass and the checker.
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "the theory pass accepts every declaration")
    _ = bank.submit(tv^.take())
    var sc = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), sc)
    for r in verdict.refused:
        print("refused", r)
    assert_equal(len(verdict.refused), 0, "every row checks")
    assert_true(not verdict.stop, "nothing stops the chunk")
    # Identities, by name.
    var view = bank.check_view()
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var keys = _key_scratch()
    var matched = 0
    var differs = 0
    var witness_bytes = List[UInt8]()
    var set_bytes = List[UInt8]()
    var name = List[UInt8]()
    for d in range(len(core.decls), Int(view.count[T_DECL]())):
        var bytes = _dag_declaration_bytes(view, DeclId(UInt32(d)), ids, keys, budget)
        var id = identity(bytes)
        ids.set(UInt32(d), id)
        name.clear()
        # A specification has no name; the old kernel's is "".
        var named = view.decl(DeclId(UInt32(d))).name
        if named.index != UInt32.MAX:
            view.append_bytes(named, name)
        var text = String(unsafe_from_utf8=name)
        if text == "judgment_store.isabelle.set.nonempty":
            witness_bytes = bytes.copy()
        elif text == "Set.set":
            set_bytes = bytes.copy()
        var want = old.get(text)
        if not want:
            print(text, "has no old declaration")
            differs += 1
        elif want.value() == id:
            matched += 1
        else:
            print(text, "DIFFERS")
            differs += 1
    assert_equal(differs, 0, "every declaration has its old identity")
    # 15 before; the witness, the type definition and its witness, member, the specification and its witness, 4 laws.
    assert_equal(matched, 25, "every declaration ported so far")
    load_old_type_definition(witness_bytes, set_bytes)


def load_old_type_definition(witness_bytes: List[UInt8], set_bytes: List[UInt8]) raises:
    """The old library's `Set.set` and its keyed witness, as ST1.4 bytes, load into a fresh bank and pass the theory pass.

    Their identities equal the old kernel's, so these are the old library's bytes: a polymorphic type definition over
    `A` whose witness states `∃P:?0 → bool. True`, accepted up to the key renaming (K2.6).
    """
    var budget = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    var e = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var t = _Terms(w)
    # The witness's proof in this bank: ∃I at λx:?0. True from ⊢ True.
    var q0 = t.tvar(e, "?0", budget)
    var prop = t.prop(e, budget)
    var truth = t.const(e, "Data.Bool.T", prop, budget)
    var pred_t = t.arrow(e, q0, prop, budget)
    var p = t.local(e, "P", pred_t, budget)
    var x = t.local(e, "x", q0, budget)
    var top = e.engine.top
    var true_row = e.engine.nd_row(0x42, [UInt64(top)], budget)
    var proof = Derivations.exists_intro(e.engine, e.abstraction(p, truth, budget), pred_t, e.abstraction(x, truth, budget),
                                         true_row, budget)
    _ = w[].publish()
    var fv = bank.check_view()
    var mine = w[].new_segment(TheoryId(core.root))
    var refs = core.refs.copy()
    var wd = _rebuild_declaration(witness_bytes, refs, _CoreHeads(fv), fv, w[], mine, TheoryId(core.root), proof, budget).decl
    refs[identity(witness_bytes)] = wd.index
    _ = w[].publish()
    var after = bank.check_view()
    var parent = theory_after(core, w[], mine, 1)
    var sd = _rebuild_declaration(set_bytes, refs, _CoreHeads(after), after, w[], mine, parent, 0, budget).decl
    _ = w[].publish()
    var dv = w[].view()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), dv.top(), Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "the old library's type definition and its keyed witness load and pass")
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    ids.set(wd.index, identity(witness_bytes))
    var keys = _key_scratch()
    var again = _dag_declaration_bytes(dv, sd, ids, keys, budget)
    assert_true(identity(again) == identity(set_bytes), "Set.set rebuilds to the old bytes")


def main() raises:
    run()
    print("isabelle foundation sets: Set.set, Set.member, the naturals and their laws match the old kernel")
