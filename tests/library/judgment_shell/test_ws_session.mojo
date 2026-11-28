"""A session over a bank snapshot and a workspace: statement-only theorem import (P5.1, ST9.8, G6, G9).

A fake `TheoremSource` writes an `Axiom` stand-in into the session's
workspace, as the Store's library does. A source that fails after writing,
and one whose row the kernel refuses, leave nothing behind: the workspace
and the engine are truncated, and a handle to the dropped row is stale,
even after a later import reuses the row's id.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import (
    CtxId, DSetId, DagBank, ENTRY_FIX, DagWriter, HSetId, NONE, NodeId, PoolId, TheoryId, T_DECL, T_HSET, T_LOCAL,
    T_NODE, T_POOL,
)
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk, RULE_ABS_THM, RULE_AXIOM, RULE_DEDUCT_ANTISYM, RULE_REFL
from judgment_core.checker import Constructor
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_snapshots import REF_CORE, REF_IMPORT, REF_OWN, ProfileMarker
from judgment_shell._ws_handles import Fact
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_import_fixture import _AliasSource, _Fake, _GOOD, _NOT_PROP, _RAISE, _UNLISTED, _id


def _verified_bank(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises:
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    _verify(bank, w)


def _verify(mut bank: DagBank, mut w: ArcPointer[DagWriter]) raises:
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the core is decided")
    _ = bank.submit(tv^.take())
    var cv = bank.check_view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(cv), Chunk(bank.watermark(), top), Budget(UInt64.MAX), s)
    assert_equal(len(verdict.refused), 0, "the core passes")
    _ = bank.submit(rows_verdict(cv, verdict))


def _failed_import(session: Session, source: _Fake) raises -> Fact:
    # The import fails; a handle to the row the source wrote, made at the generation before it, is returned.
    var generation = session._state[].epoch
    var refused = False
    try:
        _ = session.import_theorem(source, "lib.t")
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.KERNEL, "the import fails")
        if source.mode == _NOT_PROP:
            assert_true(Bool(e.refusal), "the refused theory row survives operation rollback")
            assert_true(e.refusal.value().row > 0, "the refusal keeps its original non-core row coordinate")
    assert_true(refused, "the import is refused")
    assert_equal(len(source.written[]), 1, "the source wrote its row first")
    return Fact(session._state, generation, source.written[][0], 0)


def _stale(f: Fact) raises -> Bool:
    try:
        _ = f.declaration()
        return False
    except e:
        return e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)


def test_import_and_truncation() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _verified_bank(bank, w)
    var view = w[].view()
    var session = Session._over(bank, view, 0, view.top())
    var start = session._state[].ws[][].mark().seq
    # A source that fails after writing, then one whose row the kernel refuses: both leave nothing.
    var raised = _failed_import(session, _Fake(_RAISE))
    assert_equal(session._state[].ws[][].mark().seq, start, "the failed import is truncated")
    var refused = _failed_import(session, _Fake(_NOT_PROP))
    assert_equal(session._state[].ws[][].mark().seq, start, "the refused import is truncated")
    var unlisted = _failed_import(session, _Fake(_UNLISTED))
    assert_equal(session._state[].ws[][].mark().seq, start, "a layer that hides a declaration is refused")
    assert_true(_stale(unlisted), "and its rows are dropped")
    assert_true(_stale(raised), "a handle to a truncated row is stale")
    assert_true(_stale(refused), "a handle to a refused row is stale")
    var missing = False
    try:
        _ = session.fact("lib.t")
    except e:
        missing = e.kind == LibErrorKind.NO_MATCH
    assert_true(missing, "nothing was registered")
    var misleading = False
    try:
        _ = session.import_theorem(_Fake(_GOOD), "LIMIT: diagnostic only")
    except e:
        misleading = e.kind == LibErrorKind.NO_MATCH
    assert_true(misleading, "source diagnostic text cannot impersonate LIMIT")
    # The import succeeds; its stand-in reuses the dropped rows' id, and their handles stay stale (G6).
    var good = _Fake(_GOOD)
    var f = session.import_theorem(good, "lib.t")
    assert_equal(f.declaration(), refused._decl, "the stand-in reuses the dropped row's id")
    assert_true(_stale(refused), "an older handle to that id is still stale")
    assert_equal(f.statement_node(), view.core().true_, "the imported statement")
    var source = f.imported()
    assert_true(Bool(source), "the fact is an imported statement")
    assert_equal(source.value(), String("lib|", _id(0x33), "|", _id(0x11)), "its provenance: library, version, Proven identity")
    assert_equal(session.fact("lib.t").declaration(), f.declaration(), "the fact by name")
    # The name is taken; an unknown name resolves to nothing.
    var shape = False
    try:
        _ = session.import_theorem(_Fake(_GOOD), "lib.t")
    except e:
        shape = e.kind == LibErrorKind.SHAPE
    assert_true(shape, "a used name is refused")
    var unknown = False
    try:
        _ = session.import_theorem(_Fake(_GOOD), "lib.u")
    except e:
        unknown = e.kind == LibErrorKind.NO_MATCH
    assert_true(unknown, "an unknown name is refused")
    _ = bank.committed()


def _commit(session: Session, rule: UInt8, ops: List[UInt64]) raises -> UInt64:
    # A proof row built into the session's workspace, as a producer commits one.
    ref st = session._state[]
    var b = Budget(UInt64.MAX)
    var f = st.engine.conclusion(rule, Span(ops), b)
    var narrow = List[UInt32]()
    for o in ops:
        narrow.append(UInt32(o))
    return UInt64(st.engine.w[].intern_proof(rule, Span(narrow), NodeId(f.conclusion), HSetId(f.hyps), DSetId(f.deps),
                                             CtxId(f.context), TheoryId(f.signature), TheoryId(f.home), b).index)


def test_prove_and_export() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _verified_bank(bank, w)
    var view = w[].view()
    var session = Session._over(bank, view, 0, view.top())
    var lib = session.import_theorem(_Fake(_GOOD), "lib.t")
    # ⊢ True from the imported stand-in, twice into deductAntisym: ⊢ True = True.
    var a = _commit(session, RULE_AXIOM, [UInt64(lib.declaration()), 0])
    var p = _commit(session, RULE_DEDUCT_ANTISYM, [a, a])
    var thm = session.prove("my.t", p)
    # The theorem names the Store accepts and refuses (Definition L-3a), the same table as the Store's tests.
    var sid = String("0123456789abcdef") * 4
    var good_names: List[String] = ["my.t", "a", "a1_b.c_2", "judgments.t", String("judgment.stmt.", sid),
                                  String("judgment.stmt.", sid.upper())]
    var bad_names: List[String] = ["My.t", "my..t", ".t", "my.", "my.1t", "my-t", "", "judgment", "judgment.x",
                                 "judgment.stmt.AB12", String("judgment.stmt.", sid, "0"),
                                 String("judgment.stmt.", sid[byte=:63], "g")]
    for name in bad_names:
        var refusal = False
        try:
            _ = session.export(thm, name)
        except e:
            refusal = e.kind == LibErrorKind.FORMAT
        assert_true(refusal, String("not a theorem name: '", name, "'"))
    for name in good_names:
        assert_equal(session.export(thm, name).name, name, String("a theorem name: ", name))
    var x = session.export(thm, "my.t")
    assert_equal(x.name, "my.t", "the name")
    assert_equal(len(x.imports), 1, "one library declaration cited")
    assert_true(x.imports[0].identity == _id(0x11) and x.imports[0].version == _id(0x33), "the stand-in's Proven and version")
    assert_true(len(x.rows) > 2, "the closure's rows")
    assert_equal(Int(x.rows[len(x.rows) - 1].table), T_DECL, "the Proven row last")
    assert_equal(x.decl >> 62, REF_OWN, "the Proven is the export's own")
    assert_equal(x.proof >> 62, REF_OWN, "and its proof")
    # Every reference to an own row points to an earlier one; the import is cited by the axiom row.
    var cites_import = False
    for i in range(len(x.rows)):
        ref row = x.rows[i]
        var t = Int(row.table)
        for k in range(len(row.fields)):
            var f = row.fields[k]
            if f >> 62 == REF_IMPORT:
                cites_import = True
            # Fields that are always references: a DECL's, an HSET's, a NODE's children (after head and payload).
            var always = t == T_DECL or t == T_HSET or (t == T_NODE and k >= 2)
            if always and f >> 62 == REF_OWN:
                assert_true(f < UInt64(i), "a reference to an earlier row")
    assert_true(cites_import, "the axiom row cites the import")
    var refused = False
    try:
        _ = session.export(lib, "lib.t")
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "an imported fact is not exported")
    _ = bank.committed()


def test_exhausted_budget() raises:
    # An import that exceeds the session's allowance is truncated and raises LIMIT: from the source's own charges with
    # the least allowance, and, with a little more, from paying for the rows the source wrote, when they are decided
    # and checked (the passes themselves run on the engine's saturating allowance, Definition LC-18).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _verified_bank(bank, w)
    var view = w[].view()
    var in_checks = False
    var succeeded = False
    for work in range(4, 400):
        var session = Session._over(bank, view, 0, view.top(), work=UInt64(work))
        var start = session._state[].ws[][].mark().seq
        var source = _Fake(_GOOD)
        try:
            _ = session.import_theorem(source, "lib.t")
            succeeded = True
            break
        except e:
            assert_equal(e.kind, LibErrorKind.LIMIT, "the import runs out of the allowance")
            assert_equal(session._state[].ws[][].mark().seq, start, "and is truncated")
            if len(source.written[]) > 0:
                assert_true(_stale(Fact(session._state, 0, source.written[][0], 0)), "its row is gone")
                if "cannot pay for" in String(e):
                    in_checks = True
    assert_true(in_checks, "some allowance runs out paying for the rows, after the source wrote them")
    assert_true(succeeded, "enough allowance imports")
    _ = bank.committed()


def test_trusted_layer_trace() raises:
    # Over the core and a profile alone, a source's whole-layer claim takes the trusted pass, and leaves a trace: on
    # the fact, and on an export. With a declaration above the profile, the claim is not honoured.
    # Case 0: a profile marker and only the profile above the core. Case 1: the marker, and a segment loaded above the
    # profile. Case 2: no marker over a single segment above the core, the shape of an ST9 library loaded over the
    # bare core: no profile is inferred.
    for extra in range(3):
        var bank = DagBank()
        var w = ArcPointer(bank.writer())
        var b = Budget(UInt64.MAX)
        _ = core_prefix(w[], b)
        var core_end = w[].view().top()
        var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
        var core = w[].view().core()
        # A profile: one segment over the root theory.
        _ = c.axiom_named(UInt64(w[].intern_bytes(String("profile.ax").as_bytes(), b).index), UInt64(core.true_), b)
        if extra == 1:
            # Something loaded above the profile: another segment.
            c.close_segment()
            _ = c.axiom_named(UInt64(w[].intern_bytes(String("loaded.ax").as_bytes(), b).index), UInt64(core.true_), b)
        _verify(bank, w)
        var view = w[].view()
        var marker = Optional(ProfileMarker(0, 1)) if extra < 2 else Optional[ProfileMarker](None)
        var session = Session._over(bank, view, 0, core_end, marker)
        var f = session.import_theorem(_Fake(_GOOD, whole_layer=True), "lib.t")
        var trace = f.trusted_class_layer()
        if extra == 0:
            assert_true(Bool(trace), "the trusted pass is taken over the profile alone")
            assert_equal(trace.value(), String("lib|", _id(0x33)), "and recorded with its library and version")
            var a = _commit(session, RULE_AXIOM, [UInt64(f.declaration()), 0])
            var x = session.export(session.prove("my.t", _commit(session, RULE_DEDUCT_ANTISYM, [a, a])), "my.t")
            assert_equal(len(x.trusted_layers), 1, "an export carries the trusted layer")
        else:
            # The import is still accepted, through the full theory pass, and leaves no trace.
            assert_false(Bool(trace), "no recorded profile alone below the import: no trusted pass")
            # Export cites no snapshot declaration as the profile's: a proof through the declaration above the
            # profile is refused, one through the import alone is exported.
            var loaded_decl = view.counts_at(view.top())[T_DECL] - 1
            var ab = Budget(UInt64.MAX)
            session._state[].engine.adopt_declaration(loaded_decl, ab)
            var loaded = _commit(session, RULE_AXIOM, [UInt64(loaded_decl), 0])
            var cites_loaded = session.prove("via.loaded", _commit(session, RULE_DEDUCT_ANTISYM, [loaded, loaded]))
            var refused = False
            try:
                _ = session.export(cites_loaded, "via.loaded")
            except e:
                refused = e.kind == LibErrorKind.UNSUPPORTED and "outside the profile" in String(e)
            assert_true(refused, "a declaration outside the recorded profile is not cited as the profile's")
            var a = _commit(session, RULE_AXIOM, [UInt64(f.declaration()), 0])
            var x = session.export(session.prove("my.t", _commit(session, RULE_DEDUCT_ANTISYM, [a, a])), "my.t")
            assert_equal(len(x.trusted_layers), 0, "no trusted layer")
            for row in x.rows:
                for field in row.fields:
                    assert_true(field >> 62 != UInt64(2), "no PROFILE reference")
        _ = bank.committed()


def test_profile_marker_checked() raises:
    # A marker that does not match the bank is refused: a count beyond the snapshot, or another profile.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _verified_bank(bank, w)
    var view = w[].view()
    for bad in range(2):
        var refused = False
        try:
            var marker = ProfileMarker(0, 1) if bad == 0 else ProfileMarker(7, 0)
            _ = Session._over(bank, view, 0, view.top(), Optional(marker))
        except e:
            refused = e.kind == LibErrorKind.KERNEL and "profile marker" in String(e)
        assert_true(refused, "a marker that does not match the bank is refused")
    _ = bank.committed()


def test_named_local_export() raises:
    # λ over a local fixed with its fix frame on the engine's chain: every local has a name (TD1.7), and the export
    # writes it, never the absent-name marker.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _verified_bank(bank, w)
    var view = w[].view()
    var session = Session._over(bank, view, 0, view.top())
    ref st = session._state[]
    # As `Constructor.variable` makes a local: the local and its fix frame, on the engine's chain.
    var sorts = st.engine.w[].view().context(CtxId(st.engine.top)).sorts
    var b = Budget(UInt64.MAX)
    var name = st.engine.w[].intern_bytes("lamx".as_bytes(), b)
    var fixed = st.engine.w[].fix(CtxId(st.engine.top), NodeId(view.core().prop), name, sorts)
    var x = fixed[0]
    st.engine.top = fixed[1].index
    st.engine.anchor = st.engine.top
    var r = _commit(session, RULE_REFL, [UInt64(view.core().true_)])
    var lam = _commit(session, RULE_ABS_THM, [UInt64(x.index), r])
    var thm = session.prove("lam.t", lam)
    var out = session.export(thm, "lam.t")
    var locals = 0
    for row in out.rows:
        if Int(row.table) == T_LOCAL:
            locals += 1
            assert_true(row.fields[0] != (UInt64(3) << 62) | UInt64(NONE), "an exported local carries its name")
            var pool = out.rows[Int(row.fields[0] & 0xFFFF_FFFF)].copy()
            assert_equal(Int(pool.table), T_POOL, "the name is the export's own pooled row")
            var text = String()
            for byte in pool.fields:
                text += chr(Int(byte))
            assert_equal(text, "lamx", "the name is the local's")
    assert_equal(locals, 1, "the export holds the one local")
    _ = bank.committed()


def test_import_names_and_late_failure() raises:
    var bank = DagBank()
    var writer = ArcPointer(bank.writer())
    _verified_bank(bank, writer)
    var view = writer[].view()
    var session = Session._over(bank, view, 0, view.top())
    var old = session.import_theorem(_Fake(_GOOD), "lib.t")
    var names: List[String] = ["new", "old", "alias"]
    var before = session._state[].ws[][].view().top()
    var refused = False
    try:
        _ = session.import_theorems(_AliasSource(True), names)
    except e:
        refused = e.kind == LibErrorKind.KERNEL and "no provider of old" in e.message
    assert_true(refused, "second requested name fails after the first provider was checked")
    assert_equal(session._state[].ws[][].view().top(), before)
    var results = session.import_theorems(_AliasSource(False), names)
    assert_equal(len(results), 3)
    assert_true(results[0].declaration() != old.declaration())
    assert_equal(results[1].declaration(), old.declaration())
    assert_equal(results[2].declaration(), old.declaration())
    for i in range(len(names)):
        assert_equal(session.fact(names[i]).declaration(), results[i].declaration())
    _ = bank.committed()


def main() raises:
    test_trusted_layer_trace()
    test_named_local_export()
    test_profile_marker_checked()
    test_exhausted_budget()
    test_import_and_truncation()
    test_import_names_and_late_failure()
    test_prove_and_export()
    print("test_ws_session: ok")
