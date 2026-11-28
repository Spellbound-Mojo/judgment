"""A library version as a session's snapshot (P5.2 S-a, S-e): `Library.snapshot`, `Library.recheck`.

A session over the bare core proves T1, (True = True) = (True = True), exported and published in a library created
over no profile. `Library.snapshot` loads that version in full and rechecks it; a session opened over the snapshot
imports T1 by its library name and proves T2, True = True, from it. The snapshot holds the version's declarations
as imports from it, so T2's export cites T1 by identity; it is added and published as v2, which rechecks whole and
loads as a snapshot holding both, while v1 still loads as itself. Loading and rechecking write no file: every file
of the library keeps its bytes and the hash its name gives, and a publication only adds files. A sealed session's
theorem named as a library theorem does not capture the library's name; a name of a statement `import_fact` cannot
take is refused with its reason; a missing partition keeps its error kind. A library created over the classical
profile loads as a snapshot of that profile.
"""
from std.collections import Array
from std.memory import ArcPointer
from std.os import listdir, remove
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import CtxId, DagBank, DSetId, HSetId, NodeId, TheoryId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk, RULE_DEDUCT_ANTISYM, RULE_REFL
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_snapshots import TheoremIdentity, _snapshot
from judgment_shell.ws_session import Session
from judgment_store import Library, StoreErrorKind
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_NONE
from judgment_store._library_files import _file_hash
from store.support.session import commit


def _files(path: String) raises -> List[String]:
    # Every manifest and partition file with its bytes' hash: `dir/name=hash`, and CURRENT's contents.
    var out = List[String]()
    for dir in ["manifests", "parts"]:
        var names = listdir(String(path, "/", dir))
        sort(names)
        for name in names:
            with open(String(path, "/", dir, "/", name), "r") as f:
                var data = f.read_bytes()
                out.append(String(dir, "/", name, "=", _file_hash(Span(data))))
    with open(String(path, "/CURRENT"), "r") as f:
        out.append(String("CURRENT=", f.read()))
    return out^


def _same_files(before: List[String], after: List[String], what: String) raises:
    assert_equal(len(before), len(after), String(what, ": the same files"))
    for i in range(len(before)):
        assert_equal(before[i], after[i], what)


def _same_prefix(before: List[String], after: List[String], what: String) raises:
    # Every file listed before is still there with the same bytes (a publication adds files; CURRENT moves).
    for entry in before:
        if entry.startswith("CURRENT="):
            continue
        assert_true(entry in after, String(what, ": ", entry))


def _named(path: String) raises:
    # Each file's bytes hash to its name (ST7.1).
    for entry in _files(path):
        if entry.startswith("CURRENT="):
            continue
        var parts = entry.split("=")
        var name = String(parts[0])
        var stem = String(name.split("/")[1].split(".")[0])
        assert_equal(stem, String(parts[1]), String("the bytes of ", name, " hash to its name"))


def _core_session() raises -> Session:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    _ = bank.submit(tv^.take())
    var cv = bank.check_view()
    var verdict = check_dag_chunk(DagCheckView(cv), Chunk(bank.watermark(), top), Budget(UInt64.MAX), ts)
    _ = bank.submit(rows_verdict(cv, verdict))
    var view = w[].view()
    return Session._over(bank, view, 0, view.top())


def test_snapshot_round_trip() raises:
    var dir = mkdtemp()
    var path = String(dir, "/lib")
    var created = Library.create(path, "none")
    # v1: a session theorem over the bare core.
    var session = _core_session()
    var true_ = UInt64(session._state[].engine.w[].view().core().true_)
    var refl = commit(session, RULE_REFL, [true_])
    var thm = session.prove("snap.true_refl", commit(session, RULE_DEDUCT_ANTISYM, [refl, refl]))
    var change = created.change()
    change.add(session.export(thm, "snap.true_refl"))
    _ = change.publish()
    var v1 = Library.open(path)
    var before = _files(path)
    _named(path)
    # The version as a snapshot: loaded, rechecked, and no file written.
    var b = Budget(UInt64.MAX)
    var snap = v1.snapshot(b, workers=2)
    assert_equal(snap.profile(), PROFILE_NONE, "no profile")
    _same_files(before, _files(path), "a snapshot writes no file")
    var d = Session.open(snap)
    var fact = d.import_fact("snap.true_refl")
    assert_equal(fact.format(), "⊢ (True = True) = (True = True)", "the library's theorem, by name")
    # T2 from T1: ⊢ True = True by eq_mp of the library's (True = True) = (True = True) and refl True. Its proof
    # cites the library's theorem, which the snapshot holds as an import from v1: it is exported citing it by
    # identity, added and published as v2.
    var t2 = d.prove_step("snap.from_t1", d.eq_mp(d.cite(fact), d.refl(d.true_())))
    assert_equal(t2.format(), "⊢ True = True", "T2 from T1")
    var export = d.export(t2, "snap.from_t1")
    assert_equal(len(export.imports), 1, "one import: T1's declaration")
    assert_true(export.imports[0].version == TheoremIdentity(v1.version().bytes.copy()), "imported from v1")
    var next = v1.change()
    next.add(export^)
    _ = next.publish()
    _same_prefix(before, _files(path), "publishing v2 keeps v1's files")
    var v2 = Library.open(path)
    assert_true(Bool(v2.find("snap.from_t1")), "v2 names T2")
    var middle = _files(path)
    _named(path)
    # v2 reloaded: rechecked whole, and as a snapshot holding both theorems; neither writes a file.
    var report = v2.recheck(b, workers=2)
    assert_true(report.version == v2.version() and report.exports == 2, String("v2 rechecks whole: ", report))
    var snap2 = v2.snapshot(b)
    _same_files(middle, _files(path), "the recheck and the second snapshot write no file")
    var d2 = Session.open(snap2)
    assert_equal(d2.import_fact("snap.from_t1").format(), "⊢ True = True", "v2's theorem")
    assert_equal(d2.import_fact("snap.true_refl").format(), "⊢ (True = True) = (True = True)", "and v1's")
    # The first version still loads as itself.
    var d1 = Session.open(Library.open(path, v1.version()).snapshot(b))
    var missing = False
    try:
        _ = d1.import_fact("snap.from_t1")
    except e:
        missing = "NO_MATCH" in String(e)
    assert_true(missing, "v1 has no T2")


def test_alias_capture() raises:
    # A sealed session's theorem named as a library theorem is named does not capture that name: the library's name
    # resolves to its declaration first (S4's review of S-a).
    var dir = mkdtemp()
    var path = String(dir, "/lib")
    var created = Library.create(path, "none")
    var session = _core_session()
    var true_ = UInt64(session._state[].engine.w[].view().core().true_)
    var refl = commit(session, RULE_REFL, [true_])
    var thm = session.prove("cap.true_refl", commit(session, RULE_DEDUCT_ANTISYM, [refl, refl]))
    var change = created.change()
    change.add(session.export(thm, "cap.true_refl"))
    _ = change.publish()
    var b = Budget(UInt64.MAX)
    var d = Session.open(Library.open(path).snapshot(b))
    var t = UInt64(d._state[].engine.w[].view().core().true_)
    _ = d.prove("cap.true_refl", commit(d, RULE_REFL, [t]))
    var sealed_snapshot = d.seal()
    var sealed = Session.open(sealed_snapshot)
    assert_equal(sealed.import_fact("cap.true_refl").format(), "⊢ (True = True) = (True = True)",
                 "the library's name still names the library's theorem")
    # The same for its canonical name.
    var canonical = String("judgment.stmt.", Library.open(path).find("cap.true_refl").value().sid)
    var again = Session.open(sealed_snapshot)
    var t2 = UInt64(again._state[].engine.w[].view().core().true_)
    _ = again.prove(canonical, commit(again, RULE_REFL, [t2]))
    var resealed = Session.open(again.seal())
    assert_equal(resealed.import_fact(canonical).format(), "⊢ (True = True) = (True = True)",
                 "the canonical name still names the library's theorem")
    # A missing partition is reported as what it is, not as a kernel failure.
    var parts = listdir(String(path, "/parts"))
    remove(String(path, "/parts/", parts[0]))
    var kind = Optional[StoreErrorKind]()
    try:
        _ = Library.open(path).snapshot(b)
    except e:
        kind = e.kind
    assert_true(Bool(kind) and kind.value() != StoreErrorKind.KERNEL, "a missing partition keeps its kind")


def test_withdrawn_import() raises:
    # An export citing a declaration the base has since withdrawn is refused at add (S4's review of S-a): T2 is proved
    # from T1 over v1's snapshot, then T1 is withdrawn (nothing cites it yet) as v2, and T2's export over v2 is
    # refused, nothing published.
    var dir = mkdtemp()
    var path = String(dir, "/lib")
    var created = Library.create(path, "none")
    var session = _core_session()
    var true_ = UInt64(session._state[].engine.w[].view().core().true_)
    var refl = commit(session, RULE_REFL, [true_])
    var thm = session.prove("wd.t1", commit(session, RULE_DEDUCT_ANTISYM, [refl, refl]))
    var change = created.change()
    change.add(session.export(thm, "wd.t1"))
    _ = change.publish()
    var v1 = Library.open(path)
    var b = Budget(UInt64.MAX)
    var d = Session.open(v1.snapshot(b))
    var t2 = d.prove_step("wd.t2", d.eq_mp(d.cite(d.import_fact("wd.t1")), d.refl(d.true_())))
    var export = d.export(t2, "wd.t2")
    var withdraw = v1.change()
    withdraw.withdraw("wd.t1")
    _ = withdraw.publish()
    var v2 = Library.open(path)
    var late = v2.change()
    var kind = Optional[StoreErrorKind]()
    try:
        late.add(export^)
        _ = late.publish()
    except e:
        kind = e.kind
    assert_true(Bool(kind) and kind.value() == StoreErrorKind.MISSING_DEPENDENCY, "a withdrawn import is refused")
    assert_true(Library.open(path).version() == v2.version(), "nothing published")


def test_unresolved_name() raises:
    # A name the snapshot gives a statement import_fact cannot take is refused with its reason, not NO_MATCH.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    _ = bank.submit(tv^.take())
    var cv = bank.check_view()
    var verdict = check_dag_chunk(DagCheckView(cv), Chunk(bank.watermark(), top), Budget(UInt64.MAX), ts)
    _ = bank.submit(rows_verdict(cv, verdict))
    var core_end = UInt64(bank.committed())
    var unresolved = Dict[String, String]()
    unresolved["lib.abs_rep"] = "names part 3 of a type definition"
    # An import inside the core (or the profile) is refused: those are cited by id and position, never as imports.
    var below = False
    var core_imports = Dict[Int, TheoremIdentity]()
    core_imports[0] = TheoremIdentity(Array[UInt8, 32](fill=7))
    var bank2 = DagBank()
    var w2 = ArcPointer(bank2.writer())
    _ = core_prefix(w2[], b)
    var dv2 = w2[].view()
    var top2 = dv2.top()
    var tv2 = check_theory(dv2, dv2.theory_mark(), top2, Budget(UInt64.MAX), ts)
    _ = bank2.submit(tv2^.take())
    var cv2 = bank2.check_view()
    var verdict2 = check_dag_chunk(DagCheckView(cv2), Chunk(bank2.watermark(), top2), Budget(UInt64.MAX), ts)
    _ = bank2.submit(rows_verdict(cv2, verdict2))
    try:
        _ = _snapshot(bank2^, w2, 0, UInt64(top2), None, Dict[String, UInt32](), Dict[String, String](),
                      core_imports^, Optional(TheoremIdentity(Array[UInt8, 32](fill=9))))
    except e:
        below = e.kind == LibErrorKind.KERNEL and "past its core and profile" in String(e)
    assert_true(below, "an import inside the core is refused")
    var d = Session.open(_snapshot(bank^, w, 0, core_end, None, Dict[String, UInt32](), unresolved^))
    var refused = False
    try:
        _ = d.import_fact("lib.abs_rep")
    except e:
        refused = e.kind == LibErrorKind.UNSUPPORTED and "part 3" in String(e)
    assert_true(refused, "an unresolved name is refused with its reason")


def test_snapshot_profile() raises:
    var dir = mkdtemp()
    var path = String(dir, "/classical")
    var lib = Library.create(path, "classical")
    var before = _files(path)
    var b = Budget(UInt64.MAX)
    var snap = lib.snapshot(b)
    assert_equal(snap.profile(), PROFILE_CLASSICAL, "the classical profile")
    _same_files(before, _files(path), "a snapshot writes no file")
    _ = Session.open(snap)


def main() raises:
    test_snapshot_round_trip()
    test_alias_capture()
    test_withdrawn_import()
    test_unresolved_name()
    test_snapshot_profile()
    print("test_library_snapshot: ok")
