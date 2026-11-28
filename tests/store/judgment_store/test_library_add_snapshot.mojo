"""`LibraryChange.add_snapshot` (ST7.4): a sealed snapshot's declarations published as a library version.

1. **Round trip.** A snapshot over the logic core holds a type, constants, axioms (one a profile axiom), an ACU
   operator, a literal kind, a definition and a theorem. Added to a library created over `none` and published, the
   version's declarations, as `recheck` reports them, are the snapshot's past the core, in commit order: those before
   the first axiom with the identities their ST1.4 bytes have in the snapshot (computed here from the snapshot's own
   rows, independently of the writer), and every one the same when the snapshot is published to a second library,
   whose version is the same. A library writes axioms and theorems under their statements' canonical names, so their
   identities are the library's. `snapshot` loads them, every row checked, and each fact has the snapshot's
   statement under the snapshot's name. The theorem is found by its name. The profile axiom is a library axiom after the load, not `PROFILE_AXIOM` (Definition E-1).
2. **Refusals, atomically (G9).** A snapshot with axioms but no source, one over another profile than the library's,
   one with nothing past the core, a budget too small, a snapshot of a loaded library version (it holds the
   version's declarations), a change that already holds a snapshot or anything else, and a base version with
   declarations of its own are refused with their kinds. Each refusal leaves the library's files, `CURRENT`, the
   change and the caller's budget unchanged; a later call succeeds.
"""
from std.os import listdir
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_PROVEN, DeclId, T_DECL
from judgment_core import LiteralImpl
from judgment_shell import SnapshotRows, snapshot_rows
from judgment_shell.dependency_class import DependencyClass
from judgment_shell._ws_handles import Fact
from judgment_shell._ws_snapshots import Snapshot
from judgment_shell.ws_session import Session
from judgment_store import Identity, Library, LibraryChange, StoreErrorKind
from judgment_store._identity_types import identity
from judgment_store._st9_decls import _DeclIds, _dag_declaration_bytes, _key_scratch
from judgment_store._st9_loader import _st9_core_refs
from library.judgment_shell.ws_literal_fixture import _Int, _binds
from library.judgment_shell.ws_session_fixture import _core
from store.support.library_fs import remove_tree


def _files(path: String) raises -> List[String]:
    var out = List[String]()
    for name in listdir(path):
        out.append(name)
        if name == "manifests" or name == "parts":
            for inner in listdir(String(path, "/", name)):
                out.append(String(name, "/", inner))
    sort(out)
    return out^


def _class(fact: Fact) raises -> DependencyClass:
    for dependency in fact.dependencies():
        if dependency.declaration == fact.declaration():
            return dependency.cls
    raise Error("the fact's declaration is not among its dependencies")


def _snapshot() raises -> Snapshot:
    # Every kind the session makes that Scalar's profile holds: a type, constants, axioms, a profile axiom, two ACU
    # operators, a literal kind, a definition and a theorem.
    var z = _Int(Session.open(_core(), 100_000_000))
    var laws = z.literal_laws()
    var add = z.acu_laws(z.add, z.zero, "add")
    var mul = z.acu_laws(z.mul, z.one, "mul")
    _ = z.d.acu_operator(z.add, z.zero, add[0], add[1], add[2])
    _ = z.d.acu_operator(z.mul, z.one, mul[0], mul[1], mul[2])
    _ = z.d.literal_kind("integers", LiteralImpl.EXACT_INTEGER, z.t, None, _binds(z), laws)
    _ = z.d.profile_axiom("int.principle", z.d.true_())
    _ = z.d.define("int.two", z.add(z.one, z.one))
    _ = z.d.prove_step("int.add_comm_again", z.d.cite(add[1]))
    return z.d.seal()


def _own_identities(rows: SnapshotRows) raises -> List[Identity]:
    # The identities of the snapshot's declarations past the core: ST1.4 bytes read from the snapshot's own view.
    var view = rows.view.copy()
    var ids = _DeclIds()
    for item in _st9_core_refs(view).refs.items():
        ids.set(item.value, item.key)
    var keys = _key_scratch()
    var budget = Budget(UInt64.MAX)
    var out = List[Identity]()
    for d in range(Int(rows.profile_end), Int(view.counts_at(view.top())[T_DECL])):
        var id = identity(_dag_declaration_bytes(view, DeclId(UInt32(d)), ids, keys, budget))
        ids.set(UInt32(d), id)
        out.append(id)
    return out^


def _refused(mut change: LibraryChange, snapshot: Snapshot, source: String, mut budget: Budget,
             path: String) raises -> StoreErrorKind:
    # The refusal's kind; the files, CURRENT, the change and the budget are what they were.
    var files = _files(path)
    var current = Library.open(path).version()
    var remaining = budget.remaining
    var kind = StoreErrorKind.IO
    var refused = False
    try:
        change.add_snapshot(snapshot, source, budget)
    except e:
        kind = e.kind
        refused = True
    assert_true(refused, "refused")
    assert_true(_files(path) == files, "no file of the library changed")
    assert_true(Library.open(path).version() == current, "CURRENT is unchanged")
    assert_equal(budget.remaining, remaining, "the budget is unchanged")
    assert_true(not change.snapshot, "the change holds no snapshot")
    return kind


def run() raises:
    var dir = mkdtemp()
    var path = String(dir, "/lib")
    var library = Library.create(path, "none")
    var snapshot = _snapshot()
    var rows = snapshot_rows(snapshot)
    var expected = _own_identities(rows)
    assert_true(len(expected) > 20, "the snapshot declares past the core")

    # 2. Refusals, each leaving everything as it was.
    var budget = Budget(UInt64(1) << 40)
    var change = library.change()
    assert_true(_refused(change, snapshot, "", budget, path) == StoreErrorKind.LIBRARY, "axioms need a source")
    var other = Library.create(String(dir, "/classical"), "classical")
    var other_change = other.change()
    assert_true(_refused(other_change, snapshot, "test", budget, String(dir, "/classical")) == StoreErrorKind.LIBRARY,
                "a snapshot over another profile")
    assert_true(_refused(change, _core(), "test", budget, path) == StoreErrorKind.LIBRARY, "nothing past the core")
    var small = Budget(1000)
    assert_true(_refused(change, snapshot, "test", small, path) == StoreErrorKind.LIMIT, "a budget too small")
    print("add_snapshot: refusals leave the library, the change and the budget unchanged")

    # 1. The round trip.
    var before = budget.remaining
    change.add_snapshot(snapshot, "test|1|store|add_snapshot", budget)
    assert_true(budget.remaining < before, "the transcription is charged")
    var kind = StoreErrorKind.IO
    try:
        change.add_snapshot(snapshot, "test", budget)
    except e:
        kind = e.kind
    assert_true(kind == StoreErrorKind.CONFLICT, "one snapshot per change")
    kind = StoreErrorKind.IO
    try:
        change.withdraw("int.add_comm_again")
    except e:
        kind = e.kind
    assert_true(kind == StoreErrorKind.CONFLICT, "a change adding a snapshot holds nothing else")
    var version = change.publish()
    var published = Library.open(path)
    assert_true(published.version() == version, "the new version is CURRENT")
    var whole = Budget(UInt64(1) << 40)
    var report = published.recheck(whole)
    assert_equal(len(report.declarations), len(expected), "every declaration past the core")
    # A library writes each axiom and theorem under its statement's canonical name, so from the first of them on the
    # identities are the library's; before it they are the snapshot's own.
    var renamed = 0
    while rows.view.decl_kind(DeclId(rows.profile_end + UInt32(renamed))) != DECL_AXIOM and \
            rows.view.decl_kind(DeclId(rows.profile_end + UInt32(renamed))) != DECL_PROVEN:
        renamed += 1
    assert_true(renamed >= 8, "the type and the constants come first")
    for i in range(renamed):
        assert_true(report.declarations[i] == expected[i], String("declaration ", i, " keeps its identity"))
    # The same snapshot published to another library gives the same declarations and the same version (G1).
    var twin_path = String(dir, "/twin")
    var twin = Library.create(twin_path, "none").change()
    twin.add_snapshot(snapshot, "test|1|store|add_snapshot", budget)
    var twin_version = twin.publish()
    assert_true(twin_version == version, "the same version identity")
    var twin_report = Library.open(twin_path).recheck(whole)
    assert_equal(len(twin_report.declarations), len(report.declarations))
    for i in range(len(report.declarations)):
        assert_true(twin_report.declarations[i] == report.declarations[i], String("declaration ", i, " is the same"))
    assert_true(Bool(published.find("int.add_comm_again")), "the theorem is found by its name")
    var loaded = Session.open(published.snapshot(whole), UInt64(1) << 30)
    var original = Session.open(snapshot, UInt64(1) << 30)
    for name in ["add.assoc", "add.comm", "int.law0", "int.principle", "int.two", "int.add_comm_again"]:
        var a = loaded.import_fact(name)
        var b = original.import_fact(name)
        assert_equal(a.statement().format(), b.statement().format(), String("the statement of ", name))
        assert_equal(len(a.axioms()), len(b.axioms()), String("the axioms of ", name))
    assert_true(_class(original.import_fact("int.principle")) == DependencyClass.PROFILE_AXIOM, "in the snapshot")
    assert_true(_class(loaded.import_fact("int.principle")) != DependencyClass.PROFILE_AXIOM,
                "after the load a library axiom: a provenance label is not restored")
    print("add_snapshot: ", len(expected), " declarations published, loaded and rechecked with their identities")

    # A loaded version's snapshot holds its declarations; a base with declarations takes no snapshot.
    var next = published.change()
    assert_true(_refused(next, published.snapshot(whole), "test", budget, path) == StoreErrorKind.LIBRARY,
                "a loaded library's snapshot")
    assert_true(_refused(next, snapshot, "test", budget, path) == StoreErrorKind.LIBRARY, "a base with declarations")
    remove_tree(dir)
    print("test_library_add_snapshot: ok")


def main() raises:
    run()
