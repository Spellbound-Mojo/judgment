"""`Library.profile_snapshot` (P5.2, user decision): the library's profile alone, sealed, under the caller's budget.

1. **The profile.** Over an `isabelle` library and a `classical` one, the snapshot carries the manifest's profile and
   the profile's marker, and a session opened over it reaches the profile's own declarations (the Isabelle profile's
   class `HOL.type`) and none of the library's. The profile's axioms, the four classical principles, are
   `PROFILE_AXIOM` there (Definition E-1), in `Library.snapshot`'s session too; an axiom the session declares is not.
2. **Charged (G3).** Building the profile charges the budget; the same version charges the same work every time (G1).
3. **LIMIT, atomically (G9).** A budget too small for the profile is refused with `LIMIT`; the library's files and
   `CURRENT` are unchanged, and a later call with enough budget succeeds and charges what the first successful one
   did.
4. **Statements line up.** Over the committed judgment_mathlib fixture (an `isabelle` library whose three roots it records as
   `axiom` statements), each statement the library itself provides (every kind but `profile`), imported
   statement-only into a session over `profile_snapshot`, has the statement, as authored, and the axioms that it has
   in a session over `Library.snapshot`, the version loaded in full.
"""
from std.os import listdir
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_shell.dependency_class import DependencyClass
from judgment_shell._ws_handles import Fact
from judgment_shell.ws_session import Session
from judgment_store import Identity, Library, StoreErrorKind
from judgment_store._isabelle_foundation_build import PROFILE_CLASSICAL, PROFILE_ISABELLE
from store.support.library_fs import remove_tree
from judgment_mathlib.fixtures.dag_judgment_mathlib import FIXTURE_LIBRARY, FIXTURE_VERSION


def _files(path: String) raises -> List[String]:
    var out = List[String]()
    for name in listdir(path):
        out.append(name)
        if name == "manifests" or name == "parts":
            for inner in listdir(String(path, "/", name)):
                out.append(String(name, "/", inner))
    sort(out)
    return out^


def _spent(library: Library) raises -> UInt64:
    var budget = Budget(UInt64(1) << 40)
    var before = budget.remaining
    _ = library.profile_snapshot(budget)
    return before - budget.remaining


def _class(fact: Fact) raises -> DependencyClass:
    # The class of the fact's own declaration among its dependencies (an axiom assumes itself).
    for dependency in fact.dependencies():
        if dependency.declaration == fact.declaration():
            return dependency.cls
    raise Error("the fact's declaration is not among its dependencies")


def _classical_principles(d: Session, what: String) raises:
    for name in ["classical.excluded_middle", "classical.funext", "classical.choice", "classical.infinity"]:
        assert_true(_class(d.import_fact(name)) == DependencyClass.PROFILE_AXIOM, String(name, " in ", what))


def run() raises:
    var dir = mkdtemp()
    var isabelle = Library.create(String(dir, "/isabelle"), "isabelle")
    var classical = Library.create(String(dir, "/classical"), "classical")

    # 1. The profile, and nothing of the library's own.
    var budget = Budget(UInt64(1) << 40)
    var snapshot = isabelle.profile_snapshot(budget)
    assert_equal(snapshot.profile(), PROFILE_ISABELLE)
    var session = Session.open(snapshot, UInt64(1) << 30)
    _ = session.import_class("HOL.type")
    _classical_principles(session, "the isabelle profile")
    var own = session.axiom("user.own", session.true_())
    assert_true(_class(own) == DependencyClass.UNCLASSIFIED, "an axiom the session declares")
    var other = classical.profile_snapshot(budget)
    assert_equal(other.profile(), PROFILE_CLASSICAL)
    _classical_principles(Session.open(other, UInt64(1) << 30), "the classical profile")
    var refused = False
    try:
        _ = Session.open(other, UInt64(1) << 30).import_class("HOL.type")
    except:
        refused = True
    assert_true(refused, "the classical profile has no HOL.type")
    print("profile snapshot: the manifest's profile, alone, for a session to open over")

    # 2. Charged, and the same every time.
    var cost = _spent(isabelle)
    assert_true(cost > 0, "building the profile is charged")
    assert_equal(_spent(isabelle), cost, "the same work every time")

    # 3. LIMIT with a budget one unit short; nothing changes; enough budget then succeeds.
    var path = String(dir, "/isabelle")
    var files = _files(path)
    var short = Budget(cost - 1)
    var kind = StoreErrorKind.KERNEL
    try:
        _ = isabelle.profile_snapshot(short)
    except e:
        kind = e.kind
    assert_true(kind == StoreErrorKind.LIMIT, "a budget too small is refused with LIMIT")
    assert_true(_files(path) == files, "no file of the library changed")
    assert_true(Library.open(path).version() == isabelle.version(), "CURRENT is unchanged")
    assert_equal(_spent(isabelle), cost, "a later call charges what it did before")
    remove_tree(dir)
    print("profile snapshot: charged, deterministic, and refused atomically with LIMIT")

    # 4. A statement-only import over the profile matches the full version's theorem.
    var library = Library.open(FIXTURE_LIBRARY, Optional(Identity.from_hex(FIXTURE_VERSION)))
    var names = List[String]()
    for info in library.theorems():
        if info.kind != "profile":  # a profile statement's provider is the profile, not the library
            names.append(info.name)
    assert_equal(len(names), 3, "the fixture provides its three roots")
    var whole = Budget(UInt64.MAX)
    var full = Session.open(library.snapshot(whole), UInt64(1) << 30)
    _classical_principles(full, "the version loaded in full")
    var profiled = Session.open(library.profile_snapshot(whole), UInt64(1) << 30)
    var imported = profiled.import_theorems[Library](library, names)
    assert_equal(len(imported), len(names))
    for i in range(len(names)):
        var loaded = full.import_fact(names[i])
        assert_equal(imported[i].format(), loaded.format(), String("the statement of ", names[i]))
        assert_true(imported[i].axioms() == loaded.axioms(), String("the axioms of ", names[i]))
    print("profile snapshot: ", len(names), " theorems imported statement-only match the full version's")
    print("test_library_profile_snapshot: ok")


def main() raises:
    run()
