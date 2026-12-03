"""Gate R2 (X6.3): the Scalar profile, its polynomial theory and its lemma library, published with `judgment_store`,
reloaded and rechecked.

The library is built as `build_scalar`, `build_scalar_poly` and `build_library` build it, and its sealed snapshot is
published over the `none` profile with `LibraryChange.add_snapshot`. The test reopens the version and checks:

1. **The profile snapshot.** `Library.profile_snapshot` is the logic core alone: no Scalar declaration is in it.
2. **A full load, every row rechecked.** `Library.recheck` loads the whole version into a fresh bank and checks every
   row. It has every declaration of the build past the core, and they are, in order, by `judgment_store`'s
   identities, those of a second, fresh build published to another library, whose version is the same.
3. **Statements and proofs.** In a session over `Library.snapshot`, every axiom, definition and theorem of the build's
   catalog, found by its name (normalized when it is not a theorem name, as `scalar.G1` is `scalar.g1`), has the
   build's statement and rests on as many axioms (`Fact.axioms`). The version's
   axioms are exactly the 32 of the classical foundation (4), the profile (G1–G7, 8) and the polynomial theory (P-4,
   20), and every theorem is a library `Proven`, its proof kept.
4. **Groups and bundles (X6.1, X6.2).** Every theorem of every index group, and every law of the three validated law
   bundles, is a fact of the loaded version with the build's statement.

After the load, Scalar's axioms are library axioms, not `PROFILE_AXIOM` (Definition E-1): a provenance label is not
evidence, so a load does not restore it. The test does not depend on dependency classes.

It prints the bundle's size and its load time; they are measurements, not bounds.
"""
from std.collections import Dict
from std.os import listdir
from std.os.path import getsize
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true
from std.time import perf_counter_ns

from termbank import Budget
from termbank.dag import T_DECL
from judgment_shell import Fact, Session, snapshot_rows, valid_theorem_name
from judgment_shell.errors import LibErrorKind
from judgment_store import Identity, Library, normalized_theorem_name
from scalar import ScalarLibrary, build_library, build_scalar, build_scalar_poly
from store.support.library_fs import remove_tree


def _build() raises -> ScalarLibrary:
    var budget = Budget(UInt64(1) << 40)
    var profile = build_scalar(budget)
    var poly = build_scalar_poly(profile, budget)
    return build_library(profile, budget, poly^)


def _publish(library: ScalarLibrary, path: String, mut budget: Budget) raises -> Identity:
    var change = Library.create(path, "none").change()
    change.add_snapshot(library.snapshot, "judgment|scalar|x6|gate_r2", budget)
    return change.publish()


def _bytes(path: String) raises -> Int:
    var total = 0
    for name in listdir(String(path, "/parts")):
        total += getsize(String(path, "/parts/", name))
    return total


def _same_fact(built: Session, loaded: Session, name: String) raises:
    # The loaded fact is found by the build's name, or by its normalized form when that is not a theorem name. A
    # library names its axioms canonically (`judgment.stmt.<sid>`), so the axioms a theorem rests on are compared by
    # number; which they are is fixed by the identities of check 2.
    var a = built.import_fact(name)
    var alias = Optional(name) if valid_theorem_name(name) else normalized_theorem_name(name)
    var b: Fact
    try:
        b = loaded.import_fact(name)
    except:
        b = loaded.import_fact(alias.value())
    assert_equal(b.statement().format(), a.statement().format(), String("the statement of ", name))
    assert_equal(len(b.axioms()), len(a.axioms()), String("the axioms of ", name))


def run() raises:
    var library = _build()
    assert_true(library.has_polynomials())
    var lib_thms = library.theorems()
    assert_true(len(lib_thms) > 350, "library exposes profile + library + polynomial theorems")
    var lib_groups = library.groups()
    assert_equal(len(lib_groups), 9)
    var total_grouped = 0
    for g in lib_groups:
        total_grouped += len(library.group_theorems(g))
    assert_equal(total_grouped, len(lib_thms), "every library theorem belongs to exactly one group")
    var dir = mkdtemp()
    var path = String(dir, "/scalar")
    var budget = Budget(UInt64(1) << 42)
    var version = _publish(library, path, budget)
    var published = Library.open(path)
    assert_true(published.version() == version)
    print("gate R2: published ", _bytes(path), " bytes of partitions")

    # 1. The profile snapshot: the logic core, without Scalar's declarations.
    var profile = Session.open(published.profile_snapshot(budget), UInt64(1) << 30)
    var absent = False
    try:
        _ = profile.import_fact("scalar.G1")
    except e:
        absent = e.kind == LibErrorKind.NO_MATCH
    assert_true(absent, "the profile snapshot holds no Scalar declaration")

    # 2. The whole version, every row rechecked, against a fresh build's identities.
    var start = perf_counter_ns()
    var report = published.recheck(budget)
    var elapsed = perf_counter_ns() - start
    var rows = snapshot_rows(library.snapshot)
    var own = Int(rows.view.counts_at(rows.view.top())[T_DECL]) - Int(rows.profile_end)
    assert_equal(len(report.declarations), own, "every declaration of the build past the core")
    var fresh_path = String(dir, "/fresh")
    var fresh_version = _publish(_build(), fresh_path, budget)
    assert_true(fresh_version == version, "a fresh build publishes the same version")
    var fresh = Library.open(fresh_path).recheck(budget)
    assert_equal(len(fresh.declarations), len(report.declarations))
    for i in range(len(fresh.declarations)):
        assert_true(report.declarations[i] == fresh.declarations[i], String("declaration ", i, " is the fresh build's"))
    print("gate R2: ", report.rows, " rows and ", own, " declarations rechecked in ", elapsed // 1_000_000, " ms")

    # 3. Statements, axioms and proofs.
    var built = Session.open(library.snapshot, UInt64(1) << 32)
    var loaded = Session.open(published.snapshot(budget), UInt64(1) << 32)
    var names = Dict[Int, String]()
    var facts = 0
    for entry in library._declarations:
        names[Int(entry.decl)] = entry.name
        var has_fact = True
        try:
            _ = built.import_fact(entry.name)
        except e:
            assert_equal(e.kind, LibErrorKind.NO_MATCH, "only types, constants and unnamed rows have no fact")
            has_fact = False
        if has_fact:
            _same_fact(built, loaded, entry.name)
            facts += 1
    var axioms = 0
    var theorems = 0
    for info in published.theorems():
        if info.kind == "axiom":
            axioms += 1
        elif info.kind == "theorem":
            theorems += 1
    assert_equal(axioms, 32, "the classical foundation's 4, G1-G7's 8 and P-4's 20")
    assert_true(theorems > 0)
    print("gate R2: ", facts, " facts with their statements and axioms; ", axioms, " axioms, ", theorems, " theorems")

    # 4. The index groups and the law bundles.
    var index_budget = Budget(UInt64(1) << 40)
    var index = library.index(built, index_budget)
    var by_id = Dict[Int, String]()
    for entry in index.by_name:
        by_id[entry[1].index] = entry[0]
    var members = 0
    for group in index.groups:
        for id in group[1]:
            _same_fact(built, loaded, by_id[id.index])
            members += 1
    assert_equal(len(index.bundles), 3, "CommutativeRing, OrderedField and PolynomialEvaluation")
    var laws = 0
    for bundle in index.bundles:
        for law in bundle.laws:
            _same_fact(built, loaded, names[Int(law[1].declaration())])
            laws += 1
    print("gate R2: ", len(index.groups), " groups (", members, " theorems) and ", laws, " bundle laws reloaded")
    remove_tree(dir)
    print("test_store_scalar_library: ok")


def main() raises:
    run()
