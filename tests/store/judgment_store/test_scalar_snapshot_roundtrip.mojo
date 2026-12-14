"""Round-trip persistence and rechecking of Scalar, polynomial, and classical snapshots via `LibraryChange.add_snapshot`.

1. **Exact arithmetic + polynomial + custom definition (`scalar.abs`).**
   Builds `build_scalar(budget, ProfileLevel.EXACT_ARITHMETIC)` -> `build_scalar_poly(profile, budget)`, defines
   `scalar.abs` on top, seals, publishes into `Library.create(path, "none")`, reopens, rechecks and loads with
   `workers=4`, and verifies:
   - `scalar.Scalar`, `scalar.plus`, `scalar.times`, `scalar.poly.peval`, `scalar.zero`, `scalar.one`, `scalar.abs`
     resolve cleanly;
   - `classical.funext` and `classical.choice` preserve their statements and alias type-variable names;
   - ACU operators (`acu_operators`) and literal kinds (`scalar.rationals`, `scalar.poly.polynomials`) are preserved;
   - exact rational literal folding, ACU reflexivity (`x + (y + 1) = (1 + x) + y`), and `definition_equation` work
     identically on the loaded session.
2. **Foundation and classical snapshots.**
   Round-trips `build_scalar(budget, ProfileLevel.FOUNDATION)` and a standalone `_dag_build_classical` snapshot.
3. **Rule L1 preserved for polymorphic axioms.**
   A snapshot declaring two polymorphic axioms whose statements differ only by type-variable renaming (`a` vs `b`) is
   still refused with `StoreErrorKind.LIBRARY`.
"""
from apn_mojo import Integer, Rational
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from judgment_core import LiteralValue
from judgment_shell import Session, acu_operators, forall, lambda_
from judgment_store import Library, StoreErrorKind
from library.judgment_shell.ws_session_fixture import _core
from scalar import ProfileLevel, build_scalar, build_scalar_poly
from scalar._dag_classical import _dag_build_classical
from store.support.library_fs import remove_tree


def _test_exact_poly_abs(dir: String) raises:
    var build_budget = Budget(UInt64(1) << 40)
    var profile = build_scalar(build_budget, ProfileLevel.EXACT_ARITHMETIC)
    var poly = build_scalar_poly(profile, build_budget)

    # Seal a custom definition `scalar.abs` on top of the polynomial snapshot.
    var ext = Session.open(poly.snapshot, work=UInt64(1) << 30)
    var scalar_ty = ext.import_type("scalar.Scalar")
    var ite = ext.import_symbol("scalar.ite", [scalar_ty])
    var lt = ext.import_symbol("scalar.lt")
    var zero = ext.import_symbol("scalar.zero")
    var neg = ext.import_symbol("scalar.neg")
    var x = ext.bound_var("abs.x", scalar_ty)
    _ = ext.define("scalar.abs", lambda_(x, ite(lt(x, zero), neg(x), x)))
    var snap = ext.seal()

    # Publish into a fresh library over `none`.
    var path = String(dir, "/scalar_exact_poly")
    var lib = Library.create(path, "none")
    var budget = Budget(UInt64(1) << 42)
    var change = lib.change()
    change.add_snapshot(snap, "scalar_exact_poly", budget)
    var version = change.publish()

    # Reopen, verify manifest lookup and full recheck, and load with workers=4.
    var reopened = Library.open(path)
    assert_true(reopened.version() == version, "published version is CURRENT")
    assert_true(Bool(reopened.find("classical.funext")), "classical.funext indexed")
    assert_true(Bool(reopened.find("classical.choice")), "classical.choice indexed")
    assert_true(Bool(reopened.find("scalar.g1")), "scalar.g1 indexed")
    assert_true(Bool(reopened.find("scalar.plus_comm")), "scalar.plus_comm indexed")
    assert_true(Bool(reopened.find("scalar.abs")), "scalar.abs indexed")

    var report = reopened.recheck(budget, workers=4)
    assert_true(report.rows > 0, "recheck verified rows")
    assert_true(len(report.declarations) > 50, "recheck verified Scalar + poly + abs declarations")

    var loaded_snap = reopened.snapshot(budget, workers=4)
    var original = Session.open(snap, work=UInt64(1) << 30)
    var loaded = Session.open(loaded_snap, work=UInt64(1) << 30)

    # Core Scalar, polynomial, and custom symbols resolve cleanly.
    var loaded_scalar = loaded.import_type("scalar.Scalar")
    var plus = loaded.import_symbol("scalar.plus")
    var times = loaded.import_symbol("scalar.times")
    _ = loaded.import_symbol("scalar.poly.peval")
    var loaded_zero = loaded.import_symbol("scalar.zero")
    var loaded_one = loaded.import_symbol("scalar.one")
    var abs_sym = loaded.import_symbol("scalar.abs")
    _ = loaded.definition_equation(abs_sym)

    # Polymorphic classical axioms and Scalar theorems match original statements verbatim.
    for name in ["classical.excluded_middle", "classical.funext", "classical.choice", "classical.infinity",
                 "scalar.ite_true", "scalar.plus_comm", "scalar.times_comm", "scalar.abs"]:
        var a = original.import_fact(name)
        var b = loaded.import_fact(name)
        assert_equal(b.statement().format(), a.statement().format(), String("statement of ", name))
        assert_equal(len(b.axioms()), len(a.axioms()), String("axiom count of ", name))
    assert_equal(
        loaded.import_fact("scalar.g1").statement().format(),
        original.import_fact("scalar.G1").statement().format(),
        "normalized axiom alias scalar.g1",
    )
    # Restated literal laws dropped under Rule L1 remain resolvable via their normalized aliases.
    for pair in [("scalar.literal_e2", "scalar.literal_E2"),
                 ("scalar.literal_e3", "scalar.literal_E3"),
                 ("scalar.literal_e4", "scalar.literal_E4")]:
        assert_equal(
            loaded.import_fact(pair[0]).statement().format(),
            original.import_fact(pair[1]).statement().format(),
            String("restatement alias ", pair[0]),
        )

    # ACU operators and literal kinds are preserved intact.
    var orig_acu = acu_operators(original, budget)
    var loaded_acu = acu_operators(loaded, budget)
    assert_equal(len(loaded_acu), len(orig_acu), "ACU operator count preserved")
    assert_equal(len(loaded_acu), 4, "plus, times, poly.pplus, poly.ptimes")

    var rat_kind = loaded.literal_kind_named("scalar.rationals")
    var poly_kind = loaded.literal_kind_named("scalar.poly.polynomials")
    assert_true(rat_kind.declaration() != poly_kind.declaration(), "both literal kinds resolve")

    # Exact rational literal folding and ACU reflexivity work identically on the loaded session.
    var half = loaded.literal(rat_kind, LiteralValue(Rational(Integer(1), Integer(2))))
    var third = loaded.literal(rat_kind, LiteralValue(Rational(Integer(1), Integer(3))))
    var five_sixths = loaded.literal(rat_kind, LiteralValue(Rational(Integer(5), Integer(6))))
    assert_true(plus(half, third).same_as(five_sixths), "rational literal folding on loaded session")
    assert_true(times(loaded_one, loaded_zero).same_as(times(loaded_zero, loaded_one)), "ACU times symmetry")

    var sx = loaded.symbol("user.x", loaded_scalar)
    var sy = loaded.symbol("user.y", loaded_scalar)
    var reorder = loaded.theorem("user.reorder_sum", plus(sx, plus(sy, loaded_one)) == plus(plus(loaded_one, sx), sy))
    reorder.rfl()
    var proved = reorder.finish()
    assert_equal(len(proved.admissions()), 0, "ACU reflexivity proved with zero admissions")
    print("scalar_exact_poly + scalar.abs round-trip: ok")


def _test_foundation(dir: String) raises:
    var budget = Budget(UInt64(1) << 40)
    var foundation = build_scalar(budget, ProfileLevel.FOUNDATION)
    var path = String(dir, "/scalar_foundation")
    var lib = Library.create(path, "none")
    var change = lib.change()
    change.add_snapshot(foundation.snapshot, "scalar_foundation", budget)
    var version = change.publish()
    var reopened = Library.open(path)
    assert_true(reopened.version() == version)
    var loaded = Session.open(reopened.snapshot(budget, workers=2), work=UInt64(1) << 28)
    _ = loaded.import_type("scalar.Scalar")
    _ = loaded.import_fact("classical.funext")
    _ = loaded.import_fact("classical.choice")
    _ = loaded.import_fact("scalar.ite_true")
    print("scalar foundation round-trip: ok")


def _test_classical_and_rule_l1(dir: String) raises:
    var budget = Budget(UInt64(1) << 36)
    var d = Session.open(_core(), work=UInt64(1) << 28)
    _ = _dag_build_classical(d)
    var classical_snap = d.seal()

    var path = String(dir, "/classical_only")
    var lib = Library.create(path, "none")
    var change = lib.change()
    change.add_snapshot(classical_snap, "classical_only", budget)
    var version = change.publish()
    var reopened = Library.open(path)
    assert_true(reopened.version() == version)
    var loaded = Session.open(reopened.snapshot(budget, workers=2), work=UInt64(1) << 28)
    var orig = Session.open(classical_snap, work=UInt64(1) << 28)
    for name in ["classical.excluded_middle", "classical.funext", "classical.choice", "classical.infinity"]:
        assert_equal(
            loaded.import_fact(name).statement().format(),
            orig.import_fact(name).statement().format(),
            String("classical statement ", name),
        )

    # Rule L1: two polymorphic axioms stating the same statement up to type-variable renaming are still refused.
    var dup = Session.open(_core(), work=UInt64(1) << 28)
    var a = dup.type_var("dup.a")
    var b = dup.type_var("dup.b")
    var xa = dup.bound_var("dup.xa", a)
    var xb = dup.bound_var("dup.xb", b)
    _ = dup.axiom("dup.first", forall(xa, xa == xa))
    _ = dup.axiom("dup.second", forall(xb, xb == xb))
    var dup_snap = dup.seal()
    var dup_path = String(dir, "/dup_poly_axiom")
    var dup_change = Library.create(dup_path, "none").change()
    dup_change.add_snapshot(dup_snap, "dup_test", budget)
    var refused = False
    var kind = StoreErrorKind.IO
    try:
        _ = dup_change.publish()
    except e:
        refused = True
        kind = e.kind
    assert_true(refused, "duplicate polymorphic axioms up to renaming are refused")
    assert_true(kind == StoreErrorKind.LIBRARY, "refusal kind is LIBRARY (Rule L1)")
    print("classical + Rule L1 polymorphic axiom check: ok")


def run() raises:
    var dir = mkdtemp()
    try:
        _test_exact_poly_abs(dir)
        _test_foundation(dir)
        _test_classical_and_rule_l1(dir)
    finally:
        remove_tree(dir)
    print("test_scalar_snapshot_roundtrip: ok")


def main() raises:
    run()
