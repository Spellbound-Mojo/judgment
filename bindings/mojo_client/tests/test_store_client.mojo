"""The Store's `Library` through the Mojo client (the Store variant of the core).

    pixi run python bindings/build_core.py --variant store --run bindings/mojo_client/tests/test_store_client.mojo LIBRARY

LIBRARY is the library `bindings/python/tests/example_library.mojo` publishes.
"""

from std.sys import argv
from std.tempfile import mkdtemp

from judgment import (
    Article, Budget, Identity, Library, ProfileLevel, Session, TheoremExport, acu_operators, build_scalar,
    build_scalar_poly, fetch_mathlib, lambda_, write_article,
)


def check(label: String, ok: Bool) raises:
    if not ok:
        raise Error(String("FAILED: ", label))
    print("ok", label)


def main() raises:
    var path = String(argv()[1])
    var lib = Library.open(path)
    check("a 64-digit version", String(lib.version()).byte_length() == 64)
    check("the version compares equal", lib.version() == lib.version())
    check("parse a saved version", Identity.from_hex(String(lib.version())) == lib.version())
    check("two theorems", len(lib.theorems()) == 2)
    var info = lib.find("pairs.both")
    check("find by name", info.value().name == "pairs.both")
    check("find by statement identity", Bool(lib.find(String("judgment.stmt.", info.value().sid))))
    var budget = Budget(10_000_000)
    var check_rows = lib.recheck(budget, workers=1)
    check("recheck rows", check_rows.rows > 0)
    var s = Session.open(lib.profile_snapshot(budget))
    var fact = s.import_theorem(lib, "pairs.both")
    var other = Session.open(lib.profile_snapshot(budget))
    var facts = other.import_theorems(lib, ["basics.truth", "pairs.both"])
    check("import_theorem(s)", len(facts) == 2 and String(facts[1]) == String(fact))
    var refused = False
    try:
        _ = Library.open(String(path, "/missing"))
    except e:
        refused = True
        print("missing library:", e.kind)
    check("a missing library is a StoreError", refused)

    var directory = mkdtemp()
    var author = Session()
    var proof = author.theorem("truth_refl", author.true_() == author.true_())
    proof.rfl()
    var theorem = proof.finish()
    var exported = author.export(theorem, "basics.truth_refl")
    var destination = String(directory, "/library")
    var empty = Library.create(destination, "none")
    var change = empty.change()
    change.add(exported)
    _ = change.publish()
    var reopened = Library.open(destination)
    var checked = Session.open(reopened.snapshot(budget))
    check("publish and reopen", checked.import_fact("basics.truth_refl").statement().format() == "True = True")
    # The export survives add; both article writers borrow a list of exports.
    var exports: List[TheoremExport] = [exported]
    var article_path = String(directory, "/proof.art")
    Article.write(article_path, exports, budget)
    write_article(String(directory, "/again.art"), exports, budget)
    var article = Article.open(article_path)
    var names: List[String] = [article.theorems()[0].name.copy()]
    var receiver = Session()
    var imported = receiver.import_theorem(article, names[0])
    var batch = Session()
    var imported_batch = batch.import_theorems(article, names)
    check("Article source overloads", Bool(imported.imported()) and len(imported_batch) == 1)
    var article_library = Library.create(String(directory, "/article_library"), "none")
    var article_change = article_library.change()
    article_change.add_article(article_path)
    _ = article_change.publish()
    check("publish an article", len(Library.open(String(directory, "/article_library")).theorems()) == 1)
    # Top-level `judgment.fetch_mathlib` is exported and refuses a non-library directory cleanly.
    var bad_mathlib = False
    try:
        _ = fetch_mathlib(String(directory))
    except:
        bad_mathlib = True
    check("fetch_mathlib exported from judgment", bad_mathlib)
    # Round-trip a sealed Scalar + polynomial + custom definition snapshot through Library.
    var scalar_budget = Budget(UInt64(1) << 40)
    var profile = build_scalar(scalar_budget, ProfileLevel.EXACT_ARITHMETIC)
    var poly = build_scalar_poly(profile, scalar_budget)
    var ext = Session.open(poly.sealed_snapshot(), work=UInt64(1) << 30)
    var scalar_ty = ext.import_type("scalar.Scalar")
    var ite = ext.import_symbol("scalar.ite", [scalar_ty])
    var lt = ext.import_symbol("scalar.lt")
    var zero = ext.import_symbol("scalar.zero")
    var neg = ext.import_symbol("scalar.neg")
    var x = ext.bound_var("abs.x", scalar_ty)
    _ = ext.define("scalar.abs", lambda_(x, ite(lt(x, zero), neg(x), x)))
    var scalar_snap = ext.seal()
    var scalar_lib_dir = String(directory, "/scalar_library")
    var scalar_lib = Library.create(scalar_lib_dir, "none")
    var scalar_change = scalar_lib.change()
    scalar_change.add_snapshot(scalar_snap, "mojo_client_scalar_exact_poly", scalar_budget)
    var scalar_ver = scalar_change.publish()
    var scalar_reopened = Library.open(scalar_lib_dir)
    check("scalar snapshot published", scalar_reopened.version() == scalar_ver)
    check("scalar classical.funext indexed", Bool(scalar_reopened.find("classical.funext")))
    check("scalar classical.choice indexed", Bool(scalar_reopened.find("classical.choice")))
    check("scalar.abs indexed", Bool(scalar_reopened.find("scalar.abs")))
    var scalar_loaded = Session.open(scalar_reopened.snapshot(scalar_budget, workers=4), work=UInt64(1) << 30)
    _ = scalar_loaded.import_type("scalar.Scalar")
    var loaded_plus = scalar_loaded.import_symbol("scalar.plus")
    _ = scalar_loaded.import_symbol("scalar.times")
    _ = scalar_loaded.import_symbol("scalar.poly.peval")
    _ = scalar_loaded.import_symbol("scalar.zero")
    var loaded_one = scalar_loaded.import_symbol("scalar.one")
    var loaded_abs = scalar_loaded.import_symbol("scalar.abs")
    _ = scalar_loaded.definition_equation(loaded_abs)
    check("scalar ACU operators preserved", len(acu_operators(scalar_loaded, scalar_budget)) == 4)
    _ = scalar_loaded.literal_kind_named("scalar.rationals")
    _ = scalar_loaded.literal_kind_named("scalar.poly.polynomials")
    var sx = scalar_loaded.symbol("user.x", scalar_loaded.import_type("scalar.Scalar"))
    var sy = scalar_loaded.symbol("user.y", scalar_loaded.import_type("scalar.Scalar"))
    var reorder = scalar_loaded.theorem("user.reorder_sum", loaded_plus(sx, loaded_plus(sy, loaded_one)) == loaded_plus(loaded_plus(loaded_one, sx), sy))
    reorder.rfl()
    check("scalar ACU reflexivity on loaded session", len(reorder.finish().admissions()) == 0)
    print("STORE CLIENT PASS")
