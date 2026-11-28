"""The Store's `Library` through the Mojo client (the Store variant of the core).

    pixi run python bindings/build_core.py --variant store --run bindings/mojo_client/tests/test_store_client.mojo LIBRARY

LIBRARY is the library `bindings/python/tests/example_library.mojo` publishes.
"""

from std.sys import argv
from std.tempfile import mkdtemp

from judgment import Article, Budget, Identity, Library, Session, TheoremExport, fetch_mathlib, write_article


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
    print("STORE CLIENT PASS")
