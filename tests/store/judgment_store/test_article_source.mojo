"""`Article.open` (P5.1): an OpenTheory article's theorems, checked, imported into a session, published.

1. **Import and publish.** An article proving p = p opens; a session imports its theorem by canonical name and
   proves (p = p) = (p = p) from it. Adding that to a change of a library without the article is refused
   (`MISSING_DEPENDENCY`, "add the article to the library first"); once the same article is added, the export
   publishes: the temporary library and the library give the article's declaration the same identity.
2. **Refusals leave nothing.** A tampered article (a `thm` claiming what its proof does not prove) is refused with
   `KERNEL`; an article with an axiom of its own and no provenance with `LIBRARY`. Neither leaves a directory.
3. **Lifetime.** Each `Article` owns a directory made exclusively: two in one scratch get two, and dropping one
   leaves the other's. The temporary library is removed when the `Article` is destroyed.
"""
from std.memory import ArcPointer
from std.os import listdir, makedirs
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import CtxId, DagBank, DagWriter, DSetId, HSetId, NodeId, TheoryId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk, RULE_AXIOM, RULE_DEDUCT_ANTISYM
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.ws_session import Session
from judgment_store import Article, Library, StoreErrorKind
from judgment_store._convert_dag import _ConversionRequest, _convert_into, _convert_main
from store.support.session import commit

comptime PRELUDE = String(
    "6\nversion\n",
    "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n1\ndef\npop\n",
    "\"->\"\ntypeOp\n0\nref\n1\nref\nnil\ncons\ncons\nopType\n2\ndef\npop\n",
    "\"p\"\n0\nref\nvar\n3\ndef\npop\n3\nref\nvarTerm\n4\ndef\npop\n",
    "\"=\"\nconst\n2\nref\nconstTerm\n4\nref\nappTerm\n4\nref\nappTerm\n5\ndef\npop\n",
)

comptime REFL = String(PRELUDE, "4\nref\nrefl\nnil\n5\nref\nthm\n")
"""|- p = p by reflexivity."""

comptime TAMPERED = String(PRELUDE, "4\nref\nrefl\nnil\n4\nref\nthm\n")
"""Claims |- p from the proof of p = p."""

comptime OWN_AXIOM = String(PRELUDE, "nil\n5\nref\naxiom\nnil\n5\nref\nthm\n")
"""Assumes p = p as an axiom of its own and exports it."""


def article(dir: String, name: String, text: String) raises -> String:
    var path = String(dir, "/", name, ".art")
    with open(path, "w") as f:
        f.write(text)
    return path


def _session(mut bank: DagBank, w: ArcPointer[DagWriter]) raises -> Session:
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


def import_and_publish(dir: String) raises:
    var scratch = String(dir, "/scratch")
    makedirs(scratch)
    var refl = article(dir, "refl", REFL)
    var art = Article.open(refl, scratch=scratch)
    var name = String()
    for t in art.theorems():
        if t.kind == "theorem":
            name = t.name
    assert_true(name.startswith("judgment.stmt."), "an article's theorem by its canonical name")
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = _session(bank, w)
    var p = session.import_theorem(art, name)
    var cited = commit(session, RULE_AXIOM, [UInt64(p.declaration()), 0])
    var derived = session.prove("derived", commit(session, RULE_DEDUCT_ANTISYM, [cited, cited]))
    var path = String(dir, "/lib")
    var lib = Library.create(path, "none")
    var early = lib.change()
    var missing = False
    var premature = session.export(derived, "article.derived")
    try:
        early.add(premature^)  # refused at once: the library has a declaration index
    except e:
        missing = e.kind == StoreErrorKind.MISSING_DEPENDENCY and "add the article to the library first" in String(e)
    assert_true(missing, "the article's theorem is not in the library yet")
    var with_article = lib.change()
    with_article.add_article(refl)
    _ = with_article.publish()
    var now = Library.open(path)
    var change = now.change()
    change.add(session.export(derived, "article.derived"))
    _ = change.publish()
    assert_true(Bool(Library.open(path).find("article.derived")), "published once the article is in the library")
    print("article source: imported, derived, published after the article itself")


def refusals(dir: String) raises:
    var scratch = String(dir, "/refusals")
    makedirs(scratch)
    var cases: List[String] = [article(dir, "tampered", TAMPERED), article(dir, "own_axiom", OWN_AXIOM)]
    var kinds: List[StoreErrorKind] = [StoreErrorKind.KERNEL, StoreErrorKind.LIBRARY]
    for i in range(len(cases)):
        var refused = False
        try:
            _ = Article.open(cases[i], scratch=scratch)
        except e:
            refused = e.kind == kinds[i]
            if not refused:
                print("refused otherwise:", e)
        assert_true(refused, String("refused: ", cases[i]))
        assert_equal(len(listdir(scratch)), 0, "nothing is left behind")
    print("article source: a tampered article and an unsourced axiom refused, nothing left")


def lifetime(dir: String) raises:
    var scratch = String(dir, "/lifetime")
    makedirs(scratch)
    var art = Article.open(article(dir, "lifetime", REFL), scratch=scratch)
    # Each article owns a directory of its own, made exclusively: a second one in the same scratch gets another.
    var other = Article.open(article(dir, "lifetime2", REFL), scratch=scratch)
    assert_true(other.directory != art.directory, "two articles, two directories")
    _ = other^
    assert_true(exists(art.directory), "dropping one leaves the other's")
    var held = art.directory
    assert_true(exists(held), "the temporary library exists while the article does")
    _ = art^
    assert_false(exists(held), "and is removed with it")
    print("article source: the temporary library is removed with the article")


def typed_conversion(dir: String) raises:
    # Typed and CLI entry points share normalization, checking and deterministic publication (SG6).
    var source = article(dir, "typed", REFL)
    var request = _ConversionRequest()
    request.out = dir + "/typed"
    request.articles = [source]
    request.workers = 1
    request.chunk_bytes = 1
    var version = _convert_into(request^)
    assert_equal(_convert_main(["convert_dag", "--out", dir + "/cli", "--workers", "4",
                               "--chunk-bytes", "1", source]), 0)
    assert_true(Library.open(dir + "/cli").version() == version)
    for name in listdir(dir + "/typed/parts"):
        var left: List[UInt8]
        var right: List[UInt8]
        with open(dir + "/typed/parts/" + name, "r") as f:
            left = f.read_bytes()
        with open(dir + "/cli/parts/" + name, "r") as f:
            right = f.read_bytes()
        assert_equal(len(left), len(right))
        for i in range(len(left)):
            assert_equal(left[i], right[i])
    var invalid = _ConversionRequest()
    invalid.out = dir + "/invalid"
    var refused = False
    try:
        _ = _convert_into(invalid^)
    except e:
        refused = e.kind == StoreErrorKind.LIBRARY
    assert_true(refused)
    assert_false(exists(dir + "/invalid"), "invalid requests create no output")
    var empty = article(dir, "empty", "6\nversion\n")
    var base = Library.create(dir + "/base", "none")
    var initial = base.version()
    var next = base.change()
    next.add_article(empty)
    var current = next.publish()
    var stale = _ConversionRequest()
    stale.out = dir + "/base"
    stale.base = stale.out
    stale.base_version = Optional(initial)
    stale.articles = [empty]
    refused = False
    try:
        _ = _convert_into(stale^)
    except e:
        refused = e.kind == StoreErrorKind.CONFLICT
    assert_true(refused, "typed publication preserves the base-version conflict")
    assert_true(Library.open(dir + "/base").version() == current)


def main() raises:
    typed_conversion(mkdtemp())
    var dir = mkdtemp()
    import_and_publish(dir)
    refusals(dir)
    lifetime(dir)
    print("test_article_source: ok")
