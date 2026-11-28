"""`Article.write` (P5.1 step 3): session theorems as an OpenTheory article (version 6), the equational fragment.

1. **Round trip.** A session proves equational theorems: (⊤ = ⊤) = (⊤ = ⊤) by `refl` and `deductAntisym`;
   ⊤ = ⊤ from `betaConv` of (λx. x) ⊤, `sym` and `trans`; p = p for a free variable p. `Article.write` writes them
   and reads the file back through the checking converter. `Article.open` of the file provides each as a theorem
   with the statement identity a library gives the same exports.
2. **Determinism (G1).** Written twice, the same bytes.
3. **Refusals, no file left.** A natural-deduction export over profile `none` (no definitions of the connectives), a budget too small (`LIMIT`), and
   a writer that adds an assumption, which the read-back's pin on the axiom set refuses. A directory at the path is
   refused (`IO`) and left untouched; an existing article is replaced whole.
"""
from std.memory import ArcPointer
from std.os import makedirs
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import CtxId, DagBank, DagWriter, DSetId, HSetId, NodeId, TheoryId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import (
    Chunk, RULE_BETA_CONV, RULE_DEDUCT_ANTISYM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_IMP_INTRO, RULE_REFL, RULE_SYM, RULE_TRANS,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import TheoremExport
from judgment_shell.ws_session import Session
from judgment_store import Article, Library, StoreErrorKind
from judgment_store.article_source import _write_article, write_article
from store.support.session import commit, read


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


def main() raises:
    var dir = mkdtemp()
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = _session(bank, w)
    ref st = session._state[]
    var b = Budget(UInt64.MAX)
    var view = w[].view()
    var core = view.core()
    var true_ = UInt64(core.true_)
    # (⊤ = ⊤) = (⊤ = ⊤)
    var refl = commit(session, RULE_REFL, [true_])
    var t1 = session.prove("eq.antisym", commit(session, RULE_DEDUCT_ANTISYM, [refl, refl]))
    # ⊤ = ⊤ through (λx. x) ⊤ = ⊤, its symmetric, and transitivity
    var x_pool = st.engine.w[].intern_bytes(String("x").as_bytes(), b)
    var x = st.engine.variable(UInt64(x_pool.index), UInt64(core.prop), b)
    var lam = st.engine.abstraction(x, st.engine.variable_term(x, b), b)
    var redex = st.engine.application(lam, true_, b)
    var beta = commit(session, RULE_BETA_CONV, [redex])
    var back = commit(session, RULE_SYM, [beta])
    var t2 = session.prove("eq.beta", commit(session, RULE_TRANS, [back, beta]))
    # p = p for a free variable p
    var p_pool = st.engine.w[].intern_bytes(String("p").as_bytes(), b)
    var p = st.engine.variable_term(st.engine.variable(UInt64(p_pool.index), UInt64(core.prop), b), b)
    var t3 = session.prove("eq.var", commit(session, RULE_REFL, [p]))
    var exports = List[TheoremExport]()
    exports.append(session.export(t1, "eq.antisym"))
    exports.append(session.export(t2, "eq.beta"))
    exports.append(session.export(t3, "eq.var"))

    # 1. Written, read back, and the same statement identities as a library's.
    var path = String(dir, "/eq.art")
    Article.write(path, exports, b, scratch=dir)
    assert_true(exists(path), "the article is written")
    var lib = Library.create(String(dir, "/lib"), "none")
    var change = lib.change()
    change.add(session.export(t1, "eq.antisym"))
    change.add(session.export(t2, "eq.beta"))
    change.add(session.export(t3, "eq.var"))
    _ = change.publish()
    var published = Library.open(String(dir, "/lib"))
    var art = Article.open(path, scratch=dir)
    var names: List[String] = ["eq.antisym", "eq.beta", "eq.var"]
    for name in names:
        var sid = published.find(name).value().sid
        var found = False
        for t in art.theorems():
            found = found or (t.sid == sid and t.kind == "theorem")
        assert_true(found, String(name, ": the article proves its statement"))
    print("article write: written, read back, the same statement identities")

    # 2. The same bytes.
    var again = String(dir, "/again.art")
    Article.write(again, exports, b, scratch=dir)
    assert_true(read(path) == read(again), "the same theorems give the same bytes (G1)")
    var free = String(dir, "/free.art")
    write_article(free, exports, b, scratch=dir)
    assert_true(read(path) == read(free), "write_article writes Article.write's bytes")
    print("article write: deterministic")

    # 3. Refusals, no file left.
    # ∀y:bool. y ⟹ y through a fix frame and an assume frame over it, in a fresh session (over its empty frame).
    var bank2 = DagBank()
    var w2 = ArcPointer(bank2.writer())
    var fresh = _session(bank2, w2)
    ref fs = fresh._state[]
    var base = fs.engine.top
    var y_pool = fs.engine.w[].intern_bytes(String("y").as_bytes(), b)
    var fixed = fs.engine.nd_fix(base, UInt64(y_pool.index), UInt64(core.prop), b)
    var y = fs.engine.variable_term(UInt64(fixed[0]), b)
    var assumed = fs.engine.nd_assume(fixed[1], y, b)
    var hyp = fs.engine.nd_row(RULE_HYPOTHESIS, [UInt64(assumed), UInt64(assumed)], b)
    var imp = fs.engine.nd_row(RULE_IMP_INTRO, [UInt64(assumed), UInt64(hyp)], b)
    var nd = fresh.prove("nd.imp", UInt64(fs.engine.nd_row(RULE_FORALL_INTRO, [UInt64(fixed[0]), UInt64(imp)], b)))
    var nd_exports = List[TheoremExport]()
    nd_exports.append(fresh.export(nd, "nd.imp"))
    var nd_path = String(dir, "/nd.art")
    var unwritable = False
    try:
        Article.write(nd_path, nd_exports, b, scratch=dir)
    except e:
        unwritable = e.kind == StoreErrorKind.LIBRARY and "OpenTheory article (version 6)" in String(e)
    assert_true(unwritable, "a natural-deduction row needs the classical profile")
    assert_false(exists(nd_path), "no file")
    var small = Budget(10)
    var limited = False
    var small_path = String(dir, "/small.art")
    try:
        Article.write(small_path, exports, small, scratch=dir)
    except e:
        limited = e.kind == StoreErrorKind.LIMIT
        if not limited:
            print("small budget refused otherwise:", e)
    assert_true(limited, "a budget too small")
    assert_false(exists(small_path), "no file")
    var tampered_path = String(dir, "/tampered.art")
    var tampered = False
    try:
        _write_article(tampered_path, exports, b, scratch=dir, tamper=True)
    except e:
        tampered = e.kind == StoreErrorKind.LIBRARY and "no theorem imports" in String(e)
        if not tampered:
            print("tampered refused otherwise:", e)
    assert_true(tampered, "an added assumption is refused by the read-back")
    assert_false(exists(tampered_path), "no file")
    # A directory at the path: refused (IO), and the directory and what it holds are left untouched.
    var occupied = String(dir, "/occupied.art")
    makedirs(occupied)
    with open(String(occupied, "/keep.txt"), "w") as f:
        f.write("kept")
    var io = False
    try:
        Article.write(occupied, exports, b, scratch=dir)
    except e:
        io = e.kind == StoreErrorKind.IO
    assert_true(io, "a directory is not overwritten")
    assert_true(exists(String(occupied, "/keep.txt")) and read(String(occupied, "/keep.txt")) == "kept",
                "the directory's contents are untouched")
    # An existing article is replaced whole.
    Article.write(path, exports, b, scratch=dir)
    assert_true(read(path) == read(again), "rewritten in place, whole")
    print("article write: natural deduction, a small budget and an added assumption refused, no file left; a directory untouched")
    print("test_article_write: ok")
