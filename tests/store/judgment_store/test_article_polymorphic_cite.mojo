"""The article writer on proofs that cite a polymorphic `Proven` of the classical profile (§7.8, Definition Q-17).

A `Proven` with a type parameter states `K` of its proof's sequent, its
key over `?0`, and cites the proof itself, which concludes the statement
over the proof's own type variable. A session cites the theorem by an
`axiom` row, which concludes the declared statement; the converter's
`cite` uses a `thm` row, which concludes it too.

1. A session theorem, the cited statement ∧ ⊤ (`and_intro` with `truth`),
   exported and written by `Article.write`, read back with its statement.
2. The same conjunction over a `thm` row of the `Proven`, the converter's
   citation, written by the article writer and read back: the premise's
   theorem, then `subst` of its type variables by the key's `?i`. The
   premise's proof has the engine's reserved locals and the profile's type
   variable, whose names have dots; the writer quotes each as one global
   name, as an article variable's must be.
"""
from std.memory import ArcPointer
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DECL_PROVEN, DagBank, DeclId, ProofId, T_DECL
from judgment_core.checker_base import RULE_AND_INTRO, RULE_AXIOM, RULE_THM, RULE_TRUTH
from judgment_shell import TheoremExport
from judgment_store import Article
from judgment_store._identity_types import Identity
from judgment_store._opentheory_writer import _ArticleWriter
from store.support.session import classical_engine, classical_session, name_of


def main() raises:
    var dir = mkdtemp()
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var view = st.engine.w[].view()
    # The profile's first Proven with a type parameter.
    var d = -1
    for i in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(i))) == DECL_PROVEN and view.decl_operand(DeclId(UInt32(i)), 2) >= 1:
            d = i
            break
    assert_true(d >= 0, "the classical profile has a polymorphic Proven")
    var name = name_of(view, d)
    var top = UInt64(session.base().context())
    var truth = st.engine.nd_row(RULE_TRUTH, [top], b)
    # 1. Cited as a session cites it, by an axiom row, and written by Article.write.
    var cited = st.engine.nd_row(RULE_AXIOM, [UInt64(d), 0], b)
    var both = st.engine.nd_row(RULE_AND_INTRO, [UInt64(cited), UInt64(truth)], b)
    var exports = List[TheoremExport]()
    exports.append(session.export(session.prove("poly.cited", UInt64(both)), "poly.cited"))
    var path = String(dir, "/cited.art")
    Article.write(path, exports, b, profile="classical", scratch=dir)
    # 2. Cited as the converter cites it, by a thm row of its proof, which concludes the declared statement.
    var direct_bank = DagBank()
    var direct_writer = ArcPointer(direct_bank.writer())
    var construction = classical_engine(direct_bank, direct_writer)
    ref engine = construction.engine
    view = engine.w[].view()
    d = -1
    for i in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(i))) == DECL_PROVEN and name_of(view, i) == name:
            d = i
            break
    assert_true(d >= 0 and view.decl_operand(DeclId(UInt32(d)), 2) >= 1,
                "the direct writer resolves the same polymorphic declaration by name")
    truth = engine.nd_row(RULE_TRUTH, [UInt64(engine.top)], b)
    var direct_cited = engine.nd_row(RULE_AXIOM, [UInt64(d), 0], b)
    var proof = view.decl_operand(DeclId(UInt32(d)), Int(view.decl(DeclId(UInt32(d))).ops_count) - 1)
    var thm = engine.nd_row(RULE_THM, [UInt64(proof), UInt64(d)], b)
    view = engine.w[].view()
    assert_true(view.proof(ProofId(thm)).conclusion.index == view.proof(ProofId(direct_cited)).conclusion.index,
                "the thm row concludes the declared statement, as the axiom row does")
    var both_thm = engine.nd_row(RULE_AND_INTRO, [UInt64(thm), UInt64(truth)], b)
    var writer = _ArticleWriter(engine.w[].view())
    writer.theorem(both_thm, engine, b)
    var direct = String(dir, "/thm.art")
    with open(direct, "w") as f:
        f.write(writer.out)
    var art = Article.open(direct, "classical", String("Test|poly|thm|thm"), dir)
    var public_article = Article.open(path, "classical", "Test|poly|public|public", dir)
    var public_ids = List[Identity]()
    for t in public_article.theorems():
        if t.kind == "theorem":
            public_ids.append(t.sid)
    assert_equal(len(public_ids), 1, "the public writer exports one theorem")
    var theorems = 0
    for t in art.theorems():
        if t.kind == "theorem":
            theorems += 1
            assert_true(t.sid == public_ids[0], "public AXIOM and direct THM citation export the same statement")
    assert_equal(theorems, 1, "the conjunction over the thm row, written and read back")
    print("article polymorphic cite:", name, "cited by an axiom row through Article.write and by a thm row through",
          "the writer, each written and read back")
