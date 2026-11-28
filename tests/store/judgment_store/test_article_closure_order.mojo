"""The OpenTheory writer on theorems of open sequents whose locals are bound in either order (Definition Q-3d, §7.8).

{y, f y} ⊢ y = f y, with y : bool and f : bool → bool, by `deductAntisym`
of two assumptions, in two fresh classical sessions: one fixes y before
f, the other f before y. The construction engine declares each sequent
as a `Proven` stating its canonical closure `K` (`theorem()`), which does
not depend on the order the locals are bound in, so at least one of the
two is stated outside its sequent's binding order. The `Proven` cites
the proof itself (§7.8); a `thm` row citing it is a `use` of the
`Proven` with no locals or hypotheses (Definition Q-17), so it concludes
`K`, the declaration's statement. The article writer writes the theorem
as `Article.write` does, `thm` of its proof's sequent, and the article
reads back through the checking converter: the two read-backs state one
statement.
"""
from std.memory import ArcPointer
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, HeadId, NodeId, ProofId
from judgment_core.checker_base import RULE_ASSUME, RULE_DEDUCT_ANTISYM, RULE_THM
from judgment_store import Article
from judgment_store._identity_types import Identity
from judgment_store._opentheory_writer import _ArticleWriter
from store.support.session import classical_engine


def written(dir: String, tag: String, y_first: Bool) raises -> Identity:
    """{y, f y} ⊢ y = f y declared by the engine, y fixed first or second, written as an article and read back; the
    read-back theorem's statement identity."""
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var construction = classical_engine(bank, w)
    ref engine = construction.engine
    var core = engine.w[].view().core()
    var fun = engine.w[].intern_node(HeadId(core.arrow), 0, [NodeId(core.prop), NodeId(core.prop)], b)
    var y_name = UInt64(engine.w[].intern_bytes(String("y").as_bytes(), b).index)
    var f_name = UInt64(engine.w[].intern_bytes(String("f").as_bytes(), b).index)
    var y: UInt64
    var f: UInt64
    if y_first:
        y = engine.variable(y_name, UInt64(core.prop), b)
        f = engine.variable(f_name, UInt64(fun.index), b)
    else:
        f = engine.variable(f_name, UInt64(fun.index), b)
        y = engine.variable(y_name, UInt64(core.prop), b)
    var yt = engine.variable_term(y, b)
    var fy = engine.application(engine.variable_term(f, b), yt, b)
    var a = engine.nd_row(RULE_ASSUME, [yt], b)
    var c = engine.nd_row(RULE_ASSUME, [fy], b)
    var sequent = engine.nd_row(RULE_DEDUCT_ANTISYM, [UInt64(a), UInt64(c)], b)
    var view = engine.w[].view()
    var row = view.proof(ProofId(sequent))
    var hyps = List[UInt64]()
    for i in range(view.hset_count(row.hyps)):
        hyps.append(UInt64(view.hset_item(row.hyps, i).index))
    var thm = engine.theorem(UInt64(sequent), Span(hyps), UInt64(row.conclusion.index), b)
    assert_true(thm[1] == sequent, String(tag, ": the Proven cites its proof itself"))
    var cited = engine.nd_row(RULE_THM, [UInt64(thm[1]), UInt64(thm[0].index)], b)
    var at = engine.w[].view().proof(ProofId(cited))
    var key = engine.provided_statement(thm[0].index, b).index
    assert_true(at.conclusion.index == key and engine.w[].view().hset_count(at.hyps) == 0,
                String(tag, ": the thm row concludes K, the Proven's statement"))
    var writer = _ArticleWriter(engine.w[].view())
    writer.theorem(thm[1], engine, b)
    var path = String(dir, "/", tag, ".art")
    with open(path, "w") as out:
        out.write(writer.out)
    var art = Article.open(path, "classical", String("Test|order|", tag, "|", tag), dir)
    var found = List[Identity]()
    for t in art.theorems():
        if t.kind == "theorem":
            found.append(t.sid)
    assert_equal(len(found), 1, String(tag, ": one theorem, written and read back"))
    return found[0]


def main() raises:
    var dir = mkdtemp()
    var first = written(dir, "y_first", True)
    var second = written(dir, "f_first", False)
    assert_true(first == second, "one statement whichever local is bound first")
    print("article closure order: {y, f y} ⊢ y = f y declared by K with its locals bound in either order, written",
          "as its sequent, read back as one statement")
