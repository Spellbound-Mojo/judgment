"""A type definition's two theorems in article version 6, through the DAG producer (OpenTheory, sequents.md).

Version 6's `defineTypeOp` pushes `⊢ (λa. abs (rep a)) = (λa. a)` and
`⊢ (λr. rep (abs r) = r) = (λr. P r)`: equations between functions, not the
kernel's facts with `a` and `r` free. The article defines `T2` over `[A, B]`
and applies each theorem to a variable with `appThm`, which needs the
function form; the 180 MB Isabelle prefix stopped there with ILL_TYPED.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import DagCheckView, check_dag_chunk
from judgment_core.checker.theory import check_theory
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._construction_dag import _DagConstruction
from store.support.st9_bank import Core


def _lines(commands: List[String]) -> String:
    var out = String()
    for c in commands:
        out += c + "\n"
    return out^


def _article() -> String:
    # σ = A → B → bool; P = λp:σ. T; t = λx:A. λy:B. T; the axiom ⊢ P t.
    var bool_ = '"bool"\ntypeOp\nnil\nopType'
    var a = '"A"\nvarType'
    var b = '"B"\nvarType'
    var true_ = String('"Data.Bool.T"\nconst\n', bool_, "\nconstTerm")
    var arrow = '"->"\ntypeOp'
    # A → (B → bool), built as opType -> [A, opType -> [B, bool]].
    var sigma = String(arrow, "\n", a, "\n", arrow, "\n", b, "\n", bool_, "\nnil\ncons\ncons\nopType\nnil\ncons\ncons\nopType")
    return _lines([
        "6", "version",
        '"T2"', '"T2.abs"', '"T2.rep"', '"A"', '"B"', "nil", "cons", "cons",
        "nil",
        String('"p"\n', sigma, "\nvar"), true_, "absTerm",
        String('"x"\n', a, "\nvar"), String('"y"\n', b, "\nvar"), true_, "absTerm", "absTerm",
        "appTerm", "axiom", "defineTypeOp",
        # thm2 → 1, thm1 → 2, rep and abs dropped, the type operator → 3.
        "1", "def", "pop", "2", "def", "pop", "pop", "pop", "3", "def", "pop",
        # ⊢ (λa. abs (rep a)) u = (λa. a) u for a variable u : T2[A, B].
        "2", "ref", String('"u"\n3\nref\n', a, "\n", b, "\nnil\ncons\ncons\nopType\nvar"), "varTerm", "refl", "appThm", "pop",
        # ⊢ (λr. rep (abs r) = r) s = (λr. P r) s for a variable s : σ.
        "1", "ref", String('"s"\n', sigma, "\nvar"), "varTerm", "refl", "appThm", "pop",
    ])


def run() raises:
    """Run the test's checks."""
    var text = _article()
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    _ = core
    var budget = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    var chunk = _decode_article_chunk(text, 4096, 1 << 20, budget)
    _produce_chunk(producer, chunk.text, chunk.lines, budget)
    producer.finish(budget)
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts the type definition")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    assert_equal(len(verdict.refused), 0, "every produced row passes")
    assert_true(not verdict.stop, "nothing stops the chunk")


def main() raises:
    run()
    print("typedef v6: defineTypeOp's theorems are equations of abstractions, and appThm applies them")
