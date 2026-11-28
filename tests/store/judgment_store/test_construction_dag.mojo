"""An article through the producer, the construction engine and the bank, then the checker (P1.3).

The producer runs over `_DagConstruction` and `_DagWriterSink`, which
share the bank's writer. The minimal theory pass decides its
declarations and theories, and the checker then passes every row the
article produced.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix
from judgment_core.checker.theory import check_theory
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._construction_dag import _DagConstruction


def test_article() raises:
    # bool, T : bool, ⊢ T = T by refl and by deductAntisym of two assumes, the term T = T, and thm of the latter.
    var text = String(
        "6\nversion\n",
        "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n",
        "\"T\"\nconst\n0\nref\nconstTerm\n1\ndef\n",
        "refl\n2\ndef\npop\n",
        "1\nref\nassume\n3\ndef\npop\n",
        "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n4\ndef\npop\n",
        "\"->\"\ntypeOp\n0\nref\n4\nref\nnil\ncons\ncons\nopType\n5\ndef\npop\n",
        "\"=\"\nconst\n5\nref\nconstTerm\n1\nref\nappTerm\n1\nref\nappTerm\n6\ndef\npop\n",
        "3\nref\n3\nref\ndeductAntisym\n2\nref\nsym\npop\n",
        "nil\n6\nref\nthm\n",
    )
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var budget = Budget(UInt64.MAX)
    _ = core_prefix(w[], budget)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    var chunk = _decode_article_chunk(text, 4096, 1 << 20, budget)
    _produce_chunk(producer, chunk.text, chunk.lines, budget)
    producer.finish(budget)
    assert_equal(len(producer.exports), 1, "one export")
    assert_equal(len(producer.stack), 0, "the stack is empty")
    # The theory pass decides the declarations and theories.
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    if tv.stop:
        print("theory pass stopped", tv.stop.value())
    assert_true(not tv.stop, "the theory pass accepts the article's declarations")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    for f in verdict.refused:
        print("refused", f)
    if verdict.stop:
        print("stopped", verdict.stop.value())
    assert_equal(len(verdict.refused), 0, "every produced row passes")
    assert_true(not verdict.stop, "nothing stops the chunk")
    assert_equal(verdict.passed_end, top, "the whole bank passes")


def run() raises:
    """Run the test's checks."""
    test_article()
    print("test_construction_dag: ok")


def main() raises:
    run()
