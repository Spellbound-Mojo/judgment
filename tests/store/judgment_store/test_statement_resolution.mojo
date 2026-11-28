"""One assumption per statement (Rule L1): an article axiom that an earlier provider states declares nothing.

bool-def defines the Boolean constants and proves their theorems; bool-int
restates them as its axioms. Run through one producer into one bank, the
second article declares no Axiom: each of its axioms is proved by the
earlier provider's row (an `axiom` row of a `Proven`, or a definition's
row), with an `inst` row where the type variables differ. Every row then
passes the theory pass and the checker.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DECL_AXIOM, DECL_PROVEN, DagBank, DeclId, T_DECL
from judgment_core import ScratchLimits
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._construction_dag import _DagConstruction
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from store.support.st9_bank import Core
from store.support.st9_slice import publish_sink, verify

comptime BOOL_DEF = ".cache/opentheory/bool-def-1.11/bool-def.art"
comptime BOOL_INT = ".cache/opentheory/bool-int-1.18/bool-int.art"


def produce(mut producer: _Producer[_DagConstruction, _DagWriterSink], path: String) raises:
    # As the conversion driver runs each article.
    producer.begin_article()
    var text: String
    with open(path, "r") as f:
        text = f.read()
    var b = Budget(UInt64.MAX)
    var chunk = _decode_article_chunk(text, 4096, 1 << 22, b)
    _produce_chunk(producer, chunk.text, chunk.lines, b)
    producer.finish(b)
    publish_sink(producer)


def axioms(mut bank: DagBank) raises -> Int:
    var view = bank.check_view()
    var n = 0
    for d in range(Int(view.count[T_DECL]())):
        if view.decl_kind(DeclId(UInt32(d))) == DECL_AXIOM:
            n += 1
    return n


def distinct_providers(mut bank: DagBank) raises:
    # No two Axiom or Proven declarations state the same statement (statements are in key form).
    var view = bank.check_view()
    var seen = List[UInt32]()
    for d in range(Int(view.count[T_DECL]())):
        var kind = view.decl_kind(DeclId(UInt32(d)))
        if kind == DECL_AXIOM or kind == DECL_PROVEN:
            var stmt = view.decl_operand(DeclId(UInt32(d)), 1)
            assert_true(stmt not in seen, "one provider per statement")
            seen.append(stmt)


def run() raises:
    """Run the test's checks."""
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    _ = core
    var budget = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    produce(producer, BOOL_DEF)
    var before = axioms(bank)
    produce(producer, BOOL_INT)
    var after = axioms(bank)
    print("axioms: after bool-def", before, "after bool-int", after)
    assert_equal(after, before, "bool-int's axioms restate bool-def's statements and declare nothing")
    distinct_providers(bank)
    _ = verify(bank, 4, "bool-def then bool-int")


def main() raises:
    run()
