"""An article variable whose name begins with `·` (D10): the converter escapes it, the article writer removes the escape.

Names that begin with U+00B7 `·` are reserved for the engine's and the
shell's internal locals. The converter stores an article variable `·x`
under `··x`, and `x` under `x`, so article names, reserved names and
escaped article names are three disjoint sets. An article variable is its
name and type: x : bool, y : bool and x : bool → bool are three locals. The OpenTheory writer
names each local as the article did: `··x` as `·x`, and `x` and a
reserved `·value` unchanged.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, LocalId, T_LOCAL
from judgment_core import ScratchLimits
from judgment_store._construction_dag import _DagConstruction
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._opentheory_writer import _ArticleWriter
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._st9_bank import _St9Core


comptime ARTICLE = String(
    "6\nversion\n",
    # 0 bool; 1 ·x : bool; 2 x : bool; 3 the term ·x; 4 the term x
    "\"bool\"\ntypeOp\nnil\nopType\n0\ndef\npop\n",
    "\"·x\"\n0\nref\nvar\n1\ndef\npop\n",
    "\"x\"\n0\nref\nvar\n2\ndef\npop\n",
    "1\nref\nvarTerm\n3\ndef\npop\n",
    "2\nref\nvarTerm\n4\ndef\npop\n",
    # 5 bool -> bool; 6 y : bool; 7 x : bool -> bool; 8 x : bool again, the same variable as 2
    "\"->\"\ntypeOp\n0\nref\n0\nref\nnil\ncons\ncons\nopType\n5\ndef\npop\n",
    "\"y\"\n0\nref\nvar\n6\ndef\npop\n",
    "\"x\"\n5\nref\nvar\n7\ndef\npop\n",
    "\"x\"\n0\nref\nvar\n8\ndef\npop\n",
    "8\nref\nvarTerm\n9\ndef\npop\n",
)


def main() raises:
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = _St9Core(bank, w[])
    var before = Int(w[].view().count[T_LOCAL]())
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), b)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w),
                                                                _ProducerLimits(1 << 16, 1 << 24, 1 << 24, 4096))
    var chunk = _decode_article_chunk(ARTICLE, 4096, 1 << 22, b)
    _produce_chunk(producer, chunk.text, chunk.lines, b)
    producer.finish(b)
    _ = w[].publish()
    var view = w[].view()
    var stored = List[String]()
    var ids = List[UInt32]()
    for l in range(before, Int(view.count[T_LOCAL]())):
        var bytes = List[UInt8]()
        view.append_bytes(view.local(LocalId(UInt32(l))).name, bytes)
        stored.append(String(unsafe_from_utf8=bytes))
        ids.append(UInt32(l))
    assert_equal(len(stored), 4, "four article variables: ·x, x : bool, y : bool and x : bool → bool")
    assert_equal(stored[0], "··x", "·x is stored with one more ·")
    assert_equal(stored[1], "x", "x is stored as it is")
    assert_equal(stored[2], "y", "y : bool, another local than x : bool")
    assert_equal(stored[3], "x", "x : bool → bool, another local than x : bool")
    assert_true(view.local(LocalId(ids[1])).type.index != view.local(LocalId(ids[3])).type.index, "of another type")
    # A reserved name of the engine's, beside them.
    var value = w[].intern_bytes(String("·value").as_bytes(), b)
    var reserved = producer.engine.engine.variable(UInt64(value.index), UInt64(view.core().prop), b)
    var writer = _ArticleWriter(w[].view())
    assert_equal(writer.local_name(ids[0]), "·x", "the writer removes the escape")
    assert_equal(writer.local_name(ids[1]), "x", "an article name is written as it is")
    assert_equal(writer.local_name(UInt32(reserved)), "·value", "so is a reserved name")
    assert_true(ids[0] != ids[1] and UInt32(reserved) != ids[0], "three locals")
    print("article names: ·x stored as ··x and written as ·x; x and ·value unchanged; x:bool, y:bool and",
          "x:bool → bool distinct, x:bool again the same")
