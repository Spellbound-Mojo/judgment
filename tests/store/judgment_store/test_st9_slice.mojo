"""The article vertical slice through S2's construction engine (P1.3).

An article runs through the producer, `_DagConstruction` and the bank's
shared writer; the bank is checked in parallel, published as an ST9
partition, loaded into a fresh bank, rechecked in parallel and published
again to the same bytes (`store.support.st9_slice`).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank
from judgment_core import ScratchLimits
from judgment_store._producer import _Producer, _ProducerLimits
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._construction_dag import _DagConstruction
from store.support.st9_bank import Core
from store.support.st9_slice import SliceReport, slice_roundtrip


comptime BOOL_T = String(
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
"""The type bool, T : bool, ⊢ T = T by refl and by deductAntisym of two assumes, and thm of the latter (S2's test article)."""


def slice(article: String) raises -> SliceReport:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    var budget = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    return slice_roundtrip(article, bank, core, producer, 4)


def bool_t() raises:
    """The bool/T article through the slice: the regression for two reload gaps, both closed.

    1. The engine's signature theory is the root theory, as the loader
       rebuilds a partition's theories over the core's root; it was the
       empty theory, and the fresh bank refused the `Proven`
       (MISMATCH, `DETAIL_SIGNATURE`).
    2. A spine prefix such as `eq[bool]` that a partition does not publish
       stays in scratch while the flattened spine maps (KC1.8, item 4).
    """
    var r = slice(BOOL_T)
    assert_true(r.declarations >= 2, "the constant T and the theorem at least")
    assert_equal(r.exports, 1, "one thm")
    print("bool/T article:", r.declarations, "declarations,", r.exports, "export,", r.rows, "rows verified,",
          r.reloaded, "after reload,", r.bytes, "bytes")


def run() raises:
    """Run the test's checks."""
    var empty = slice("6\nversion\n")
    assert_equal(empty.declarations, 0, "a version line declares nothing")
    assert_equal(empty.exports, 0)
    bool_t()


def main() raises:
    run()
    print("st9 slice: article, producer, bank, check, library, fresh bank, recheck")
