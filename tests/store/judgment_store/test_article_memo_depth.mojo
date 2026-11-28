"""Deep worklists and scope cleanup on budget exhaustion (G2/G3, LG5)."""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, HeadId, NodeId
from judgment_core.checker import core_prefix
from judgment_core.checker_scratch import ScratchLimits
from judgment_shell import Session, forall
from judgment_shell._dag_bundles import _SyntaxComparison, _same_rows
from judgment_store._construction_types import Constructor
from judgment_store._opentheory_writer import _ArticleWriter
from judgment_store import StoreErrorKind
from library.support.dag_identity import checked_bank


def test_scope_unwind() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var x = d.bound_var("scope.x", d.prop_type())
    var y = d.bound_var("scope.y", d.prop_type())
    var a = forall(x, x == x)
    var b = forall(y, y == y)
    var acu = Dict[UInt32, Bool]()
    var comparison = _SyntaxComparison()
    # The entry is charged, its binder is installed, then child staging exhausts this allowance.
    var small = Budget(1)
    var refused = False
    try:
        _ = _same_rows(d._state[], a._row, b._row, acu, comparison, 0, small)
    except e:
        refused = e._is_limit()
    assert_true(refused)
    assert_equal(len(comparison.bound), 0, "LIMIT unwinds the installed binder pairing")
    assert_equal(len(comparison.results), 0, "the unfinished comparison is not cached")
    var retry = Budget(1000)
    assert_true(_same_rows(d._state[], a._row, b._row, acu, comparison, 0, retry))
    assert_equal(len(comparison.bound), 0)


def test_deep_open_terms() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var setup = Budget(UInt64.MAX)
    _ = core_prefix(w[], setup)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), setup)
    var core = w[].view().core()
    var empty = List[NodeId]()
    var node = w[].intern_node(HeadId(core.bvar), 0, Span(empty), setup).index
    for _ in range(4096):
        node = w[].intern_node(HeadId(core.and_), 0, [NodeId(node), NodeId(core.true_)], setup).index
    var writer = _ArticleWriter(w[].view())
    var variable = writer.new_var("deep.x", core.prop, setup)
    var normalization = Budget(200_000)
    var result = writer.norm(node, [variable], c, normalization)
    assert_equal(result[0], -1)
    assert_equal(result[1], node)
    var binders: List[Int] = [variable]
    var emission = Budget(300_000)
    writer.term(node, binders, c, emission)
    assert_equal(len(binders), 1, "the caller's binder environment is preserved")
    assert_true(writer.out.byte_length() < 1_000_000)
    var lam = writer.raw(core.lam, 0, [core.prop, node], c, setup)
    var empty_binders = List[Int]()
    var before = writer.fresh
    var tiny = Budget(25)
    var refused = False
    try:
        writer.term(lam, empty_binders, c, tiny)
    except e:
        refused = e.kind == StoreErrorKind.LIMIT
    assert_true(refused)
    assert_true(writer.fresh > before, "emission entered the lambda before exhaustion")
    assert_equal(len(empty_binders), 0, "LIMIT also restores the caller's binders")


def run() raises:
    """Run the focused worklist and cleanup regressions."""
    test_scope_unwind()
    test_deep_open_terms()


def main() raises:
    run()
