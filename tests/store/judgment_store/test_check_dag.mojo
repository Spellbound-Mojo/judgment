"""Checking a termbank.dag bank through Store's driver (KC1.12): the submit loop, every refused row, and the theory gate."""
from std.testing import assert_equal, assert_true
from termbank.dag import FactRow, AnswerRow, VERDICT_THEORY, Verdict
from judgment_store._check_dag import _TheoryGate, _check_all, _check_rows
from store.support.dag_build import build


def run() raises:
    """Run the test's checks."""
    # Every committed row at 1, 2 and 4 workers: the watermark stops at the one wrong row, which the report names.
    var chunks = -1
    for workers in [1, 2, 4]:
        var built = build()
        var report = _check_all(built.bank, workers)
        assert_equal(report.watermark, built.bad, "the watermark stops at the wrong row")
        assert_equal(len(report.refused), 1, "one refused row")
        assert_equal(report.refused[0], built.bad, "the wrong row")
        assert_true(not report.waiting, "nothing waits")
        if chunks < 0:
            chunks = report.chunks
        assert_equal(report.chunks, chunks, "chunk cuts do not depend on workers")
    # The theory gate: the proof rows lie above the theory mark, so no chunk starts until the theory pass publishes them.
    var built = build()
    var view = built.bank.check_view()
    var mark = view.theory_mark()
    var top = view.top()
    assert_true(mark < top, "the proof rows lie above the theory mark")
    var gate = _TheoryGate(view)
    var held = _check_rows(built.bank, 4, top, gate)
    assert_true(held.waiting, "chunks wait for the theory pass")
    assert_equal(held.watermark, built.bank.watermark(), "nothing was submitted while waiting")
    # The theory pass, stood in for: it decides the rest.
    _ = built.bank.submit(Verdict(view, mark, top, top, 0, List[FactRow](), List[AnswerRow](), kind=VERDICT_THEORY))
    var done = _check_rows(built.bank, 4, top, gate)
    assert_true(not done.waiting, "the gate opens")
    assert_equal(done.watermark, built.bad, "then the watermark reaches the wrong row")


def main() raises:
    run()
    print("check dag: submit loop, refusals, theory gate")
