"""The bridge-rule expansion generator on produced articles (KC1.14; sequents page, Definition Q-13).

For every proof row of a sequent rule or a declaration kind that the
producer writes, `br_expand` gives a macro whose case fits the row's kind,
whose step count is within the case's bound, whose premises cite earlier
steps or premise rows only, and whose last claim is the row's stored
conclusion. The generator is untrusted: this test checks its shape only.
The reference checker judges the instances.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import DagBank, ProofId, T_PROOF
from judgment_core.checker.dag_view import DagCheckView
from judgment_core.checker_scratch import ScratchLimits
from judgment_core.testing.br_expand import br_expand
from judgment_core.testing.br_format import J_STEP, REF_BANK, bound, case_fits, dump
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from judgment_store._construction_dag import _DagConstruction
from store.support.st9_bank import Core


def _articles() -> List[String]:
    return [
        "tests/store/corpus/article_checked_expanded_choice.art",
        "tests/store/corpus/article_checked_expanded_eta.art",
        "tests/store/corpus/article_checked_forall.art",
        "tests/store/corpus/article_checked_reuse_local.art",
        "tests/store/corpus/article_checked_specification.art",
        "tests/store/corpus/article_checked_type_erased_parameter.art",
        ".cache/opentheory/axiom-choice-1.8/axiom-choice.art",
        ".cache/opentheory/axiom-extensionality-1.9/axiom-extensionality.art",
        ".cache/opentheory/bool-class-1.26/bool-class.art",
        ".cache/opentheory/bool-def-1.11/bool-def.art",
        ".cache/opentheory/bool-ext-1.12/bool-ext.art",
        ".cache/opentheory/bool-int-1.18/bool-int.art",
    ]


def _expand_all(path: String, mut rows: Int, mut steps: Int, mut by_case: List[Int]) raises:
    var text: String
    with open(path, "r") as f:
        text = f.read()
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var core = Core(bank, w[])
    _ = core
    var budget = Budget(UInt64.MAX)
    var engine = _DagConstruction(w, ScratchLimits(1 << 16, 1 << 28), budget)
    var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(w), _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
    var chunk = _decode_article_chunk(text, 1 << 20, 1 << 20, budget)
    _produce_chunk(producer, chunk.text, chunk.lines, budget)
    producer.finish(budget)
    var view = w[].view()
    for seq in range(Int(view.top())):
        var where = view.locate(UInt64(seq))
        if where.table != T_PROOF:
            continue
        var kind = view.proof(ProofId(where.index)).rule
        var got = br_expand(DagCheckView(view), UInt64(seq))
        if kind >= 0x40:
            assert_true(not got, "a natural-deduction row is not expanded")
            continue
        assert_true(Bool(got), "every sequent and declaration row is expanded")
        var m = got.take()
        rows += 1
        steps += len(m.steps)
        by_case[Int(m.line)] += 1
        if not case_fits(m.line, kind) or len(m.steps) > bound(m.line, m.peel) or len(m.steps) == 0:
            print(path, "kind", Int(kind))
            print(dump(m))
        assert_true(case_fits(m.line, kind), "the case fits the row's kind")
        assert_true(len(m.steps) > 0 and len(m.steps) <= bound(m.line, m.peel), "within the bound")
        for i in range(len(m.steps)):
            for p in m.steps[i].premises:
                if p.kind == J_STEP:
                    assert_true(Int(p.index) < i, "a step cites earlier steps")
        ref last = m.steps[len(m.steps) - 1].claim.conclusion
        assert_true(last.kind == REF_BANK and last.index == view.proof(ProofId(where.index)).conclusion.index,
                    "the last claim is the stored conclusion")


def main() raises:
    var rows = 0
    var steps = 0
    var by_case = List[Int](length=32, fill=0)
    for a in _articles():
        _expand_all(a, rows, steps, by_case)
    print("br_expand:", rows, "rows,", steps, "instances")
    var line = String("by case:")
    for c in range(len(by_case)):
        if by_case[c] > 0:
            line += String(" ", c, ":", by_case[c])
    print(line)
    assert_true(rows > 0, "rows expanded")
    print("test_br_expand: ok")
