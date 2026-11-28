"""Independent checks of standard OpenTheory specification and type-definition rows (P3.4, G16).

The kernel checks every produced row first. The reference checker, its batch
interface and the bridge-rule reference then check the declaration rows.
A type definition's row must refuse its other fact as a replacement conclusion.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import (
    DECL_TYPE_DEFINITION, DagBank, DagView, DagWriter, DeclId, NodeId, ProofId,
    T_PROOF,
)
from judgment_core import Scratch, ScratchLimits, check_theory
from judgment_core.checker.dag_view import DagCheckView
from judgment_core.testing.br_expand import br_expand
from judgment_core.testing.br_reference import br_verdict
from judgment_core.testing.reference_checker import ReferenceChecker, _Expected, _Ref, reference_check
from judgment_store._opentheory_decode import _decode_article_chunk
from judgment_store._check_dag import _check_all
from judgment_store._construction_dag import _DagConstruction
from judgment_store._producer import _Producer, _ProducerLimits, _produce_chunk
from judgment_store._producer_dag import _DagWriterSink
from store.support.st9_bank import Core


struct _Bank(Movable):
    var bank: DagBank
    var w: ArcPointer[DagWriter]

    def __init__(out self, path: String) raises:
        var text: String
        with open(path, "r") as f:
            text = f.read()
        self.bank = DagBank()
        self.w = ArcPointer(self.bank.writer())
        var core = Core(self.bank, self.w[])
        _ = core
        var budget = Budget(UInt64.MAX)
        var engine = _DagConstruction(self.w, ScratchLimits(1 << 16, 1 << 28), budget)
        var producer = _Producer[_DagConstruction, _DagWriterSink](engine^, _DagWriterSink(self.w),
                                                                   _ProducerLimits(1 << 16, 1 << 20, 1 << 20, 4096))
        var chunk = _decode_article_chunk(text, 1 << 20, 1 << 20, budget)
        _produce_chunk(producer, chunk.text, chunk.lines, budget)
        producer.finish(budget)
        # The kernel first: the theory pass, then every row.
        _ = self.w[].publish()
        var view = self.bank.check_view()
        var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
        var tv = check_theory(view, view.theory_mark(), view.top(), Budget(UInt64.MAX), ts)
        if tv.stop:
            raise Error(String(path, ": the theory pass refused a row: ", tv.stop.value()))
        _ = self.bank.submit(tv^.take())
        var report = _check_all(self.bank, 2)
        if len(report.refused) > 0 or report.watermark != self.bank.committed():
            raise Error(String(path, ": the kernel refused ", len(report.refused), " rows"))


def _refused_with(v: DagView, row: ProofId, d: DeclId, wrong: Int, mut r: _Ref) raises -> Bool:
    # The row's `use` checked against `wrong` instead of its own statement: refused, or raises REFUSED.
    var e = _Expected()
    try:
        return not r.use(row, d, wrong, e)
    except err:
        return String(err).startswith("REFUSED: ")


def _check(path: String, mut seen: List[Int]) raises:
    var b = _Bank(path)
    var v = b.bank.check_view()
    var batch = ReferenceChecker(v)
    # Each proof row's sequence number, which `br_expand` takes.
    var seq_of = List[UInt64](length=Int(v.count[T_PROOF]()), fill=0)
    for s in range(Int(v.top())):
        var where = v.locate(UInt64(s))
        if where.table == T_PROOF:
            seq_of[Int(where.index)] = UInt64(s)
    for i in range(Int(v.count[T_PROOF]())):
        var p = ProofId(UInt32(i))
        var rule = v.proof_rule(p)
        if rule != 0x13 and rule != 0x14:
            continue
        var d = DeclId(v.proof_operand(p, 0))
        var k = v.decl_kind(d)
        seen[Int(rule) - 0x13] += 1
        var what = String(path, " row ", i, " (kind ", rule, ")")
        assert_true(reference_check(v, p), String(what, ": reference_check"))
        assert_true(batch.check(p), String(what, ": ReferenceChecker"))
        var m = br_expand(DagCheckView(v), seq_of[i])
        assert_true(Bool(m), String(what, ": br_expand"))
        assert_equal(br_verdict(v, m.value(), True), String(), String(what, ": br_verdict"))
        # A statement the row does not license is refused.
        var r = _Ref(v)
        var part = v.proof_operand(p, 1)
        if k == DECL_TYPE_DEFINITION:
            var other = r.type_definition_fact(d, 7 - part)
            assert_true(Bool(other) and _refused_with(v, p, d, other.value(), r), String(what, ": the other fact"))


def main() raises:
    var seen: List[Int] = [0, 0]
    for name in ["article_checked_specification", "article_checked_type_erased_parameter"]:
        _check(String("tests/store/corpus/", name, ".art"), seen)
    for j in range(2):
        assert_true(seen[j] > 0, String("no row of kind ", 0x13 + j, " among the fixtures"))
    print("test_reference_decls: specification and type-definition rows:", seen[0], seen[1])
