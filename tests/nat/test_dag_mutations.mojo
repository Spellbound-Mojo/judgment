"""Mutated proof rows of the natural numbers are refused by the DAG checker (K1.10)."""
from std.collections import Dict
from std.testing import assert_true

from termbank import Budget
from termbank.dag import NodeId, ProofId, proof_layout
from termbank.dag import DeclId as DagDecl
from judgment_core.checker import DagCheckView, check_dag_chunk
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell import Session
from judgment_nat import build_nat, recognize

from nat.support.dag_profile import dag_session, decl_count, declare_profile


def _proof_slots(layout: StaticString) -> List[Int]:
    var out = List[Int]()
    var i = 0
    for c in layout.codepoint_slices():
        if c == "*" or c == "?":
            break
        if c == "J":
            out.append(i)
        i += 1
    return out^


def _rows(s: Session, root: UInt32) raises -> List[UInt32]:
    var view = s._state[].ws[][].view()
    var out: List[UInt32] = [root]
    var seen = Dict[Int, Bool]()
    seen[Int(root)] = True
    var at = 0
    while at < len(out):
        var p = ProofId(out[at])
        at += 1
        for i in _proof_slots(proof_layout(view.proof_rule(p))):
            if i < Int(view.proof_ops_count(p)):
                var q = view.proof_operand(p, i)
                if Int(q) not in seen:
                    seen[Int(q)] = True
                    out.append(q)
    return out^


def _proof_of(s: Session, decl: Int) raises -> UInt32:
    var view = s._state[].ws[][].view()
    var at = DagDecl(UInt32(decl))
    var n = Int(view.decl_operand(at, 2))
    return view.decl_operand(at, 3 + n)


def _refused(s: Session, row: UInt32, conclusion: NodeId, ops: List[UInt32]) raises -> Bool:
    ref ws = s._state[].ws[][]
    var before = ws.view().top()
    var r = ws.view().proof(ProofId(row))
    var ops32 = ops.copy()
    var budget = Budget(UInt64.MAX)
    _ = ws.writer().intern_proof(r.rule, Span(ops32), conclusion, r.hyps, r.deps, r.context, r.signature, r.home,
                                 budget)
    _ = ws.writer().publish()
    var cv = ws.view()
    assert_true(cv.top() > before, "the mutated row is a new row")
    var scratch = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(cv), Chunk(before, cv.top()), Budget(UInt64.MAX), scratch)
    return len(verdict.refused) > 0 or Bool(verdict.stop)


def test_mutated_proofs_fail() raises:
    var s = dag_session()
    declare_profile(s)
    var budget = Budget(UInt64.MAX)
    var first = decl_count(s)
    _ = build_nat(s, recognize(s, budget), budget)
    var cases = 0
    for row in [5, 11, 25, 32]:
        var rows = _rows(s, _proof_of(s, first + row - 1))
        var size = len(rows)
        assert_true(size >= 6, String("row ", row, ": a proof of ", size, " rows"))
        for how in range(2):
            for i in [size // 3, size // 2, size - 2]:
                var view = s._state[].ws[][].view()
                var p = ProofId(rows[i])
                var r = view.proof(p)
                var ops = List[UInt32]()
                for k in range(Int(view.proof_ops_count(p))):
                    ops.append(view.proof_operand(p, k))
                var conclusion = r.conclusion
                var others = List[Int]()
                for j in range(1, size):
                    var q = rows[(i + j) % size]
                    if view.proof(ProofId(q)).conclusion.index != r.conclusion.index and len(others) < 2:
                        others.append(Int(q))
                assert_true(len(others) == 2, "other conclusions to substitute")
                var other = others[0]
                var swapped = False
                if how == 1:
                    for k in _proof_slots(proof_layout(r.rule)):
                        if k < len(ops) and not swapped:
                            var before = view.proof(ProofId(ops[k])).conclusion.index
                            if view.proof(ProofId(UInt32(other))).conclusion.index != before:
                                ops[k] = UInt32(other)
                                swapped = True
                if not swapped:
                    conclusion = view.proof(ProofId(UInt32(others[how]))).conclusion
                assert_true(_refused(s, rows[i], conclusion, ops),
                            String("row ", row, ": mutated proof row ", i, " (how ", how, ") accepted"))
                cases += 1
    assert_true(cases == 24, String(cases, " cases"))


def run() raises:
    """Run the test's checks."""
    test_mutated_proofs_fail()
    print("dag mutations: ok")


def main() raises:
    run()
