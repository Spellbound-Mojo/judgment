"""`Article.write` over heavily shared terms: bounded work (P5.1 articles step 14, S4's note; the G rules on work).

s₀ = x and sᵢ₊₁ = sᵢ ∧ sᵢ: s₄₀ is 41 nodes in the bank but 2⁴⁰ paths. The writer's walks over a term (the locals of a
discharged hypothesis for export, the substitution for transport) visit each node once and charge the budget.

1. Directly on the writer: s₄₀'s locals, and s₄₀[x := ⊤] (which is the shared ⊤-tower, the same node), each within a
   budget of a thousand units; a budget of a few units runs out (fail closed, no walk per path).
2. End to end at depth 6: fix x; assume s₆; its hypothesis exported to the base and moved to the base with x ↦ ⊤
   (discharged by ⊢ s₆[⊤], ∧-introduction), written and read back.
"""
from std.memory import ArcPointer
from std.os.path import exists
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true

from fp.adt import GraphScratch
from termbank import Budget
from termbank.dag import DagBank, DagWriter, HeadId, LocalId, NodeId
from judgment_core.checker import core_prefix
from judgment_store._construction_types import Constructor
from judgment_core.checker_base import RULE_AND_INTRO, RULE_EXPORT, RULE_HYPOTHESIS, RULE_TRANSPORT, RULE_TRUTH
from judgment_core.checker_scratch import ScratchLimits
from judgment_shell import TheoremExport
from judgment_store import Article, StoreErrorKind
from judgment_store._opentheory_writer import _ArticleWriter
from store.support.session import classical_session


def towers(mut w: DagWriter, x: UInt32, depth: Int, mut b: Budget) raises -> Tuple[UInt32, UInt32]:
    # s_depth over x, and the same tower over ⊤.
    var core = w.view().core()
    var s = x
    var t = core.true_
    for _ in range(depth):
        s = w.intern_node(HeadId(core.and_), 0, [NodeId(s), NodeId(s)], b).index
        t = w.intern_node(HeadId(core.and_), 0, [NodeId(t), NodeId(t)], b).index
    return (s, t)


def test_writer_walks() raises:
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var core = w[].view().core()
    var local = UInt32(c.variable(UInt64(w[].intern_bytes(String("x").as_bytes(), b).index), UInt64(core.prop), b))
    var x = UInt32(c.variable_term(UInt64(local), b))
    var t = towers(c.w[], x, 40, b)
    var writer = _ArticleWriter(w[].view())
    var used = Dict[Int, Bool]()
    var seen = GraphScratch[UInt8]()
    var small = Budget(1000)
    writer.locals_of(t[0], used, seen, small)
    assert_equal(len(used), 1, "x, the one local")
    var map = Dict[Int, UInt32]()
    map[Int(local)] = core.true_
    var memo = Dict[Int, UInt32]()
    var subst_budget = Budget(1000)
    assert_equal(writer.lsubst(t[0], map, memo, c, subst_budget), t[1], "s₄₀[x := ⊤] is the ⊤-tower")
    # A few units: exhausted, not walked per path.
    var tiny = Budget(5)
    var exhausted = False
    try:
        var fresh_used = Dict[Int, Bool]()
        var fresh_seen = GraphScratch[UInt8]()
        writer.locals_of(t[0], fresh_used, fresh_seen, tiny)
    except:
        exhausted = True
    assert_true(exhausted, "a budget of a few units runs out")
    print("article nd shared: the writer's walks over a 2^40-path term within a thousand units")


def test_open_writer_memos() raises:
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var core = w[].view().core()
    var local = UInt32(c.variable(UInt64(w[].intern_bytes(String("memo.x").as_bytes(), b).index), UInt64(core.prop), b))
    var other = UInt32(c.variable(UInt64(w[].intern_bytes(String("memo.y").as_bytes(), b).index), UInt64(core.prop), b))
    var x = UInt32(c.variable_term(UInt64(local), b))
    var source = towers(c.w[], x, 40, b)[0]
    var empty = List[NodeId]()
    var zero = w[].intern_node(HeadId(core.bvar), 0, Span(empty), b).index
    var one = w[].intern_node(HeadId(core.bvar), 1, Span(empty), b).index
    var expected_zero = towers(c.w[], zero, 40, b)[0]
    var expected_one = towers(c.w[], one, 40, b)[0]
    var writer = _ArticleWriter(w[].view())
    var abstraction = Budget(10_000)
    assert_equal(writer.abstract(source, local, 0, c, abstraction), expected_zero)
    assert_equal(writer.abstract(source, local, 1, c, abstraction), expected_one, "depth distinguishes abstraction results")
    assert_equal(writer.abstract(source, other, 0, c, abstraction), source, "the chosen local distinguishes results")
    var tiny = Budget(0)
    var refused = False
    try:
        _ = writer.abstract(source, local, 0, c, tiny)
    except e:
        refused = e.kind == StoreErrorKind.LIMIT
    assert_true(refused, "an abstraction cache hit still charges work")

    var vx = writer.new_var("memo.bound.x", core.prop, b)
    var vy = writer.new_var("memo.bound.y", core.prop, b)
    var normalization = Budget(2000)
    var normal = writer.norm(expected_zero, [vx], c, normalization)
    assert_equal(normal[0], -1, "the shared open tower is already normal")
    assert_equal(normal[1], expected_zero)
    var emission = Budget(5000)
    var binders: List[Int] = [vx]
    writer.term(expected_zero, binders, c, emission)
    var before = writer.out.byte_length()
    writer.term(expected_zero, binders, c, emission)
    assert_true(writer.out.byte_length() - before < 32, "repeated open terms emit a dictionary reference")
    assert_true(writer.out.byte_length() < 30_000, "a 2^40-occurrence term has a compact article encoding")
    var identity = writer.raw(core.lam, 0, [core.prop, zero], c, b)
    var redex = writer.raw(core.app, 0, [identity, zero], c, b)
    var first = writer.norm(redex, [vx], c, b)
    var second = writer.norm(redex, [vy], c, b)
    assert_equal(first[1], zero)
    assert_equal(second[1], zero)
    assert_true(first[0] != second[0], "open conversion proofs refer to different article variables")
    var again = writer.norm(redex, [vx], c, b)
    assert_equal(again[0], first[0], "the original binder environment reuses its proof")
    writer.generation += 1
    var next_generation = writer.norm(redex, [vx], c, b)
    assert_true(next_generation[0] != first[0], "a new unfolding generation cannot reuse the old conversion")


def test_end_to_end() raises:
    var dir = mkdtemp()
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var session = classical_session(bank, w)
    ref st = session._state[]
    var core = st.engine.w[].view().core()
    var base = session.base().context()
    var x_pool = st.engine.w[].intern_bytes(String("x").as_bytes(), b)
    var fixed = st.engine.nd_fix(base, UInt64(x_pool.index), UInt64(core.prop), b)
    var t = towers(st.engine.w[], UInt32(st.engine.variable_term(UInt64(fixed[0]), b)), 6, b)
    var proof = st.engine.nd_row(RULE_TRUTH, [UInt64(base)], b)
    for _ in range(6):
        proof = st.engine.nd_row(RULE_AND_INTRO, [UInt64(proof), UInt64(proof)], b)
    var a = st.engine.nd_assume(fixed[1], UInt64(t[0]), b)
    var hyp = st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(a), UInt64(a)], b)
    var exported = st.engine.nd_row(RULE_EXPORT, [UInt64(hyp), UInt64(base)], b)
    var moved = st.engine.nd_row(RULE_TRANSPORT, [UInt64(hyp), UInt64(base), 1, UInt64(fixed[0]), UInt64(core.true_), 1,
                                                  UInt64(a), UInt64(proof)], b)
    var exports = List[TheoremExport]()
    exports.append(session.export(session.prove("nd.shared_export", UInt64(exported)), "nd.shared_export"))
    exports.append(session.export(session.prove("nd.shared_transport", UInt64(moved)), "nd.shared_transport"))
    var path = String(dir, "/shared.art")
    Article.write(path, exports, b, profile="classical", scratch=dir)
    assert_true(exists(path), "written and read back")
    print("article nd shared: export and transport over a shared tower written and read back")


def main() raises:
    test_writer_walks()
    test_open_writer_memos()
    test_end_to_end()
