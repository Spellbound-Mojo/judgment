"""ST9.9's mark and number passes over a real `DagBank`: ST9.10's proof committed to a bank and published as rows."""
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import (
    CtxId, DECL_AXIOM, DECL_CONSTANT, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, DSetId, DagBank, DagWriter, DeclId,
    HSetId, NONE, NodeId, PoolId, TheoryId,
)
from judgment_store import StoreErrorKind
from judgment_store._st9_rows import (
    _St9Rows, _T_REF, _T_DECL, _T_TYPE, _T_SPINE, _T_THEORY, _T_CONTEXT, _T_HSET, _T_DSET, _T_PROOF,
)
from judgment_store._st9_codec import _st9_encode, _st9_decode
from judgment_store._st9_writer import _NoOperands, _St9Selection, _st9_rows_from_bank, _St9Chain, _st9_chain_rows


def name(mut w: DagWriter, text: String) raises -> UInt32:
    var b = Budget(UInt64.MAX)
    return w.intern_bytes(text.as_bytes(), b).index


def node(mut w: DagWriter, head: UInt32, children: List[NodeId]) raises -> NodeId:
    from termbank.dag import HeadId
    var b = Budget(UInt64.MAX)
    return w.intern_node(HeadId(head), 0, Span(children), b)


def run() raises:
    """Run the test's checks."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var none = DeclId(NONE)
    var tvar = w.register_head(String("tvar").as_bytes(), 0, True, 2, 0, False, 0, none, b, kind=5)
    var root = w.intern_theory(Span(List[UInt32]()), 0, TheoryId(NONE), b)
    var no_deps = w.intern_dset(Span(List[UInt64]()), b)
    var empty_frame = w.intern_context(CtxId(NONE), root, no_deps)
    var core = w.new_segment(root)
    # The logic core: Prop, the arrow, True, eq, propext.
    var prop_ops = [name(w, "Prop"), UInt32(0)]
    var prop_d = w.declare(DECL_TYPE_CONSTRUCTOR, core, root, Span(prop_ops))
    var prop_h = w.register_head(String("type:Prop").as_bytes(), 0, False, 0, 0, False, 0, prop_d, b, kind=7)
    var prop = node(w, prop_h.index, List[NodeId]())
    var arrow_ops = [name(w, "fun"), UInt32(2)]
    var arrow_d = w.declare(DECL_TYPE_CONSTRUCTOR, core, root, Span(arrow_ops))
    var arrow = w.register_head(String("arrow").as_bytes(), 2, False, 0, 0, False, 0, arrow_d, b, kind=7)
    var alpha = w.intern_node(tvar, UInt64(name(w, "a")), Span(List[NodeId]()), b)
    var true_ops = [name(w, "True"), prop.index, UInt32(0)]
    var true_d = w.declare(DECL_CONSTANT, core, root, Span(true_ops))
    var true_h = w.register_head(String("const:True").as_bytes(), 0, True, 0, 0, False, 0, true_d, b, kind=6)
    var true_n = node(w, true_h.index, List[NodeId]())
    var a_prop = node(w, arrow.index, [alpha, prop])
    var eq_type = node(w, arrow.index, [alpha, a_prop])
    var eq_ops = [name(w, "eq"), eq_type.index, UInt32(1), alpha.index]
    var eq_d = w.declare(DECL_CONSTANT, core, root, Span(eq_ops))
    var eq_h = w.register_head(String("const:eq").as_bytes(), 1, True, 0, 0, False, 0, eq_d, b, kind=6)
    var px_ops = [name(w, "propext"), true_n.index, UInt32(0)]
    var propext = w.declare(DECL_AXIOM, core, root, Span(px_ops))
    # The proof of ST9.10.
    var tt = node(w, eq_h.index, [prop, true_n, true_n])
    var no_hyps = w.intern_hset(Span(List[NodeId]()), b)
    var refl = w.intern_proof(0x00, Span([true_n.index]), tt, no_hyps, no_deps, empty_frame, root, root, b)
    var hyp = w.intern_hset(Span([tt]), b)
    var assume = w.intern_proof(0x06, Span([tt.index]), tt, hyp, no_deps, empty_frame, root, root, b)
    var ttt = node(w, eq_h.index, [prop, tt, tt])
    var px_items = [(UInt64(1) << 32) | UInt64(propext.index)]
    var px_deps = w.intern_dset(Span(px_items), b)
    var da = w.intern_proof(0x08, Span([assume.index, refl.index]), ttt, no_hyps, px_deps, empty_frame, root, root, b)
    # The partition's own declaration, in a segment of its own.
    var mine = w.new_segment(root)
    var demo_ops = [name(w, "demo.tt"), ttt.index, UInt32(0), da.index]
    var demo = w.declare(DECL_PROVEN, mine, root, Span(demo_ops))
    _ = w.publish()

    var view = bank.check_view()
    var sel = _St9Selection(64, core.index)
    sel.import_declaration(prop_d, 0)
    sel.import_declaration(true_d, 1)
    sel.import_declaration(eq_d, 2)
    sel.import_declaration(propext, 3)
    sel.import_declaration(arrow_d, 4)
    sel.own_declaration(demo, 0)
    sel.export(da)
    # Nothing is verified yet: a library refuses unverified rows.
    var refused = False
    try:
        _ = _st9_rows_from_bank(view, sel, _NoOperands(), b)
    except e:
        refused = e.kind == StoreErrorKind.LIBRARY
    assert_true(refused, "unverified rows are refused")
    var rows = _st9_rows_from_bank(view, sel, _NoOperands(), b, require_verified=False)
    # ST9.10's eighteen rows: four references, Prop, True, the root theory, the empty frame, two equations,
    # two hypothesis sets, two dependency sets, three proofs and the own declaration. Heads, names and the
    # arrow are not reached from the roots.
    assert_equal(rows.count(), 18, "rows")
    var counts = List[Int](length=256, fill=0)
    for i in range(rows.count()):
        counts[Int(rows.tag(i))] += 1
    assert_equal(counts[Int(_T_REF)], 4, "REF rows")
    assert_equal(counts[Int(_T_DECL)], 1, "DECL rows")
    assert_equal(counts[Int(_T_TYPE)], 1, "type rows")
    assert_equal(counts[Int(_T_SPINE)], 3, "spine rows")
    assert_equal(counts[Int(_T_THEORY)], 1, "THEORY rows")
    assert_equal(counts[Int(_T_CONTEXT)], 1, "CONTEXT rows")
    assert_equal(counts[Int(_T_HSET)], 2, "HSET rows")
    assert_equal(counts[Int(_T_DSET)], 2, "DSET rows")
    assert_equal(counts[Int(_T_PROOF)] + counts[Int(_T_PROOF) + 6] + counts[Int(_T_PROOF) + 8], 3, "PROOF rows")
    # The deductAntisym row cites the assume row, then the refl row, and its deps are {propext}.
    var last_proof = -1
    for i in range(rows.count()):
        if rows.tag(i) == _T_PROOF + 8:
            last_proof = i
    assert_true(last_proof > 0, "the deductAntisym row")
    assert_equal(len(sel.proof_rows), 1)
    assert_equal(sel.proof_rows[0], last_proof, "the export's proof row")
    assert_equal(rows.tag(Int(rows.op(last_proof, 0))), _T_PROOF + 6, "first premise: assume")
    assert_equal(rows.tag(Int(rows.op(last_proof, 1))), _T_PROOF, "second premise: refl")
    var deps = Int(rows.op(last_proof, 4))
    assert_equal(rows.tag(deps), _T_DSET, "deps")
    assert_equal(rows.op(deps, 0), 1, "one declaration")
    assert_equal(rows.tag(Int(rows.op(deps, 4))), _T_REF, "propext is imported")
    assert_equal(rows.op(Int(rows.op(deps, 4)), 0), 3, "propext's section-1 position")
    # The empty frame has no parent, and the rows encode and decode.
    var budget = Budget(UInt64.MAX)
    var enc = _st9_encode(rows, 5, 1, budget)
    var back = _st9_decode(enc.directory, enc.blocks, enc.root.copy(), 5, 1, budget)
    assert_equal(back.count(), 18, "decoded rows")
    for i in range(18):
        assert_equal(back.tag(i), rows.tag(i), "decoded tags")
    # Unreachable rows must neither change the bytes nor consume traversal work.
    for i in range(32768):
        _ = name(w, String("unreachable.", i))
    _ = w.publish()
    var chain = _St9Chain(bank.check_view())
    var exhausted = Budget(1)
    var limited = False
    try:
        _ = _st9_chain_rows(bank.check_view(), sel, _NoOperands(), chain, exhausted, require_verified=False)
    except e:
        limited = e.kind == StoreErrorKind.LIMIT
    assert_true(limited, "bounded reachability walk fails before publication")
    var retry_budget = Budget(1024)
    var retried = _st9_chain_rows(bank.check_view(), sel, _NoOperands(), chain, retry_budget, require_verified=False)
    assert_true(retried.tags == rows.tags and retried.ops == rows.ops, "failure restores chain numbering for retry")
    var bounded = Budget(1024)
    var same = _st9_rows_from_bank(bank.check_view(), sel, _NoOperands(), bounded, require_verified=False)
    assert_true(same.tags == rows.tags, "unreachable suffix preserves row kinds")
    assert_true(same.ops == rows.ops, "unreachable suffix preserves numbering and operands")
    var again = _st9_encode(same, 5, 1, budget)
    assert_true(again.directory == enc.directory, "same encoded directory")
    assert_true(again.blocks == enc.blocks, "same encoded blocks")


def main() raises:
    run()
    print("st9 writer: ST9.10's proof from a bank")
