"""A partition's round trip: bank → ST9 library → a fresh bank → parallel recheck → the same rows and declarations (ST9.8, ST9.9).

A `thm` row citing an imported `Axiom` is refused at load: its implicit
proof would be the declaration's, and an axiom has none (ST9.3).
"""
from std.collections import Dict
from std.testing import assert_equal, assert_true
from termbank import Budget
from termbank.dag import (
    AnswerRow, CoreIds, CtxId, DECL_AXIOM, DECL_CLASS, DECL_CONSTANT, DECL_SPECIFICATION, DECL_PROVEN, DECL_TYPE_CONSTRUCTOR, DECL_TYPE_DEFINITION, DSetId, DagBank,
    DagWriter, DeclId, FactRow, HeadId, HSetId, NONE, NodeId, SegId, T_THEORY, TheoryId, VERDICT_THEORY, Verdict,
)
from judgment_core import core_prefix
from judgment_store.errors import StoreErrorKind
from judgment_store._identity_types import Identity, core_identity, identity
from judgment_store._check_dag import _check_all
from judgment_store._st9_codec import _St9Export, _st9_encode, _st9_decode, _st9_encode_exports, _st9_decode_exports, _Digest
from judgment_store._st9_decls import _CoreHeads, _DeclIds, _dag_declaration_bytes, _key_scratch, _param_count, _rebuild_declaration, _PartMetadata, _WitnessTypes
from judgment_store._st9_loader import _st9_core_refs, _st9_load, _st9_put_imports, _st9_put_decls, _st9_dependents
from judgment_store._st9_partition import _St9Sections, _st9_write_partition, _st9_read_partition
from judgment_store._st9_rows import _St9Rows, _T_PART, _T_PROOF
from store.support.st9_bank import Core, Library, load, name, node, publish, theory_pass
from judgment_store._st9_writer import _LayoutOperands, _St9Selection, _st9_rows_from_bank



def test_implicit_thm_refused() raises:
    """A `thm` row citing an imported declaration that is not a `Proven` is refused at load (ST9.3).

    Its `J` is implicit, as for every `thm` of an imported declaration, so
    the loader would take the declaration's proof; an `Axiom` (the core's
    `propext`) has none. The row is written unverified: a checker refuses it
    before any library is written.
    """
    var b = Budget(UInt64.MAX)
    var bank = DagBank()
    var w = bank.writer()
    var core = Core(bank, w)
    assert_equal(bank.check_view().decl_kind(DeclId(core.propext)), DECL_AXIOM, "propext is an axiom")
    var root = TheoryId(core.root)
    var frame = CtxId(core.frame)
    var no_deps = w.intern_dset(Span(List[UInt64]()), b)
    var no_hyps = w.intern_hset(Span(List[NodeId]()), b)
    var tt = node(w, core.eq_h, [core.prop, core.true_n, core.true_n])
    var refl = w.intern_proof(0x00, Span([core.true_n.index]), tt, no_hyps, no_deps, frame, root, root, b)
    var thm = w.intern_proof(0x11, Span([refl.index, core.propext]), tt, no_hyps, no_deps, frame, root, root, b)
    var mine = w.new_segment(root)
    var ops = [name(w, "demo.bad"), tt.index, UInt32(0), thm.index]
    var bad = w.declare(DECL_PROVEN, mine, root, Span(ops))
    _ = w.publish()
    var own: List[UInt32] = [bad.index]
    var proofs: List[UInt32] = [thm.index]
    var names: List[String] = ["demo.bad"]
    var lib = publish(bank, core, own, proofs, names, verified=False)
    var refused = False
    try:
        _ = load(lib, 1)
    except e:
        refused = True
        assert_true(String(e).find("not a Proven") >= 0, String("the refusal names the declaration: ", e))
    assert_true(refused, "a thm row citing an imported Axiom is refused")


def run() raises:
    """Run the test's checks."""
    test_implicit_thm_refused()
    test_parts()
    test_parts_st9()
    test_keyed()
    test_witness_metadata()
    var b = Budget(UInt64.MAX)
    # The source bank: the core, an own constant demo.c : Prop, ST9.10's proof and refl of demo.c, and demo.tt.
    var bank = DagBank()
    var w = bank.writer()
    var core = Core(bank, w)
    var root = TheoryId(core.root)
    var no_sorts = w.intern_dset(Span(List[UInt64]()), b)
    var frame = CtxId(core.frame)
    var mine = w.new_segment(root)
    var c_ops = [name(w, "demo.c"), core.prop.index, UInt32(0)]
    var c_d = w.declare(DECL_CONSTANT, mine, root, Span(c_ops))
    var c_h = w.register_head(String("const:demo.c").as_bytes(), 0, True, 0, 0, False, 0, c_d, b, kind=6)
    var c = node(w, c_h, List[NodeId]())
    var no_deps = w.intern_dset(Span(List[UInt64]()), b)
    var no_hyps = w.intern_hset(Span(List[NodeId]()), b)
    var tt = node(w, core.eq_h, [core.prop, core.true_n, core.true_n])
    var refl = w.intern_proof(0x00, Span([core.true_n.index]), tt, no_hyps, no_deps, frame, root, root, b)
    var hyp = w.intern_hset(Span([tt]), b)
    var assume = w.intern_proof(0x06, Span([tt.index]), tt, hyp, no_deps, frame, root, root, b)
    var ttt = node(w, core.eq_h, [core.prop, tt, tt])
    var px = w.intern_dset(Span([(UInt64(1) << 32) | UInt64(core.propext)]), b)
    var da = w.intern_proof(0x08, Span([assume.index, refl.index]), ttt, no_hyps, px, frame, root, root, b)
    var cc = node(w, core.eq_h, [core.prop, c, c])
    var after_vec = core.base()
    after_vec.append(mine.index)
    after_vec.append(1)
    var after_c = w.intern_theory(Span(after_vec), 0, TheoryId(NONE), b)
    var c_frame = w.intern_context(CtxId(core.frame), after_c, no_sorts)
    _ = w.intern_proof(0x00, Span([c.index]), cc, no_hyps, no_deps, c_frame, after_c, after_c, b)
    var demo_ops = [name(w, "demo.tt"), ttt.index, UInt32(0), da.index]
    var demo = w.declare(DECL_PROVEN, mine, after_c, Span(demo_ops))
    _ = w.publish()
    theory_pass(bank, core.root)
    var checked = _check_all(bank, 4)
    for i in range(len(checked.refused)):
        print("refused row", checked.refused[i], "kind", checked.codes[i], "table", bank.check_view().locate(checked.refused[i]).table)
    assert_equal(checked.watermark, bank.committed(), "the source bank checks")
    var own: List[UInt32] = [c_d.index, demo.index]
    var proofs: List[UInt32] = [da.index]
    var names: List[String] = ["demo.tt"]
    var lib = publish(bank, core, own, proofs, names)

    # Load: a fresh bank with the same core, the partition's sections, the commit loop.
    var fresh = DagBank()
    var fw = fresh.writer()
    var core2 = Core(fresh, fw)
    var sections = _st9_read_partition(lib.file, b)
    var rows = _st9_decode(sections.directory, sections.blocks, lib.root.copy(), len(core.decls), 2, b)
    var exports = _st9_decode_exports(sections.contents[9], rows, 2, b)
    var loaded = _st9_load(rows, sections.contents[0], sections.contents[1], exports, core2.refs, core2.base(), fresh, fw, b)
    assert_equal(len(loaded.decls), 2, "two own declarations")
    assert_equal(loaded.names[0], "demo.tt")
    # Recheck in parallel.
    theory_pass(fresh, core2.root)
    var rechecked = _check_all(fresh, 4)
    assert_equal(rechecked.watermark, fresh.committed(), "the loaded bank rechecks")
    assert_equal(len(rechecked.refused), 0, "nothing refused")
    # The same library again: rows, declarations and blocks byte for byte.
    var again = publish(fresh, core2, loaded.decls, loaded.proofs, loaded.names)
    assert_equal(len(again.decl_bytes), 2)
    for i in range(2):
        assert_equal(len(again.decl_bytes[i]), len(lib.decl_bytes[i]), "declaration bytes")
        for j in range(len(lib.decl_bytes[i])):
            assert_equal(again.decl_bytes[i][j], lib.decl_bytes[i][j], "declaration bytes")
    assert_equal(len(again.blocks), len(lib.blocks), "blocks")
    for j in range(len(lib.blocks)):
        assert_equal(again.blocks[j], lib.blocks[j], "blocks")
    # The forward pass: a failed refl marks the deductAntisym that cites it and the theorem that cites that.
    var refl_row = -1
    var da_row = -1
    var refl_c_row = -1
    for r in range(rows.count()):
        if rows.tag(r) == _T_PROOF and refl_row < 0:
            refl_row = r
        elif rows.tag(r) == _T_PROOF:
            refl_c_row = r
        if rows.tag(r) == _T_PROOF + 8:
            da_row = r
    var failed: List[Int] = [refl_row]
    var count = rows.count()
    var marks = _st9_dependents(rows^, failed, b)
    assert_true(marks[refl_row] and marks[da_row], "the failed refl and the deductAntisym citing it")
    assert_equal(refl_c_row, -1, "refl of demo.c is not reached from the roots, so it is not published")
    var marked = 0
    for r in range(count):
        if marks[r]:
            marked += 1
    assert_equal(marked, 2, "nothing else: the theorem's DECL row cites its proof only through the export table")


def own_decls(mut bank: DagBank, mut w: DagWriter, core: Core) raises -> List[UInt32]:
    """A type definition demo.t with its abs (part 1) and rep (part 2), a constant demo.k : demo.t, and an axiom citing abs and rep."""
    var b = Budget(UInt64.MAX)
    var root = TheoryId(core.root)
    var mine = w.new_segment(root)
    var pred = node(w, HeadId(core.ids.lam), [core.prop, core.true_n])
    var td_ops = [name(w, "demo.t"), name(w, "demo.abs"), name(w, "demo.rep"), UInt32(0), pred.index, core.propext]
    var td = w.declare(DECL_TYPE_DEFINITION, mine, root, Span(td_ops))
    var t_h = w.register_head(String("type:demo.t").as_bytes(), 0, False, 0, 0, False, 0, td, b, kind=7)
    var abs_h = w.register_head(String("const:demo.abs").as_bytes(), 0, True, 0, 0, False, 0, td, b, kind=6, part=1)
    var rep_h = w.register_head(String("const:demo.rep").as_bytes(), 0, True, 0, 0, False, 0, td, b, kind=6, part=2)
    var t = node(w, t_h, List[NodeId]())
    var k_ops = [name(w, "demo.k"), t.index, UInt32(0)]
    var after1 = core.base()
    after1.append(mine.index)
    after1.append(1)
    var k = w.declare(DECL_CONSTANT, mine, w.intern_theory(Span(after1), 0, TheoryId(NONE), b), Span(k_ops))
    var k_h = w.register_head(String("const:demo.k").as_bytes(), 0, True, 0, 0, False, 0, k, b, kind=6)
    var k_n = node(w, k_h, List[NodeId]())
    var rk = node(w, rep_h, [k_n])
    var ark = node(w, abs_h, [rk])
    var stmt = node(w, core.eq_h, [t, ark, k_n])
    var ax_ops = [name(w, "demo.ax"), stmt.index, UInt32(0)]
    var after2 = core.base()
    after2.append(mine.index)
    after2.append(2)
    var ax = w.declare(DECL_AXIOM, mine, w.intern_theory(Span(after2), 0, TheoryId(NONE), b), Span(ax_ops))
    var more = spec_and_class(w, core, mine, t)
    _ = w.publish()
    var out: List[UInt32] = [td.index, k.index, ax.index]
    out.extend(more^)
    return out^


def leaf(mut w: DagWriter, head: UInt32, payload: UInt64) raises -> NodeId:
    var b = Budget(UInt64.MAX)
    return w.intern_node(HeadId(head), payload, Span(List[NodeId]()), b)


def after(core: Core, mut w: DagWriter, mine: SegId, n: Int) raises -> TheoryId:
    var b = Budget(UInt64.MAX)
    var vec = core.base()
    vec.append(mine.index)
    vec.append(UInt32(n))
    return w.intern_theory(Span(vec), 0, TheoryId(NONE), b)


def spec_and_class(mut w: DagWriter, core: Core, mine: SegId, t: NodeId) raises -> List[UInt32]:
    """A specification of demo.c1 : α → β and demo.c2 : α (parts 1 and 2), a class demo.cls with its predicate
    (part 1), and an axiom citing c1, c2, the predicate and a type variable of the class."""
    var b = Budget(UInt64.MAX)
    var ids = core.ids
    var alpha = leaf(w, ids.tvar, UInt64(name(w, "α")))
    var beta = leaf(w, ids.tvar, UInt64(name(w, "β")))
    var t1 = node(w, HeadId(ids.arrow), [alpha, beta])
    # ∀v₁:α→β. ∀v₂:α. v₁ = v₁ → v₂ = v₂ → ⊤, as ∀'s canonical spines forall[τ](λ:τ. b).
    var v1 = leaf(w, ids.bvar, 1)
    var v2 = leaf(w, ids.bvar, 0)
    var e1 = node(w, core.eq_h, [t1, v1, v1])
    var e2 = node(w, core.eq_h, [alpha, v2, v2])
    var body = node(w, HeadId(ids.imp), [e1, node(w, HeadId(ids.imp), [e2, core.true_n])])
    var inner = node(w, HeadId(ids.forall_), [alpha, node(w, HeadId(ids.lam), [alpha, body])])
    var stmt = node(w, HeadId(ids.forall_), [t1, node(w, HeadId(ids.lam), [t1, inner])])
    var w_ops = [name(w, "demo.w"), stmt.index, UInt32(2), alpha.index, beta.index]
    var wit = w.declare(DECL_AXIOM, mine, after(core, w, mine, 3), Span(w_ops))
    var sp_ops = [UInt32(2), name(w, "demo.c1"), name(w, "demo.c2"), wit.index]
    var sp = w.declare(DECL_SPECIFICATION, mine, after(core, w, mine, 4), Span(sp_ops))
    var c1_h = w.register_head(String("const:demo.c1").as_bytes(), 2, True, 0, 0, False, 0, sp, b, kind=6, part=1)
    var c2_h = w.register_head(String("const:demo.c2").as_bytes(), 1, True, 0, 0, False, 0, sp, b, kind=6, part=2)
    var cl_ops = [name(w, "demo.cls"), UInt32(0), UInt32(0), core.true_n.index]  # the axiom is a node (`S*D;*D;R`)
    var cl = w.declare(DECL_CLASS, mine, after(core, w, mine, 5), Span(cl_ops))
    var cls_h = w.register_head(String("class:demo.cls").as_bytes(), 0, False, 0, 0, False, 0, cl, b, kind=9)
    var of_h = w.register_head(String("const:class.demo.cls").as_bytes(), 1, True, 0, 0, False, 0, cl, b, kind=6, part=1)
    var gamma = w.intern_node(HeadId(ids.tvar), UInt64(name(w, "γ")), Span([leaf(w, cls_h.index, 0)]), b)
    var c1 = node(w, c1_h, [alpha, beta])
    var c2 = node(w, c2_h, [alpha])
    var of_g = node(w, of_h, [gamma])
    var u = node(w, HeadId(ids.imp), [node(w, core.eq_h, [t1, c1, c1]), node(w, HeadId(ids.app), [of_g, c2])])
    var u_ops = [name(w, "demo.use"), u.index, UInt32(3), alpha.index, beta.index, gamma.index]
    var use = w.declare(DECL_AXIOM, mine, after(core, w, mine, 6), Span(u_ops))
    _ = t
    return [wit.index, sp.index, cl.index, use.index]


def test_witness_metadata() raises:
    var bank = DagBank()
    var w = bank.writer()
    var core = Core(bank, w)
    var b = Budget(UInt64.MAX)
    var root = TheoryId(core.root)
    var mine = w.new_segment(root)
    var alpha = leaf(w, core.ids.tvar, UInt64(name(w, "metadata.alpha")))
    var statement = core.true_n
    for i in range(63, -1, -1):
        var type = core.prop if i % 2 == 0 else alpha
        statement = node(w, HeadId(core.ids.forall_), [type, node(w, HeadId(core.ids.lam), [type, statement])])
    var witness = w.declare(DECL_AXIOM, mine, root, Span([name(w, "metadata.witness"), statement.index, UInt32(1), alpha.index]))
    var ops: List[UInt32] = [64]
    for i in range(64):
        ops.append(name(w, String("metadata.c", i)))
    ops.append(witness.index)
    var spec = w.declare(DECL_SPECIFICATION, mine, after(core, w, mine, 1), Span(ops))
    var view = w.view()
    var metadata = _PartMetadata()
    var bounded = Budget(64 * 6)
    # Request the last type first, then every earlier type twice in reverse order.
    for _ in range(2):
        for i in range(63, -1, -1):
            assert_equal(metadata.count(view, spec, UInt16(i + 1), bounded), i % 2)
    assert_true(bounded.remaining > 0, "all parts and repeated queries fit linear prefix work")
    var prefix = _WitnessTypes(view, witness)
    _ = prefix.at(view, 64, b)
    var refused = False
    try:
        _ = prefix.at(view, 65, b)
    except:
        refused = True
    assert_true(refused, "an exhausted witness prefix is not a type")
    assert_equal(prefix.at(view, 1, b).index, core.prop.index, "failed extension keeps earlier metadata")


def test_parts() raises:
    """ST1.4 with parts: abs and rep cited as parts 1 and 2 of their type definition, rebuilt in a fresh bank to the same bytes."""
    var b = Budget(UInt64.MAX)
    var keys = _key_scratch()
    var bank = DagBank()
    var w = bank.writer()
    var core = Core(bank, w)
    var own = own_decls(bank, w, core)
    var view = bank.check_view()
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var bytes = List[List[UInt8]]()
    for d in own:
        var x = _dag_declaration_bytes(view, DeclId(d), ids, keys, b)
        ids.set(d, identity(x))
        bytes.append(x^)
    # The axiom cites demo.t (part 0), abs (part 1) and rep (part 2) of one identity.
    var td_id = ids.get(own[0])
    var cited = 0
    var count = Int(bytes[2][1]) | (Int(bytes[2][2]) << 8)
    for i in range(count):
        var at = 5 + 36 * i
        var same = True
        for j in range(32):
            if bytes[2][at + j] != td_id.bytes[j]:
                same = False
        if same:
            cited += 1
    assert_equal(cited, 3, "the type definition's parts 0, 1 and 2")
    # Parts' type parameters: c1 : α → β has two, c2 : α one, the class predicate one.
    assert_equal(_param_count(view, DeclId(own[4]), 1, b), 2, "c1's type parameters")
    assert_equal(_param_count(view, DeclId(own[4]), 2, b), 1, "c2's type parameters")
    assert_equal(_param_count(view, DeclId(own[5]), 1, b), 1, "the class predicate's type parameter")
    # Rebuild in a fresh bank, in order, and write them again.
    var fresh = DagBank()
    var fw = fresh.writer()
    var core2 = Core(fresh, fw)
    var refs = core2.refs.copy()
    var root = TheoryId(core2.root)
    var mine = fw.new_segment(root)
    var ids2 = _DeclIds()
    for i in range(len(core2.decls)):
        ids2.set(core2.decls[i], core2.identities[i])
    for i in range(len(own)):
        _ = fw.publish()
        var v = fresh.check_view()
        var parent = root
        if i > 0:
            var vec = core2.base()
            vec.append(mine.index)
            vec.append(UInt32(i))
            parent = fw.intern_theory(Span(vec), 0, TheoryId(NONE), b)
        var d = _rebuild_declaration(bytes[i], refs, _CoreHeads(v), v, fw, mine, parent, NONE, b).decl
        refs[identity(bytes[i])] = d.index
        _ = fw.publish()
        var fv = fresh.check_view()
        for p in range(1, 3):
            var h = fv.head_of(d, UInt16(p))
            if h:
                assert_equal(fv.head(h.value()).arity, view.head(view.head_of(DeclId(own[i]), UInt16(p)).value()).arity,
                             String("declaration ", i, " part ", p, "'s rebuilt head"))
        var again = _dag_declaration_bytes(fv, d, ids2, keys, b)
        ids2.set(d.index, identity(again))
        assert_equal(len(again), len(bytes[i]), "rebuilt bytes")
        for j in range(len(again)):
            assert_equal(again[j], bytes[i][j], String("rebuilt declaration ", i, " byte ", j))


def all_tt(mut w: DagWriter, core: Core, types: List[NodeId]) raises -> NodeId:
    """∀x₁:τ₁. … ∀xₙ:τₙ. ⊤ as ∀'s canonical spines, forall[τ](λ:τ. b)."""
    var ids = core.ids
    var body = core.true_n
    for i in range(len(types) - 1, -1, -1):
        var lam = node(w, HeadId(ids.lam), [types[i], body])
        body = node(w, HeadId(ids.forall_), [types[i], lam])
    return body


def test_keyed() raises:
    """A theorem with one to six type variables is written as declared exactly when it is declared as its key."""
    var b = Budget(UInt64.MAX)
    var keys = _key_scratch()
    var bank = DagBank()
    var w = bank.writer()
    var core = Core(bank, w)
    var root = TheoryId(core.root)
    var mine = w.new_segment(root)
    var no_deps = w.intern_dset(Span(List[UInt64]()), b)
    var no_hyps = w.intern_hset(Span(List[NodeId]()), b)
    var tt = node(w, core.eq_h, [core.prop, core.true_n, core.true_n])
    var proof = w.intern_proof(0x00, Span([core.true_n.index]), tt, no_hyps, no_deps, CtxId(core.frame), root, root, b)
    var q0 = leaf(w, core.ids.tvar, UInt64(name(w, "?0")))
    var q1 = leaf(w, core.ids.tvar, UInt64(name(w, "?1")))
    var alpha = leaf(w, core.ids.tvar, UInt64(name(w, "α")))
    var one = all_tt(w, core, [q0])
    var s01 = all_tt(w, core, [q0, q1])
    var s10 = all_tt(w, core, [q1, q0])
    var named = all_tt(w, core, [alpha])
    var decls = List[UInt32]()
    var forms: List[List[UInt32]] = [
        [name(w, "k.one"), one.index, UInt32(1), q0.index, proof.index],
        [name(w, "k.s01"), s01.index, UInt32(2), q0.index, q1.index, proof.index],
        [name(w, "k.s10"), s10.index, UInt32(2), q1.index, q0.index, proof.index],  # first-occurrence order (ST1.4)
        [name(w, "k.named"), named.index, UInt32(1), alpha.index, proof.index],
    ]
    for f in forms:
        decls.append(w.declare(DECL_PROVEN, mine, root, Span(f)).index)
    _ = w.publish()
    theory_pass(bank, core.root)
    var view = bank.check_view()
    var ids = _DeclIds()
    for i in range(len(core.decls)):
        ids.set(core.decls[i], core.identities[i])
    var written = List[Bool]()
    var bytes = List[List[UInt8]]()
    for d in decls:
        try:
            bytes.append(_dag_declaration_bytes(view, DeclId(d), ids, keys, b))
            written.append(True)
        except e:
            assert_equal(e.kind, StoreErrorKind.LIBRARY, "refused as not declared by key")
            bytes.append(List[UInt8]())
            written.append(False)
    assert_true(written[0], "∀x:?0. ⊤ is its own key")
    assert_true(written[1] != written[2], "exactly one order of ∀x:?0. ∀y:?1. ⊤ is the key")
    assert_true(not written[3], "∀x:α. ⊤ is not its key")
    # The keyed one rebuilds in a fresh bank to the same bytes.
    var fresh = DagBank()
    var fw = fresh.writer()
    var core2 = Core(fresh, fw)
    var fmine = fw.new_segment(TheoryId(core2.root))
    var fno = fw.intern_dset(Span(List[UInt64]()), b)
    var fnh = fw.intern_hset(Span(List[NodeId]()), b)
    var ftt = node(fw, core2.eq_h, [core2.prop, core2.true_n, core2.true_n])
    var fproof = fw.intern_proof(0x00, Span([core2.true_n.index]), ftt, fnh, fno, CtxId(core2.frame), TheoryId(core2.root),
                                 TheoryId(core2.root), b)
    _ = fw.publish()
    var fv = fresh.check_view()
    var d = _rebuild_declaration(bytes[0], core2.refs, _CoreHeads(fv), fv, fw, fmine, TheoryId(core2.root), fproof.index, b).decl
    _ = fw.publish()
    theory_pass(fresh, core2.root)
    var ids2 = _DeclIds()
    for i in range(len(core2.decls)):
        ids2.set(core2.decls[i], core2.identities[i])
    var again = _dag_declaration_bytes(fresh.check_view(), d, ids2, keys, b)
    assert_equal(len(again), len(bytes[0]), "rebuilt keyed theorem")
    for j in range(len(again)):
        assert_equal(again[j], bytes[0][j], "rebuilt keyed theorem")



def test_parts_st9() raises:
    """A type definition's abs and rep as nodes: PART rows, through a partition and a fresh bank, to the same bytes."""
    var bank = DagBank()
    var w = bank.writer()
    var core = Core(bank, w)
    var own = own_decls(bank, w, core)
    var lib = publish(bank, core, own, List[UInt32](), List[String](), verified=False)
    assert_equal(lib.part_rows, 5, "abs, rep, c1, c2 and the class predicate are PART rows")
    var loaded = load(lib, len(own))
    var again = publish(loaded[0], loaded[1], loaded[2], List[UInt32](), List[String](), verified=False)
    assert_equal(again.part_rows, 5)
    assert_equal(len(again.blocks), len(lib.blocks), "blocks")
    for j in range(len(lib.blocks)):
        assert_equal(again.blocks[j], lib.blocks[j], "blocks")
    for i in range(len(own)):
        assert_equal(len(again.decl_bytes[i]), len(lib.decl_bytes[i]), "declaration bytes")
        for j in range(len(lib.decl_bytes[i])):
            assert_equal(again.decl_bytes[i][j], lib.decl_bytes[i][j], "declaration bytes")


def main() raises:
    run()
    print("st9 load: bank, library, fresh bank, recheck, same bytes")
