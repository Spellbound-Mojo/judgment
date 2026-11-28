"""A synthetic proof DAG in a `DagBank` for the checking driver's tests: a small theory, its signature answer, and
`refl`, `assume`, `sym` and `trans` rows over terms `fⁿ(c)` and `gⁿ(c)` with one wrong row near the end."""
from termbank import Budget
from termbank.dag import (
    AnswerRow, CtxId, DECL_TYPE_CONSTRUCTOR, DECL_CONSTANT, DagBank, DagWriter, FactRow, HeadId, NONE, NodeId, PoolId,
    TheoryId, VERDICT_THEORY, Verdict,
)
from judgment_core.checker_base import K_CONSTANT, K_TYPE_CONSTRUCTOR
from judgment_core.checker import core_prefix


comptime TERMS = 400
"""How many terms `fⁿ(c)` and `gⁿ(c)` of each."""


def _name(mut w: DagWriter, text: String) raises -> PoolId:
    var b = Budget(UInt64.MAX)
    return w.intern_bytes(text.as_bytes(), b)


def _node(mut w: DagWriter, head: HeadId, children: List[NodeId]) raises -> NodeId:
    var b = Budget(UInt64.MAX)
    return w.intern_node(head, 0, Span(children), b)


@fieldwise_init
struct Built(Movable):
    """The bank, its wrong row and its row count."""

    var bank: DagBank
    var bad: UInt64
    var rows: Int


def build(terms: Int = TERMS) raises -> Built:
    """Commit the theory and `terms` terms of each kind with their proof rows; the wrong row is `Built.bad`."""
    var bank = DagBank()
    var w = bank.writer()
    var b = Budget(UInt64.MAX)
    var core = core_prefix(w, b)
    var arrow = HeadId(core.arrow)
    var eq_h = HeadId(core.eq)
    var root = TheoryId(core.root)
    # nat, c, f and g, in a segment over the root theory (the core's segment is segment 0, of 15 declarations).
    var g = w.new_segment(root)
    var nat_ops = [_name(w, "nat").index, UInt32(0)]
    var nat_d = w.declare(DECL_TYPE_CONSTRUCTOR, g, root, Span(nat_ops))
    var nat_h = w.register_head(String("type:nat").as_bytes(), 0, False, 0, 0, False, 0, nat_d, b, kind=K_TYPE_CONSTRUCTOR)
    var nat = _node(w, nat_h, List[NodeId]())
    var nn = _node(w, arrow, [nat, nat])
    var c_ops = [_name(w, "c").index, nat.index, UInt32(0)]
    var c_d = w.declare(DECL_CONSTANT, g, root, Span(c_ops))
    var c_h = w.register_head(String("const:c").as_bytes(), 0, True, 0, 0, False, 0, c_d, b, kind=K_CONSTANT)
    var c = _node(w, c_h, List[NodeId]())
    var f_ops = [_name(w, "f").index, nn.index, UInt32(0)]
    var f_d = w.declare(DECL_CONSTANT, g, root, Span(f_ops))
    var f_h = w.register_head(String("const:f").as_bytes(), 0, True, 0, 0, False, 0, f_d, b, kind=K_CONSTANT)
    var g_ops = [_name(w, "g").index, nn.index, UInt32(0)]
    var g_d = w.declare(DECL_CONSTANT, g, root, Span(g_ops))
    var g_h = w.register_head(String("const:g").as_bytes(), 0, True, 0, 0, False, 0, g_d, b, kind=K_CONSTANT)
    # The theories just after each declaration, which are the homes of the terms (the producer interns them): a fact
    # is published, and so reused by later rows, only when its home is a stored theory (KC1.4, item 3).
    for k in range(1, 4):
        var prefix = [UInt32(0), UInt32(15), g.index, UInt32(k)]
        _ = w.intern_theory(Span(prefix), 0, TheoryId.none(), b)
    var vec = [UInt32(0), UInt32(15), g.index, UInt32(4)]
    var thy = w.intern_theory(Span(vec), 0, TheoryId.none(), b)
    var no_sorts = w.intern_dset(Span(List[UInt64]()), b)
    var root_frame = w.intern_context(CtxId(0), thy, no_sorts)
    _ = w.publish()
    # The theory pass, stood in for: the signature answer, through a THEORY verdict over everything so far.
    var view = bank.check_view()
    var top = view.top()
    var answers = List[AnswerRow]()
    answers.append(AnswerRow(1, root.index, NONE, NONE, root.index, 0, 1))
    answers.append(AnswerRow(1, thy.index, NONE, NONE, thy.index, 0, 1))
    _ = bank.submit(Verdict(view, 0, top, top, 0, List[FactRow](), answers^, kind=VERDICT_THEORY))
    # Proof rows.
    var no_hyps = w.intern_hset(Span(List[NodeId]()), b)
    var no_deps = w.intern_dset(Span(List[UInt64]()), b)
    var fs = List[NodeId]()
    var gs = List[NodeId]()
    var fx = c
    var gx = c
    for _ in range(terms):
        fx = _node(w, f_h, [fx])
        gx = _node(w, g_h, [gx])
        fs.append(fx)
        gs.append(gx)
    var bad: UInt64 = 0
    for i in range(terms):
        # refl fⁱ(c); assume fⁱ(c) = gⁱ(c); sym of it; trans of the assume with refl gⁱ(c).
        var t = fs[i]
        var u = gs[i]
        var tt = _node(w, eq_h, [nat, t, t])
        var ops = [t.index]
        _ = w.intern_proof(0x00, Span(ops), tt, no_hyps, no_deps, root_frame, thy, thy, b)
        var tu = _node(w, eq_h, [nat, t, u])
        var ut = _node(w, eq_h, [nat, u, t])
        var hyp = w.intern_hset(Span([tu]), b)
        var aops = [tu.index]
        var assume = w.intern_proof(0x06, Span(aops), tu, hyp, no_deps, root_frame, thy, thy, b)
        var sops = [assume.index]
        _ = w.intern_proof(0x01, Span(sops), ut, hyp, no_deps, root_frame, thy, thy, b)
        var uu = _node(w, eq_h, [nat, u, u])
        var rops = [u.index]
        var refl_u = w.intern_proof(0x00, Span(rops), uu, no_hyps, no_deps, root_frame, thy, thy, b)
        var tops = [assume.index, refl_u.index]
        _ = w.intern_proof(0x02, Span(tops), tu, hyp, no_deps, root_frame, thy, thy, b)
        if i == terms - 3:
            # A sym row whose conclusion is not flipped.
            _ = w.intern_proof(0x01, Span(sops), tu, hyp, no_deps, root_frame, thy, thy, b)
            bad = w.sequence() - 1
    _ = w.publish()
    var rows = Int(bank.committed())
    return Built(bank^, bad, rows)
