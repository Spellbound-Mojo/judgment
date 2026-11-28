"""The reference checker of sequent rows against the checker (P3.4, G16).

A bank gets sequent rows from the construction engine, committed as a
producer commits them (as in tests/judgment_core/checker/test_construct.mojo),
and rows with stored fields chosen directly: mutants, whose fields or
record are wrong, and a few valid rows a producer cannot make (a `False`
premise). `check_dag_chunk` checks the whole bank; `reference_check` must
accept every valid row and refuse every mutant, and the two must agree on
each. Among the mutants: `appThm` with the `True` flag over `⊢ True` and
the non-literal operand `zero`, which Definition Q-16 excludes.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_false, assert_true

from termbank import Budget
from termbank.dag import (
    CtxId, DECL_AXIOM, DECL_PROVEN, DSetId, DagBank, DagView, DagWriter, DeclId, HSetId, HeadId, LocalId, NodeId,
    ProofId, Seq, SegId, T_DECL, T_PROOF, TheoryId,
)
from judgment_core.checker_base import (
    Chunk, RULE_REFL, RULE_SYM, RULE_TRANS, RULE_ASSUME, RULE_EQ_MP, RULE_DEDUCT_ANTISYM, RULE_ABS_THM, RULE_APP_THM,
    RULE_PROVE_HYP, RULE_SUBST, RULE_AXIOM, RULE_THM, RULE_DEFINE_CONST, RULE_BETA_CONV, RULE_FORALL_ELIM,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker import Constructor, DagCheckView, check_dag_chunk, core_prefix
from judgment_core.checker.theory import check_theory
from judgment_core.testing.reference_checker import _Ref, reference_check, reference_proven
from judgment_core.testing.br_expand import br_expand
from judgment_core.testing.br_reference import br_verdict


def _name(mut w: ArcPointer[DagWriter], text: StaticString) raises -> UInt64:
    var b = Budget(UInt64.MAX)
    return UInt64(w[].intern_bytes(text.as_bytes(), b).index)


def _commit(mut c: Constructor, mut w: ArcPointer[DagWriter], rule: UInt8, ops: List[UInt64]) raises -> UInt64:
    # As the producer's sink commits a step.
    var b = Budget(UInt64.MAX)
    var f = c.conclusion(rule, Span(ops), b)
    var narrow = List[UInt32]()
    for o in ops:
        narrow.append(UInt32(o))
    return UInt64(w[].intern_proof(rule, Span(narrow), NodeId(f.conclusion), HSetId(f.hyps), DSetId(f.deps),
                                   CtxId(f.context), TheoryId(f.signature), TheoryId(f.home), b).index)


def _mutant_at(mut w: ArcPointer[DagWriter], rule: UInt8, ops: List[UInt64], conclusion: UInt64, hyps: List[UInt64],
               deps: List[UInt64], context: CtxId, signature: TheoryId, home: TheoryId) raises -> Seq:
    # A row with every stored field chosen; its sequence number.
    var b = Budget(UInt64.MAX)
    var narrow = List[UInt32]()
    for o in ops:
        narrow.append(UInt32(o))
    var hs = List[NodeId]()
    for h in hyps:
        hs.append(NodeId(UInt32(h)))
    var h = w[].intern_hset(Span(hs), b)
    var d = w[].intern_dset(Span(deps), b)
    var before = w[].view().top()
    _ = w[].intern_proof(rule, Span(narrow), NodeId(UInt32(conclusion)), h, d, context, signature, home, b)
    var after = w[].view().top()
    assert_equal(after, before + 1, String("the mutated row is new: rule ") + String(rule) + " home " + String(home.index))
    return before


def _mutant(mut w: ArcPointer[DagWriter], rule: UInt8, ops: List[UInt64], like: UInt64, conclusion: UInt64,
            hyps: List[UInt64], deps: List[UInt64]) raises -> Seq:
    # A row with chosen stored fields and the context, signature and home of the row `like`; its sequence number.
    var p = w[].view().proof(ProofId(UInt32(like)))
    return _mutant_at(w, rule, ops, conclusion, hyps, deps, p.context, p.signature, p.home)


def _merge(a: List[UInt64], b: List[UInt64]) -> List[UInt64]:
    # The union of two strictly increasing lists.
    var out = List[UInt64]()
    var i = 0
    var j = 0
    while i < len(a) or j < len(b):
        if j >= len(b) or (i < len(a) and a[i] < b[j]):
            out.append(a[i])
            i += 1
        elif i >= len(a) or b[j] < a[i]:
            out.append(b[j])
            j += 1
        else:
            out.append(a[i])
            i += 1
            j += 1
    return out^


def _row_id(w: ArcPointer[DagWriter], s: Seq) raises -> UInt64:
    # The proof id of the row at a sequence number.
    var where = w[].view().locate(s)
    assert_equal(where.table, T_PROOF, "a proof row")
    return UInt64(where.index)


def _hyps(w: ArcPointer[DagWriter], row: UInt64) raises -> List[UInt64]:
    var v = w[].view()
    var p = v.proof(ProofId(UInt32(row)))
    var out = List[UInt64]()
    for i in range(v.hset_count(p.hyps)):
        out.append(UInt64(v.hset_item(p.hyps, i).index))
    return out^


def _deps(w: ArcPointer[DagWriter], row: UInt64) raises -> List[UInt64]:
    var v = w[].view()
    var p = v.proof(ProofId(UInt32(row)))
    var out = List[UInt64]()
    for i in range(v.dset_count(p.deps)):
        out.append(v.dset_item(p.deps, i))
    return out^


def _conclusion(w: ArcPointer[DagWriter], row: UInt64) raises -> UInt64:
    return UInt64(w[].view().proof(ProofId(UInt32(row))).conclusion.index)


def _antisym(mut c: Constructor, mut w: ArcPointer[DagWriter], eq: UInt64, a: UInt64, cc: UInt64) raises -> UInt64:
    # {a = c, c = a} ⊢ (a = c) = (c = a): deductAntisym of the two assumptions.
    var b = Budget(UInt64.MAX)
    var ac = c.application(c.application(eq, a, b), cc, b)
    var ca = c.application(c.application(eq, cc, b), a, b)
    var h1 = _commit(c, w, RULE_ASSUME, [ac])
    var h2 = _commit(c, w, RULE_ASSUME, [ca])
    return _commit(c, w, RULE_DEDUCT_ANTISYM, [h1, h2])


def _declare_proven(mut w: ArcPointer[DagWriter], like: DeclId, stmt: UInt32, params: List[UInt32], proof: UInt32,
                    name: StaticString, segment: Optional[SegId] = None,
                    parent: Optional[TheoryId] = None) raises -> DeclId:
    # A Proven written directly: `like`'s segment and parent unless given, with the chosen statement, parameters and
    # proof (layout: name, statement, parameter count, parameters, proof).
    var v = w[].view()
    var row = v.decl(like)
    var ops: List[UInt32] = [UInt32(_name(w, name)), stmt, UInt32(len(params))]
    ops.extend(params.copy())
    ops.append(proof)
    return w[].declare(DECL_PROVEN, segment.or_else(row.segment), parent.or_else(row.parent), Span(ops))


def _params(v: DagView, d: DeclId) raises -> List[UInt32]:
    var out = List[UInt32]()
    for q in range(Int(v.decl(d).params)):
        out.append(v.decl_param(d, q).index)
    return out^


def _proof_of(v: DagView, d: DeclId) raises -> UInt32:
    return v.decl_operand(d, Int(v.decl(d).ops_count) - 1)


def _proven_mutants(mut c: Constructor, mut w: ArcPointer[DagWriter], view: DagView, decls: List[DeclId],
                    opens: List[UInt64], p: UInt64, cls: DeclId) raises:
    # Proven declarations written after the checked chunk, each wrong in one way reference_proven decides
    # (K1.3's `Proven`, 7.7, 7.8), after a control written the same way that it accepts.
    var b = Budget(UInt64.MAX)
    var d0 = decls[0]
    var stmt0 = view.decl_operand(d0, 1)
    var proof0 = _proof_of(view, d0)
    var control = _declare_proven(w, d0, stmt0, _params(view, d0), proof0, "mut.control")
    assert_true(reference_proven(w[].view(), control), "a Proven written directly as the engine declares it")
    # A closure that is not K: K's two antecedents swapped (cl_{π_b,σ} for the other σ).
    var core = view.core()
    var f1 = view.child(NodeId(stmt0), 1)
    var f2 = view.child(view.child(f1, 1), 1)
    var body = view.child(view.child(f2, 1), 1)
    var ant_a = view.child(body, 0)
    var rest = view.child(body, 1)
    var ant_b = view.child(rest, 0)
    var concl = view.child(rest, 1)
    var k1: List[NodeId] = [ant_a, concl]
    var inner = w[].intern_node(HeadId(core.imp), 0, Span(k1), b)
    var k2: List[NodeId] = [ant_b, inner]
    var swapped = w[].intern_node(HeadId(core.imp), 0, Span(k2), b)
    var ty = view.child(f2, 0)
    var k3: List[NodeId] = [ty, swapped]
    var lam2 = w[].intern_node(HeadId(core.lam), 0, Span(k3), b)
    var k4: List[NodeId] = [ty, lam2]
    var all2 = w[].intern_node(HeadId(core.forall_), 0, Span(k4), b)
    var k5: List[NodeId] = [view.child(f1, 0), all2]
    var lam1 = w[].intern_node(HeadId(core.lam), 0, Span(k5), b)
    var k6: List[NodeId] = [view.child(NodeId(stmt0), 0), lam1]
    var not_k = w[].intern_node(HeadId(core.forall_), 0, Span(k6), b)
    assert_true(not_k.index != stmt0, "the swapped closure is another node")
    var m1 = _declare_proven(w, d0, not_k.index, _params(view, d0), proof0, "mut.not_k")
    assert_false(reference_proven(w[].view(), m1), "reference_proven refuses a closure that is not K")
    # Parameters swapped, and one parameter missing, on the Proven over b2 and b3.
    var d3 = decls[3]
    var ps = _params(view, d3)
    var swapped_ps: List[UInt32] = [ps[1], ps[0]]
    var m2 = _declare_proven(w, d3, view.decl_operand(d3, 1), swapped_ps, _proof_of(view, d3), "mut.params_swapped")
    assert_false(reference_proven(w[].view(), m2), "reference_proven refuses swapped parameters")
    var one: List[UInt32] = [ps[0]]
    var m3 = _declare_proven(w, d3, view.decl_operand(d3, 1), one, _proof_of(view, d3), "mut.params_short")
    assert_false(reference_proven(w[].view(), m3), "reference_proven refuses a wrong parameter count")
    # A home that is not before the declaration: the control's content in a new segment over the root theory.
    var seg = w[].new_segment(TheoryId(core.root))
    var m4 = _declare_proven(w, d0, stmt0, _params(view, d0), proof0, "mut.home", seg, TheoryId(core.root))
    assert_false(reference_proven(w[].view(), m4), "reference_proven refuses a proof whose home is not before it")
    # Proof rows like the control's, each wrong in its record, cited by a Proven of the control's statement.
    var pr = view.proof(ProofId(proof0))
    var ops = List[UInt64]()
    for i in range(Int(pr.ops_count)):
        ops.append(UInt64(view.proof_operand(ProofId(proof0), i)))
    var hyps = _hyps(w, UInt64(proof0))
    var deps = _deps(w, UInt64(proof0))
    # Another signature than the root theory.
    var s5 = _mutant_at(w, pr.rule, ops, UInt64(pr.conclusion.index), hyps, deps, pr.context, pr.home, pr.home)
    var m5 = _declare_proven(w, d0, stmt0, _params(view, d0), UInt32(_row_id(w, s5)), "mut.signature")
    assert_false(reference_proven(w[].view(), m5), "reference_proven refuses a proof that is not on the plain signature")
    # A free local off the chain of the others: fixed over the frame below p's.
    var below = view.local(LocalId(UInt32(p))).parent
    var off = c.nd_fix(below.index, _name(w, "off"), UInt64(view.local(LocalId(UInt32(p))).type.index), b)
    var deps6 = deps.copy()
    deps6.append((UInt64(3) << 32) | UInt64(off[0]))
    sort(deps6)
    var s6 = _mutant_at(w, pr.rule, ops, UInt64(pr.conclusion.index), hyps, deps6, pr.context, pr.signature, pr.home)
    var m6 = _declare_proven(w, d0, stmt0, _params(view, d0), UInt32(_row_id(w, s6)), "mut.chain")
    assert_false(reference_proven(w[].view(), m6), "reference_proven refuses locals off one chain")
    # A sort hypothesis no instance witnesses: the sort of the class HOL.type, which has none.
    var sort_node = c.sorted_type_variable(_name(w, ""), [UInt64(cls.index)], b)
    var deps7 = deps.copy()
    deps7.append((UInt64(2) << 32) | sort_node)
    sort(deps7)
    var s7 = _mutant_at(w, pr.rule, ops, UInt64(pr.conclusion.index), hyps, deps7, pr.context, pr.signature, pr.home)
    var m7 = _declare_proven(w, d0, stmt0, _params(view, d0), UInt32(_row_id(w, s7)), "mut.sort")
    assert_false(reference_proven(w[].view(), m7), "reference_proven refuses an unwitnessed sort hypothesis")


def _br_verdict(view: DagView, row: UInt32) raises -> String:
    # br_expand then br_verdict on a proof row, found by its sequence number: empty when the macro is accepted.
    for q in range(Int(view.top())):
        var where = view.locate(UInt64(q))
        if where.table == T_PROOF and where.index == row:
            var got = br_expand(DagCheckView(view), UInt64(q))
            if not got:
                return String("not expanded")
            return br_verdict(view, got.take())
    return String("no such row")


def _contains(xs: List[Seq], x: Seq) -> Bool:
    for y in xs:
        if y == x:
            return True
    return False


def _reference(view: DagView, p: ProofId, mut raised: String) -> Int:
    # 1 accepted, 0 refused, -1 raised, with the error in `raised`.
    raised = String()
    try:
        return 1 if reference_check(view, p) else 0
    except e:
        raised = String(e)
        return -1


def test_reference_checker() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    var b = Budget(UInt64.MAX)
    _ = core_prefix(w[], b)
    var c = Constructor(w, ScratchLimits(1 << 16, 1 << 28), b)
    var arrow = c.type_operator(_name(w, "->"), b)
    var bool_ = c.type_application(c.type_operator(_name(w, "bool"), b), List[UInt64](), b)
    var nat = c.type_application(c.type_operator(_name(w, "nat"), b), List[UInt64](), b)
    var nat_nat = c.type_application(arrow, [nat, nat], b)
    var p = c.variable(_name(w, "p"), bool_, b)
    var pt = c.variable_term(p, b)
    var x = c.variable(_name(w, "x"), nat, b)
    var xt = c.variable_term(x, b)
    var zero = c.constant_term(c.constant(_name(w, "zero"), b), nat, b)
    var suc = c.constant_term(c.constant(_name(w, "suc"), b), nat_nat, b)
    var suc_x = c.application(suc, xt, b)
    var nat_bool = c.type_application(arrow, [nat, bool_], b)
    var eq_nat = c.constant_term(c.constant(_name(w, "="), b), c.type_application(arrow, [nat, nat_bool], b), b)
    # Valid sequent rows.
    var a = _commit(c, w, RULE_ASSUME, [pt])
    var r = _commit(c, w, RULE_REFL, [suc_x])
    _ = _commit(c, w, RULE_BETA_CONV, [suc_x])
    var s1 = _commit(c, w, RULE_SYM, [r])
    _ = _commit(c, w, RULE_TRANS, [r, s1])
    var pp = _commit(c, w, RULE_DEDUCT_ANTISYM, [a, a])
    var mp = _commit(c, w, RULE_EQ_MP, [pp, a])
    _ = _commit(c, w, RULE_PROVE_HYP, [a, mp])
    _ = _commit(c, w, RULE_ABS_THM, [x, r])
    var rs = _commit(c, w, RULE_REFL, [suc])
    _ = _commit(c, w, RULE_APP_THM, [rs, r, 0])
    var sub = _commit(c, w, RULE_SUBST, [r, 0, 1, x, zero])
    # A hypothesis that mentions x, and rows over it: absThm at another local, appThm, subst into the hypothesis.
    var x_zero = c.application(c.application(eq_nat, xt, b), zero, b)
    var hx = _commit(c, w, RULE_ASSUME, [x_zero])
    var y0 = c.variable(_name(w, "y0"), nat, b)
    _ = _commit(c, w, RULE_ABS_THM, [y0, hx])
    var app_hx = _commit(c, w, RULE_APP_THM, [rs, hx, 0])
    _ = _commit(c, w, RULE_SUBST, [app_hx, 0, 1, x, suc_x])
    # β: appThm of refl (λx. suc x) and x = zero contracts both sides.
    var lam = c.abstraction(x, suc_x, b)
    var rl = _commit(c, w, RULE_REFL, [lam])
    _ = _commit(c, w, RULE_APP_THM, [rl, hx, 0])
    # Type and term instantiation of a polymorphic ⊢ y = y, y : b.
    var tb = c.type_variable(_name(w, "b"), b)
    var y = c.variable(_name(w, "y"), tb, b)
    var yt = c.variable_term(y, b)
    var ry = _commit(c, w, RULE_REFL, [yt])
    _ = _commit(c, w, RULE_SUBST, [ry, 1, tb, nat, 1, y, zero])
    var yn = c.variable(_name(w, "yn"), nat, b)
    _ = _commit(c, w, RULE_SUBST, [ry, 1, tb, nat, 1, y, c.variable_term(yn, b)])
    # Declarations and their rows: a definition, an axiom with a hypothesis, a theorem.
    var k = c.define_constant(_name(w, "k"), lam, b)
    var def_k = _commit(c, w, RULE_DEFINE_CONST, [UInt64(k.index), 0])
    var eq_sz = c.application(c.application(eq_nat, suc_x, b), zero, b)
    # The axiom states K of its sequent; resolve_axiom gives the row for that sequent (Rule L1).
    _ = c.axiom([pt], eq_sz, b)
    _ = c.resolve_axiom([pt], eq_sz, b)
    # An axiom with two hypotheses over two locals: the row for its sequent is accepted whatever its antecedents'
    # order (acceptance, binding order of the locals).
    _ = c.axiom([pt, x_zero], eq_sz, b)
    var use2 = c.resolve_axiom([pt, x_zero], eq_sz, b)
    # Bridge-rule expansion of rows whose statement lists its antecedents in another order than the structural
    # order of the hypotheses. Axioms ∀u v. u = v → v = u → φ_i over {u = v, v = u}, in four namings and binding
    # orders: an antecedent must match its own hypothesis, never the other one with its arguments permuted.
    var br_rows = List[UInt64]()
    var pairs: List[StaticString] = ["ba", "bc", "bd", "be", "bf", "bg", "bh", "bi"]
    var phis: List[StaticString] = ["phi0", "phi1", "phi2", "phi3"]
    for i in range(4):
        var u = c.variable(_name(w, pairs[2 * i]), nat, b)
        var vv = c.variable(_name(w, pairs[2 * i + 1]), nat, b)
        var ut = c.variable_term(u, b)
        var vt = c.variable_term(vv, b)
        var uv = c.application(c.application(eq_nat, ut, b), vt, b)
        var vu = c.application(c.application(eq_nat, vt, b), ut, b)
        var phi_i = c.constant_term(c.constant(_name(w, phis[i]), b), bool_, b)
        _ = c.axiom([uv, vu], phi_i, b)
        br_rows.append(c.resolve_axiom([uv, vu], phi_i, b))
    # Specifications (K2.6) from witnesses ∀v. v = zero → A → B → C v, the antecedents in either order, and one
    # whose antecedents mention v; a row concludes each fact {A, B} ⊢ C c through its definitional row.
    var p_p_p = c.type_application(arrow, [bool_, c.type_application(arrow, [bool_, bool_], b)], b)
    var imp_c = c.constant_term(c.constant(_name(w, "Data.Bool.==>"), b), p_p_p, b)
    var a0 = c.constant_term(c.constant(_name(w, "spec.A0"), b), bool_, b)
    var b0 = c.constant_term(c.constant(_name(w, "spec.B0"), b), bool_, b)
    var spec_names: List[StaticString] = ["spec.c1", "spec.c2", "spec.c3"]
    var sv_names: List[StaticString] = ["sv0", "sv1", "sv2"]
    var pred_names: List[StaticString] = ["spec.C1", "spec.C2", "spec.C3"]
    for i in range(3):
        var sv = c.variable(_name(w, sv_names[i]), nat, b)
        var svt = c.variable_term(sv, b)
        var pc = c.constant_term(c.constant(_name(w, pred_names[i]), b), nat_bool, b)
        var first = a0
        var second = b0
        if i == 1:
            first = b0
            second = a0
        if i == 2:
            first = c.application(c.constant_term(c.constant(_name(w, "spec.PA"), b), nat_bool, b), svt, b)
            second = c.application(c.constant_term(c.constant(_name(w, "spec.PB"), b), nat_bool, b), svt, b)
        var body = c.application(c.application(imp_c, first, b),
                                 c.application(c.application(imp_c, second, b), c.application(pc, svt, b), b), b)
        var sv_zero = c.application(c.application(eq_nat, svt, b), zero, b)
        var wit = c.axiom([sv_zero], body, b)
        var name_i = _name(w, spec_names[i])
        var names_i: List[UInt64] = [name_i]
        _ = c.specify(Span(names_i), wit.index, b)
        var ci = c.constant_term(c.constant(name_i, b), nat, b)
        var h1 = a0
        var h2 = b0
        if i == 2:
            h1 = c.application(c.constant_term(c.constant(_name(w, "spec.PA"), b), nat_bool, b), ci, b)
            h2 = c.application(c.constant_term(c.constant(_name(w, "spec.PB"), b), nat_bool, b), ci, b)
        var row_i = c.resolve_axiom([h1, h2], c.application(pc, ci, b), b)
        assert_true(row_i != UInt64.MAX, "a provider states the specification's fact")
        br_rows.append(row_i)
    var view0 = DagCheckView(w[].view())
    var th = c.theorem(pp, List[UInt64](), UInt64(view0.proof_conclusion(UInt32(pp))), b)
    var thr = _commit(c, w, RULE_THM, [UInt64(th[1]), UInt64(th[0].index)])
    # Proven declarations of open sequents with two locals and two hypotheses (k = n = 2): Γ = {a = c, c = a} ⊢
    # (a = c) = (c = a) by deductAntisym, over nat, over a type variable, and over nat with the locals fixed in the
    # other binding order. The engine declares K (7.5); reference_proven recomputes it, and the first and the last
    # state one statement (Theorem Q-3a).
    var nat_names: List[StaticString] = ["a1", "c1", "c2", "a2"]
    var opens = List[UInt64]()
    var u1 = c.variable(_name(w, nat_names[0]), nat, b)
    var v1 = c.variable(_name(w, nat_names[1]), nat, b)
    opens.append(_antisym(c, w, eq_nat, c.variable_term(u1, b), c.variable_term(v1, b)))
    var tb2 = c.type_variable(_name(w, "b2"), b)
    var b2_bool = c.type_application(arrow, [tb2, bool_], b)
    var eq_b2 = c.constant_term(c.constant(_name(w, "="), b), c.type_application(arrow, [tb2, b2_bool], b), b)
    var y1 = c.variable(_name(w, "y1"), tb2, b)
    var y2 = c.variable(_name(w, "y2"), tb2, b)
    opens.append(_antisym(c, w, eq_b2, c.variable_term(y1, b), c.variable_term(y2, b)))
    var v2 = c.variable(_name(w, nat_names[2]), nat, b)
    var u2v = c.variable(_name(w, nat_names[3]), nat, b)
    opens.append(_antisym(c, w, eq_nat, c.variable_term(u2v, b), c.variable_term(v2, b)))
    # Two type variables: {y1 = y1, z1 = z1} ⊢ (y1 = y1) = (z1 = z1) at b2 and b3, a Proven with two parameters.
    var tb3 = c.type_variable(_name(w, "b3"), b)
    var b3_bool = c.type_application(arrow, [tb3, bool_], b)
    var eq_b3 = c.constant_term(c.constant(_name(w, "="), b), c.type_application(arrow, [tb3, b3_bool], b), b)
    var z1 = c.variable(_name(w, "z1"), tb3, b)
    var y1t = c.variable_term(y1, b)
    var z1t = c.variable_term(z1, b)
    var hy1 = _commit(c, w, RULE_ASSUME, [c.application(c.application(eq_b2, y1t, b), y1t, b)])
    var hz1 = _commit(c, w, RULE_ASSUME, [c.application(c.application(eq_b3, z1t, b), z1t, b)])
    opens.append(_commit(c, w, RULE_DEDUCT_ANTISYM, [hy1, hz1]))
    var open_decls = List[DeclId]()
    for o in opens:
        var v0 = DagCheckView(w[].view())
        var tho = c.theorem(o, _hyps(w, o), UInt64(v0.proof_conclusion(UInt32(o))), b)
        open_decls.append(tho[0])
    # A natural-deduction row citing a sequent premise with two locals and two hypotheses reads it as its row closure
    # cl_r (Definition LC-21(1)): ∀E at zero of ∀a1 c1. a1 = c1 → c1 = a1 → (a1 = c1) = (c1 = a1).
    var fe2 = c.nd_row(RULE_FORALL_ELIM, [opens[0], zero], b)
    # Two hypotheses with one closed form: x = zero and the β-redex (λx. x = zero) x, interned raw.
    var lam_xz = c.abstraction(x, x_zero, b)
    var raw_kids: List[NodeId] = [NodeId(UInt32(lam_xz)), NodeId(UInt32(xt))]
    var xz_redex = UInt64(w[].intern_node(HeadId(w[].view().core().app), 0, Span(raw_kids), b).index)
    # Trivial premises (Definition Q-16): axioms concluding True and False, and rows over them.
    var true_n = UInt64(w[].view().core().true_)
    var false_n = UInt64(w[].view().core().false_)
    var at = _commit(c, w, RULE_AXIOM, [UInt64(c.axiom(List[UInt64](), true_n, b).index), 0])
    var af = _commit(c, w, RULE_AXIOM, [UInt64(c.axiom(List[UInt64](), false_n, b).index), 0])
    _ = _commit(c, w, RULE_SYM, [at])
    _ = _commit(c, w, RULE_TRANS, [r, at])
    _ = _commit(c, w, RULE_TRANS, [at, r])
    _ = _commit(c, w, RULE_EQ_MP, [at, a])
    # inst with a type substitution over a hypothesis: y = y ⊢ y = y at b := nat, y := zero.
    var b_bool = c.type_application(arrow, [tb, bool_], b)
    var eq_b = c.constant_term(c.constant(_name(w, "="), b), c.type_application(arrow, [tb, b_bool], b), b)
    var hy = _commit(c, w, RULE_ASSUME, [c.application(c.application(eq_b, yt, b), yt, b)])
    _ = _commit(c, w, RULE_SUBST, [hy, 1, tb, nat, 1, y, zero])
    # Bounded work on a DAG-shaped term: t₀ = x, tᵢ₊₁ = add tᵢ tᵢ has 2⁴⁰ leaves as a tree and 41 shared nodes.
    var nat3 = c.type_application(arrow, [nat, nat_nat], b)
    var add = c.constant_term(c.constant(_name(w, "add"), b), nat3, b)
    var big = xt
    for _ in range(40):
        big = c.application(c.application(add, big, b), big, b)
    var r_big = _commit(c, w, RULE_REFL, [big])
    _ = _commit(c, w, RULE_ABS_THM, [x, r_big])
    # Outside the reference checker's scope: a class predicate's defining theorem raises rather than answers.
    var true_t = c.constant_term(c.constant(_name(w, "Data.Bool.T"), b), bool_, b)
    var cls = c.declare_class(_name(w, "HOL.type"), List[UInt64](), List[UInt64](), true_t, b)
    var cls_thm = c.definition_theorem(c.constant(_name(w, "class.HOL.type"), b), b)
    assert_equal(cls_thm[0].index, cls.index, "the class's predicate theorem")
    _ = _commit(c, w, RULE_DEFINE_CONST, [UInt64(cls_thm[0].index), UInt64(cls_thm[1])])
    var valid_end = w[].view().top()
    var class_row = valid_end - 1

    # Mutations: rows with wrong stored fields.
    var mutants = List[Seq]()
    var names = List[String]()
    # 1. A wrong conclusion: refl suc(x) concluding suc = suc.
    mutants.append(_mutant(w, RULE_REFL, [suc_x], r, _conclusion(w, rs), List[UInt64](), _deps(w, r)))
    names.append("wrong conclusion")
    # 2. A dropped hypothesis: eqMp concluding p with no hypothesis.
    mutants.append(_mutant(w, RULE_EQ_MP, [pp, a], mp, _conclusion(w, mp), List[UInt64](), _deps(w, mp)))
    names.append("dropped hypothesis")
    # 3. absThm whose eigenvariable is free in a hypothesis: x from x = zero ⊢ x = zero.
    var nn_bool = c.type_application(arrow, [nat_nat, c.type_application(arrow, [nat_nat, bool_], b)], b)
    var eq_nn = c.constant_term(c.constant(_name(w, "="), b), nn_bool, b)
    var lam_x = c.abstraction(x, xt, b)
    var lam_zero = c.abstraction(x, zero, b)
    var abs_concl = c.application(c.application(eq_nn, lam_x, b), lam_zero, b)
    mutants.append(_mutant(w, RULE_ABS_THM, [x, hx], hx, abs_concl, _hyps(w, hx), _deps(w, hx)))
    names.append("absThm eigenvariable")
    # 4. An ill-typed subst: x : nat := p : bool, with the conclusion of x := zero.
    mutants.append(_mutant(w, RULE_SUBST, [r, 0, 1, x, pt], sub, _conclusion(w, sub), List[UInt64](), _deps(w, sub)))
    names.append("ill-typed subst")
    # 5. Subtle: refl suc(x) whose dependency set lacks x, which its conclusion mentions.
    mutants.append(_mutant(w, RULE_REFL, [suc_x], r, _conclusion(w, r), List[UInt64](), List[UInt64]()))
    names.append("free local missing from deps")
    # 6. Subtle: deductAntisym whose declarations lack propext.
    var no_propext = List[UInt64]()
    for item in _deps(w, pp):
        if (item >> 32) != 1:
            no_propext.append(item)
    mutants.append(_mutant(w, RULE_DEDUCT_ANTISYM, [a, a], pp, _conclusion(w, pp), _hyps(w, pp), no_propext))
    names.append("deductAntisym without propext")
    # 7. Subtle: appThm with the True flag although its second premise is an equation.
    mutants.append(_mutant(w, RULE_APP_THM, [rs, r, 1, xt], r, _conclusion(w, r), List[UInt64](), _deps(w, r)))
    names.append("appThm flag")
    # appThm with the True flag over ⊢ True and the operand zero: Definition Q-16 requires a literal operand.
    mutants.append(_mutant(w, RULE_APP_THM, [rs, at, 1, zero], rs, _conclusion(w, rs), List[UInt64](), _deps(w, rs)))
    names.append("appThm True premise, non-literal operand")
    # 8. Subtle: trans whose middle terms differ (suc x = suc x, then x = zero), concluding suc x = zero.
    var tr_concl = c.application(c.application(eq_nat, suc_x, b), zero, b)
    var tr_deps = _deps(w, hx)
    mutants.append(_mutant(w, RULE_TRANS, [r, hx], hx, tr_concl, _hyps(w, hx), tr_deps))
    names.append("trans middle term")
    # Rows with a False premise, which a producer cannot make (their conclusion is any proposition): valid.
    var crafted = List[Seq]()
    var any_deps = _merge(_deps(w, af), _deps(w, a))
    var any_seq = _mutant(w, RULE_EQ_MP, [af, a], af, pt, _hyps(w, a), any_deps)
    crafted.append(any_seq)
    var any_row = _row_id(w, any_seq)
    crafted.append(_mutant(w, RULE_SYM, [af], af, true_n, List[UInt64](), _deps(w, af)))
    # 9 to 13. Right conclusion, hypotheses and dependencies, but a wrong record (Definition Q-4).
    var pr = w[].view().proof(ProofId(UInt32(r)))
    var root = TheoryId(w[].view().core().root)
    var theory = w[].view().context(pr.context).theory
    assert_true(theory.index != root.index, "the rows' theory is not the root theory")
    var mr_home: List[UInt64] = []
    # refl suc(x) at a later context, whose theory also has k: valid with its own home, refused with that theory's.
    var def_row = w[].view().proof(ProofId(UInt32(def_k)))
    var later = w[].view().context(def_row.context).theory
    crafted.append(_mutant_at(w, RULE_REFL, [suc_x], _conclusion(w, r), mr_home.copy(), _deps(w, r), def_row.context,
                              pr.signature, pr.home))
    mutants.append(_mutant_at(w, RULE_REFL, [suc_x], _conclusion(w, r), mr_home.copy(), _deps(w, r), def_row.context,
                              pr.signature, later))
    names.append("home strictly larger than required")
    mutants.append(_mutant_at(w, RULE_REFL, [suc_x], _conclusion(w, r), mr_home.copy(), _deps(w, r), pr.context,
                              pr.signature, root))
    names.append("home lacking the operand's declarations")
    mutants.append(_mutant_at(w, RULE_DEFINE_CONST, [UInt64(k.index), 0], _conclusion(w, def_k), mr_home.copy(),
                              _deps(w, def_k), def_row.context, def_row.signature, pr.home))
    names.append("home lacking the cited declaration")
    var wrong_sig = _mutant_at(w, RULE_REFL, [suc_x], _conclusion(w, r), mr_home.copy(), _deps(w, r), pr.context,
                               theory, pr.home)
    mutants.append(wrong_sig)
    names.append("signature not sig(T)")
    mutants.append(_mutant_at(w, RULE_REFL, [suc_x], _conclusion(w, r), mr_home.copy(), _deps(w, r), CtxId(0),
                              pr.signature, pr.home))
    names.append("context of the root theory")
    # 14. A premise with another signature: sym of the row with the wrong signature.
    mutants.append(_mutant(w, RULE_SYM, [_row_id(w, wrong_sig)], s1, _conclusion(w, s1), mr_home.copy(), _deps(w, s1)))
    names.append("premise with another signature")
    # 15. eqMp of a False premise concluding a term that is not a proposition.
    mutants.append(_mutant(w, RULE_EQ_MP, [af, a], any_row, zero, _hyps(w, any_row), _deps(w, any_row)))
    names.append("False premise, conclusion not a proposition")
    # 16. A non-canonical operand: refl of the β-redex (λx. suc x) zero.
    var cv = w[].view().core()
    var redex_kids: List[NodeId] = [NodeId(UInt32(lam)), NodeId(UInt32(zero))]
    var redex = w[].intern_node(HeadId(cv.app), 0, Span(redex_kids), b)
    var eq_kids: List[NodeId] = [NodeId(UInt32(nat)), redex, redex]
    var redex_eq = w[].intern_node(HeadId(cv.eq), 0, Span(eq_kids), b)
    mutants.append(_mutant(w, RULE_REFL, [UInt64(redex.index)], r, UInt64(redex_eq.index), mr_home.copy(),
                           _deps(w, rs)))
    names.append("beta-redex operand")
    # 17. thm naming a proof other than the declaration's.
    mutants.append(_mutant(w, RULE_THM, [r, UInt64(th[0].index)], thr, _conclusion(w, thr), mr_home.copy(),
                           _deps(w, thr)))
    names.append("thm naming the wrong proof")
    # A hypothesis set that is equal as a set but unsorted or duplicated cannot be stored: the writer refuses it.
    var unsorted = False
    try:
        var hs: List[NodeId] = [NodeId(UInt32(x_zero)), NodeId(UInt32(pt))]
        if hs[0].index < hs[1].index:
            hs = [hs[1], hs[0]]
        _ = w[].intern_hset(Span(hs), b)
    except:
        unsorted = True
    assert_true(unsorted, "the writer refuses an unsorted hypothesis set")

    # The theory pass, then the checker over the whole bank.
    var dv = w[].view()
    var top = dv.top()
    var ts = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var tv = check_theory(dv, dv.theory_mark(), top, Budget(UInt64.MAX), ts)
    assert_true(not tv.stop, "the theory pass accepts every declaration")
    _ = bank.submit(tv^.take())
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var verdict = check_dag_chunk(DagCheckView(bank.check_view()), Chunk(0, top), Budget(UInt64.MAX), s)
    assert_true(not verdict.stop, "nothing stops the chunk")
    var refused = List[Seq]()
    for f in verdict.refused:
        refused.append(f.row)
        if not _contains(mutants, f.row) and not _contains(crafted, f.row):
            assert_true(False, String("the checker refused a row that is not a mutant: ") + String(f))

    # Every sequent row: the two checks agree.
    var view = bank.check_view()
    var checked = 0
    var disagreements = 0
    for q in range(Int(top)):
        var where = view.locate(UInt64(q))
        if where.table != T_PROOF:
            continue
        var pid = ProofId(where.index)
        if view.proof(pid).rule >= 0x40:
            continue
        var raised = String()
        var mine = _reference(view, pid, raised)
        var theirs = 0 if _contains(refused, UInt64(q)) else 1
        var is_mutant = _contains(mutants, UInt64(q))
        var label = String("valid row")
        for i in range(len(mutants)):
            if mutants[i] == UInt64(q):
                label = names[i]
        if UInt64(q) == class_row:
            # The class predicate's definition (Definition Y-8) is in the reference checker's scope: both pass it.
            assert_equal(mine, 1, String("reference_check passes a class predicate's theorem: ") + raised)
            assert_equal(theirs, 1, "the checker passes it")
        checked += 1
        if mine == -1:
            print("reference_check raised at proof", pid.index, ":", raised)
        if mine != theirs:
            disagreements += 1
            print("DISAGREEMENT at seq", q, "(", label, ", rule", view.proof(pid).rule, "): reference", mine,
                  "checker", theirs)
        if is_mutant:
            assert_equal(mine, 0, String("reference_check refuses: ") + label)
        elif _contains(crafted, UInt64(q)):
            assert_equal(mine, 1, String("reference_check accepts the crafted valid row at ") + String(q))
        else:
            assert_true(UInt64(q) < valid_end, "a valid row")
            assert_equal(mine, 1, String("reference_check accepts the valid row at ") + String(q))
    assert_true(checked >= 30, "every sequent row is checked")
    assert_equal(disagreements, 0, "the reference checker and the checker agree on every sequent row")
    for m in mutants:
        assert_true(_contains(refused, m), "the checker refuses every mutant")
    for m in crafted:
        assert_true(not _contains(refused, m), "the checker accepts every crafted valid row")
    # The row for an axiom's sequent with two hypotheses (acceptance, 7.7).
    assert_true(use2 != UInt64.MAX, "resolve_axiom finds the axiom")
    var u2 = ProofId(UInt32(use2))
    assert_equal(view.hset_count(view.proof(u2).hyps), 2, "the axiom's row has two hypotheses")
    var raised2 = String()
    assert_equal(_reference(view, u2, raised2), 1, String("reference_check accepts it: ") + raised2)
    # Every `Proven` states K of its proof's sequent (Proposition Q-3c); an axiom is not a `Proven`.
    var provens = 0
    for i in range(Int(view.count[T_DECL]())):
        var d = DeclId(UInt32(i))
        if view.decl_kind(d) == DECL_PROVEN:
            provens += 1
            assert_true(reference_proven(view, d), String("reference_proven accepts the Proven ") + String(i))
        elif view.decl_kind(d) == DECL_AXIOM:
            assert_false(reference_proven(view, d), "reference_proven refuses an axiom")
    assert_true(provens >= 4, "the bank has the Provens")
    # The ND row over the sequent premise with two hypotheses: the checker accepted it (no refusal outside the
    # mutants), and so does the reference.
    var raised3 = String()
    assert_equal(_reference(view, ProofId(fe2), raised3), 1, String("reference_check reads cl_r of the premise: ") + raised3)
    # A sequent premise whose two hypotheses share a closed form is refused MISMATCH (7.7, Lemma Q-2b(4)): directly,
    # and as the premise of the same ∀E row, written after the checked chunk.
    var why = String()
    var rr = _Ref(view)
    try:
        _ = rr.closed_form_order([UInt32(x)], [UInt32(x_zero), UInt32(xz_redex)])
    except e:
        why = String(e)
    assert_true(why.startswith("REFUSED: MISMATCH"), String("closed forms that coincide: ") + why)
    var hx_row = view.proof(ProofId(UInt32(hx)))
    var bad_premise = _row_id(w, _mutant(w, RULE_ASSUME, [x_zero], hx, x_zero, [x_zero, xz_redex], _deps(w, hx)))
    var fe_row = view.proof(ProofId(fe2))
    var bad_nd = _row_id(w, _mutant_at(w, RULE_FORALL_ELIM, [bad_premise, zero], UInt64(fe_row.conclusion.index),
                                       _hyps(w, UInt64(fe2)), _deps(w, UInt64(fe2)), fe_row.context, fe_row.signature,
                                       fe_row.home))
    var after = w[].view()
    var why_nd = String()
    var ra = _Ref(after)
    try:
        _ = ra.check(ProofId(UInt32(bad_nd)))
    except e:
        why_nd = String(e)
    assert_true(why_nd.startswith("REFUSED: MISMATCH"), String("the ∀E row over that premise: ") + why_nd)
    assert_equal(hx_row.conclusion.index, UInt32(x_zero), "hx assumes x = zero")
    _proven_mutants(c, w, view, open_decls, opens, p, cls)
    # Each of those rows expands to a macro that the bridge-rule reference accepts.
    for r_br in br_rows:
        var pr_br = view.proof(ProofId(UInt32(r_br)))
        assert_equal(view.hset_count(pr_br.hyps), 2, "the row has two hypotheses")
        var verdict_br = _br_verdict(view, UInt32(r_br))
        assert_equal(verdict_br, String(), String("br_reference on row ") + String(r_br) + ": " + verdict_br)
    for d in open_decls:
        var proof = ProofId(view.decl_operand(d, Int(view.decl(d).ops_count) - 1))
        assert_equal(view.hset_count(view.proof(proof).hyps), 2, "an open Proven's proof has two hypotheses")
    assert_equal(view.decl_operand(open_decls[0], 1), view.decl_operand(open_decls[2], 1),
                 "one statement for either binding order")
    assert_equal(Int(view.decl(open_decls[1]).params), 1, "the polymorphic Proven has one type parameter")
    assert_equal(Int(view.decl(open_decls[3]).params), 2, "the Proven over b2 and b3 has two type parameters")


def run() raises:
    """Run the test's checks."""
    test_reference_checker()


def main() raises:
    run()
