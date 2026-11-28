"""Local checks of the sequent rules: `check_proof` (KC1.7; Definitions Q-4 to Q-11, Q-14, Q-15).

A proof row stores its conclusion `φ`, hypothesis set `Γ`, dependency set
(its declarations `D`, sort hypotheses `S` and free locals `V`, told apart
by item tag), context `β`, signature and home `H`. The check of a row:

- **C1.** Each premise is a proof row below the row, with the row's
  signature, and its context is on `β`'s chain. The signature is the
  snapshot's signature of `β`'s theory `T`.
- **C2.** Each operand term has a fact for the signature: bound-closed,
  canonical, of the type the rule requires, with home included in `T` and
  scope on `β`'s chain.
- **C3.** `V ⊇ V_r`, and each local of `V` is fixed on `β`'s chain.
- **The rule's step**, by id comparisons and sorted-set merges, or by a
  rebuild in scratch for `appThm`, `absThm`, `subst` and LIFT; a rebuilt
  part that the view does not hold is `MISMATCH`/`LOOKUP_MISS`.
- **C4 to C6.** `H`, `D` and `S` equal (R3), (R5) and (R4).

The operand layouts are TD1.8's. They name neither the retained locals,
which the check reads from `V`, nor the sides of an equational premise
whose conclusion is `True` or `False` (Definition Q-6(4)); a row that
needs such sides is refused `UNSUPPORTED` until TD1.8 gives them.
"""
from fp.data import Err, Ok, Result
from termbank import Budget

from .checker_base import (
    DETAIL_SCRATCH, CheckFail, Facts, Info, NONE, NO_REF, NO_OPERAND, Ref, Refusal, RefusalKind, SCRATCH_BIT, fail, is_scratch,
    T_NODE, T_POOL, T_HSET, T_DSET, T_THEORY, T_LOCAL, T_PROOF,
    RULE_REFL, RULE_SYM, RULE_TRANS, RULE_APP_THM, RULE_ABS_THM, RULE_BETA_CONV, RULE_ASSUME, RULE_EQ_MP,
    RULE_DEDUCT_ANTISYM, RULE_PROVE_HYP, RULE_SUBST, RULE_LIFT, RULE_FIRST_DECLARATION, RULE_FIRST_AUTHORING, RULE_LAST_AUTHORING,
    RULE_AXIOM, RULE_THM, RULE_DEFINE_CONST, RULE_DEFINE_INSTANCE, RULE_INSTANCE, RULE_CLASS_RELATION,
    RULE_LAST_DECLARATION, DECL_AXIOM, DECL_PROVEN, DECL_DEFINITION, DECL_INSTANCE_DEFINITION, DECL_INSTANCE,
    DECL_CLASS_RELATION, DETAIL_DECL_FORM, DECL_SPECIFICATION, DECL_TYPE_DEFINITION, K_LAMBDA, K_LITERAL,
    RULE_DEFINE_CONST_LIST, RULE_DEFINE_TYPE_OP, RULE_DEFINE_SORTED_TYPE_OP, RULE_OF_CLASS, DECL_CLASS,
    RULE_HYPOTHESIS, RULE_IMP_INTRO, RULE_IMP_ELIM, RULE_FORALL_INTRO, RULE_FORALL_ELIM, RULE_EQ_ABSTRACT, RULE_CONVERT,
    RULE_EQ_REFL, RULE_USE, RULE_EXPORT, RULE_EQ_SYM, RULE_EQ_TRANS, RULE_EQ_APPLY, RULE_EQ_SUBST, RULE_TRANSPORT, RULE_ND_LIFT, RULE_ND_OF_CLASS, RULE_UNCONSTRAIN,
    DETAIL_UNFOLD, DETAIL_CONVERT,
    DEP_DECL, DEP_SORT, DEP_LOCAL, DEP_TVAR, DEP_HYP, T_CONTEXT, ENTRY_NONE, ENTRY_FIX, ENTRY_ASSUME, FACT_TYPE, dep_item, dep_tag, dep_id, FACT_CANONICAL, FACT_PROP, K_LOCAL,
    DETAIL_LAYOUT, DETAIL_ROW_KIND, DETAIL_CONCLUSION, DETAIL_HYPS, DETAIL_DEPS, DETAIL_HOME, DETAIL_SORTS,
    DETAIL_CONTEXT, DETAIL_SIGNATURE, DETAIL_PREMISE, DETAIL_NOT_EQUATION, DETAIL_MIDDLE, DETAIL_TYPE,
    DETAIL_EIGENVARIABLE, DETAIL_NOT_PROP, DETAIL_LOCALS, DETAIL_NOT_CANONICAL, DETAIL_ADMISSIBLE, DETAIL_ANSWER,
    DETAIL_RULE, DETAIL_VISIBLE, DETAIL_LIFT, DETAIL_BROKEN, DETAIL_SUBST, DETAIL_LOOKUP_MISS, DETAIL_SCRATCH_ANSWER,
    DETAIL_FREE_LOCALS,
)
from termbank import fnv1a64
from termbank.dag import proof_layout

from .checker_view import CheckView
from .checker_answers import entails_decls, member_decls, witness_decls
from .checker_scratch import Scratch
from .checker_nd_logic import is_nd_logic, nd_logic_conclusion
from .checker_terms import t_head, t_arity, t_child, t_payload, t_spooled, t_class, make_node, make_bvar, sort_refs, type_params
from .checker_engine import (
    canonical_app, make_spine, of_class_spine, abstract, substitute, rebuild, sort_node_of, make_sort_node, new_map_job, subst_type,
    J_TYPES, constant_type, instantiate, unfold,
)

from .checker_closure import CanonicalClosure, canonical_closure, closed_form, quantify

from .checker_facts import (
    term_info, publish_fact, th_after, th_join, th_includes, th_equal, sort_unique_words, dset_count, dset_item,
    is_ancestor,
)


@fieldwise_init
struct _Row(ImplicitlyCopyable, TrivialRegisterPassable):
    # The checked row's stored fields.
    var p: UInt32
    var rule: UInt8
    var sig: UInt32
    var ctx: UInt32
    var theory: UInt32
    var conclusion: UInt32
    var hyps: UInt32
    var deps: UInt32
    var home: UInt32


@fieldwise_init
struct _Eq(ImplicitlyCopyable, TrivialRegisterPassable):
    # The sides of an equation and their type.
    var type: Ref
    var left: Ref
    var right: Ref


def _bounds[V: CheckView](v: V, mut s: Scratch, seq: UInt64) raises CheckFail:
    # Lookups find rows below the checked row only (KC1.2, item 6).
    s.row = seq
    s.below_node = v.count(T_NODE, seq)
    s.below_pool = v.count(T_POOL, seq)
    s.below_hset = v.count(T_HSET, seq)
    s.below_dset = v.count(T_DSET, seq)
    s.below_theory = v.count(T_THEORY, seq)
    s.below_local = v.count(T_LOCAL, seq)


def _op[V: CheckView](v: V, s: Scratch, r: _Row, i: Int) raises CheckFail -> UInt32:
    # An operand of the row, or in produce mode of the row being produced.
    if s.produce:
        if i >= len(s.out_ops):
            raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, UInt32(i))
        return s.out_ops[i]
    if i >= Int(v.proof_ops(r.p)):
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, UInt32(i))
    return v.proof_op(r.p, UInt32(i))


def _layout[V: CheckView](v: V, s: Scratch, r: _Row, count: Int) raises CheckFail:
    var n = len(s.out_ops) if s.produce else Int(v.proof_ops(r.p))
    if n != count:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)


def _premise[V: CheckView](v: V, mut s: Scratch, r: _Row, i: Int) raises CheckFail -> UInt32:
    # C1: a proof row below the row, of the row's signature, whose context is on the row's chain.
    var q = _op(v, s, r, i)
    if q >= r.p:
        raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, UInt32(i))
    if r.rule != RULE_LIFT and v.proof_signature(q) != r.sig:
        raise fail(RefusalKind.MISMATCH, DETAIL_SIGNATURE, UInt32(i))
    if r.rule != RULE_LIFT and not is_ancestor(v, s, v.proof_context(q), r.ctx):
        raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT, UInt32(i))
    if v.proof_rule(q) >= RULE_FIRST_AUTHORING:
        # A sequent rule reads a natural-deduction premise only as a closed sequent (Definition LC-21(2)).
        var d = UInt64(v.proof_deps(q))
        for k in range(dset_count(v, s, d)):
            var tag = dep_tag(dset_item(v, s, d, k))
            if tag == DEP_HYP or tag == DEP_LOCAL:
                raise fail(RefusalKind.SCOPE, DETAIL_PREMISE, UInt32(i))
    return q


def _equation[V: CheckView](v: V, s: Scratch, phi: Ref, operand: Int) raises CheckFail -> _Eq:
    # The sides of an equational premise (Definition Q-6(4)).
    var core = v.core()
    if t_head(v, s, phi) == core.eq and t_arity(v, s, phi) == 3:
        return _Eq(t_child(v, s, phi, 0), t_child(v, s, phi, 1), t_child(v, s, phi, 2))
    if phi == Ref(core.true_) or phi == Ref(core.false_):
        # Sides given as operands: TD1.8 has no operand for them yet.
        raise fail(RefusalKind.UNSUPPORTED, DETAIL_NOT_EQUATION, UInt32(operand))
    raise fail(RefusalKind.SIDE_CONDITION, DETAIL_NOT_EQUATION, UInt32(operand))


def _eq[V: CheckView](v: V, mut s: Scratch, sig: UInt32, type: Ref, a: Ref, b: Ref) raises CheckFail -> Ref:
    # Eq(a, b): eq[τ](a, b), canonical, so `True` or `False` between literals of a kind's carrier.
    var base = len(s.refs)
    s.refs.append(type)
    s.refs.append(a)
    s.refs.append(b)
    return make_spine(v, s, sig, v.core().eq, base)


def _operand[V: CheckView](v: V, mut s: Scratch, r: _Row, t: Ref, position: Int) raises CheckFail -> Info:
    # C2: a fact for the signature: canonical, bound-closed (checked by `term_info`), home in T, scope on β's chain.
    var operand = NO_OPERAND if position < 0 else UInt32(position)
    var info = term_info(v, s, r.sig, t)
    if info.flags & FACT_CANONICAL == 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, operand)
    if not th_includes(v, s, UInt64(r.theory), info.home):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, operand)
    if info.scope != NONE and not is_ancestor(v, s, info.scope, r.ctx):
        raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT, operand)
    publish_fact(s, r.sig, t, info)
    return info


def _compare_hyps[V: CheckView](v: V, mut s: Scratch, r: _Row, start: Int) raises CheckFail:
    # The computed `Γ`, `s.set_words[start:]` (node refs), sorted and deduplicated, equals the stored set; in produce
    # mode it is the row's Γ.
    sort_unique_words(s, start)
    var n = len(s.set_words) - start
    if s.produce:
        s.out_hyps.clear()
        for i in range(n):
            s.out_hyps.append(s.set_words[start + i])
        s.set_words.shrink(start)
        return
    s.charge(UInt64(n + 1))
    if n != Int(v.hset_count(r.hyps)):
        raise fail(RefusalKind.MISMATCH, DETAIL_HYPS)
    for i in range(n):
        var x = s.set_words[start + i]
        if is_scratch(x):
            raise fail(RefusalKind.MISMATCH, DETAIL_LOOKUP_MISS)
        if UInt32(x) != v.hset_item(r.hyps, UInt32(i)):
            raise fail(RefusalKind.MISMATCH, DETAIL_HYPS)
    s.set_words.shrink(start)


def _push_hyps[V: CheckView](v: V, mut s: Scratch, q: UInt32, without: Ref = NO_REF) raises CheckFail:
    var h = v.proof_hyps(q)
    var n = Int(v.hset_count(h))
    s.charge(UInt64(n))
    for i in range(n):
        var x = Ref(v.hset_item(h, UInt32(i)))
        if x != without:
            s.set_words.append(x)


def _conclusion(mut s: Scratch, r: _Row, phi: Ref) raises CheckFail:
    if s.produce:
        s.out_conclusion = phi
        return
    if is_scratch(phi):
        raise fail(RefusalKind.MISMATCH, DETAIL_LOOKUP_MISS)
    if phi != Ref(r.conclusion):
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)


# ------------------------------------------------------------- C3 to C6


def _push_tagged[V: CheckView](v: V, mut s: Scratch, d: UInt64, tag: UInt64) raises CheckFail:
    var n = dset_count(v, s, d)
    s.charge(UInt64(n))
    for i in range(n):
        var item = dset_item(v, s, d, i)
        if dep_tag(item) == tag:
            s.set_words.append(item)


def _push_part_tvars[V: CheckView](v: V, mut s: Scratch, sig: UInt32, q: UInt32) raises CheckFail:
    # tv(s_q): the sorted type variables of a premise's parts and of its free locals' types.
    var info = term_info(v, s, sig, Ref(v.proof_conclusion(q)))
    _push_tagged(v, s, info.sorts, DEP_TVAR)
    var h = v.proof_hyps(q)
    for i in range(Int(v.hset_count(h))):
        info = term_info(v, s, sig, Ref(v.hset_item(h, UInt32(i))))
        _push_tagged(v, s, info.sorts, DEP_TVAR)
    _push_local_type_tvars(v, s, sig, UInt64(v.proof_deps(q)))


def _push_part_type_vars[V: CheckView](v: V, mut s: Scratch, q: UInt32) raises CheckFail:
    # TV(s_q) on `s.words`: every type variable, sorted or not, of a premise's parts and of its free locals' types,
    # by first-occurrence walks (`type_params`); repeats across parts are kept.
    _ = type_params(v, s, Ref(v.proof_conclusion(q)))
    var h = v.proof_hyps(q)
    for i in range(Int(v.hset_count(h))):
        _ = type_params(v, s, Ref(v.hset_item(h, UInt32(i))))
    var deps = UInt64(v.proof_deps(q))
    for i in range(dset_count(v, s, deps)):
        var item = dset_item(v, s, deps, i)
        if dep_tag(item) == DEP_LOCAL:
            _ = type_params(v, s, Ref(v.local_type(dep_id(item))))


def _push_local_type_tvars[V: CheckView](v: V, mut s: Scratch, sig: UInt32, deps: UInt64) raises CheckFail:
    var n = dset_count(v, s, deps)
    for i in range(n):
        var item = dset_item(v, s, deps, i)
        if dep_tag(item) == DEP_LOCAL:
            var info = term_info(v, s, sig, Ref(v.local_type(dep_id(item))))
            _push_tagged(v, s, info.sorts, DEP_TVAR)


def _stored_conclusion(s: Scratch, r: _Row) -> Ref:
    # The row's conclusion: stored, or computed in produce mode.
    return s.out_conclusion if s.produce else Ref(r.conclusion)


def _hyp_count[V: CheckView](v: V, s: Scratch, r: _Row) raises CheckFail -> Int:
    return len(s.out_hyps) if s.produce else Int(v.hset_count(r.hyps))


def _hyp_item[V: CheckView](v: V, s: Scratch, r: _Row, i: Int) raises CheckFail -> Ref:
    return s.out_hyps[i] if s.produce else Ref(v.hset_item(r.hyps, UInt32(i)))


def _records[V: CheckView](v: V, mut s: Scratch, r: _Row, premises: Int, extra_home: UInt64, in_start: Int,
                           e_start: Int, premise_tv: Bool = True) raises CheckFail:
    # C4 to C6. `s.set_words[in_start:e_start]` holds the In of (R2) beyond the premises' own variables (the operands'
    # sorted type variables), and `s.set_words[e_start:]` the extra declarations E as declaration items. `extra_home` is
    # the operands' home join. With `premise_tv` False the caller has put the premises' share of In there too (`inst`).
    # Everything from `in_start` is popped.
    var e_end = len(s.set_words)
    # (R3): H = sig(T) ⊔ Hᵢ ⊔ home(φ) ⊔ homes of V's types ⊔ operand homes ⊔ T_d⁺ for d ∈ E.
    var home = th_join(v, s, UInt64(r.sig), extra_home)
    for i in range(premises):
        home = th_join(v, s, home, UInt64(v.proof_home(_premise_id(v, s, r, i))))
    var phi = term_info(v, s, r.sig, _stored_conclusion(s, r))
    home = th_join(v, s, home, phi.home)
    var deps = UInt64(r.deps)
    var nd = len(s.out_locals) if s.produce else dset_count(v, s, deps)
    for i in range(nd):
        var item = s.out_locals[i] if s.produce else dset_item(v, s, deps, i)
        if dep_tag(item) == DEP_LOCAL:
            var l = dep_id(item)
            var frame = v.local_frame(l)
            if frame == NONE or not is_ancestor(v, s, frame, r.ctx):
                raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
            var info = term_info(v, s, r.sig, Ref(v.local_type(l)))
            if not th_includes(v, s, UInt64(r.theory), info.home):
                raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
            home = th_join(v, s, home, info.home)
    for i in range(e_start, e_end):
        home = th_join(v, s, home, th_after(v, s, dep_id(s.set_words[i])))
    if not th_includes(v, s, UInt64(r.theory), home):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
    if s.produce:
        s.out_home = home
    elif not th_equal(v, s, home, UInt64(r.home)):
        raise fail(RefusalKind.MISMATCH, DETAIL_HOME)
    # (R2): In = tv(premises) ∪ tv(operands); Lost = In \ tv(s).
    var lost = len(s.set_words)
    for i in range(in_start, e_start):
        s.set_words.append(s.set_words[i])
    if premise_tv:
        for i in range(premises):
            _push_part_tvars(v, s, r.sig, _premise_id(v, s, r, i))
    sort_unique_words(s, lost)
    var kept = len(s.set_words)
    _push_tagged(v, s, phi.sorts, DEP_TVAR)
    for i in range(_hyp_count(v, s, r)):
        var info = term_info(v, s, r.sig, _hyp_item(v, s, r, i))
        _push_tagged(v, s, info.sorts, DEP_TVAR)
    if s.produce:
        for i in range(len(s.out_locals)):
            var info = term_info(v, s, r.sig, Ref(v.local_type(dep_id(s.out_locals[i]))))
            _push_tagged(v, s, info.sorts, DEP_TVAR)
    else:
        _push_local_type_tvars(v, s, r.sig, deps)
    sort_unique_words(s, kept)
    var out_end = len(s.set_words)
    # (R4) and (R5): the expected dependency set: premises' D and S, E, the lost sorts or their witnesses, and V.
    var want = len(s.set_words)
    for i in range(premises):
        var qd = UInt64(v.proof_deps(_premise_id(v, s, r, i)))
        _push_tagged(v, s, qd, DEP_DECL)
        _push_tagged(v, s, qd, DEP_SORT)
    for i in range(e_start, e_end):
        s.set_words.append(s.set_words[i])
    var retained = kept
    for i in range(lost, kept):
        var alpha = s.set_words[i]
        # Both ranges are sorted and unique. Advance through the retained variables once (R2).
        while retained < out_end and s.set_words[retained] < alpha:
            s.charge(1)
            retained += 1
        s.charge(1)
        if retained == out_end or s.set_words[retained] != alpha:
            _lost_variable(v, s, r, home, Ref(dep_id(alpha)), kept, out_end)
    # V's locals as stored: V ⊇ V_r is checked by the rule.
    if s.produce:
        for i in range(len(s.out_locals)):
            s.set_words.append(s.out_locals[i])
    else:
        _push_tagged(v, s, deps, DEP_LOCAL)
    sort_unique_words(s, want)
    var n = len(s.set_words) - want
    if s.produce:
        s.out_deps.clear()
        for i in range(n):
            s.out_deps.append(s.set_words[want + i])
        s.set_words.shrink(in_start)
        return
    if n != nd:
        raise fail(RefusalKind.MISMATCH, _deps_detail(v, s, deps, want))
    for i in range(n):
        if s.set_words[want + i] != dset_item(v, s, deps, i):
            raise fail(RefusalKind.MISMATCH, _deps_detail(v, s, deps, want))
    s.set_words.shrink(in_start)


def _deps_detail[V: CheckView](v: V, s: Scratch, deps: UInt64, want: Int) raises CheckFail -> UInt16:
    # Which part of the dependency set differs: the sorts or the declarations.
    var stored_sorts = 0
    for i in range(dset_count(v, s, deps)):
        if dep_tag(dset_item(v, s, deps, i)) == DEP_SORT:
            stored_sorts += 1
    var want_sorts = 0
    for i in range(want, len(s.set_words)):
        if dep_tag(s.set_words[i]) == DEP_SORT:
            want_sorts += 1
    return DETAIL_SORTS if stored_sorts != want_sorts else DETAIL_DEPS


def _lost_variable[V: CheckView](v: V, mut s: Scratch, r: _Row, home: UInt64, alpha: Ref, kept: Int, out_end: Int) raises CheckFail:
    # (R4) and (R5) for one lost sorted variable: its sort is recorded unless redundant; a witness's declarations are added.
    # Entailment and witnessing are decided in the home (Definitions Y-10a, Y-12a, Y-13): the home is fixed before
    # this, so every class relation and instance they use must already be in it.
    var sort = sort_node_of(v, s, alpha)
    for k in range(kept, out_end):
        var beta = Ref(dep_id(s.set_words[k]))
        if entails_decls(v, s, home, sort_node_of(v, s, beta), sort):
            return
    if witness_decls(v, s, home, sort):
        return
    if is_scratch(sort):
        raise fail(RefusalKind.UNREADY, DETAIL_SCRATCH_ANSWER)
    s.set_words.append(dep_item(DEP_SORT, UInt32(sort)))


def _premise_id[V: CheckView](v: V, s: Scratch, r: _Row, i: Int) raises CheckFail -> UInt32:
    # The i-th premise: operand 0 and 1 of `JJ`, `J`; operand 1 of `LJ`.
    if r.rule == RULE_ABS_THM:
        return _op(v, s, r, 1)
    return _op(v, s, r, i)


def _has_item[V: CheckView](v: V, mut s: Scratch, d: UInt64, item: UInt64) raises CheckFail -> Bool:
    # Bisection over a sorted dependency set.
    var lo = 0
    var hi = dset_count(v, s, d)
    while lo < hi:
        s.charge(1)
        var mid = (lo + hi) // 2
        var x = dset_item(v, s, d, mid)
        if x == item:
            return True
        if x < item:
            lo = mid + 1
        else:
            hi = mid
    return False


def _require_locals[V: CheckView](v: V, mut s: Scratch, r: _Row, start: Int) raises CheckFail:
    # C3: V ⊇ V_r, where V_r is `s.set_words[start:]` (tagged local items); popped. In produce mode V is V_r, which
    # each rule computes as V_r ∪ ⋃ V(premises) where the premises' locals are retained.
    sort_unique_words(s, start)
    if s.produce:
        s.out_locals.clear()
        for i in range(start, len(s.set_words)):
            s.out_locals.append(s.set_words[i])
        s.set_words.shrink(start)
        return
    var deps = UInt64(r.deps)
    var n = dset_count(v, s, deps)
    var j = 0
    for i in range(start, len(s.set_words)):
        var x = s.set_words[i]
        s.charge(1)
        while j < n and dset_item(v, s, deps, j) < x:
            j += 1
        if j >= n or dset_item(v, s, deps, j) != x:
            raise fail(RefusalKind.MISMATCH, DETAIL_LOCALS)
    s.set_words.shrink(start)


def _push_premise_locals[V: CheckView](v: V, mut s: Scratch, q: UInt32, without: UInt32 = NONE) raises CheckFail:
    var d = UInt64(v.proof_deps(q))
    var n = dset_count(v, s, d)
    for i in range(n):
        var item = dset_item(v, s, d, i)
        if dep_tag(item) == DEP_LOCAL and dep_id(item) != without:
            s.set_words.append(item)


def _push_term_locals[V: CheckView](v: V, mut s: Scratch, info: Info) raises CheckFail:
    _push_tagged(v, s, info.locals, DEP_LOCAL)


def _push_term_tvars[V: CheckView](v: V, mut s: Scratch, info: Info) raises CheckFail:
    _push_tagged(v, s, info.sorts, DEP_TVAR)


def _push_frame_tvars[V: CheckView](v: V, mut s: Scratch, sig: UInt32, frame: UInt32) raises CheckFail:
    # A premise's frame's sorted variables, inputs of Definition Y-13 as its conclusion's are: a judgment's sorted
    # variables are its conclusion's and its frame's (Definition LC-7(5)), those of the locals' types and the
    # propositions on its chain.
    var f = frame
    while f != NONE:
        s.charge(1)
        var kind = v.ctx_entry_kind(f)
        if kind == ENTRY_FIX:
            _push_term_tvars(v, s, term_info(v, s, sig, Ref(v.local_type(v.ctx_entry(f)))))
        elif kind == ENTRY_ASSUME:
            _push_term_tvars(v, s, term_info(v, s, sig, Ref(v.ctx_entry(f))))
        f = v.ctx_parent(f)


# ------------------------------------------------------------------ the rules


def _refl[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # refl t and betaConv c: ∅ ⊢ Eq(t, t); V_r = locs(t).
    _layout(v, s, r, 1)
    var t = Ref(_op(v, s, r, 0))
    var info = _operand(v, s, r, t, 0)
    if info.type == NO_REF:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 0)
    _conclusion(s, r, _eq(v, s, r.sig, info.type, t, t))
    _compare_hyps(v, s, r, len(s.set_words))
    var vr = len(s.set_words)
    _push_term_locals(v, s, info)
    _require_locals(v, s, r, vr)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, info)
    _records(v, s, r, 0, info.home, inp, len(s.set_words))


def _assume[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # assume φ: {φ} ⊢ φ, φ : Prop; V_r = locs(φ).
    _layout(v, s, r, 1)
    var phi = Ref(_op(v, s, r, 0))
    var info = _operand(v, s, r, phi, 0)
    if info.flags & FACT_PROP == 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP, 0)
    _conclusion(s, r, phi)
    var h = len(s.set_words)
    s.set_words.append(phi)
    _compare_hyps(v, s, r, h)
    var vr = len(s.set_words)
    _push_term_locals(v, s, info)
    _require_locals(v, s, r, vr)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, info)
    _records(v, s, r, 0, info.home, inp, len(s.set_words))


def _trivial[V: CheckView](v: V, q: UInt32) raises CheckFail -> Int:
    # A trivial premise (Definition Q-6(4)): 1 when its conclusion is True, 2 when False, 0 otherwise.
    var phi = v.proof_conclusion(q)
    if phi == v.core().true_:
        return 1
    if phi == v.core().false_:
        return 2
    return 0


def _sym[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    _layout(v, s, r, 1)
    var q = _premise(v, s, r, 0)
    var t = _trivial(v, q)
    var vr = len(s.set_words)
    if t == 2:
        # Definition Q-16: from False, any proposition of T with its locals in V.
        _any_proposition(v, s, r)
    elif t == 1:
        _conclusion(s, r, Ref(v.core().true_))
    else:
        var e = _equation(v, s, Ref(v.proof_conclusion(q)), 0)
        _conclusion(s, r, _eq(v, s, r.sig, e.type, e.right, e.left))
    var h = len(s.set_words)
    _push_hyps(v, s, q)
    _compare_hyps(v, s, r, h)
    _push_premise_locals(v, s, q)
    _require_locals(v, s, r, vr)
    var inp = len(s.set_words)
    _records(v, s, r, 1, UInt64(r.sig), inp, inp)


def _any_proposition[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # The conclusion of a row with a False premise (Definition Q-16): canonical, of type Prop, home in T, scope on β's
    # chain; its locals are pushed on `s.set_words` to join V_r. A producer cannot choose it.
    if s.produce:
        raise fail(RefusalKind.UNSUPPORTED, DETAIL_RULE)
    var info = _operand(v, s, r, Ref(r.conclusion), NO_OPERAND_INDEX)
    if info.flags & FACT_PROP == 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP)
    _push_term_locals(v, s, info)


comptime NO_OPERAND_INDEX = -1
"""`_operand`'s operand position for a stored field that is not an operand."""


def _two[V: CheckView](v: V, mut s: Scratch, r: _Row, phi: Ref, union_hyps: Bool, extra: UInt32 = NONE,
                       any_prop: Bool = False, operand: Int = -1) raises CheckFail:
    # The common end of `trans`, `appThm` and `eqMp`: Γ = Γ₁ ∪ Γ₂, V_r = V₁ ∪ V₂. With `any_prop` the conclusion is
    # any proposition (a False premise, Definition Q-16); `operand` is `appThm`'s optional term operand x.
    var vr = len(s.set_words)
    if any_prop:
        _any_proposition(v, s, r)
    else:
        _conclusion(s, r, phi)
    var home = UInt64(r.sig)
    var x_info = Info(NO_REF, UInt64(r.sig), NONE, 0, 0, 0, 0)
    if operand >= 0:
        x_info = term_info(v, s, r.sig, Ref(_op(v, s, r, operand)))
        home = x_info.home
        _push_term_locals(v, s, x_info)
    var q1 = _premise_id(v, s, r, 0)
    var q2 = _premise_id(v, s, r, 1)
    if union_hyps:
        var h = len(s.set_words)
        _push_hyps(v, s, q1)
        _push_hyps(v, s, q2)
        _compare_hyps(v, s, r, h)
    _push_premise_locals(v, s, q1)
    _push_premise_locals(v, s, q2)
    _require_locals(v, s, r, vr)
    var inp = len(s.set_words)
    if operand >= 0:
        _push_term_tvars(v, s, x_info)
    var e_start = len(s.set_words)
    if extra != NONE:
        s.set_words.append(dep_item(DEP_DECL, extra))
    _records(v, s, r, 2, home, inp, e_start)


def _trans[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    _layout(v, s, r, 2)
    var q1 = _premise(v, s, r, 0)
    var q2 = _premise(v, s, r, 1)
    var t1 = _trivial(v, q1)
    var t2 = _trivial(v, q2)
    if t1 == 2 or t2 == 2:
        _two(v, s, r, NO_REF, True, any_prop=True)
        return
    if t1 == 1:
        _two(v, s, r, Ref(v.proof_conclusion(q2)), True)
        return
    if t2 == 1:
        _two(v, s, r, Ref(v.proof_conclusion(q1)), True)
        return
    var a = _equation(v, s, Ref(v.proof_conclusion(q1)), 0)
    var b = _equation(v, s, Ref(v.proof_conclusion(q2)), 1)
    if a.right != b.left:
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)
    _two(v, s, r, _eq(v, s, r.sig, a.type, a.left, b.right), True)


def _app_thm[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # Γ₁ ⊢ Eq(f, g), Γ₂ ⊢ Eq(x, y) give Eq(N(f(x)), N(g(y))), with f, g : σ → τ and x, y : σ. Layout `JJ?R;`: the
    # operand x is present exactly when the second premise is True (Definition Q-16).
    var flag = _op(v, s, r, 2)
    if flag > 1:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, 2)
    _layout(v, s, r, 4 if flag == 1 else 3)
    var q1 = _premise(v, s, r, 0)
    var q2 = _premise(v, s, r, 1)
    var t2 = _trivial(v, q2)
    if (t2 == 1) != (flag == 1):
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, 2)
    var fg = _equation(v, s, Ref(v.proof_conclusion(q1)), 0)
    var arrow = v.core().arrow
    if t_head(v, s, fg.type) != arrow:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE)
    if t2 == 2:
        _two(v, s, r, NO_REF, True, any_prop=True)
        return
    var x: Ref
    var y: Ref
    if t2 == 1:
        x = Ref(_op(v, s, r, 3))
        # Definition Q-16: with the second premise True, x is a literal of type σ (Lemma Q-6).
        if v.head_class(t_head(v, s, x)) != K_LITERAL:
            raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, 3)
        var info = _operand(v, s, r, x, 3)
        if info.type != t_child(v, s, fg.type, 0):
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 3)
        y = x
    else:
        var xy = _equation(v, s, Ref(v.proof_conclusion(q2)), 1)
        if t_child(v, s, fg.type, 0) != xy.type:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE)
        x = xy.left
        y = xy.right
    var base = len(s.refs)
    s.refs.append(x)
    var fx = canonical_app(v, s, r.sig, fg.left, base)
    s.refs.append(y)
    var gy = canonical_app(v, s, r.sig, fg.right, base)
    _two(v, s, r, _eq(v, s, r.sig, t_child(v, s, fg.type, 1), fx, gy), True, operand=3 if t2 == 1 else -1)


def _eq_mp[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    _layout(v, s, r, 2)
    var q1 = _premise(v, s, r, 0)
    var q2 = _premise(v, s, r, 1)
    var t1 = _trivial(v, q1)
    if t1 == 2:
        _two(v, s, r, NO_REF, True, any_prop=True)
        return
    if t1 == 1:
        _two(v, s, r, Ref(v.proof_conclusion(q2)), True)
        return
    var e = _equation(v, s, Ref(v.proof_conclusion(q1)), 0)
    if e.type != Ref(v.core().prop):
        raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP)
    if Ref(v.proof_conclusion(q2)) != e.left:
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)
    _two(v, s, r, e.right, True)


def _deduct_antisym[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    _layout(v, s, r, 2)
    var q1 = _premise(v, s, r, 0)
    var q2 = _premise(v, s, r, 1)
    var a = Ref(v.proof_conclusion(q1))
    var b = Ref(v.proof_conclusion(q2))
    var phi = _eq(v, s, r.sig, Ref(v.core().prop), a, b)
    var h = len(s.set_words)
    _push_hyps(v, s, q1, b)
    _push_hyps(v, s, q2, a)
    _compare_hyps(v, s, r, h)
    _two(v, s, r, phi, False, v.core().propext)


def _prove_hyp[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    _layout(v, s, r, 2)
    var q1 = _premise(v, s, r, 0)
    var q2 = _premise(v, s, r, 1)
    var a = Ref(v.proof_conclusion(q1))
    var h = len(s.set_words)
    _push_hyps(v, s, q1)
    _push_hyps(v, s, q2, a)
    _compare_hyps(v, s, r, h)
    _two(v, s, r, Ref(v.proof_conclusion(q2)), False)


def _abs_thm[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # absThm v: Γ ⊢ Eq(s, t) gives Γ ⊢ Eq(λ_v s, λ_v t), v ∉ locs(A) for A ∈ Γ; V_r = V₁ \ {v}.
    _layout(v, s, r, 2)
    var l = _op(v, s, r, 0)
    if l >= s.below_local:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, 0)
    var q = _premise(v, s, r, 1)
    var t = _trivial(v, q)
    var frame = v.local_frame(l)
    if frame == NONE or not is_ancestor(v, s, frame, r.ctx):
        raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT, 0)
    var local = UInt64(l)
    var item = dep_item(DEP_LOCAL, l)
    # The eigenvariable condition, on the canonical hypotheses.
    var h = v.proof_hyps(q)
    for i in range(Int(v.hset_count(h))):
        var info = term_info(v, s, r.sig, Ref(v.hset_item(h, UInt32(i))))
        var n = dset_count(v, s, info.locals)
        for k in range(n):
            if dset_item(v, s, info.locals, k) == item:
                raise fail(RefusalKind.SIDE_CONDITION, DETAIL_EIGENVARIABLE, 0)
    var tau = Ref(v.local_type(l))
    var vr0 = len(s.set_words)
    if t == 2:
        _abs_false(v, s, r, tau, item)
    elif t == 1:
        _abs_true(v, s, r, tau)
    else:
        var e = _equation(v, s, Ref(v.proof_conclusion(q)), 1)
        var left = _lambda(v, s, r.sig, tau, abstract(v, s, r.sig, e.left, local))
        var right = _lambda(v, s, r.sig, tau, abstract(v, s, r.sig, e.right, local))
        var arrow_base = len(s.refs)
        s.refs.append(tau)
        s.refs.append(e.type)
        var fun_type = make_node(v, s, v.core().arrow, 0, 0, arrow_base)
        _conclusion(s, r, _eq(v, s, r.sig, fun_type, left, right))
    # The conclusion's locals (a False premise) are moved past the hypotheses' area below.
    var extra_locals = len(s.set_words) - vr0
    var hs = len(s.set_words)
    _push_hyps(v, s, q)
    _compare_hyps(v, s, r, hs)
    _ = extra_locals
    _push_premise_locals(v, s, q, l)
    _require_locals(v, s, r, vr0)
    var tinfo = term_info(v, s, r.sig, tau)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, tinfo)
    _records(v, s, r, 1, tinfo.home, inp, len(s.set_words))


def _abs_false[V: CheckView](v: V, mut s: Scratch, r: _Row, tau: Ref, item: UInt64) raises CheckFail:
    # absThm on a False premise (Definition Q-16): φ is the rule's own shape, an equation of two abstractions over τ_v,
    # Eq(λ:τ_v. A, λ:τ_v. B), in which v does not occur. Any proposition would let v leave V while the premise needs it:
    # from Γ ⊢^{v} False, Γ ⊢ False, which fails where τ_v is empty (Theorem Q-28). A producer cannot choose it.
    if s.produce:
        raise fail(RefusalKind.UNSUPPORTED, DETAIL_RULE)
    var phi = Ref(r.conclusion)
    var core = v.core()
    if t_head(v, s, phi) != core.eq or t_arity(v, s, phi) != 3:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var fun_type = t_child(v, s, phi, 0)
    if t_head(v, s, fun_type) != core.arrow or t_arity(v, s, fun_type) != 2 or t_child(v, s, fun_type, 0) != tau:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    for k in range(1, 3):
        var side = t_child(v, s, phi, k)
        if t_head(v, s, side) != core.lam or t_child(v, s, side, 0) != tau:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var at = len(s.set_words)
    _any_proposition(v, s, r)
    for k in range(at, len(s.set_words)):
        if s.set_words[k] == item:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)


def _abs_true[V: CheckView](v: V, mut s: Scratch, r: _Row, tau: Ref) raises CheckFail:
    # absThm on a True premise (Definition Q-16): φ = Eq(u, u), u = λ:τ_v. a for a literal a of the carrier σ.
    if s.produce:
        raise fail(RefusalKind.UNSUPPORTED, DETAIL_RULE)
    var phi = Ref(r.conclusion)
    var core = v.core()
    if t_head(v, s, phi) != core.eq or t_arity(v, s, phi) != 3:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var u = t_child(v, s, phi, 1)
    if t_child(v, s, phi, 2) != u or t_head(v, s, u) != core.lam or t_child(v, s, u, 0) != tau:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var a = t_child(v, s, u, 1)
    var fun_type = t_child(v, s, phi, 0)
    if t_head(v, s, fun_type) != core.arrow or t_child(v, s, fun_type, 0) != tau:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var sigma = t_child(v, s, fun_type, 1)
    var kind = NONE if is_scratch(sigma) else v.sig_carrier(r.sig, UInt32(sigma))
    if kind == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var literal = a == Ref(v.lit_bind(kind, 0)) or a == Ref(v.lit_bind(kind, 1)) or t_head(v, s, a) == v.decl_head(kind)
    if not literal:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var info = _operand(v, s, r, u, NO_OPERAND_INDEX)
    if info.type != fun_type:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE)
    _ = _operand(v, s, r, phi, NO_OPERAND_INDEX)


def _lambda[V: CheckView](v: V, mut s: Scratch, sig: UInt32, tau: Ref, body: Ref) raises CheckFail -> Ref:
    # N(λ:τ. body) for a canonical body: a λ over a canonical body is canonical (Definition C-3).
    var base = len(s.refs)
    s.refs.append(tau)
    s.refs.append(body)
    return make_node(v, s, v.core().lam, 0, 0, base)


def _subst[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # inst θ μ (Definition Q-8): layout `J*TT;*LR;`.
    var q = _premise(v, s, r, 0)
    var nt = Int(_op(v, s, r, 1))
    var at_locals = 2 + 2 * nt
    var nl = Int(_op(v, s, r, at_locals))
    _layout(v, s, r, at_locals + 1 + 2 * nl)
    var ms = len(s.words)
    var e_start = len(s.set_words)
    var home = UInt64(r.sig)
    var tvar = v.core().tvar
    if s.comp >= (UInt64(1) << 61) - 1:
        raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
    s.comp += 1
    var map_key = (UInt64(1) << 63) | (s.comp << 2)
    # θ: distinct type variables, each value well formed in T and admissible.
    for i in range(nt):
        var alpha = Ref(_op(v, s, r, 2 + 2 * i))
        var tau = Ref(_op(v, s, r, 3 + 2 * i))
        if t_head(v, s, alpha) != tvar:
            raise fail(RefusalKind.MISMATCH, DETAIL_SUBST, UInt32(2 + 2 * i))
        s.charge(1)
        if s.map_index.get(map_key, alpha) != UInt64.MAX:
            raise fail(RefusalKind.MISMATCH, DETAIL_SUBST, UInt32(2 + 2 * i))
        s.map_index.put(map_key, alpha, UInt64(i))
        s.room()
        var info = _operand(v, s, r, tau, 3 + 2 * i)
        if info.type != NO_REF:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(3 + 2 * i))
        # τ has α's sort in T (Definition Y-11); M(θ), the declarations its membership uses, on the E stack.
        if t_arity(v, s, alpha) > 0 and not member_decls(v, s, r.theory, tau, sort_node_of(v, s, alpha)):
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_ADMISSIBLE, UInt32(3 + 2 * i))
        home = th_join(v, s, home, info.home)
        s.words.append(alpha)
        s.words.append(tau)
    var tjob = new_map_job(s, J_TYPES, ms, nt, 0)
    # μ: each value has the type τ_ℓθ.
    var vr = len(s.set_words)
    for i in range(nl):
        var l = _op(v, s, r, at_locals + 1 + 2 * i)
        if l >= s.below_local:
            raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, UInt32(at_locals + 1 + 2 * i))
        # μ's locals are distinct members of V₁, the premise's own (Definition Q-8).
        s.charge(1)
        if s.map_index.get(map_key + 1, UInt64(l)) != UInt64.MAX:
            raise fail(RefusalKind.MISMATCH, DETAIL_SUBST, UInt32(at_locals + 1 + 2 * i))
        s.map_index.put(map_key + 1, UInt64(l), UInt64(i))
        s.room()
        if not _has_item(v, s, UInt64(v.proof_deps(q)), dep_item(DEP_LOCAL, l)):
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_SUBST, UInt32(at_locals + 1 + 2 * i))
        var value = Ref(_op(v, s, r, at_locals + 2 + 2 * i))
        var info = _operand(v, s, r, value, at_locals + 2 + 2 * i)
        if info.type != subst_type(v, s, tjob, Ref(v.local_type(l))):
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(at_locals + 2 + 2 * i))
        home = th_join(v, s, home, info.home)
        s.words.append(UInt64(l))
        s.words.append(value)
    # V_r: the locals of μ(ℓ) for ℓ ∈ V₁, the identity elsewhere; In: tv of the values.
    var d1 = UInt64(v.proof_deps(q))
    for i in range(dset_count(v, s, d1)):
        var item = dset_item(v, s, d1, i)
        if dep_tag(item) != DEP_LOCAL:
            continue
        s.charge(1)
        var mapped = s.map_index.get(map_key + 1, UInt64(dep_id(item)))
        var image = NO_REF
        if mapped != UInt64.MAX:
            image = Ref(_op(v, s, r, at_locals + 2 + 2 * Int(mapped)))
        if image == NO_REF:
            s.set_words.append(item)
        else:
            _push_term_locals(v, s, term_info(v, s, r.sig, image))
    var vr_end = len(s.set_words)
    # The conclusion and hypotheses, rebuilt.
    var phi = substitute(v, s, r.sig, Ref(v.proof_conclusion(q)), ms, nt, nl)
    _conclusion(s, r, phi)
    var h = len(s.set_words)
    var hq = v.proof_hyps(q)
    for i in range(Int(v.hset_count(hq))):
        s.set_words.append(substitute(v, s, r.sig, Ref(v.hset_item(hq, UInt32(i))), ms, nt, nl))
    _compare_hyps(v, s, r, h)
    # V ⊇ V_r: move V_r to the top, check, and drop it.
    var moved = len(s.set_words)
    for i in range(vr, vr_end):
        s.set_words.append(s.set_words[i])
    _require_locals(v, s, r, moved)
    s.set_words.shrink(vr)
    s.words.shrink(ms)
    # In of (R2) for inst (Definition Q-8): tv(s₁) less dom θ, the tv of θ(α) for α ∈ dom θ ∩ TV(s₁), and the tv of
    # μ's values; a moved variable is instantiated, not lost. A variable that θ moves but s₁ lacks instantiates
    # nothing, so its value's variables do not enter. TV counts unsorted variables too, which facts do not carry: s₁'s
    # type variables are walked only when some θ value has a sorted one. In is laid kept below E, which is moved up.
    var inp = len(s.set_words)
    for i in range(nl):
        _push_term_tvars(v, s, term_info(v, s, r.sig, Ref(_op(v, s, r, at_locals + 2 + 2 * i))))
    var tv1 = -1
    var tv_end = -1
    for i in range(nt):
        var mark = len(s.set_words)
        _push_term_tvars(v, s, term_info(v, s, r.sig, Ref(_op(v, s, r, 3 + 2 * i))))
        # TV(s₁) lies on top of `s.words`: a fact computed after the walk must leave it as it was.
        if tv1 >= 0 and len(s.words) != tv_end:
            raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
        if len(s.set_words) == mark:
            continue
        if tv1 < 0:
            tv1 = len(s.words)
            _push_part_type_vars(v, s, q)
            tv_end = len(s.words)
            for k in range(tv1, tv_end):
                s.charge(1)
                s.map_index.put(map_key + 2, s.words[k], 0)
                s.room()
        var alpha = Ref(_op(v, s, r, 2 + 2 * i))
        s.charge(1)
        if s.map_index.get(map_key + 2, alpha) == UInt64.MAX:
            s.set_words.shrink(mark)
    if tv1 >= 0:
        s.words.shrink(tv1)
    var ptv = len(s.set_words)
    _push_part_tvars(v, s, r.sig, q)
    var w = ptv
    for i in range(ptv, len(s.set_words)):
        s.charge(1)
        if s.map_index.get(map_key, Ref(dep_id(s.set_words[i]))) == UInt64.MAX:
            s.set_words[w] = s.set_words[i]
            w += 1
    s.set_words.shrink(w)
    # Now [e_start, inp) is E and [inp, w) is In: swap them into In, then E.
    var in_start = len(s.set_words)
    for i in range(inp, w):
        s.set_words.append(s.set_words[i])
    var new_e = len(s.set_words)
    for i in range(e_start, inp):
        s.set_words.append(s.set_words[i])
    # Drop the originals: copy the reordered block down to `e_start`.
    var count = len(s.set_words) - in_start
    for i in range(count):
        s.set_words[e_start + i] = s.set_words[in_start + i]
    s.set_words.shrink(e_start + count)
    _records(v, s, r, 1, home, e_start, e_start + (new_e - in_start), False)


def _lift[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # LIFT (Definition Q-10): H₁ ⊑ T', Σ ⊆ Σ'; Γ = {N_Σ'(A)}, φ = N_Σ'(φ₁); V = V₁ (with retained locals).
    _layout(v, s, r, 1)
    var q = _premise(v, s, r, 0)
    var h1 = UInt64(v.proof_home(q))
    if not th_includes(v, s, UInt64(r.theory), h1):
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_LIFT)
    if not th_includes(v, s, UInt64(r.sig), UInt64(v.proof_signature(q))):
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_LIFT)
    _conclusion(s, r, rebuild(v, s, r.sig, Ref(v.proof_conclusion(q))))
    var h = len(s.set_words)
    var hq = v.proof_hyps(q)
    for i in range(Int(v.hset_count(hq))):
        s.set_words.append(rebuild(v, s, r.sig, Ref(v.hset_item(hq, UInt32(i)))))
    _compare_hyps(v, s, r, h)
    var vr = len(s.set_words)
    _push_premise_locals(v, s, q)
    _require_locals(v, s, r, vr)
    var inp = len(s.set_words)
    _records(v, s, r, 1, UInt64(r.sig), inp, inp)


# ------------------------------------------------------- declaration kinds


def _binding_order[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail -> Int:
    # V's locals in binding order π_b (Definition Q-2): (depth, local) pairs pushed on `s.words`, insertion-sorted by
    # depth; returns the first pair's word. The locals of V lie on one chain, so their depths differ and each lies
    # on the deepest one's chain; otherwise SCOPE (Proposition Q-3c).
    var w = len(s.words)
    var deps = UInt64(r.deps)
    var nd = len(s.out_locals) if s.produce else dset_count(v, s, deps)
    for i in range(nd):
        var item = s.out_locals[i] if s.produce else dset_item(v, s, deps, i)
        if dep_tag(item) == DEP_LOCAL:
            var l = dep_id(item)
            var depth = UInt64(v.local_depth(l))
            var j = len(s.words)
            s.words.append(0)
            s.words.append(0)
            while j > w and s.words[j - 2] >= depth:
                s.charge(1)
                if s.words[j - 2] == depth:
                    raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
                s.words[j] = s.words[j - 2]
                s.words[j + 1] = s.words[j - 1]
                j -= 2
            s.words[j] = depth
            s.words[j + 1] = UInt64(l)
    var k = (len(s.words) - w) // 2
    if k > 1:
        var deepest = v.local_frame(UInt32(s.words[w + 2 * (k - 1) + 1]))
        for i in range(k - 1):
            var f = v.local_frame(UInt32(s.words[w + 2 * i + 1]))
            if f == NONE or deepest == NONE or not is_ancestor(v, s, f, deepest):
                raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
    return w


def _closed_hyps[V: CheckView](v: V, mut s: Scratch, r: _Row, w: Int) raises CheckFail -> Int:
    # The closed forms c_{π_b}(A) of the row's hypotheses, pushed on `s.refs` in T1.6 order; returns their first
    # index. Two hypotheses with one closed form are refused (MISMATCH, Lemma Q-2b(4)).
    var base = len(s.refs)
    var n = _hyp_count(v, s, r)
    s.charge(UInt64(n + 1))
    for i in range(n):
        var c = closed_form(v, s, r.sig, _hyp_item(v, s, r, i), w)
        s.refs.append(c)
    sort_refs(v, s, base)
    for i in range(base + 1, len(s.refs)):
        if s.refs[i] == s.refs[i - 1]:
            raise fail(RefusalKind.MISMATCH, DETAIL_HYPS)
    return base


def _closure[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail -> Ref:
    # The row closure cl_r(s) = cl_{π_b,σ_c}(s) (Definition Q-2): the locals of V in binding order, the hypotheses by
    # the T1.6 order of their closed forms, as F_π(c(A₁) → ⋯ → c(A_n) → c(φ)) (Lemma Q-2b(5)). Each constructor
    # returns N of what it builds.
    var core = v.core()
    var w = _binding_order(v, s, r)
    var acc = closed_form(v, s, r.sig, _stored_conclusion(s, r), w)
    var base = _closed_hyps(v, s, r, w)
    for i in range(len(s.refs) - 1, base - 1, -1):
        var a = s.refs[i]
        var at = len(s.refs)
        s.refs.append(a)
        s.refs.append(acc)
        acc = make_spine(v, s, r.sig, core.imp, at)
    s.refs.shrink(base)
    acc = quantify(v, s, r.sig, acc, w)
    s.words.shrink(w)
    return acc


def _canonical[V: CheckView](v: V, mut s: Scratch, r: _Row, trace: Bool = False) raises CheckFail -> CanonicalClosure:
    # K(s) of the row's sequent (Definition Q-3d), after the refusals of the row closure: locals off one chain or two
    # at one depth (SCOPE), two hypotheses with one closed form (MISMATCH) (Proposition Q-3c).
    var w = _binding_order(v, s, r)
    var locals = List[UInt32]()
    for i in range((len(s.words) - w) // 2):
        locals.append(UInt32(s.words[w + 2 * i + 1]))
    var base = _closed_hyps(v, s, r, w)
    s.refs.shrink(base)
    s.words.shrink(w)
    var hyps = List[Ref]()
    for i in range(_hyp_count(v, s, r)):
        hyps.append(_hyp_item(v, s, r, i))
    return canonical_closure(v, s, r.sig, locals^, hyps^, _stored_conclusion(s, r), trace)


def _accepts[V: CheckView](v: V, mut s: Scratch, r: _Row, statement: Ref) raises CheckFail -> Bool:
    # Acceptance (Definition Q-2, Proposition Q-3c): `statement` peels at V's locals in binding order, each binder
    # of its local's type, into `n` antecedents that are the closed forms of the hypotheses in some order, and
    # then the closed form of the conclusion. No search.
    var core = v.core()
    var w = _binding_order(v, s, r)
    var k = (len(s.words) - w) // 2
    var t = statement
    for i in range(k):
        s.charge(1)
        if t_head(v, s, t) != core.forall_ or t_arity(v, s, t) != 2:
            s.words.shrink(w)
            return False
        var lam = t_child(v, s, t, 1)
        if t_head(v, s, lam) != core.lam or t_arity(v, s, lam) != 2:
            s.words.shrink(w)
            return False
        var tau = Ref(v.local_type(UInt32(s.words[w + 2 * i + 1])))
        if t_child(v, s, t, 0) != tau or t_child(v, s, lam, 0) != tau:
            s.words.shrink(w)
            return False
        t = t_child(v, s, lam, 1)
    var base = _closed_hyps(v, s, r, w)
    var n = len(s.refs) - base
    var peeled = len(s.refs)
    for _ in range(n):
        s.charge(1)
        if t_head(v, s, t) != core.imp or t_arity(v, s, t) != 2:
            s.refs.shrink(base)
            s.words.shrink(w)
            return False
        s.refs.append(t_child(v, s, t, 0))
        t = t_child(v, s, t, 1)
    var ok = t == closed_form(v, s, r.sig, _stored_conclusion(s, r), w)
    if ok:
        # The antecedents, as a set, are the closed hypotheses: sort them and compare in order.
        sort_refs(v, s, peeled)
        for i in range(n):
            s.charge(1)
            if s.refs[peeled + i] != s.refs[base + i]:
                ok = False
                break
    s.refs.shrink(base)
    s.words.shrink(w)
    return ok


def _decl_op[V: CheckView](v: V, d: UInt32, i: Int) raises CheckFail -> UInt32:
    if i < 0 or i >= Int(v.decl_operand_count(d)):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    return v.decl_operand(d, UInt32(i))


def _decl_of_kind[V: CheckView](v: V, s: Scratch, r: _Row, operand: Int, kind: UInt8, also: UInt8 = 0xFF) raises CheckFail -> UInt32:
    # A `D` operand naming a declaration of the given form, below the row.
    var d = _op(v, s, r, operand)
    var k = v.decl_kind(d)
    if k != kind and k != also:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(operand))
    return d


def _part_zero[V: CheckView](v: V, s: Scratch, r: _Row) raises CheckFail:
    # The `N` of a `DN` layout: these declarations have one statement, part 0 (Definition I-1).
    _layout(v, s, r, 2)
    if _op(v, s, r, 1) != 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)


def _use[V: CheckView](v: V, mut s: Scratch, r: _Row, d: UInt32, statement: Ref) raises CheckFail:
    # `use d ᾱ_d` (Definition Q-9): N(stmt(d)), read in the row's signature (a lift when it is larger than that of
    # d's parent; at ᾱ_d nothing is instantiated), accepts the row's sequent (Definition Q-2). V_r = V, so no local is retained; the operands are ᾱ_d,
    # the type variables of the statement, and E = {d} ∪ M(ᾱ_d), where M at the variables themselves is empty.
    if not v.visible(r.theory, d):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
    var target = rebuild(v, s, r.sig, statement)
    if not _accepts(v, s, r, target):
        raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION)
    var info = term_info(v, s, r.sig, target)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, info)
    var e = len(s.set_words)
    s.set_words.append(dep_item(DEP_DECL, d))
    _records(v, s, r, 0, UInt64(r.sig), inp, e)


def _statement_use[V: CheckView](v: V, mut s: Scratch, r: _Row, d: UInt32) raises CheckFail:
    # An axiom or `Proven` declaration: its statement is operand 1 (`SR*T;`, `SR*T;J`).
    _use(v, s, r, d, Ref(_decl_op(v, d, 1)))


def _equation_use[V: CheckView](v: V, mut s: Scratch, r: _Row, d: UInt32) raises CheckFail:
    # A definition's equation Eq(c[ᾱ_c], t) (`STRN*T;`) or an instance definition's Eq(c[τ̄], t) (`D*T;R`).
    var head: UInt32
    var body: Ref
    var at = len(s.refs)
    var type = NO_REF
    if v.decl_kind(d) == DECL_DEFINITION:
        type = Ref(_decl_op(v, d, 1))
        body = Ref(_decl_op(v, d, 2))
        head = v.decl_head(d)
        var n = Int(_decl_op(v, d, 4))
        for i in range(n):
            s.refs.append(Ref(_decl_op(v, d, 5 + i)))
    else:
        var c = _decl_op(v, d, 0)
        head = v.decl_head(c)
        var n = Int(_decl_op(v, d, 1))
        for i in range(n):
            s.refs.append(Ref(_decl_op(v, d, 2 + i)))
        body = Ref(_decl_op(v, d, 2 + n))
    if head == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var instance = make_spine(v, s, r.sig, head, at)
    if type == NO_REF:
        type = constant_type(v, s, v.head_decl(head), instance)
    _use(v, s, r, d, _eq(v, s, r.sig, type, instance, body))


def _at_own_params[V: CheckView](v: V, mut s: Scratch, sig: UInt32, head: UInt32, type: Ref, arg: Ref) raises CheckFail -> Ref:
    # c[ᾱ_c](arg) for a constant of the given type: its type arguments are its own parameters, in order of first
    # occurrence in its type (Definition S-3).
    var tw = len(s.words)
    var m = type_params(v, s, type)
    var at = len(s.refs)
    for i in range(m):
        s.refs.append(Ref(s.words[tw + i]))
    s.words.shrink(tw)
    if arg != NO_REF:
        s.refs.append(arg)
    return make_spine(v, s, sig, head, at)


def _forall[V: CheckView](v: V, mut s: Scratch, sig: UInt32, type: Ref, body: Ref) raises CheckFail -> Ref:
    # forall[τ](λ:τ. body), for a body with #0 bound by the λ.
    var core = v.core()
    var at = len(s.refs)
    s.refs.append(type)
    s.refs.append(body)
    var lam = make_node(v, s, core.lam, 0, 0, at)
    at = len(s.refs)
    s.refs.append(type)
    s.refs.append(lam)
    return make_spine(v, s, sig, core.forall_, at)


def type_definition_fact[V: CheckView](v: V, mut s: Scratch, sig: UInt32, d: UInt32, part: UInt32) raises CheckFail -> Ref:
    """Build fact 3 or 4 of a type definition (`SSS*T;RD`; Definition I-1).

    They are ∀a. abs(rep a) = a and ∀r. P r = (rep(abs r) = r), where
    P : σ → Prop, a : κ(ᾱ), rep : κ(ᾱ) → σ and abs : σ → κ(ᾱ), at the
    declaration's own parameters.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        d: The type definition.
        part: The fact's part, 3 or 4.

    Returns:
        The fact's statement, canonical.

    Raises:
        CheckFail: `MISMATCH` (`DECL_FORM`) for a malformed declaration or another part; what the engine raises.
    """
    var core = v.core()
    var n = Int(_decl_op(v, d, 3))
    # P is canonical for its own signature: rebuilt for this one (C1.5).
    var pred = rebuild(v, s, sig, Ref(_decl_op(v, d, 4 + n)))
    var kappa = v.part_head(d, 0)
    var abs_h = v.part_head(d, 1)
    var rep_h = v.part_head(d, 2)
    if kappa == NONE or abs_h == NONE or rep_h == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var at = len(s.refs)
    for i in range(n):
        s.refs.append(Ref(_decl_op(v, d, 4 + i)))
    var kt = make_node(v, s, kappa, 0, 0, at)
    var p_type = term_info(v, s, sig, pred).type
    if p_type == NO_REF or t_head(v, s, p_type) != core.arrow:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var sigma = t_child(v, s, p_type, 0)
    at = len(s.refs)
    s.refs.append(sigma)
    s.refs.append(kt)
    var abs_type = make_node(v, s, core.arrow, 0, 0, at)
    at = len(s.refs)
    s.refs.append(kt)
    s.refs.append(sigma)
    var rep_type = make_node(v, s, core.arrow, 0, 0, at)
    var b0 = make_bvar(v, s, 0)
    if part == 3:
        var abs_rep = _at_own_params(v, s, sig, abs_h, abs_type, _at_own_params(v, s, sig, rep_h, rep_type, b0))
        return _forall(v, s, sig, kt, _eq(v, s, sig, kt, abs_rep, b0))
    if part == 4:
        # N(P r): under the binder, P's own body when P is a λ (β with #0 for #0), else the application.
        var p_r: Ref
        if t_class(v, s, pred) == K_LAMBDA:
            p_r = t_child(v, s, pred, 1)
        else:
            at = len(s.refs)
            s.refs.append(b0)
            p_r = canonical_app(v, s, sig, pred, at)
        var rep_abs = _at_own_params(v, s, sig, rep_h, rep_type, _at_own_params(v, s, sig, abs_h, abs_type, b0))
        var inner = _eq(v, s, sig, sigma, rep_abs, b0)
        return _forall(v, s, sig, sigma, _eq(v, s, sig, Ref(core.prop), p_r, inner))
    raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)


def specification_fact[V: CheckView](v: V, mut s: Scratch, sig: UInt32, d: UInt32, part: UInt32) raises CheckFail -> Ref:
    """Build fact k + 1 of a specification of c₁ … c_k (`*S;D`; Definition I-1): N(φ[c̄/v̄]).

    The witness states W = ∀v₁ ⋯ ∀v_k. Eq(v₁, t₁) → ⋯ → Eq(v_k, t_k) → φ
    (Definition Q-12); each c_i is at its own parameters.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        d: The specification.
        part: The fact's part, k + 1.

    Returns:
        The fact's statement, canonical.

    Raises:
        CheckFail: `MISMATCH` (`DECL_FORM`) for a malformed declaration or another part; what the engine raises.
    """
    var core = v.core()
    var k = Int(_decl_op(v, d, 0))
    if part != UInt32(k + 1):
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
    var w = _decl_op(v, d, 1 + k)
    # A theorem or an axiom (K2.6); both state their statement at operand 1.
    if v.decl_kind(w) != DECL_PROVEN and v.decl_kind(w) != DECL_AXIOM:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var x = Ref(_decl_op(v, w, 1))
    for i in range(k):
        if t_head(v, s, x) != core.forall_ or t_arity(v, s, x) != 2:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        var tau = t_child(v, s, x, 0)
        var lam = t_child(v, s, x, 1)
        var h = v.part_head(d, UInt32(i + 1))
        if t_class(v, s, lam) != K_LAMBDA or h == NONE:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        x = instantiate(v, s, sig, t_child(v, s, lam, 1), _at_own_params(v, s, sig, h, tau, NO_REF))
    for _ in range(k):
        if t_head(v, s, x) != core.imp or t_arity(v, s, x) != 2:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
        x = t_child(v, s, x, 1)
    return x


def _of_class[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # ofClass τ c (`TD`; Definition Q-9): ∅ ⊢ N(of_class_c(TYPE[τ])) when τ : {c} in T (Definition Y-9); V_r = ∅;
    # E = {c} ∪ M(τ : {c}).
    _layout(v, s, r, 2)
    var tau = Ref(_op(v, s, r, 0))
    var c = _decl_of_kind(v, s, r, 1, DECL_CLASS)
    var info = _operand(v, s, r, tau, 0)
    if info.flags & FACT_TYPE == 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 0)
    var core = v.core()
    var atom_h = v.decl_head(c)
    var pred_h = v.part_head(c, 1)
    if atom_h == NONE or pred_h == NONE or core.type_ == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
    # τ : {c}: the sort {c} is the `tvar` node with the empty name over c's atom.
    var atom = make_node(v, s, atom_h, 0, 0, len(s.refs))
    var at = len(s.refs)
    s.refs.append(atom)
    var sort = make_sort_node(v, s, at)
    _conclusion(s, r, of_class_spine(v, s, r.sig, pred_h, tau))
    _compare_hyps(v, s, r, len(s.set_words))
    _require_locals(v, s, r, len(s.set_words))
    var inp = len(s.set_words)
    _push_term_tvars(v, s, info)
    var e = len(s.set_words)
    s.set_words.append(dep_item(DEP_DECL, c))
    # τ : {c} in T (Definition Y-9), with the declarations its descent uses.
    if not member_decls(v, s, r.theory, tau, sort):
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_ADMISSIBLE, 0)
    _records(v, s, r, 0, info.home, inp, e)


def class_alpha[V: CheckView](v: V, mut s: Scratch, d: UInt32) raises CheckFail -> Ref:
    """Find a class's type variable α (Definition Y-8): its parameters' or its axiom's one type variable, else `a`.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        d: A class (`S*D;*D;R`).

    Returns:
        α, the empty-sort type variable `a` when neither the parameters nor the axiom mention one, as K2.8 names it.

    Raises:
        CheckFail: `MISMATCH` for a malformed class; what the view raises.
    """
    var nsup = Int(_decl_op(v, d, 1))
    var npar = Int(_decl_op(v, d, 2 + nsup))
    var at = len(s.words)
    if npar > 0:
        _ = type_params(v, s, Ref(v.decl_type(_decl_op(v, d, 3 + nsup))))
    else:
        _ = type_params(v, s, Ref(_decl_op(v, d, 3 + nsup + npar)))
    var n = len(s.words) - at
    if n > 1:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    if n == 1:
        var alpha = Ref(s.words[at])
        s.words.shrink(at)
        return alpha
    s.lit.clear()
    s.lit.append(UInt8(ord("a")))
    var p = v.lookup_bytes(s.lit, s.below_pool)
    if p != NONE:
        return make_node(v, s, v.core().tvar, UInt64(p), 0, len(s.refs))
    return make_node(v, s, v.core().tvar, s.add_span(fnv1a64(Span(s.lit))), 1, len(s.refs))


def class_body[V: CheckView](v: V, mut s: Scratch, sig: UInt32, d: UInt32) raises CheckFail -> Ref:
    """Build a class predicate's body, λ_:itself(α). of_class_c₁(TYPE[α]) ∧ … ∧ A(α) (Definition Y-8).

    It reads the superclasses' predicates, never the class's own, so the theory pass can build it while the class's
    head is not yet in its view.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        d: A class.

    Returns:
        The body, canonical for `sig`.

    Raises:
        CheckFail: `MISMATCH` for a malformed class or a superclass without a predicate.
    """
    var core = v.core()
    var nsup = Int(_decl_op(v, d, 1))
    var npar = Int(_decl_op(v, d, 2 + nsup))
    var axiom = Ref(_decl_op(v, d, 3 + nsup + npar))
    if core.type_ == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var alpha = class_alpha(v, s, d)
    var at = len(s.refs)
    s.refs.append(alpha)
    var type_alpha = make_node(v, s, core.type_, 0, 0, at)
    var itself_alpha = constant_type(v, s, v.head_decl(core.type_), type_alpha)
    # of_class_c₁(TYPE[α]) ∧ (… ∧ (of_class_cₙ(TYPE[α]) ∧ A(α))), the superclasses in their declared order.
    var body = axiom
    var i = nsup - 1
    while i >= 0:
        var super_h = v.part_head(_decl_op(v, d, 2 + i), 1)
        if super_h == NONE:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, UInt32(2 + i))
        at = len(s.refs)
        s.refs.append(alpha)
        s.refs.append(type_alpha)
        var holds = make_spine(v, s, sig, super_h, at)
        at = len(s.refs)
        s.refs.append(holds)
        s.refs.append(body)
        body = make_spine(v, s, sig, core.and_, at)
        i -= 1
    at = len(s.refs)
    s.refs.append(itself_alpha)
    s.refs.append(body)
    return make_node(v, s, core.lam, 0, 0, at)


def class_statement[V: CheckView](v: V, mut s: Scratch, sig: UInt32, d: UInt32) raises CheckFail -> Ref:
    """Build a class predicate's defining equation, Eq(of_class_c[α], λ_:itself(α). of_class_c₁(TYPE[α]) ∧ … ∧ A(α)) (Definition Y-8).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        d: A class.

    Returns:
        The equation, canonical for `sig`.

    Raises:
        CheckFail: `MISMATCH` for a malformed class or a superclass without a predicate.
    """
    var core = v.core()
    var pred_h = v.part_head(d, 1)
    if pred_h == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM)
    var lam = class_body(v, s, sig, d)
    var alpha = class_alpha(v, s, d)
    var at = len(s.refs)
    s.refs.append(alpha)
    var pred = make_spine(v, s, sig, pred_h, at)
    var itself_alpha = t_child(v, s, lam, 0)
    at = len(s.refs)
    s.refs.append(itself_alpha)
    s.refs.append(Ref(core.prop))
    var pred_type = make_node(v, s, core.arrow, 0, 0, at)
    return _eq(v, s, sig, pred_type, pred, lam)


def _thm[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # thm p d: `use` of d at ᾱ_d with V = Γ = ∅, where d is `Proven` with proof p (`JD`; Definition Q-17).
    _layout(v, s, r, 2)
    var d = _decl_of_kind(v, s, r, 1, DECL_PROVEN)
    var count = Int(v.decl_operand_count(d))
    if count == 0 or v.decl_operand(d, UInt32(count - 1)) != _op(v, s, r, 0):
        raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 0)
    if _hyp_count(v, s, r) != 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_HYPS)
    if s.produce:
        if len(s.out_locals) != 0:
            raise fail(RefusalKind.MISMATCH, DETAIL_LOCALS)
    else:
        var deps = UInt64(r.deps)
        for i in range(dset_count(v, s, deps)):
            if dep_tag(dset_item(v, s, deps, i)) == DEP_LOCAL:
                raise fail(RefusalKind.MISMATCH, DETAIL_LOCALS)
    _statement_use(v, s, r, d)


def _witness_use[V: CheckView](v: V, mut s: Scratch, r: _Row, form: UInt8, witness_at: Int) raises CheckFail:
    # instance and classRelation: `use` of d's witness w, a `Proven` declaration, at ᾱ_w; E = {w} ∪ M(ᾱ_w).
    _part_zero(v, s, r)
    var d = _decl_of_kind(v, s, r, 0, form)
    var w = _decl_op(v, d, Int(v.decl_operand_count(d)) - 1 if witness_at < 0 else witness_at)
    if v.decl_kind(w) != DECL_PROVEN:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
    _statement_use(v, s, r, w)


def _declaration_kind[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # The rows of the declaration kinds (Definition Q-17).
    var k = r.rule
    if k == RULE_AXIOM:
        # An axiom row names the declaration that states its closure: an axiom, or a theorem (Definition Q-12).
        _part_zero(v, s, r)
        _statement_use(v, s, r, _decl_of_kind(v, s, r, 0, DECL_AXIOM, DECL_PROVEN))
    elif k == RULE_THM:
        _thm(v, s, r)
    elif k == RULE_DEFINE_CONST:
        _layout(v, s, r, 2)
        var d = _decl_of_kind(v, s, r, 0, DECL_DEFINITION, DECL_CLASS)
        if v.decl_kind(d) == DECL_CLASS:
            # A class's predicate is the opaque definition of Definition Y-8, part 1 of the class.
            if _op(v, s, r, 1) != 1:
                raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
            _use(v, s, r, d, class_statement(v, s, r.sig, d))
        else:
            _part_zero(v, s, r)
            _equation_use(v, s, r, d)
    elif k == RULE_DEFINE_INSTANCE:
        _part_zero(v, s, r)
        _equation_use(v, s, r, _decl_of_kind(v, s, r, 0, DECL_INSTANCE_DEFINITION))
    elif k == RULE_DEFINE_CONST_LIST:
        _layout(v, s, r, 2)
        var d = _decl_of_kind(v, s, r, 0, DECL_SPECIFICATION)
        _use(v, s, r, d, specification_fact(v, s, r.sig, d, _op(v, s, r, 1)))
    elif k == RULE_DEFINE_TYPE_OP or k == RULE_DEFINE_SORTED_TYPE_OP:
        _layout(v, s, r, 2)
        var d = _decl_of_kind(v, s, r, 0, DECL_TYPE_DEFINITION)
        if k == RULE_DEFINE_TYPE_OP:
            # The unsorted form: no parameter carries a sort.
            var n = Int(_decl_op(v, d, 3))
            for i in range(n):
                if t_arity(v, s, Ref(_decl_op(v, d, 4 + i))) != 0:
                    raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 0)
        _use(v, s, r, d, type_definition_fact(v, s, r.sig, d, _op(v, s, r, 1)))
    elif k == RULE_INSTANCE:
        _witness_use(v, s, r, DECL_INSTANCE, -1)
    elif k == RULE_CLASS_RELATION:
        _witness_use(v, s, r, DECL_CLASS_RELATION, 2)
    elif k == RULE_OF_CLASS:
        _of_class(v, s, r)
    else:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)


# ------------------------------------------------------- natural deduction


def _entry_frame[V: CheckView](v: V, mut s: Scratch, f: UInt32) raises CheckFail -> UInt32:
    # The nearest frame at or above f with an entry; the empty frame 0 when none.
    var x = f
    while x != 0 and v.ctx_entry_kind(x) == ENTRY_NONE:
        s.charge(1)
        x = v.ctx_parent(x)
    return x


def _nd_premise[V: CheckView](v: V, mut s: Scratch, r: _Row, i: Int) raises CheckFail -> UInt32:
    # A premise of a natural-deduction row: a proof row below it, of its signature.
    var q = _op(v, s, r, i)
    if q >= r.p:
        raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, UInt32(i))
    if v.proof_signature(q) != r.sig:
        raise fail(RefusalKind.MISMATCH, DETAIL_SIGNATURE, UInt32(i))
    return q


def _is_nd[V: CheckView](v: V, q: UInt32) raises CheckFail -> Bool:
    return v.proof_rule(q) >= RULE_FIRST_AUTHORING


def _claim_frame[V: CheckView](v: V, q: UInt32) raises CheckFail -> UInt32:
    # The frame of a premise's claim: its own, or for a sequent row the empty frame (Definition LC-21(1)).
    return v.proof_context(q) if _is_nd(v, q) else 0


def _claim_theory[V: CheckView](v: V, q: UInt32) raises CheckFail -> UInt32:
    return v.ctx_theory(v.proof_context(q))


def _claim_conclusion[V: CheckView](v: V, mut s: Scratch, sig: UInt32, q: UInt32) raises CheckFail -> Ref:
    # A natural-deduction premise's conclusion, or a sequent premise's closure (Definition LC-21(1)).
    if _is_nd(v, q):
        return Ref(v.proof_conclusion(q))
    var qr = _Row(q, v.proof_rule(q), sig, v.proof_context(q), _claim_theory(v, q), v.proof_conclusion(q),
                  v.proof_hyps(q), v.proof_deps(q), v.proof_home(q))
    var produce = s.produce
    s.produce = False
    var out: Ref
    try:
        out = _closure(v, s, qr)
    except e:
        s.produce = produce
        raise e
    s.produce = produce
    return out


def _push_claim_items[V: CheckView](v: V, mut s: Scratch, q: UInt32, without: UInt64 = 0) raises CheckFail:
    # A premise's claim's dependency items (Definition LC-8): all of a natural-deduction row's; a sequent row's
    # declarations and sort hypotheses, its closure having no local and no hypothesis (Definition LC-21(1)).
    var d = UInt64(v.proof_deps(q))
    var nd = _is_nd(v, q)
    for k in range(dset_count(v, s, d)):
        s.charge(1)
        var item = dset_item(v, s, d, k)
        var tag = dep_tag(item)
        if item == without:
            continue
        if nd or tag == DEP_DECL or tag == DEP_SORT:
            s.set_words.append(item)


def _site[V: CheckView](v: V, mut s: Scratch, r: _Row, entry: UInt32, theory: UInt64) raises CheckFail:
    # The row's frame is its site (Definition LC-9): the entry frame when its theory is the site's theory, else the
    # rebase of the entry frame to it. Produce mode reports the pair instead.
    if s.produce:
        s.out_site_entry = entry
        s.out_site_theory = theory
        return
    if th_equal(v, s, UInt64(v.ctx_theory(entry)), theory):
        if r.ctx != entry:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT)
        return
    if (v.ctx_entry_kind(r.ctx) != ENTRY_NONE or v.ctx_parent(r.ctx) != entry
            or not th_equal(v, s, UInt64(v.ctx_theory(r.ctx)), theory)):
        raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT)


def _deepest[V: CheckView](v: V, mut s: Scratch, a: UInt32, b: UInt32) raises CheckFail -> UInt32:
    # The deeper of two entry frames on one chain (Definition LC-9); SCOPE when they are not.
    if is_ancestor(v, s, a, b):
        return b
    if is_ancestor(v, s, b, a):
        return a
    raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)


def _largest[V: CheckView](v: V, mut s: Scratch, a: UInt64, b: UInt64) raises CheckFail -> UInt64:
    # The larger of two theories ordered by inclusion (Definition LC-9); SCOPE when they are not.
    if th_includes(v, s, b, a):
        return b
    if th_includes(v, s, a, b):
        return a
    raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)


def _nd_records[V: CheckView](v: V, mut s: Scratch, r: _Row, phi: Ref, home: UInt64, items: Int, in_start: Int,
                              entry: UInt32, theory: UInt64) raises CheckFail:
    # The summary equations (Definition LC-10). `s.set_words[items:in_start]` holds the claimed dependency items
    # (premises', the rule's additions, the conclusion's locals), `s.set_words[in_start:]` the sorted type variables
    # of the premises' conclusions and the introduced terms; `home` joins the premises' homes and the introduced
    # terms'. Everything from `items` is popped.
    var info = term_info(v, s, r.sig, phi)
    if info.flags & FACT_PROP == 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP)
    var h = th_join(v, s, th_join(v, s, home, info.home), UInt64(r.sig))
    if not th_includes(v, s, theory, h):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
    # Lost sorted variables: their sorts, unless redundant (Definition Y-13).
    sort_unique_words(s, in_start)
    var kept = len(s.set_words)
    _push_tagged(v, s, info.sorts, DEP_TVAR)
    # The judgment keeps its conclusion's sorted variables and its frame's (Definition LC-7(5)): those of the
    # locals' types and the propositions on the site's chain.
    var f = entry
    while f != NONE:
        s.charge(1)
        var kind = v.ctx_entry_kind(f)
        if kind == ENTRY_FIX:
            _push_tagged(v, s, term_info(v, s, r.sig, Ref(v.local_type(v.ctx_entry(f)))).sorts, DEP_TVAR)
        elif kind == ENTRY_ASSUME:
            _push_tagged(v, s, term_info(v, s, r.sig, Ref(v.ctx_entry(f))).sorts, DEP_TVAR)
        f = v.ctx_parent(f)
    sort_unique_words(s, kept)
    var out_end = len(s.set_words)
    var lost_add = len(s.set_words)
    var retained = kept
    for i in range(in_start, kept):
        var alpha = s.set_words[i]
        # LC-10's input and retained variable sets are sorted and unique.
        while retained < out_end and s.set_words[retained] < alpha:
            s.charge(1)
            retained += 1
        s.charge(1)
        if retained == out_end or s.set_words[retained] != alpha:
            _lost_variable(v, s, r, h, Ref(dep_id(alpha)), kept, out_end)
    # The claimed items: the premises' and the rule's, the lost sorts' records, and the conclusion's locals.
    var want = len(s.set_words)
    for i in range(items, in_start):
        s.set_words.append(s.set_words[i])
    for i in range(lost_add, want):
        s.set_words.append(s.set_words[i])
    _push_tagged(v, s, info.locals, DEP_LOCAL)
    sort_unique_words(s, want)
    var n = len(s.set_words) - want
    # Every local and hypothesis lies on the site's chain.
    for i in range(n):
        var item = s.set_words[want + i]
        var tag = dep_tag(item)
        var f = NONE
        if tag == DEP_LOCAL:
            f = v.local_frame(dep_id(item))
        elif tag == DEP_HYP:
            f = dep_id(item)
        if tag == DEP_LOCAL or tag == DEP_HYP:
            var site = entry if s.produce else r.ctx
            if f == NONE or not is_ancestor(v, s, f, site):
                raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
    _site(v, s, r, entry, theory)
    if s.produce:
        s.out_conclusion = phi
        s.out_hyps.clear()
        s.out_deps.clear()
        for i in range(n):
            s.out_deps.append(s.set_words[want + i])
        s.out_home = h
        s.set_words.shrink(items)
        return
    _conclusion(s, r, phi)
    if not th_equal(v, s, h, UInt64(r.home)):
        raise fail(RefusalKind.MISMATCH, DETAIL_HOME)
    var deps = UInt64(r.deps)
    if n != dset_count(v, s, deps):
        raise fail(RefusalKind.MISMATCH, _deps_detail(v, s, deps, want))
    for i in range(n):
        if s.set_words[want + i] != dset_item(v, s, deps, i):
            raise fail(RefusalKind.MISMATCH, _deps_detail(v, s, deps, want))
    s.set_words.shrink(items)


def _hypothesis[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # hypothesis(Γ, h) (`CH`; Hyp, K1.8): h is an assume entry of Γ; Γ ⊢ A, A lifted to Γ's signature; H = {h}.
    _layout(v, s, r, 2)
    var ctx = _op(v, s, r, 0)
    var h = _op(v, s, r, 1)
    if v.ctx_entry_kind(h) != ENTRY_ASSUME or not is_ancestor(v, s, h, ctx):
        raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT, 1)
    var phi = rebuild(v, s, r.sig, Ref(v.ctx_entry(h)))
    var items = len(s.set_words)
    s.set_words.append(dep_item(DEP_HYP, h))
    var inp = len(s.set_words)
    var theory = UInt64(v.ctx_theory(ctx))
    # Γ is given: its entry frame and theory are the site.
    _nd_records(v, s, r, phi, UInt64(r.sig), items, inp, _entry_frame(v, s, ctx), theory)


def _intro[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # imp_intro(h, p) (`HJ`; →I), forall_intro(x, p) (`LJ`; ∀I) and eq_abstract(x, p) (`LJ`; ξ): the entry is the
    # innermost entry of p's context; the result lies in the entry's parent context rebased to p's theory (K1.8).
    # Every hypothesis of p lies on its chain above x's fix frame, so none mentions x (Definition LC-7): the
    # eigenvariable condition of ∀I and ξ holds by construction.
    _layout(v, s, r, 2)
    var q = _nd_premise(v, s, r, 1)
    if not _is_nd(v, q):
        raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 1)
    var frame: UInt32
    var discharged: UInt64
    if r.rule == RULE_IMP_INTRO:
        frame = _op(v, s, r, 0)
        if v.ctx_entry_kind(frame) != ENTRY_ASSUME:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT, 0)
        discharged = dep_item(DEP_HYP, frame)
    else:
        var l = _op(v, s, r, 0)
        if l >= s.below_local:
            raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, 0)
        frame = v.local_frame(l)
        # x's frame: the fix frame of the local itself.
        if frame == NONE or v.ctx_entry_kind(frame) != ENTRY_FIX or v.ctx_entry(frame) != l:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT, 0)
        discharged = dep_item(DEP_LOCAL, l)
    if _entry_frame(v, s, v.proof_context(q)) != frame:
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_EIGENVARIABLE, 0)
    var theory = UInt64(_claim_theory(v, q))
    var body = Ref(v.proof_conclusion(q))
    var phi: Ref
    var core = v.core()
    if r.rule == RULE_IMP_INTRO:
        var a = rebuild(v, s, r.sig, Ref(v.ctx_entry(frame)))
        var at = len(s.refs)
        s.refs.append(a)
        s.refs.append(body)
        phi = make_spine(v, s, r.sig, core.imp, at)
    elif r.rule == RULE_EQ_ABSTRACT:
        # Γ, x:τ ⊢ a = b gives Γ ⊢ (λ:τ. abs_x a) = (λ:τ. abs_x b), at τ → σ.
        if t_head(v, s, body) != core.eq or t_arity(v, s, body) != 3:
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_NOT_EQUATION, 1)
        var l = _op(v, s, r, 0)
        var local = UInt64(l)
        var tau = rebuild(v, s, r.sig, Ref(v.local_type(l)))
        var left = _lambda(v, s, r.sig, tau, abstract(v, s, r.sig, t_child(v, s, body, 1), local))
        var right = _lambda(v, s, r.sig, tau, abstract(v, s, r.sig, t_child(v, s, body, 2), local))
        var at = len(s.refs)
        s.refs.append(tau)
        s.refs.append(t_child(v, s, body, 0))
        var fun_type = make_node(v, s, core.arrow, 0, 0, at)
        phi = _eq(v, s, r.sig, fun_type, left, right)
    else:
        var l = _op(v, s, r, 0)
        var tau = rebuild(v, s, r.sig, Ref(v.local_type(l)))
        var lam = _lambda(v, s, r.sig, tau, abstract(v, s, r.sig, body, UInt64(l)))
        var at = len(s.refs)
        s.refs.append(tau)
        s.refs.append(lam)
        phi = make_spine(v, s, r.sig, core.forall_, at)
    var items = len(s.set_words)
    _push_claim_items(v, s, q, discharged)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, term_info(v, s, r.sig, body))
    _push_frame_tvars(v, s, r.sig, _claim_frame(v, q))
    _nd_records(v, s, r, phi, UInt64(v.proof_home(q)), items, inp, _entry_frame(v, s, v.ctx_parent(frame)), theory)


def _imp_elim[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # imp_elim(p, q) (`JJ`; →E): p concludes A → B and q concludes A; the conclusion is B.
    _layout(v, s, r, 2)
    var p = _nd_premise(v, s, r, 0)
    var q = _nd_premise(v, s, r, 1)
    var ab = _claim_conclusion(v, s, r.sig, p)
    var a = _claim_conclusion(v, s, r.sig, q)
    if t_head(v, s, ab) != v.core().imp or t_arity(v, s, ab) != 2:
        raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 0)
    if t_child(v, s, ab, 0) != a:
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE)
    var phi = t_child(v, s, ab, 1)
    var entry = _deepest(v, s, _entry_frame(v, s, _claim_frame(v, p)), _entry_frame(v, s, _claim_frame(v, q)))
    var theory = _largest(v, s, UInt64(_claim_theory(v, p)), UInt64(_claim_theory(v, q)))
    var items = len(s.set_words)
    _push_claim_items(v, s, p)
    _push_claim_items(v, s, q)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, term_info(v, s, r.sig, ab))
    _push_term_tvars(v, s, term_info(v, s, r.sig, a))
    var home = th_join(v, s, UInt64(v.proof_home(p)), UInt64(v.proof_home(q)))
    _nd_records(v, s, r, phi, home, items, inp, entry, theory)


def _forall_elim[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # forall_elim(p, t) (`JR`; ∀E): p concludes forall[τ](f) and t : τ; the conclusion is N(app(f, t)).
    _layout(v, s, r, 2)
    var p = _nd_premise(v, s, r, 0)
    var all = _claim_conclusion(v, s, r.sig, p)
    if t_head(v, s, all) != v.core().forall_ or t_arity(v, s, all) != 2:
        raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, 0)
    var t = Ref(_op(v, s, r, 1))
    var info = term_info(v, s, r.sig, t)
    if info.flags & FACT_CANONICAL == 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, 1)
    if info.type != t_child(v, s, all, 0):
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 1)
    var at = len(s.refs)
    s.refs.append(t)
    var phi = canonical_app(v, s, r.sig, t_child(v, s, all, 1), at)
    var entry = _entry_frame(v, s, _claim_frame(v, p))
    if info.scope != NONE:
        entry = _deepest(v, s, entry, _entry_frame(v, s, info.scope))
    var theory = UInt64(_claim_theory(v, p))
    if info.scope != NONE:
        # The largest theory of the entry frames, t's scope's included (Definition LC-9).
        theory = _largest(v, s, theory, UInt64(v.ctx_theory(info.scope)))
    var items = len(s.set_words)
    _push_claim_items(v, s, p)
    _push_term_locals(v, s, info)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, term_info(v, s, r.sig, all))
    _push_term_tvars(v, s, info)
    _nd_records(v, s, r, phi, th_join(v, s, UInt64(v.proof_home(p)), info.home), items, inp, entry, theory)



def _use_nd[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # use(Γ, d, τ̄, t̄) (`CD*T;*R;`; (Use), then ∀E at each tᵢ; K2.6, K2.7, K2.9): d is an axiom, a `Proven`
    # declaration, a definition or an instance definition visible at the site, whose statement (or equation) is stated
    # over its type parameters ᾱ; |τ̄| = |ᾱ| and each τᵢ has αᵢ's sort (Definition Y-11). The statement is read in
    # Σ_r and its types substituted there, or, when some τᵢ is a function type, substituted in the signature of d's
    # parent and then lifted (K2.9); each tᵢ instantiates the next ∀. The summary has d and the declarations of the
    # memberships, the terms' locals, and as inputs the sorted variables of τ̄ and t̄ (Definition LC-10).
    var n = len(s.out_ops) if s.produce else Int(v.proof_ops(r.p))
    if n < 4:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var nt = Int(_op(v, s, r, 2))
    if n < 4 + nt:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var nm = Int(_op(v, s, r, 3 + nt))
    if n != 4 + nt + nm:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var ctx = _op(v, s, r, 0)
    var d = _op(v, s, r, 1)
    var kind = v.decl_kind(d)
    if kind != DECL_AXIOM and kind != DECL_PROVEN and kind != DECL_DEFINITION and kind != DECL_INSTANCE_DEFINITION:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
    # The site: Γ's entry frame and theory, joined with each term's scope's (Definition LC-9). Types have no scope.
    var entry = _entry_frame(v, s, ctx)
    var theory = UInt64(v.ctx_theory(ctx))
    var home = th_join(v, s, UInt64(r.sig), th_after(v, s, d))
    for i in range(nm):
        var t = Ref(_op(v, s, r, 4 + nt + i))
        var info = term_info(v, s, r.sig, t)
        if info.flags & FACT_CANONICAL == 0:
            raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, UInt32(4 + nt + i))
        if info.type == NO_REF:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(4 + nt + i))
        if info.scope != NONE:
            entry = _deepest(v, s, entry, _entry_frame(v, s, info.scope))
            theory = _largest(v, s, theory, UInt64(v.ctx_theory(info.scope)))
        home = th_join(v, s, home, info.home)
    if not v.visible(UInt32(theory), d):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, 1)
    # d's statement and its type parameters ᾱ, in their stored order: an instance definition's are the type variables
    # of its type arguments in order of first occurrence (Definition S-3).
    var params = List[Ref]()
    var statement: Ref
    var eq_type = NO_REF
    var eq_lhs_head = NONE
    var eq_args = List[Ref]()
    if kind == DECL_AXIOM or kind == DECL_PROVEN:
        statement = Ref(_decl_op(v, d, 1))
        var k = Int(_decl_op(v, d, 2))
        for i in range(k):
            params.append(Ref(_decl_op(v, d, 3 + i)))
    elif kind == DECL_DEFINITION:
        eq_type = Ref(_decl_op(v, d, 1))
        statement = Ref(_decl_op(v, d, 2))
        eq_lhs_head = v.decl_head(d)
        var k = Int(_decl_op(v, d, 4))
        for i in range(k):
            params.append(Ref(_decl_op(v, d, 5 + i)))
            eq_args.append(params[i])
    else:
        var c = _decl_op(v, d, 0)
        eq_lhs_head = v.decl_head(c)
        var k = Int(_decl_op(v, d, 1))
        var tw = len(s.words)
        for i in range(k):
            var a = Ref(_decl_op(v, d, 2 + i))
            eq_args.append(a)
            var at = len(s.words)
            var m = type_params(v, s, a)
            for j in range(at, at + m):
                var seen = False
                for q in params:
                    s.charge(1)
                    if q == Ref(s.words[j]):
                        seen = True
                if not seen:
                    params.append(Ref(s.words[j]))
            s.words.shrink(at)
        s.words.shrink(tw)
        statement = Ref(_decl_op(v, d, 2 + k))
    if (kind == DECL_DEFINITION or kind == DECL_INSTANCE_DEFINITION) and eq_lhs_head == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
    if nt != len(params):
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 2)
    # τ̄: types, each with its parameter's sort in T_r (Definition Y-11); the memberships' declarations join the
    # summary's declarations and the home.
    var items = len(s.set_words)
    s.set_words.append(dep_item(DEP_DECL, d))
    var at_function = False
    var tvar = v.core().tvar
    for i in range(nt):
        var tau = Ref(_op(v, s, r, 3 + i))
        var info = term_info(v, s, r.sig, tau)
        if info.flags & FACT_CANONICAL == 0:
            raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, UInt32(3 + i))
        if info.type != NO_REF:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(3 + i))
        home = th_join(v, s, home, info.home)
        if t_head(v, s, tau) == v.core().arrow:
            at_function = True
        var alpha = params[i]
        if t_head(v, s, alpha) != tvar:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
        if t_arity(v, s, alpha) > 0:
            var mark = len(s.set_words)
            if not member_decls(v, s, UInt32(theory), tau, sort_node_of(v, s, alpha)):
                raise fail(RefusalKind.SIDE_CONDITION, DETAIL_ADMISSIBLE, UInt32(3 + i))
            for j in range(mark, len(s.set_words)):
                if dep_tag(s.set_words[j]) == DEP_DECL:
                    home = th_join(v, s, home, th_after(v, s, dep_id(s.set_words[j])))
    # The statement at τ̄, canonical for Σ_r (K2.9 at a function type).
    var sig = r.sig
    if at_function:
        var parent = v.decl_parent(d)
        var ps = v.signature_of(parent)
        if ps != NONE:
            sig = ps
        elif (not th_includes(v, s, UInt64(parent), UInt64(v.core().root))
              and th_includes(v, s, UInt64(r.sig), UInt64(parent))):
            # The snapshot answers SIGNATURE for theories that include the root (Definition LC-13). A parent that does
            # not include the root lies in the core prefix, which has no ACU operator and no literal kind (K1.4), and
            # whose heads are never class-level operators: no class-level ACU declaration applies there, so lifting
            # first gives the same node (Lemma C-9(3)). A missing answer for any other parent is UNREADY, never read
            # as this case.
            at_function = False
        else:
            raise fail(RefusalKind.UNREADY, DETAIL_ANSWER, 1)
    if not at_function:
        statement = rebuild(v, s, sig, statement)
    if eq_lhs_head != NONE:
        var at = len(s.refs)
        for a in eq_args:
            s.refs.append(a)
        var lhs = make_spine(v, s, sig, eq_lhs_head, at)
        if eq_type == NO_REF:
            eq_type = constant_type(v, s, v.head_decl(eq_lhs_head), lhs)
        statement = _eq(v, s, sig, eq_type, lhs, statement)
    var ms = len(s.words)
    for i in range(nt):
        s.words.append(params[i])
        s.words.append(Ref(_op(v, s, r, 3 + i)))
    var phi = substitute(v, s, sig, statement, ms, nt, 0)
    s.words.shrink(ms)
    if at_function:
        phi = rebuild(v, s, r.sig, phi)
    # t̄: each instantiates the next ∀ at its type (∀E).
    for i in range(nm):
        var t = Ref(_op(v, s, r, 4 + nt + i))
        if t_head(v, s, phi) != v.core().forall_ or t_arity(v, s, phi) != 2:
            raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, UInt32(4 + nt + i))
        var info = term_info(v, s, r.sig, t)
        if info.type != t_child(v, s, phi, 0):
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(4 + nt + i))
        var at = len(s.refs)
        s.refs.append(t)
        phi = canonical_app(v, s, r.sig, t_child(v, s, phi, 1), at)
        _push_term_locals(v, s, info)
    var inp = len(s.set_words)
    for i in range(nt):
        _push_term_tvars(v, s, term_info(v, s, r.sig, Ref(_op(v, s, r, 3 + i))))
    for i in range(nm):
        _push_term_tvars(v, s, term_info(v, s, r.sig, Ref(_op(v, s, r, 4 + nt + i))))
    _nd_records(v, s, r, phi, home, items, inp, entry, theory)


def _drop_item(mut s: Scratch, start: Int, item: UInt64) raises CheckFail -> Bool:
    # Remove one occurrence of `item` from `s.set_words[start:]`; whether it was there.
    for i in range(start, len(s.set_words)):
        s.charge(1)
        if s.set_words[i] == item:
            s.set_words[i] = s.set_words[len(s.set_words) - 1]
            _ = s.set_words.pop()
            return True
    return False


def _export[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # export(p, Γ_o) (`JC`; Theorem D-4, K1.9): Γ_o's entry frame is an ancestor of p's. Walking p's chain from its
    # entry frame up to Γ_o's, innermost first, each hypothesis p uses is discharged (→I, its proposition lifted) and
    # each local p uses is generalized (∀I, its type lifted); unused entries and frames without one are skipped. No
    # local is generalized while a kept hypothesis mentions it (A08). The result lies at Γ_o rebased to p's theory
    # (Definition LC-9); the summary is p's less what was discharged and generalized (Definition LC-10). The check
    # costs the length of the path.
    _layout(v, s, r, 2)
    var q = _nd_premise(v, s, r, 0)
    var a = _claim_conclusion(v, s, r.sig, q)
    var outer = _op(v, s, r, 1)
    var eo = _entry_frame(v, s, outer)
    var ep = _entry_frame(v, s, _claim_frame(v, q))
    var theory = UInt64(_claim_theory(v, q))
    if not is_ancestor(v, s, eo, ep) or not th_includes(v, s, theory, UInt64(v.ctx_theory(outer))):
        raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT, 1)
    var core = v.core()
    var items = len(s.set_words)
    _push_claim_items(v, s, q)
    var phi = a
    var f = ep
    while f != eo:
        s.charge(1)
        var kind = v.ctx_entry_kind(f)
        if kind == ENTRY_ASSUME:
            if _drop_item(s, items, dep_item(DEP_HYP, f)):
                var b = rebuild(v, s, r.sig, Ref(v.ctx_entry(f)))
                var at = len(s.refs)
                s.refs.append(b)
                s.refs.append(phi)
                phi = make_spine(v, s, r.sig, core.imp, at)
        elif kind == ENTRY_FIX:
            var l = v.ctx_entry(f)
            if _drop_item(s, items, dep_item(DEP_LOCAL, l)):
                # A08: no hypothesis kept in the summary mentions l.
                var mine = dep_item(DEP_LOCAL, l)
                for i in range(items, len(s.set_words)):
                    var item = s.set_words[i]
                    if dep_tag(item) != DEP_HYP:
                        continue
                    var hl = term_info(v, s, r.sig, Ref(v.ctx_entry(dep_id(item)))).locals
                    for k in range(dset_count(v, s, hl)):
                        s.charge(1)
                        if dset_item(v, s, hl, k) == mine:
                            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_EIGENVARIABLE, 1)
                var tau = rebuild(v, s, r.sig, Ref(v.local_type(l)))
                var lam = _lambda(v, s, r.sig, tau, abstract(v, s, r.sig, phi, UInt64(l)))
                var at = len(s.refs)
                s.refs.append(tau)
                s.refs.append(lam)
                phi = make_spine(v, s, r.sig, core.forall_, at)
        f = _entry_frame(v, s, v.ctx_parent(f))
    var inp = len(s.set_words)
    _push_term_tvars(v, s, term_info(v, s, r.sig, a))
    # The frames export leaves: their sorted variables are p's, lost unless the result keeps them.
    _push_frame_tvars(v, s, r.sig, ep)
    _nd_records(v, s, r, phi, UInt64(v.proof_home(q)), items, inp, eo, theory)


def _equation_claim[V: CheckView](v: V, mut s: Scratch, r: _Row, i: Int) raises CheckFail -> Tuple[UInt32, Ref]:
    # Premise i, read as its claim, which must be an equation eq[τ](a, b): the premise and its conclusion.
    var q = _nd_premise(v, s, r, i)
    var a = _claim_conclusion(v, s, r.sig, q)
    if t_head(v, s, a) != v.core().eq or t_arity(v, s, a) != 3:
        raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, UInt32(i))
    return (q, a)


def _eq_sym_trans[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # eq_sym(p) (`J`; Sym): A_p is t = s; the conclusion is s = t. eq_trans(p, q) (`JJ`; Trans): A_p is t = s and A_q
    # is s = u with the middle terms one node; the conclusion is t = u. Each is built canonical by _eq at the premise's
    # type (Definition LC-11's table). The site joins the premises' (Definition LC-9).
    var trans = r.rule == RULE_EQ_TRANS
    _layout(v, s, r, 2 if trans else 1)
    var pa = _equation_claim(v, s, r, 0)
    var p = pa[0]
    var a = pa[1]
    var entry = _entry_frame(v, s, _claim_frame(v, p))
    var theory = UInt64(_claim_theory(v, p))
    var home = UInt64(v.proof_home(p))
    var items = len(s.set_words)
    _push_claim_items(v, s, p)
    var phi: Ref
    var b = NO_REF
    if trans:
        var qb = _equation_claim(v, s, r, 1)
        var q = qb[0]
        b = qb[1]
        if t_child(v, s, a, 2) != t_child(v, s, b, 1):
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE, 1)
        entry = _deepest(v, s, entry, _entry_frame(v, s, _claim_frame(v, q)))
        theory = _largest(v, s, theory, UInt64(_claim_theory(v, q)))
        home = th_join(v, s, home, UInt64(v.proof_home(q)))
        _push_claim_items(v, s, q)
        phi = _eq(v, s, r.sig, t_child(v, s, a, 0), t_child(v, s, a, 1), t_child(v, s, b, 2))
    else:
        phi = _eq(v, s, r.sig, t_child(v, s, a, 0), t_child(v, s, a, 2), t_child(v, s, a, 1))
    var inp = len(s.set_words)
    _push_term_tvars(v, s, term_info(v, s, r.sig, a))
    if trans:
        _push_term_tvars(v, s, term_info(v, s, r.sig, b))
    _nd_records(v, s, r, phi, home, items, inp, entry, theory)


def _eq_apply[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # eq_apply(p, q̄) (`J*J;`; Cong): A_p is f = g at τ₁ → … → τ_m → σ and each A_{qᵢ} is aᵢ = bᵢ at τᵢ; the conclusion
    # is f(ā) = g(b̄) at σ, each side built by canonical_app (ACU spines re-sorted, β reduced). An argument equation
    # whose canonical form is True or False carries no sides and is refused as not an equation (MISMATCH PREMISE).
    var n = len(s.out_ops) if s.produce else Int(v.proof_ops(r.p))
    if n < 2:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var m = Int(_op(v, s, r, 1))
    if n != 2 + m:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var pa = _equation_claim(v, s, r, 0)
    var p = pa[0]
    var fg = pa[1]
    var tau = t_child(v, s, fg, 0)
    var entry = _entry_frame(v, s, _claim_frame(v, p))
    var theory = UInt64(_claim_theory(v, p))
    var home = UInt64(v.proof_home(p))
    var items = len(s.set_words)
    _push_claim_items(v, s, p)
    var claims = List[Ref]()
    claims.append(fg)
    var lefts = List[Ref]()
    var rights = List[Ref]()
    var arrow = v.core().arrow
    for i in range(m):
        var qa = _equation_claim(v, s, r, 2 + i)
        var q = qa[0]
        var ab = qa[1]
        if t_head(v, s, tau) != arrow or t_child(v, s, tau, 0) != t_child(v, s, ab, 0):
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(2 + i))
        tau = t_child(v, s, tau, 1)
        lefts.append(t_child(v, s, ab, 1))
        rights.append(t_child(v, s, ab, 2))
        claims.append(ab)
        entry = _deepest(v, s, entry, _entry_frame(v, s, _claim_frame(v, q)))
        theory = _largest(v, s, theory, UInt64(_claim_theory(v, q)))
        home = th_join(v, s, home, UInt64(v.proof_home(q)))
        _push_claim_items(v, s, q)
    var base = len(s.refs)
    for a in lefts:
        s.refs.append(a)
    var fx = canonical_app(v, s, r.sig, t_child(v, s, fg, 1), base) if m > 0 else t_child(v, s, fg, 1)
    for b in rights:
        s.refs.append(b)
    var gy = canonical_app(v, s, r.sig, t_child(v, s, fg, 2), base) if m > 0 else t_child(v, s, fg, 2)
    var phi = _eq(v, s, r.sig, tau, fx, gy)
    var inp = len(s.set_words)
    for c in claims:
        _push_term_tvars(v, s, term_info(v, s, r.sig, c))
    _nd_records(v, s, r, phi, home, items, inp, entry, theory)


def _eq_subst[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # eq_subst(P, p, q) (`RJJ`; Subst): P : τ → Prop is a canonical term, A_p is a = b at τ, and A_q is the rebuilt
    # app(P, a) (SIDE_CONDITION MIDDLE otherwise); the conclusion is the rebuilt app(P, b). The site joins P's scope
    # and the premises' (Definition LC-9); the summary has P's locals and the premises' items (Definition LC-10).
    _layout(v, s, r, 3)
    var pred = Ref(_op(v, s, r, 0))
    var info = term_info(v, s, r.sig, pred)
    if info.flags & FACT_CANONICAL == 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, 0)
    var ptype = info.type
    if (ptype == NO_REF or t_head(v, s, ptype) != v.core().arrow
            or t_child(v, s, ptype, 1) != Ref(v.core().prop)):
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 0)
    var pa = _equation_claim(v, s, r, 1)
    var p = pa[0]
    var ab = pa[1]
    if t_child(v, s, ab, 0) != t_child(v, s, ptype, 0):
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 1)
    var q = _nd_premise(v, s, r, 2)
    var aq = _claim_conclusion(v, s, r.sig, q)
    var base = len(s.refs)
    s.refs.append(t_child(v, s, ab, 1))
    var pa_ = canonical_app(v, s, r.sig, pred, base)
    if aq != pa_:
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_MIDDLE, 2)
    s.refs.append(t_child(v, s, ab, 2))
    var phi = canonical_app(v, s, r.sig, pred, base)
    var entry = _deepest(v, s, _entry_frame(v, s, _claim_frame(v, p)), _entry_frame(v, s, _claim_frame(v, q)))
    var theory = _largest(v, s, UInt64(_claim_theory(v, p)), UInt64(_claim_theory(v, q)))
    if info.scope != NONE:
        entry = _deepest(v, s, entry, _entry_frame(v, s, info.scope))
        theory = _largest(v, s, theory, UInt64(v.ctx_theory(info.scope)))
    var home = th_join(v, s, th_join(v, s, UInt64(v.proof_home(p)), UInt64(v.proof_home(q))), info.home)
    var items = len(s.set_words)
    _push_claim_items(v, s, p)
    _push_claim_items(v, s, q)
    _push_term_locals(v, s, info)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, info)
    _push_term_tvars(v, s, term_info(v, s, r.sig, ab))
    _push_term_tvars(v, s, term_info(v, s, r.sig, aq))
    _nd_records(v, s, r, phi, home, items, inp, entry, theory)


def _lifted_premise[V: CheckView](v: V, mut s: Scratch, r: _Row, i: Int) raises CheckFail -> Tuple[UInt32, Ref]:
    # A transport premise: a proof row below the row whose signature Σ_r includes; its claim read in its own signature
    # and lifted to Σ_r (Definition LC-21(1), Corollary C-9a).
    var q = _op(v, s, r, i)
    if q >= r.p:
        raise fail(RefusalKind.MISMATCH, DETAIL_PREMISE, UInt32(i))
    var qs = v.proof_signature(q)
    if not th_includes(v, s, UInt64(r.sig), UInt64(qs)):
        raise fail(RefusalKind.MISMATCH, DETAIL_SIGNATURE, UInt32(i))
    return (q, rebuild(v, s, r.sig, _claim_conclusion(v, s, qs, q)))


def _transport[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # transport(p, m) (`JC*LR;*HJ;`; Theorem D-5, K1.12): the target Γ*'s theory includes p's home (SCOPE otherwise).
    # m maps locals to terms of their types usable in Γ*, and hypotheses (assume frames) to judgments whose frames Γ*
    # extends, each pair at most once; every pair is validated, used or not: a local's term visible in Γ*'s theory,
    # a hypothesis an assume frame. Every local and hypothesis p's claim uses must be mapped (SCOPE). The conclusion
    # is A_p lifted to Σ_r with the used locals substituted, and each used hypothesis's judgment must conclude A_h
    # rebuilt the same way (MISMATCH CONCLUSION). The result lies at Γ* (Definition LC-9); its summary is p's
    # declarations and sort hypotheses, the mapped terms' locals and the hypothesis judgments' items, with the sorted
    # variables of p's claim, its used hypotheses and the terms as inputs (Definition LC-10, Definition Y-13).
    var n = len(s.out_ops) if s.produce else Int(v.proof_ops(r.p))
    if n < 4:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var nl = Int(_op(v, s, r, 2))
    if n < 4 + 2 * nl:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var hs = 3 + 2 * nl
    var nh = Int(_op(v, s, r, hs))
    if n != 4 + 2 * nl + 2 * nh:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var pa = _lifted_premise(v, s, r, 0)
    var p = pa[0]
    var a = pa[1]
    var target = _op(v, s, r, 1)
    var entry = _entry_frame(v, s, target)
    var theory = UInt64(v.ctx_theory(target))
    if not th_includes(v, s, theory, UInt64(v.proof_home(p))):
        raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, 0)
    var home = UInt64(v.proof_home(p))
    if s.comp >= (UInt64(1) << 61) - 1:
        raise fail(RefusalKind.CAPACITY, DETAIL_SCRATCH)
    s.comp += 1
    var map_key = (UInt64(1) << 63) | (s.comp << 2)
    # The map's terms: each of its local's type, usable at Γ*; no local twice.
    for i in range(nl):
        var l = _op(v, s, r, 3 + 2 * i)
        if l >= s.below_local:
            raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT, UInt32(3 + 2 * i))
        s.charge(1)
        if s.map_index.get(map_key, UInt64(l)) != UInt64.MAX:
            raise fail(RefusalKind.MISMATCH, DETAIL_SUBST, UInt32(3 + 2 * i))
        s.map_index.put(map_key, UInt64(l), UInt64(i))
        s.room()
        var t = Ref(_op(v, s, r, 4 + 2 * i))
        var info = term_info(v, s, r.sig, t)
        if info.flags & FACT_CANONICAL == 0:
            raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, UInt32(4 + 2 * i))
        if info.type != rebuild(v, s, r.sig, Ref(v.local_type(l))):
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, UInt32(4 + 2 * i))
        if info.scope != NONE and not is_ancestor(v, s, _entry_frame(v, s, info.scope), entry):
            raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT, UInt32(4 + 2 * i))
        # Usable in Γ*: visible in T*, used or not (an unused pair's term joins no home, so the summary does not catch
        # it).
        if not th_includes(v, s, theory, info.home):
            raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE, UInt32(4 + 2 * i))
    for i in range(nh):
        var h = _op(v, s, r, hs + 1 + 2 * i)
        s.charge(1)
        if s.map_index.get(map_key + 1, UInt64(h)) != UInt64.MAX:
            raise fail(RefusalKind.MISMATCH, DETAIL_SUBST, UInt32(hs + 1 + 2 * i))
        s.map_index.put(map_key + 1, UInt64(h), UInt64(i))
        s.room()
        # A hypothesis: an assume frame, used or not.
        if v.ctx_entry_kind(h) != ENTRY_ASSUME:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT, UInt32(hs + 1 + 2 * i))
        # Every hypothesis judgment, used or not: below the row, of a signature Σ_r includes, at a frame Γ* extends.
        var qa = _lifted_premise(v, s, r, hs + 2 + 2 * i)
        if (not is_ancestor(v, s, _entry_frame(v, s, _claim_frame(v, qa[0])), entry)
                or not th_includes(v, s, theory, UInt64(_claim_theory(v, qa[0])))):
            raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT, UInt32(hs + 2 + 2 * i))
    # p's claim items: its declarations and sorts carry over; its locals must be mapped, its hypotheses discharged by
    # their judgments.
    var items = len(s.set_words)
    var ms = len(s.words)
    var used_hyps = List[UInt32]()
    var used_terms = List[Ref]()
    var d = UInt64(v.proof_deps(p))
    var nd = _is_nd(v, p)
    for k in range(dset_count(v, s, d)):
        s.charge(1)
        var item = dset_item(v, s, d, k)
        var tag = dep_tag(item)
        if tag == DEP_DECL or tag == DEP_SORT:
            s.set_words.append(item)
        elif nd and tag == DEP_LOCAL:
            var l = dep_id(item)
            s.charge(1)
            var found = Int(s.map_index.get(map_key, UInt64(l)))
            if found < 0:
                raise fail(RefusalKind.SCOPE, DETAIL_SUBST, 2)
            var t = Ref(_op(v, s, r, 4 + 2 * found))
            var info = term_info(v, s, r.sig, t)
            _push_term_locals(v, s, info)
            home = th_join(v, s, home, info.home)
            used_terms.append(t)
            s.words.append(UInt64(l))
            s.words.append(t)
        elif nd and tag == DEP_HYP:
            used_hyps.append(dep_id(item))
    var used = (len(s.words) - ms) // 2
    var pairs_end = len(s.words)
    var phi = substitute(v, s, r.sig, a, ms, 0, used)
    # Each used hypothesis: its judgment, at a frame Γ* extends, concludes A_h[m].
    var claims = List[Ref]()
    claims.append(a)
    for h in used_hyps:
        s.charge(1)
        var found = Int(s.map_index.get(map_key + 1, UInt64(h)))
        if found < 0:
            raise fail(RefusalKind.SCOPE, DETAIL_SUBST, UInt32(hs))
        var qa = _lifted_premise(v, s, r, hs + 2 + 2 * found)
        var q = qa[0]
        if (not is_ancestor(v, s, _entry_frame(v, s, _claim_frame(v, q)), entry)
                or not th_includes(v, s, theory, UInt64(_claim_theory(v, q)))):
            raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT, UInt32(hs + 2 + 2 * found))
        var ah = rebuild(v, s, r.sig, Ref(v.ctx_entry(h)))
        claims.append(ah)
        # The map's pairs sit on s.words across these calls, which leave it balanced; a broken invariant is refused.
        if len(s.words) != pairs_end:
            raise fail(RefusalKind.INTERNAL, DETAIL_BROKEN)
        if substitute(v, s, r.sig, ah, ms, 0, used) != qa[1]:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONCLUSION, UInt32(hs + 2 + 2 * found))
        _push_claim_items(v, s, q)
        home = th_join(v, s, home, UInt64(v.proof_home(q)))
    s.words.shrink(ms)
    var inp = len(s.set_words)
    for c in claims:
        _push_term_tvars(v, s, term_info(v, s, r.sig, c))
    for t in used_terms:
        _push_term_tvars(v, s, term_info(v, s, r.sig, t))
    # p's frame and the used hypothesis judgments' frames: the target need not extend them.
    _push_frame_tvars(v, s, r.sig, _claim_frame(v, p))
    for h in used_hyps:
        s.charge(1)
        var j = Int(s.map_index.get(map_key + 1, UInt64(h)))
        _push_frame_tvars(v, s, r.sig, _claim_frame(v, _nd_premise(v, s, r, hs + 2 + 2 * j)))
    _nd_records(v, s, r, phi, home, items, inp, entry, theory)


def _nd_lift[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # LIFT(p, T') (`J`; Theorem D-7): T' is the row's own theory, which includes p's claim theory (SIDE_CONDITION LIFT
    # otherwise); Γ_r is p's entry frame rebased to T', and the conclusion is p's claim rebuilt for Σ_r,
    # N_{sig(T')}(A_p). The summary is p's (Definition LC-10).
    _layout(v, s, r, 1)
    var pa = _lifted_premise(v, s, r, 0)
    var p = pa[0]
    var theory = UInt64(r.theory)
    if not th_includes(v, s, theory, UInt64(_claim_theory(v, p))):
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_LIFT, 0)
    var items = len(s.set_words)
    _push_claim_items(v, s, p)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, term_info(v, s, r.sig, pa[1]))
    _nd_records(v, s, r, pa[1], UInt64(v.proof_home(p)), items, inp, _entry_frame(v, s, _claim_frame(v, p)), theory)


def _nd_of_class[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # of_class(Γ, τ, c) (`CTD`; Definition Y-14): τ is a canonical type, c a class, and τ : {c} holds in T_r with its
    # evidence (Definition Y-9; SIDE_CONDITION ADMISSIBLE otherwise); the conclusion is of_class_c(TYPE[τ]), built as
    # the sequent ofClass builds it. The site is Γ's (a type has no scope); the summary has c and the declarations the
    # membership rests on, which join the home (Definition LC-10).
    _layout(v, s, r, 3)
    var ctx = _op(v, s, r, 0)
    var tau = Ref(_op(v, s, r, 1))
    var c = _decl_of_kind(v, s, r, 2, DECL_CLASS)
    var info = term_info(v, s, r.sig, tau)
    if info.flags & FACT_CANONICAL == 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, 1)
    if info.flags & FACT_TYPE == 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 1)
    var core = v.core()
    var atom_h = v.decl_head(c)
    var pred_h = v.part_head(c, 1)
    if atom_h == NONE or pred_h == NONE or core.type_ == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 2)
    var atom = make_node(v, s, atom_h, 0, 0, len(s.refs))
    var at = len(s.refs)
    s.refs.append(atom)
    var sort = make_sort_node(v, s, at)
    var phi = of_class_spine(v, s, r.sig, pred_h, tau)
    var theory = UInt64(v.ctx_theory(ctx))
    var home = th_join(v, s, th_join(v, s, UInt64(r.sig), info.home), th_after(v, s, c))
    var items = len(s.set_words)
    s.set_words.append(dep_item(DEP_DECL, c))
    var mark = len(s.set_words)
    if not member_decls(v, s, UInt32(theory), tau, sort):
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_ADMISSIBLE, 1)
    for j in range(mark, len(s.set_words)):
        if dep_tag(s.set_words[j]) == DEP_DECL:
            home = th_join(v, s, home, th_after(v, s, dep_id(s.set_words[j])))
    var inp = len(s.set_words)
    _push_term_tvars(v, s, info)
    _nd_records(v, s, r, phi, home, items, inp, _entry_frame(v, s, ctx), theory)


def _unconstrain[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # unconstrain(p, α^S) (`JT`; Definition Y-14): α^S is a sorted type variable (MISMATCH TYPE otherwise) that is not
    # among the sorted variables of p's frame chain (SCOPE CONTEXT); with α the variable of its name and the empty
    # sort, and c₁ … cₙ the classes of S in the order of its atoms, the conclusion is
    # of_class_c₁(TYPE[α]) → … → of_class_cₙ(TYPE[α]) → A_p[α/α^S]. The summary is p's; α^S is exempt from the lost
    # variables, so no sort is recorded for it (Definition Y-13).
    _layout(v, s, r, 2)
    var q = _nd_premise(v, s, r, 0)
    var a = _claim_conclusion(v, s, r.sig, q)
    var alpha_s = Ref(_op(v, s, r, 1))
    var core = v.core()
    if t_head(v, s, alpha_s) != core.tvar or t_arity(v, s, alpha_s) == 0 or core.type_ == NONE:
        raise fail(RefusalKind.MISMATCH, DETAIL_TYPE, 1)
    var info = term_info(v, s, r.sig, alpha_s)
    var mine = dep_item(DEP_TVAR, UInt32(alpha_s))
    var entry = _entry_frame(v, s, _claim_frame(v, q))
    var f = entry
    while f != NONE and f != 0:
        s.charge(1)
        var kind = v.ctx_entry_kind(f)
        var sorts = UInt64(0)
        var has = False
        if kind == ENTRY_FIX:
            sorts = term_info(v, s, r.sig, Ref(v.local_type(v.ctx_entry(f)))).sorts
            has = True
        elif kind == ENTRY_ASSUME:
            sorts = term_info(v, s, r.sig, Ref(v.ctx_entry(f))).sorts
            has = True
        if has:
            for k in range(dset_count(v, s, sorts)):
                s.charge(1)
                if dset_item(v, s, sorts, k) == mine:
                    raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT, 1)
        f = v.ctx_parent(f)
    var alpha = make_node(v, s, core.tvar, t_payload(v, s, alpha_s), t_spooled(s, alpha_s), len(s.refs))
    var ms = len(s.words)
    s.words.append(alpha_s)
    s.words.append(alpha)
    var phi = substitute(v, s, r.sig, a, ms, 1, 0)
    s.words.shrink(ms)
    for i in range(t_arity(v, s, alpha_s) - 1, -1, -1):
        var c = v.head_decl(t_head(v, s, t_child(v, s, alpha_s, i)))
        var pred_h = v.part_head(c, 1)
        if c == NONE or v.decl_kind(c) != DECL_CLASS or pred_h == NONE:
            raise fail(RefusalKind.MISMATCH, DETAIL_DECL_FORM, 1)
        var prem = of_class_spine(v, s, r.sig, pred_h, alpha)
        var at = len(s.refs)
        s.refs.append(prem)
        s.refs.append(phi)
        phi = make_spine(v, s, r.sig, core.imp, at)
    var items = len(s.set_words)
    _push_claim_items(v, s, q)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, term_info(v, s, r.sig, a))
    # α^S is unconstrained, not lost: no record for it.
    var w = inp
    for i in range(inp, len(s.set_words)):
        if s.set_words[i] != mine:
            s.set_words[w] = s.set_words[i]
            w += 1
    s.set_words.shrink(w)
    _nd_records(v, s, r, phi, th_join(v, s, UInt64(v.proof_home(q)), info.home), items, inp, entry,
                UInt64(_claim_theory(v, q)))


def _eq_refl[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # eq_refl(Γ, t) (`CR`; Refl): t is a canonical term of some type τ; the conclusion is t = t at τ, canonical (so
    # `True` for a literal). The site joins Γ's entry frame and theory with t's scope's (Definition LC-9).
    _layout(v, s, r, 2)
    var ctx = _op(v, s, r, 0)
    var t = Ref(_op(v, s, r, 1))
    var info = term_info(v, s, r.sig, t)
    if info.flags & FACT_CANONICAL == 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, 1)
    if info.type == NO_REF:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE, 1)
    var entry = _entry_frame(v, s, ctx)
    var theory = UInt64(v.ctx_theory(ctx))
    if info.scope != NONE:
        entry = _deepest(v, s, entry, _entry_frame(v, s, info.scope))
        theory = _largest(v, s, theory, UInt64(v.ctx_theory(info.scope)))
    var phi = _eq(v, s, r.sig, info.type, t, t)
    var items = len(s.set_words)
    _push_term_locals(v, s, info)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, info)
    _nd_records(v, s, r, phi, th_join(v, s, UInt64(r.sig), info.home), items, inp, entry, theory)


def _convert[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # convert(p, Q, U) (`JR*D;`; Conv): U lists transparent definitions visible in T_r, and D_U(A_p) and D_U(Q) are
    # one node (Corollary C-8a); the conclusion is Q, and U joins the declarations and the home (Definition LC-10).
    var n = len(s.out_ops) if s.produce else Int(v.proof_ops(r.p))
    if n < 3 or n != 3 + Int(_op(v, s, r, 2)):
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var p = _nd_premise(v, s, r, 0)
    var a = _claim_conclusion(v, s, r.sig, p)
    var q = Ref(_op(v, s, r, 1))
    var info = term_info(v, s, r.sig, q)
    if info.flags & FACT_CANONICAL == 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, 1)
    if info.flags & FACT_PROP == 0:
        raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP, 1)
    var entry = _entry_frame(v, s, _claim_frame(v, p))
    var theory = UInt64(_claim_theory(v, p))
    if info.scope != NONE:
        entry = _deepest(v, s, entry, _entry_frame(v, s, info.scope))
        theory = _largest(v, s, theory, UInt64(v.ctx_theory(info.scope)))
    var home = th_join(v, s, UInt64(v.proof_home(p)), info.home)
    var us = len(s.words)
    for i in range(3, n):
        var d = _op(v, s, r, i)
        if v.decl_kind(d) != DECL_DEFINITION or _decl_op(v, d, 3) != 1:
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_UNFOLD, UInt32(i))
        var after = th_after(v, s, d)
        if not th_includes(v, s, theory, after):
            raise fail(RefusalKind.SIDE_CONDITION, DETAIL_UNFOLD, UInt32(i))
        home = th_join(v, s, home, after)
        s.words.append(UInt64(d))
    var k = len(s.words) - us
    var same = unfold(v, s, r.sig, a, us, k) == unfold(v, s, r.sig, q, us, k)
    if not same:
        raise fail(RefusalKind.SIDE_CONDITION, DETAIL_CONVERT)
    var items = len(s.set_words)
    _push_claim_items(v, s, p)
    _push_term_locals(v, s, info)
    for i in range(k):
        s.set_words.append(dep_item(DEP_DECL, UInt32(s.words[us + i])))
    s.words.shrink(us)
    var inp = len(s.set_words)
    _push_term_tvars(v, s, term_info(v, s, r.sig, a))
    _push_term_tvars(v, s, info)
    _nd_records(v, s, r, q, home, items, inp, entry, theory)


def _nd_connective[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # truth, the ∧ and ∨ rules and false_elim: the shared steps of a natural-deduction row, around the rule's step in
    # checker_nd_logic. The operands follow TD1.8's layout: `J` a premise read as its claim, `R` a term argument (a
    # canonical proposition: Q, or the other disjunct), `C` a given frame. Their entry frames (a term's scope's) lie
    # on one chain and their theories are ordered (Definition LC-9).
    var layout = proof_layout(r.rule).as_bytes()
    _layout(v, s, r, len(layout))
    var at = len(s.refs)
    var items = len(s.set_words)
    var entry = UInt32(0)
    var theory = UInt64(0)
    var placed = False
    var home = UInt64(r.sig)
    for i in range(len(layout)):
        var e = NONE
        var t = UInt64(0)
        var got = True
        if Int(layout[i]) == ord("J"):
            var q = _nd_premise(v, s, r, i)
            s.refs.append(_claim_conclusion(v, s, r.sig, q))
            _push_claim_items(v, s, q)
            home = th_join(v, s, home, UInt64(v.proof_home(q)))
            e = _entry_frame(v, s, _claim_frame(v, q))
            t = UInt64(_claim_theory(v, q))
        elif Int(layout[i]) == ord("R"):
            var x = Ref(_op(v, s, r, i))
            var info = term_info(v, s, r.sig, x)
            if info.flags & FACT_CANONICAL == 0:
                raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL, UInt32(i))
            if info.flags & FACT_PROP == 0:
                raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP, UInt32(i))
            s.refs.append(x)
            _push_term_locals(v, s, info)
            home = th_join(v, s, home, info.home)
            got = info.scope != NONE
            if got:
                e = _entry_frame(v, s, info.scope)
                t = UInt64(v.ctx_theory(info.scope))
        else:
            # `C`: the frame Γ is given (truth).
            var ctx = _op(v, s, r, i)
            e = _entry_frame(v, s, ctx)
            t = UInt64(v.ctx_theory(ctx))
        if got and not placed:
            entry = e
            theory = t
            placed = True
        elif got:
            entry = _deepest(v, s, entry, e)
            theory = _largest(v, s, theory, t)
    if not placed:
        # Only closed term arguments: no rule has that layout.
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    var inp = len(s.set_words)
    for i in range(at, len(s.refs)):
        _push_term_tvars(v, s, term_info(v, s, r.sig, s.refs[i]))
    var phi = nd_logic_conclusion(v, s, r.sig, r.rule, at)
    _nd_records(v, s, r, phi, home, items, inp, entry, theory)


# ------------------------------------------------------------------ dispatch


def _dispatch[V: CheckView](v: V, mut s: Scratch, r: _Row) raises CheckFail:
    # The one dispatcher of the closed set of rules (G10).
    var k = r.rule
    if k == RULE_REFL or k == RULE_BETA_CONV:
        _refl(v, s, r)
    elif k == RULE_ASSUME:
        _assume(v, s, r)
    elif k == RULE_SYM:
        _sym(v, s, r)
    elif k == RULE_TRANS:
        _trans(v, s, r)
    elif k == RULE_APP_THM:
        _app_thm(v, s, r)
    elif k == RULE_ABS_THM:
        _abs_thm(v, s, r)
    elif k == RULE_EQ_MP:
        _eq_mp(v, s, r)
    elif k == RULE_DEDUCT_ANTISYM:
        _deduct_antisym(v, s, r)
    elif k == RULE_PROVE_HYP:
        _prove_hyp(v, s, r)
    elif k == RULE_SUBST:
        _subst(v, s, r)
    elif k == RULE_LIFT:
        _lift(v, s, r)
    elif k >= RULE_FIRST_DECLARATION and k <= RULE_LAST_DECLARATION:
        _declaration_kind(v, s, r)
    elif k == RULE_HYPOTHESIS:
        _hypothesis(v, s, r)
    elif k == RULE_IMP_INTRO or k == RULE_FORALL_INTRO or k == RULE_EQ_ABSTRACT:
        _intro(v, s, r)
    elif k == RULE_IMP_ELIM:
        _imp_elim(v, s, r)
    elif k == RULE_FORALL_ELIM:
        _forall_elim(v, s, r)
    elif k == RULE_CONVERT:
        _convert(v, s, r)
    elif k == RULE_EQ_REFL:
        _eq_refl(v, s, r)
    elif k == RULE_USE:
        _use_nd(v, s, r)
    elif k == RULE_EXPORT:
        _export(v, s, r)
    elif k == RULE_EQ_SYM or k == RULE_EQ_TRANS:
        _eq_sym_trans(v, s, r)
    elif k == RULE_EQ_APPLY:
        _eq_apply(v, s, r)
    elif k == RULE_EQ_SUBST:
        _eq_subst(v, s, r)
    elif k == RULE_TRANSPORT:
        _transport(v, s, r)
    elif k == RULE_ND_LIFT:
        _nd_lift(v, s, r)
    elif k == RULE_ND_OF_CLASS:
        _nd_of_class(v, s, r)
    elif k == RULE_UNCONSTRAIN:
        _unconstrain(v, s, r)
    elif is_nd_logic(k):
        _nd_connective(v, s, r)
    elif k >= RULE_FIRST_AUTHORING and k <= RULE_LAST_AUTHORING:
        # Any other authoring kind is refused.
        raise fail(RefusalKind.UNSUPPORTED, DETAIL_RULE)
    else:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)


def check_proof_row[V: CheckView](v: V, seq: UInt64, mut s: Scratch) raises CheckFail -> Facts:
    """Check one proof row against its premises' stored fields, raising its refusal.

    The caller owns the mark and the truncation.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        seq: The row's sequence number.
        s: The scratch; its `steps` is the budget.

    Returns:
        The facts the check established, as a run of the fact log.

    Raises:
        CheckFail: The row's refusal.
    """
    if seq >= v.top():
        raise fail(RefusalKind.UNREADY, DETAIL_ROW_KIND)
    var where = v.locate(seq)
    if Int(where >> 32) != T_PROOF:
        raise fail(RefusalKind.MISMATCH, DETAIL_ROW_KIND)
    _bounds(v, s, seq)
    var p = UInt32(where & 0xFFFF_FFFF)
    var ctx = v.proof_context(p)
    var theory = v.ctx_theory(ctx)
    var r = _Row(p, v.proof_rule(p), v.proof_signature(p), ctx, theory, v.proof_conclusion(p), v.proof_hyps(p),
                 v.proof_deps(p), v.proof_home(p))
    # The snapshot of the row's theory must be published before its answers are read (Definition LC-13).
    if not v.theory_published(theory):
        raise fail(RefusalKind.UNREADY, DETAIL_ANSWER)
    var sig = v.signature_of(theory)
    if sig == NONE:
        raise fail(RefusalKind.UNREADY, DETAIL_ANSWER)
    if sig != r.sig:
        raise fail(RefusalKind.MISMATCH, DETAIL_SIGNATURE)
    # A sequent's dependency set holds no hypothesis items; a natural-deduction row's hypothesis set of
    # propositions is empty, its hypotheses being items of its dependency set (Definition LC-8).
    if r.rule < RULE_FIRST_AUTHORING:
        for i in range(Int(v.dset_count(r.deps))):
            if dep_tag(v.dset_item(r.deps, UInt32(i))) == DEP_HYP:
                raise fail(RefusalKind.MISMATCH, DETAIL_DEPS)
    elif v.hset_count(r.hyps) != 0:
        raise fail(RefusalKind.MISMATCH, DETAIL_HYPS)
    var first = len(s.facts)
    var first_answer = len(s.answers)
    s.charge(1)
    _dispatch(v, s, r)
    return Facts(UInt32(first), UInt32(len(s.facts) - first), UInt32(first_answer), UInt32(len(s.answers) - first_answer))


def produce_proof_row[V: CheckView](v: V, mut s: Scratch, rule: UInt8, ctx: UInt32, sig: UInt32) raises CheckFail:
    """Compute the stored fields of a proof row the producer is about to commit, by the rules that check it.

    The rules run in produce mode: where they would compare a stored field,
    they record the value they compute instead. The operands are
    `s.out_ops`; for a declaration kind the caller also sets the sequent it
    concludes (`out_conclusion`, `out_hyps`, `out_locals`), which `use`
    checks against the declaration's statement. On return `out_conclusion`,
    `out_hyps`, `out_locals`, `out_deps` and `out_home` hold the row's
    fields. The caller owns marks and truncation.

    Parameters:
        V: The view's type.

    Args:
        v: The view, which holds every row the operands name.
        s: The scratch.
        rule: The row's kind (TD1.8).
        ctx: The row's context β.
        sig: The signature theory of β's theory.

    Raises:
        CheckFail: The refusal the row would get, or `UNSUPPORTED` where the producer cannot choose a field (the
            conclusion of a step with a `False` or `True` premise, Definition Q-16).
    """
    _bounds(v, s, v.top())
    var r = _Row(NONE, rule, sig, ctx, v.ctx_theory(ctx), NONE, NONE, NONE, NONE)
    s.produce = True
    try:
        s.charge(1)
        _dispatch(v, s, r)
    except e:
        s.produce = False
        raise e
    s.produce = False


def produce_closure[V: CheckView](v: V, mut s: Scratch, sig: UInt32) raises CheckFail -> Ref:
    """Build `K(s)`, the canonical closure of the sequent in `out_conclusion`, `out_hyps` and `out_locals` (Definition Q-3d).

    A `Proven`'s statement is `K` of its proof's sequent (Proposition Q-3c).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.

    Returns:
        The canonical closure, canonical for `sig`; possibly a scratch node.

    Raises:
        CheckFail: `SCOPE` for locals off one chain; `MISMATCH` for two hypotheses with one closed form; `LIMIT`;
            what the construction raises.
    """
    return produce_canonical(v, s, sig).key


def produce_canonical[V: CheckView](v: V, mut s: Scratch, sig: UInt32, trace: Bool = False) raises CheckFail -> CanonicalClosure:
    """Search for `K(s)` of the sequent in `out_conclusion`, `out_hyps` and `out_locals`, and keep the search (Definition Q-3d).

    Its `key` is `K(s)`; `best_locals`, `best_hyps` and `best_order` give
    `π*`, `σ*` and `θ*`, the leaf and renaming that instantiate a `Proven`
    from its proof's sequent.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        trace: Whether to record the search nodes and twin classes.

    Returns:
        The search.

    Raises:
        CheckFail: What `produce_closure` raises.
    """
    _bounds(v, s, v.top())
    var r = _Row(NONE, RULE_AXIOM, sig, NONE, NONE, NONE, NONE, NONE, NONE)
    s.produce = True
    try:
        var out = _canonical(v, s, r, trace)
        s.produce = False
        return out^
    except e:
        s.produce = False
        raise e


def produce_accepts[V: CheckView](v: V, mut s: Scratch, sig: UInt32, statement: Ref) raises CheckFail -> Bool:
    """Decide whether a closed statement accepts the sequent in `out_conclusion`, `out_hyps` and `out_locals`.

    The statement is read in `sig` (a `use` row's lift), then peeled at the
    sequent's locals in binding order and its hypotheses as a set (Definition
    Q-2), as a `use` row's check reads it.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.
        statement: A closed statement.

    Returns:
        Whether a `use` row of the statement concludes the sequent.

    Raises:
        CheckFail: `SCOPE` for locals off one chain; `MISMATCH` for two hypotheses with one closed form; what the
            construction raises.
    """
    _bounds(v, s, v.top())
    var r = _Row(NONE, RULE_AXIOM, sig, NONE, NONE, NONE, NONE, NONE, NONE)
    s.produce = True
    var out: Bool
    try:
        out = _accepts(v, s, r, rebuild(v, s, sig, statement))
    except e:
        s.produce = False
        raise e
    s.produce = False
    return out


def produce_row_closure[V: CheckView](v: V, mut s: Scratch, sig: UInt32) raises CheckFail -> Ref:
    """Build `cl_r(s)`, the row closure of the sequent in `out_conclusion`, `out_hyps` and `out_locals` (Definition Q-2).

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        s: The scratch.
        sig: The signature theory.

    Returns:
        The closure, canonical for `sig`; possibly a scratch node.

    Raises:
        CheckFail: `SCOPE` for locals off one chain; `MISMATCH` for two hypotheses with one closed form; what the
            construction raises.
    """
    _bounds(v, s, v.top())
    var r = _Row(NONE, RULE_AXIOM, sig, NONE, NONE, NONE, NONE, NONE, NONE)
    s.produce = True
    var out: Ref
    try:
        out = _closure(v, s, r)
    except e:
        s.produce = False
        raise e
    s.produce = False
    return out


def check_proof[V: CheckView](v: V, seq: UInt64, mut budget: Budget, mut s: Scratch) -> Result[Facts, Refusal]:
    """Check one inference step: one proof row (KC1.7). Never raises.

    On refusal the scratch is truncated to the mark taken on entry, so a
    refused row leaves no facts.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        seq: The row's sequence number.
        budget: Charged; termbank's `Budget`.
        s: The scratch.

    Returns:
        The facts established, or the row's refusal.
    """
    var mark = s.mark()
    s.steps = budget.remaining
    var rule: UInt16 = 0xFFFF
    try:
        var where = v.locate(seq)
        if Int(where >> 32) == T_PROOF:
            rule = UInt16(v.proof_rule(UInt32(where & 0xFFFF_FFFF)))
        var facts = check_proof_row(v, seq, s)
        budget.remaining = s.steps
        return Ok(facts)
    except e:
        budget.remaining = s.steps
        s.truncate(mark)
        return Err(Refusal(e.kind, seq, rule, e.detail, e.operand))


# -------------------------------------------------------------------- frames


def _frame_sorts[V: CheckView](v: V, mut s: Scratch, f: UInt32, entry: UInt64) raises CheckFail:
    # Definition LC-7(5): the stored `sorts` is the parent's `sorts` (none for the root) with the entry's sorted type
    # variables, `entry` a fact's `sorts` or NONE; compared item by item, so the set's id is not asked for.
    var start = len(s.set_words)
    var p = v.ctx_parent(f)
    if p != NONE:
        var ps = UInt64(v.ctx_sorts(p))
        for i in range(dset_count(v, s, ps)):
            s.set_words.append(dset_item(v, s, ps, i))
    if entry != UInt64(NONE):
        for i in range(dset_count(v, s, entry)):
            s.set_words.append(dset_item(v, s, entry, i))
    sort_unique_words(s, start)
    var stored = UInt64(v.ctx_sorts(f))
    var n = len(s.set_words) - start
    s.charge(UInt64(n))
    var same = dset_count(v, s, stored) == n
    if same:
        for i in range(n):
            var item = dset_item(v, s, stored, i)
            if item != s.set_words[start + i] or dep_tag(item) != DEP_TVAR:
                same = False
                break
    s.set_words.shrink(start)
    if not same:
        raise fail(RefusalKind.MISMATCH, DETAIL_SORTS)


def check_frame_row[V: CheckView](v: V, seq: UInt64, mut s: Scratch) raises CheckFail -> Facts:
    """Check one frame row (Definition LC-7), raising its refusal.

    Parameters:
        V: The view's type.

    Args:
        v: The view.
        seq: The row's sequence number.
        s: The scratch; its `steps` is the budget.

    Returns:
        The facts the check established.

    Raises:
        CheckFail: The row's refusal.
    """
    var where = v.locate(seq)
    if Int(where >> 32) != T_CONTEXT:
        raise fail(RefusalKind.MISMATCH, DETAIL_ROW_KIND)
    _bounds(v, s, seq)
    s.charge(1)
    var f = UInt32(where & 0xFFFF_FFFF)
    var first = len(s.facts)
    var p = v.ctx_parent(f)
    var tf = v.ctx_theory(f)
    var kind = v.ctx_entry_kind(f)
    if p == NONE:
        # The root frame: the root theory, no entry, depth 0.
        if tf != v.core().root or kind != ENTRY_NONE or v.ctx_depth(f) != 0 or v.ctx_jump(f) != f:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT)
        _frame_sorts(v, s, f, UInt64(NONE))
        return Facts(UInt32(first), 0, UInt32(len(s.answers)), 0)
    var tp = v.ctx_theory(p)
    # (5) The derived fields: depth plus one, and the jump pointer of TD1.7.
    var dp = v.ctx_depth(p)
    var q = v.ctx_jump(p)
    var dq = v.ctx_depth(q)
    var jump = v.ctx_jump(q) if dp - dq == dq - v.ctx_depth(v.ctx_jump(q)) else p
    if v.ctx_depth(f) != dp + 1 or v.ctx_jump(f) != jump:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT)
    # (1) T(f) includes T(p).
    if not th_includes(v, s, UInt64(tf), UInt64(tp)):
        raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT)
    if kind == ENTRY_NONE:
        # (2) A rebase follows a frame with an entry, or the root, and changes the theory.
        if (v.ctx_entry_kind(p) == ENTRY_NONE and v.ctx_parent(p) != NONE) or tf == tp:
            raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT)
        _frame_sorts(v, s, f, UInt64(NONE))
        return Facts(UInt32(first), 0, UInt32(len(s.answers)), 0)
    if tf != tp:
        raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT)
    if not v.theory_published(tf):
        raise fail(RefusalKind.UNREADY, DETAIL_ANSWER)
    var sig = v.signature_of(tf)
    if sig == NONE:
        raise fail(RefusalKind.UNREADY, DETAIL_ANSWER)
    var entry = v.ctx_entry(f)
    if kind == ENTRY_FIX:
        # (3) The local is the row just before; its type is well formed in T(f).
        if seq == 0 or v.locate(seq - 1) != (UInt64(T_LOCAL) << 32) | UInt64(entry):
            raise fail(RefusalKind.MISMATCH, DETAIL_CONTEXT)
        var t = Ref(v.local_type(entry))
        var info = term_info(v, s, sig, t)
        if info.flags & FACT_TYPE == 0:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_TYPE)
        if not th_includes(v, s, UInt64(tf), info.home):
            raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
        _frame_sorts(v, s, f, info.sorts)
        publish_fact(s, sig, t, info)
    elif kind == ENTRY_ASSUME:
        # (4) A proposition of T(f), canonical, mentioning only locals fixed before the frame.
        var a = Ref(entry)
        var info = term_info(v, s, sig, a)
        if info.flags & FACT_PROP == 0:
            raise fail(RefusalKind.ILL_TYPED, DETAIL_NOT_PROP)
        if info.flags & FACT_CANONICAL == 0:
            raise fail(RefusalKind.MISMATCH, DETAIL_NOT_CANONICAL)
        if not th_includes(v, s, UInt64(tf), info.home):
            raise fail(RefusalKind.SCOPE, DETAIL_VISIBLE)
        if info.scope != NONE and not is_ancestor(v, s, info.scope, p):
            raise fail(RefusalKind.SCOPE, DETAIL_CONTEXT)
        _frame_sorts(v, s, f, info.sorts)
        publish_fact(s, sig, a, info)
    else:
        raise fail(RefusalKind.MISMATCH, DETAIL_LAYOUT)
    return Facts(UInt32(first), UInt32(len(s.facts) - first), UInt32(len(s.answers)), 0)
