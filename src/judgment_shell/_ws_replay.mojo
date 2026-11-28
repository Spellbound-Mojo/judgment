"""Authoring and replay over a `Session`: statements authored from stored nodes, recorded
proof rules read back, and a proven theorem's placement keyed by its canonical closure.
"""
from .errors import _classified_error
from .errors import _is_limit
from judgment_core import ErrorKind
from std.collections import Dict
from std.memory import ArcPointer
from termbank import BankError, Budget
from termbank.dag import (
    CtxId, DagView, DECL_AXIOM, DECL_DEFINITION, DECL_PROVEN, DeclId, DSetId, HeadId, LocalId, NodeId, NONE, PoolId,
    proof_layout, ProofId, ProofRow, T_DECL, T_PROOF, TheoryId,
)
from termbank.dag import (
    DEP_HYP, DEP_LOCAL, dependency_tag_table, K_APPLY, K_BOUND, K_CONSTANT, K_LAMBDA, K_LITERAL, K_TVAR,
    K_TYPE_CONSTRUCTOR, operand_tables, RULE_AND_INTRO, RULE_AND_LEFT, RULE_AXIOM, RULE_CONVERT, RULE_DEFINE_CONST,
    RULE_FIRST_AUTHORING, RULE_FORALL_ELIM, RULE_FORALL_INTRO, RULE_HYPOTHESIS, RULE_ND_LIFT, RULE_SUBST,
    RULE_TRANSPORT, RULE_TRUTH, RULE_USE,
)
from judgment_core import DagCheckView
from .errors import _charge, _kernel_error, LibError, LibErrorKind
from ._ws_state import (
    _DagState, _DagTypeSyntax, _fact_key, _failed, _failure, _OP_AND, _OP_APPLY, _OP_EQ, _OP_EXISTS, _OP_FORALL,
    _OP_IFF, _OP_IMP, _OP_LAMBDA, _OP_NOT, _OP_OR, _pool_string, _rollback, _start, _undone,
)
from ._ws_rows import _atom_row, _base_context, _declaration_header, _node_type, _pool, _settle, TypeExpr, _variant_e
from ._ws_terms import _syntax_children, _rebuild_syntax, _build_expr, _subst_type_node, _type_substitution


def _definition_equation(state: ArcPointer[_DagState], decl: UInt32) raises LibError -> UInt32:
    # A definition's equation `c = t` as its defining row concludes it at the session's signature (`_ensure_authored`'s
    # statement), made as an operation: marks, then settled, or truncated to the marks on failure (G9).
    ref st = state[]
    var marks = _start(st)
    try:
        var statement = _conclusion(st, UInt32(st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(decl), 0], st.work)))
        _settle(st)
        return statement
    except e:
        raise _undone(st, marks, e, String("the definition's equation: ", e))


def _conclusion(mut st: _DagState, proof: UInt32) raises LibError -> UInt32:
    # A proof row's stored conclusion.
    return st.engine.w[].view().proof(ProofId(proof)).conclusion.index


def _decl_params(mut st: _DagState, d: UInt32) raises LibError -> List[UInt32]:
    # A type definition's declared parameters (`SSS*T;RD`: operand 3 is n, 4 to 3 + n the type variables).
    var view = st.engine.w[].view()
    var out = List[UInt32]()
    for i in range(Int(view.decl_operand(DeclId(d), 3))):
        out.append(view.decl_operand(DeclId(d), 4 + i))
    return out^


def _inst_row(mut st: _DagState, premise: UInt32, alphas: List[UInt32], taus: List[Int]) raises LibError -> UInt32:
    # `inst θ μ` (Definition Q-8, `J*TT;*LR;`) of a sequent row at ᾱ ↦ τ̄: θ as given; μ maps each local of the
    # premise whose type θ moves to a fresh local of its name at the moved type, as the engine's own instantiation of a
    # provider's sequent does (statement resolution).
    var sub = _type_substitution(alphas, taus, st.budget)
    var ops: List[UInt64] = [UInt64(premise), UInt64(len(alphas))]
    for i in range(len(alphas)):
        ops.append(UInt64(alphas[i]))
        ops.append(UInt64(st.types[taus[i]].node))
    var view = st.engine.w[].view()
    var deps = view.proof(ProofId(premise)).deps
    var pairs = List[UInt64]()
    for i in range(view.dset_count(deps)):
        var item = view.dset_item(deps, i)
        if item >> 32 != 3:
            continue
        var l = UInt32(item & 0xFFFF_FFFF)
        var row = view.local(LocalId(l))
        var moved = _subst_type_node(st, row.type.index, sub)
        if moved == row.type.index:
            continue
        # A new local of the moved type (D10's `variant_e` of `·r·` and the local's name).
        var base = String("·r·", _pool_string(view, row.name))
        var fresh = st.engine.variable(_variant_e(st, moved, base), UInt64(moved), st.work)
        pairs.append(UInt64(l))
        pairs.append(st.engine.variable_term(fresh, st.work))
        view = st.engine.w[].view()
    ops.append(UInt64(len(pairs) // 2))
    ops.extend(pairs^)
    return st.engine.nd_row(RULE_SUBST, ops, st.work)


def _hyp_rows(st: _DagState, proof: UInt32, sources: List[Int]) raises LibError -> List[Int]:
    # The row's hypotheses, each by an authored row of the same node among the premises' statements and hypotheses:
    # the first in premise order, so a hypothesis two premises author differently prints as the first premise's.
    var view = st.engine.w[].view()
    var hs = view.proof(ProofId(proof)).hyps
    var out = List[Int]()
    for i in range(view.hset_count(hs)):
        var node = view.hset_item(hs, i).index
        var found = -1
        for r in sources:
            if st.syntax[r].node == node:
                found = r
                break
        if found < 0:
            raise LibError(LibErrorKind.KERNEL, "a hypothesis with no authored statement")
        out.append(found)
    return out^


def _rebuilt(mut st: _DagState, row: Int, mut memo: Dict[Int, Int], signature: UInt32) raises LibError -> Int:
    # Rebuild at the requested historical signature, without recursion (G2, G15).
    var jobs: List[Tuple[Int, Bool]] = [(row, False)]
    while len(jobs):
        var job = jobs.pop()
        var current = job[0]
        if current in memo:
            continue
        if job[1]:
            var children = _syntax_children(st.syntax[current], arguments_first=True)
            for i in range(len(children)):
                children[i] = memo.get(children[i], children[i])
            memo[current] = _rebuild_syntax(st, current, children, signature, arguments_first=True, keep_same=False)
            continue
        st.fmt_charge(1)
        if st.syntax[current].form == 0 and st.syntax[current].signature == signature:
            continue
        st.budget.charge(UInt64(len(st.syntax[current].args) + st.syntax[current].label.byte_length()) + 1)
        var x = st.syntax[current].copy()
        if x.form == 0:
            x.node = st.engine.canonical_node(x.node, signature, st.work)
            x.signature = signature
            if x.definition_args:
                st.definition_arguments += UInt64(len(x.definition_args.value()[]))
            st.syntax.append(x^)
            memo[current] = len(st.syntax) - 1
        else:
            var children = _syntax_children(x, arguments_first=True)
            jobs.append((current, True))
            for i in range(len(children) - 1, -1, -1):
                jobs.append((children[i], False))
    return memo.get(row, row)


def _canonical_node(mut st: _DagState, row: Int, signature: UInt32 = NONE) raises LibError -> UInt32:
    # The node of an authored expression at the requested signature (the current one by default).
    var memo = Dict[Int, Int]()
    return st.syntax[_rebuilt(st, row, memo, st.engine.sig if signature == NONE else signature)].node


def _statement_row(mut st: _DagState, row: Int, kernel: UInt32, signature: UInt32 = NONE) raises LibError -> Int:
    # Reuse an exact match unless the returned expression would inherit a later construction signature.
    var sig = st.engine.sig if signature == NONE else signature
    if st.syntax[row].node == kernel and (sig == st.engine.sig or st.syntax[row].signature == sig):
        return row
    var memo = Dict[Int, Int]()
    var rebuilt = _rebuilt(st, row, memo, sig)
    return rebuilt if st.syntax[rebuilt].node == kernel else -1


def _same_statement(mut st: _DagState, row: Int, kernel: UInt32) raises LibError -> Bool:
    # Whether an authored statement states the kernel's node (`_statement_row`).
    return _statement_row(st, row, kernel) >= 0


def _entry_frame(view: DagView, f: UInt32) raises BankError -> UInt32:
    # The nearest frame at or above f with an entry; the empty frame 0 when none.
    var x = f
    while x != 0 and view.context(CtxId(x)).entry_kind == 0:
        x = view.context(CtxId(x)).parent.index
    return x


def _scope_theory(view: DagView, required: TheoryId, available: TheoryId, snapshot_decls: Optional[UInt32],
                  mut budget: Budget) raises BankError -> Bool:
    # Compare ordered theory vectors. A canonical signature needs exact inclusion. When checking a proof,
    # the snapshot boundary allows an uncovered theorem authored by this session: it is a derived fact
    # and does not extend the caller's theory.
    if required.index == available.index:
        return True
    var count = view.theory_count(available)
    var at = 0
    for i in range(view.theory_count(required)):
        budget.charge(1)
        var need = view.theory_entry(required, i)
        var have: UInt32 = 0
        while at < count:
            budget.charge(1)
            var entry = view.theory_entry(available, at)
            if entry[0].index == need[0].index:
                have = entry[1]
            if entry[0].index >= need[0].index:
                break
            at += 1
        if have < need[1] and not snapshot_decls:
            return False
        for pos in range(Int(have) + 1, Int(need[1]) + 1):
            budget.charge(1)
            var key = view.decl_at(need[0], UInt32(pos))
            if not key or key.value().index < snapshot_decls.value() or view.decl_kind(key.value()) != DECL_PROVEN:
                return False
    return True


def _scope_step(view: DagView, proof: ProofId, goal: CtxId, snapshot_decls: UInt32,
                mut budget: Budget) raises BankError -> Bool:
    budget.charge(1)
    var row = view.proof(proof)
    var frame = view.context(goal)
    # A sequent contributes its closed claim at the empty lexical frame (LC-21). Its construction site can
    # carry an unrelated active assumption. The checked signature and home still have to be visible.
    var site = CtxId(0)
    var signature = row.signature
    if row.rule >= 0x40:
        site = row.context
        signature = view.context(site).theory
    # Rebases change the theory but introduce no lexical entry. The nearest real entry has to enclose the goal.
    while site.index != 0:
        budget.charge(1)
        var prefix = view.context(site)
        if prefix.entry_kind != 0:
            if prefix.depth > frame.depth:
                return False
            var hops: UInt64 = 0
            var ancestor = view.ancestor_at(goal, prefix.depth, hops)
            budget.charge(hops)
            if ancestor.index != site.index:
                return False
            break
        site = prefix.parent
    if not _scope_theory(view, signature, frame.theory, snapshot_decls, budget):
        return False
    return row.home.index == signature.index or _scope_theory(view, row.home, frame.theory, snapshot_decls, budget)


@fieldwise_init
struct _ReplayRule(Movable):
    var source: UInt32
    var context: UInt32
    var rule: UInt8
    var values: List[UInt32]
    var tables: List[Int]


def _read_rule(view: DagView, p: UInt32, mut work: Budget) raises LibError -> _ReplayRule:
    var row: ProofRow
    try:
        row = view.proof(ProofId(p))
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading proof row ", p, ": ", e))
    _charge(work, UInt64(row.ops_count) + 1)
    try:
        var ops = List[UInt32](capacity=Int(row.ops_count))
        for i in range(Int(row.ops_count)):
            ops.append(view.proof_operand(ProofId(p), i))
        var tables = operand_tables(proof_layout(row.rule), ops)
        return _ReplayRule(p, row.context.index, row.rule, ops^, tables^)
    except e:
        raise LibError(LibErrorKind.KERNEL, String("reading proof row ", p, ": ", e))


def _recorded_proof(view: DagView, decl: DeclId) raises BankError -> UInt32:
    # A Proven declaration's last operand: its proof, whose sequent's canonical closure K is the stored statement
    # (Definition Q-3d). Its sequent is not K's form: `_key_form` makes a row concluding K from it.
    return view.decl_operand(decl, Int(view.decl(decl).ops_count) - 1)


def _key_variables(mut st: _DagState, key: UInt32, mut budget: Budget) raises LibError -> Dict[String, UInt32]:
    # The type variables of a canonical closure K, by name: `?0`, `?1`, … (Definition I-5). One walk of its distinct
    # nodes, charged.
    var view = st.engine.w[].view()
    var out = Dict[String, UInt32]()
    var seen = Dict[Int, Bool]()
    var pending: List[UInt32] = [key]
    while len(pending):
        budget.charge(1)
        var n = pending.pop()
        if Int(n) in seen:
            continue
        seen[Int(n)] = True
        var row = view.node(NodeId(n))
        if view.head_class(row.head) == K_TVAR:
            out[_pool_string(view, PoolId(UInt32(row.payload)))] = n
        for i in range(Int(row.arity)):
            pending.append(view.child(NodeId(n), i).index)
    return out^


def _binding_order(view: DagView, mut binding: List[UInt32], mut budget: Budget) raises LibError:
    # Stable bottom-up merge, caching each local's depth once (Definition Q-3).
    var n = len(binding)
    _charge(budget, UInt64(n))
    var depths = Dict[UInt32, UInt32]()
    for local in binding:
        depths[local] = view.local_depth(LocalId(local))
    var buffer = List[UInt32]()
    var width = 1
    while width < n:
        _charge(budget, UInt64(n) * 3)
        buffer.clear()
        var lo = 0
        while lo < n:
            var mid = min(lo + width, n)
            var hi = min(mid + width, n)
            var i = lo
            var j = mid
            for _ in range(lo, hi):
                if j == hi or (i < mid and depths[binding[i]] <= depths[binding[j]]):
                    buffer.append(binding[i])
                    i += 1
                else:
                    buffer.append(binding[j])
                    j += 1
            lo = hi
        swap(binding, buffer)
        width = min(width, n - width) + width


def _key_form(mut st: _DagState, premise: UInt32, frame: UInt32, mut budget: Budget) raises LibError -> UInt32:
    # A row concluding the canonical closure K(s) of the sequent `premise` concludes (Theorem Q-3b): the statement of
    # a `Proven` declared from that sequent, whose declaration cites the proof itself (Definition I-5, 7.8). K renames
    # the sequent's type variables by θ* (`type_variables[i]` to `?i`) and quantifies its locals in the order π*; σ*
    # orders hypotheses, which a session theorem has none of (`prove` refuses them). The premise is lifted at `frame`
    # to its closed claim (its locals in binding order, ND lift, LC-21) and renamed by an `inst` row; when π* is not
    # binding order, the claim's quantifiers are eliminated at fresh locals fixed over the claim's own context in π*'s
    # order under the reserved name `·perm`, introduced again, and the result lifted. The premise itself when K is its
    # closed claim. The closure search is charged to `budget`.
    var order = st.engine.closure_local_order(UInt64(premise), budget)
    if len(order.hyps):
        raise LibError(LibErrorKind.KERNEL, "a theorem's recorded proof has hypotheses")
    var view = st.engine.w[].view()
    var pairs = List[UInt64]()
    if len(order.type_variables):
        var names = _key_variables(st, order.key, budget)
        for i in range(len(order.type_variables)):
            var key = names.get(String("?", i))
            if not key:
                raise LibError(LibErrorKind.KERNEL, String("the canonical closure has no key variable ?", i))
            pairs.append(UInt64(order.type_variables[i]))
            pairs.append(UInt64(key.value()))
    # Binding order: the locals by binding depth, outermost first (one chain).
    var binding = order.locals.copy()
    _binding_order(view, binding, budget)
    var permuted = False
    for i in range(len(binding)):
        permuted = permuted or binding[i] != order.locals[i]
    if len(pairs) == 0 and len(binding) == 0:
        return premise
    var claim = st.engine.nd_row(RULE_ND_LIFT, [UInt64(premise)], st.work, at=frame)
    if len(pairs):
        var inst: List[UInt64] = [UInt64(claim), UInt64(len(pairs) // 2)]
        inst.extend(pairs.copy())
        inst.append(0)
        var site = st.engine.w[].view().proof_context(ProofId(claim)).index
        claim = st.engine.nd_row(RULE_SUBST, inst, st.work, at=site)
    if not permuted:
        return claim
    # The closed claim's binder types, in binding order, read off its ∀ prefix: ∀ applied to λx:τ. body.
    var k = len(binding)
    view = st.engine.w[].view()
    var types = List[UInt32]()
    var n = view.proof(ProofId(claim)).conclusion.index
    for _ in range(k):
        budget.charge(1)
        var row = view.node(NodeId(n))
        var lam = view.child(NodeId(n), Int(row.arity) - 1).index
        types.append(view.child(NodeId(lam), 0).index)
        n = view.child(NodeId(lam), 1).index
    # u_i, for K's binder i, fixed in π*'s order; binding position j holds π*'s position of binding[j].
    var position = List[Int]()
    var canonical_positions = Dict[UInt32, Int]()
    var binding_positions = Dict[UInt32, Int]()
    budget.charge(UInt64(k) * 2)
    for i in range(k):
        canonical_positions[order.locals[i]] = i
        binding_positions[binding[i]] = i
    for j in range(k):
        var found = canonical_positions.get(binding[j])
        if not found:
            raise LibError(LibErrorKind.KERNEL, "canonical closure lost a binding local")
        position.append(found.value())
    # They extend the closed claim's own context, so the result depends on no frame the claim does not.
    var us = List[UInt64]()
    var parent = st.engine.w[].view().proof_context(ProofId(claim)).index
    for i in range(k):
        budget.charge(1)
        var found = binding_positions.get(order.locals[i])
        if not found:
            raise LibError(LibErrorKind.KERNEL, "canonical closure added a binding local")
        var j = found.value()
        var fx = st.engine.nd_fix(parent, _pool(st, "·perm"), UInt64(types[j]), budget)
        us.append(UInt64(fx[0]))
        parent = fx[1]
    var inner = parent
    var result = st.engine.nd_row(RULE_TRANSPORT, [UInt64(claim), UInt64(inner), 0, 0], st.work, at=inner)
    for j in range(k):
        var term = st.engine.variable_term(us[position[j]], st.work)
        result = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(result), term], st.work, at=inner)
    for i in range(k - 1, -1, -1):
        var at = st.engine.w[].view().proof_context(ProofId(result)).index
        result = st.engine.nd_row(RULE_FORALL_INTRO, [us[i], UInt64(result)], st.work, at=at)
    # The introductions leave the closed claim at u₀'s frame; it is lifted back, as the premise was.
    return st.engine.nd_row(RULE_ND_LIFT, [UInt64(result)], st.work, at=frame)


def _apply_proven(mut st: _DagState, var premise: UInt32, frame: UInt32, types: List[UInt64],
                  args: List[UInt64], goal: UInt32) raises LibError -> UInt32:
    # USE supplies ordered type and term arguments to the stored, key-normalized derivation (I-5, Q-8).
    # ND lift takes the sequent's implicit closure before simultaneous type substitution (LC-21).
    if len(types):
        var closed = st.engine.nd_row(RULE_ND_LIFT, [UInt64(premise)], st.work, at=frame)
        var inst: List[UInt64] = [UInt64(closed), UInt64(len(types) // 2)]
        inst.extend(types.copy())
        inst.append(0)
        var site = st.engine.w[].view().proof_context(ProofId(closed)).index
        premise = st.engine.nd_row(RULE_SUBST, inst, st.work, at=site)
    var result = st.engine.nd_row(RULE_TRANSPORT, [UInt64(premise), UInt64(frame), 0, 0], st.work, at=frame)
    for arg in args:
        result = st.engine.nd_row(RULE_FORALL_ELIM, [UInt64(result), arg], st.work, at=frame)
    return st.engine.nd_row(RULE_CONVERT, [UInt64(result), UInt64(goal), 0], st.work, at=frame)


def _expand_placement(mut st: _DagState, view: DagView, root: UInt32, dest: TheoryId) raises LibError -> UInt32:
    # The verified bank is topologically ordered, including the evidence recorded by a Proven declaration.
    # Visit only unavailable homes, reusing shared premises. Preserve all nonproof operands and lexical frames.
    var pending: List[UInt32] = [root]
    var reading = Dict[UInt32, _ReplayRule]()
    var ready = Dict[UInt32, UInt32]()
    var origins = Dict[UInt32, UInt32]()
    while len(pending):
        st.fmt_charge(1)
        var p = pending[len(pending) - 1]
        if p in ready:
            _ = pending.pop()
            continue
        if p not in reading:
            var row = view.proof(ProofId(p))
            if _scope_theory(view, row.home, dest, None, st.budget):
                ready[p] = p
                _ = pending.pop()
                continue
            var r = _read_rule(view, p, st.budget)
            if r.rule == RULE_AXIOM or r.rule == RULE_USE:
                var d = DeclId(r.values[0 if r.rule == RULE_AXIOM else 1])
                if Int(d.index) in st.tables.origin and not view.visible(dest, d) and view.decl_kind(d) == DECL_PROVEN:
                    if r.rule == RULE_USE or r.values[1] == 0:
                        var origin = _recorded_proof(view, d)
                        if origin >= p:
                            raise LibError(LibErrorKind.KERNEL, "a theorem citation precedes its derivation")
                        origins[p] = origin
                        pending.append(origin)
            for i in range(len(r.values)):
                if r.tables[i] == T_PROOF:
                    if r.values[i] >= p:
                        raise LibError(LibErrorKind.KERNEL, "a proof premise must precede its user")
                    pending.append(r.values[i])
            reading[p] = r^
            continue
        var r = reading.pop(p)
        var origin = origins.get(p)
        if origin and r.rule == RULE_AXIOM:
            # The citation's sequent is closed. Place its derivation at the citation's exact frame so a
            # sequent parent sees the same ancestor and signature even when two theory rebases are siblings.
            # The closure search runs on the operation's saturating allowance, as the engine's other work does.
            var search = Budget(UInt64.MAX)
            var keyed = _key_form(st, ready[origin.value()], r.context, search)
            var cite = st.engine.nd_row(RULE_TRANSPORT, [UInt64(keyed), UInt64(r.context), 0, 0],
                                        st.work, at=r.context)
            var goal = view.proof_conclusion_of(ProofId(p)).index
            var claim = st.engine.nd_row(RULE_CONVERT, [UInt64(cite), UInt64(goal), 0], st.work, at=r.context)
            # An identity substitution records the closed claim as a sequent again (Q-8).
            # Its HOL parent sees this physical frame. An ND parent sees the empty lexical frame (LC-21).
            ready[p] = st.engine.nd_row(RULE_SUBST, [UInt64(claim), 0, 0], st.work, at=r.context)
        elif origin:
            var d = DeclId(r.values[1])
            var nt = Int(r.values[2])
            var terms = 4 + nt
            var types = List[UInt64](capacity=2 * nt)
            for i in range(nt):
                types.append(UInt64(view.decl_param(d, i).index))
                types.append(UInt64(r.values[3 + i]))
            var args = List[UInt64]()
            for i in range(Int(r.values[terms - 1])):
                args.append(UInt64(r.values[terms + i]))
            # The closure search runs on the operation's saturating allowance, as the engine's other work does.
            var search = Budget(UInt64.MAX)
            var keyed = _key_form(st, ready[origin.value()], r.values[0], search)
            ready[p] = _apply_proven(st, keyed, r.values[0], types, args, view.proof_conclusion_of(ProofId(p)).index)
        else:
            var ops = List[UInt64](capacity=len(r.values))
            for i in range(len(r.values)):
                var v = r.values[i]
                ops.append(UInt64(ready[v] if r.tables[i] == T_PROOF else v))
            ready[p] = st.engine.nd_row(r.rule, ops, st.work, at=r.context)
        _ = pending.pop()
    return ready[root]


def _identity_transport(mut st: _DagState, proof: UInt32, to: UInt32) raises LibError -> UInt32:
    # D-5 maps every used free local to itself and every used assumption to that exact frame's hypothesis.
    var view = st.engine.w[].view()
    var source = view.proof(ProofId(proof))
    var locals = List[UInt64]()
    var hypotheses = List[UInt64]()
    if source.rule >= RULE_FIRST_AUTHORING:
        var count = view.dset_count(source.deps)
        st.fmt_charge(UInt64(count) * 3 + 1)
        for i in range(count):
            var entry = view.dset_item(source.deps, i)
            var id = UInt32(entry & 0xFFFF_FFFF)
            if entry >> 32 == DEP_LOCAL:
                locals.append(UInt64(id))
                locals.append(st.engine.variable_term(UInt64(id), st.work))
            elif entry >> 32 == DEP_HYP:
                hypotheses.append(UInt64(id))
                hypotheses.append(UInt64(st.engine.nd_row(RULE_HYPOTHESIS, [UInt64(to), UInt64(id)], st.work, at=to)))
    var ops: List[UInt64] = [UInt64(proof), UInt64(to), UInt64(len(locals) // 2)]
    ops.extend(locals^)
    ops.append(UInt64(len(hypotheses) // 2))
    ops.extend(hypotheses^)
    return st.engine.nd_row(RULE_TRANSPORT, ops, st.work, at=to)


def _place_claim(mut st: _DagState, var proof: UInt32, to: UInt32) raises LibError -> UInt32:
    # D-7 preserves the source's lexical entry and its individual hypotheses while lifting the theory.
    # If the target has additional lexical entries, D-3 weakens using a truth proof there.
    var view = st.ws[][].verified_view()
    var source = view.proof(ProofId(proof))
    var dest = view.context(CtxId(to)).theory
    if not _scope_theory(view, source.home, dest, None, st.budget):
        proof = _expand_placement(st, view, proof, dest)
        source = st.engine.w[].view().proof(ProofId(proof))
    if source.rule >= 0x40 and source.context.index == to:
        return proof
    var built = st.engine.w[].view()
    if not _scope_theory(built, built.context(source.context).theory, dest, None, st.budget):
        return _identity_transport(st, proof, to)
    var sig = _evidence_signature(DagCheckView(view), dest)
    var p = proof
    if source.signature.index != sig:
        p = st.engine.nd_row(RULE_ND_LIFT, [UInt64(p)], st.work, at=to)
    var lifted = st.engine.w[].view().proof(ProofId(p))
    if lifted.context.index != to or lifted.rule < RULE_FIRST_AUTHORING:
        var truth = st.engine.nd_row(RULE_TRUTH, [UInt64(to)], st.work, at=to)
        var pair = st.engine.nd_row(RULE_AND_INTRO, [UInt64(p), UInt64(truth)], st.work, at=to)
        p = st.engine.nd_row(RULE_AND_LEFT, [UInt64(pair)], st.work, at=to)
        if st.engine.w[].view().proof(ProofId(p)).context.index != to:
            raise LibError(LibErrorKind.KERNEL, "the checked claim did not reach the requested context")
    return p


def _decl_deps(view: DagView, deps: DSetId) raises LibError -> List[UInt32]:
    # The declarations a D-set names; the caller charges `dset_count`.
    var out = List[UInt32]()
    for i in range(view.dset_count(deps)):
        var item = view.dset_item(deps, i)
        if dependency_tag_table(item >> 32) == T_DECL:
            out.append(UInt32(item & 0xFFFF_FFFF))
    return out^


struct _Author(Movable):
    # Authoring a stored statement: the binders' atoms, innermost last, and the frame each is fixed on (the base
    # frame's chain, one per enclosing binder); closed subterms' rows by node, open ones by node and the binders they
    # reach; types' rows by node; the binders made, for their names; whether authoring met a stored form it cannot
    # author, so that a caller reports `UNSUPPORTED` by this flag, never by the message.
    var binders: List[Int]
    var frames: List[UInt32]
    var terms: Dict[Int, Int]
    var open_terms: Dict[String, Int]
    var types: Dict[Int, Int]
    var made: Int
    var unsupported: Bool

    def __init__(out self, base: UInt32):
        self.binders = List[Int]()
        self.frames = [base]
        self.terms = Dict[Int, Int]()
        self.open_terms = Dict[String, Int]()
        self.types = Dict[Int, Int]()
        self.made = 0
        self.unsupported = False


def _author_conclusion(mut st: _DagState, proof: UInt32, what: StaticString) raises LibError -> Int:
    # A row's conclusion authored under the base frame: `UNSUPPORTED` when authoring met a form it cannot author (its
    # flag), else the failure's kind (`LIMIT` for an exhausted allowance, `KERNEL`). The caller rolls back.
    var a = _Author(NONE)
    try:
        a = _Author(_base_context(st))
        return _author_term(st, a, _conclusion(st, proof))
    except e:
        if a.unsupported:
            raise LibError(LibErrorKind.UNSUPPORTED, String(what, e))
        raise _failed(st, e, String(what, e))


comptime _PARAM_PREFIX = "_authoring_type_"
"""The internal names of proofs' type parameters: `_authoring_type_<scope>_<n>`."""


def _shown(state: ArcPointer[_DagState], mut a: _Author) raises LibError:
    # A node carries a friendly name only while its registered proof parameter is live.
    ref st = state[]
    for item in a.types.items():
        st.fmt_charge(1)
        var param = st.tables.rigid_scopes.get(item.key)
        if param:
            var shown = param.value().type_row
            st.fmt_charge(UInt64(st.types[shown].label.byte_length()))
            var label = st.types[shown].label.copy()
            st.types[item.value].label = label^


def _type_row(state: ArcPointer[_DagState], node: UInt32) raises LibError -> TypeExpr:
    # A type node as an authored type of the session, a proof's type parameters under their headers' names.
    var before = len(state[].types)
    var a = _Author(0)
    try:
        var row = _author_type(state[], a, node)
        _shown(state, a)
        return TypeExpr(state, state[].epoch, row)
    except e:
        while len(state[].types) > before:
            _ = state[].types.pop()
        if _is_limit(e):
            raise _classified_error(e, LibErrorKind.LIMIT, String(e))
        raise _kernel_error("authoring a type: ", e)


def _header_types(state: ArcPointer[_DagState], decl: UInt32, part: UInt32) raises LibError -> List[TypeExpr]:
    var params = _declaration_header(state[], decl, part)
    var out = List[TypeExpr](capacity=len(params))
    var before = len(state[].types)
    try:
        for node in params:
            out.append(_type_row(state, node))
        return out^
    except e:
        while len(state[].types) > before:
            _ = state[].types.pop()
        raise e^


def _author_type(mut st: _DagState, mut a: _Author, node: UInt32) raises LibError -> Int:
    var jobs: List[Tuple[UInt32, Bool]] = [(node, False)]
    while len(jobs):
        var job = jobs.pop()
        var current = job[0]
        if Int(current) in a.types:
            continue
        if not job[1]:
            st.fmt_charge(1)
        var view = st.engine.w[].view()
        var core = view.core()
        var h = view.node_head(NodeId(current))
        var cls = view.head_class(h)
        var kids = List[NodeId]()
        view.children(NodeId(current), kids)
        if job[1]:
            if h.index == core.arrow and len(kids) == 2:
                st.types.append(_DagTypeSyntax(current, String(), a.types[Int(kids[0].index)],
                                               a.types[Int(kids[1].index)], List[Int]()))
            else:
                var args = List[Int]()
                for k in kids:
                    args.append(a.types[Int(k.index)])
                st.budget.charge(UInt64(view.pool_length(view.head(h).name)))
                st.types.append(_DagTypeSyntax(current, _head_label(view, h), -1, -1, args^))
        else:
            if current == core.prop:
                st.types.append(_DagTypeSyntax(current, String("Prop"), -1, -1, List[Int]()))
            elif cls == K_TVAR:
                var pool = PoolId(UInt32(view.node_payload(NodeId(current))))
                st.budget.charge(UInt64(view.pool_length(pool)))
                st.types.append(_DagTypeSyntax(current, _pool_string(view, pool), -1, -1, List[Int]()))
            elif cls == K_TYPE_CONSTRUCTOR:
                jobs.append((current, True))
                for i in range(len(kids) - 1, -1, -1):
                    jobs.append((kids[i].index, False))
                continue
            else:
                a.unsupported = True
                raise LibError.from_kind(ErrorKind.UNSUPPORTED, "UNSUPPORTED: a stored type the session cannot author")
        a.types[Int(current)] = len(st.types) - 1
    return a.types[Int(node)]


def _author_binder(mut st: _DagState, mut a: _Author, type_node: UInt32) raises LibError -> Int:
    # A variable for a stored binder: fixed under the enclosing binder's frame (the base frame for the outermost), so
    # a statement's binders lie on one chain and the engine's own top never moves (a fork's merge stays possible);
    # labelled `x·k`, k counting the statement's binders, and not registered as a variable; its local is named `·x·k`,
    # a reserved name (D10).
    a.made += 1
    var name = String("x·", a.made)
    var type_row = _author_type(st, a, type_node)
    var fx = st.engine.nd_fix(a.frames[len(a.frames) - 1], _pool(st, String("·", name)), UInt64(type_node), st.work)
    var node = UInt32(st.engine.variable_term(UInt64(fx[0]), st.work))
    a.frames.append(UInt32(fx[1]))
    return _atom_row(st, node, name^, type_row, UInt32(fx[0]))


struct _AuthorJob(Movable):
    var node: UInt32
    var after: Bool
    var closed: Bool
    var key: String
    var base: Int
    var op: Int
    var label: String
    var binder: Int
    var atom: Int

    def __init__(out self, node: UInt32):
        self.node = node
        self.after = False
        self.closed = False
        self.key = String()
        self.base = 0
        self.op = -1
        self.label = String()
        self.binder = -1
        self.atom = -1


def _remember_author(mut st: _DagState, mut a: _Author, job: _AuthorJob, row: Int) raises LibError:
    if job.closed and st.syntax[row].node != job.node:
        a.unsupported = True
        raise LibError.from_kind(ErrorKind.UNSUPPORTED, "UNSUPPORTED: the authored statement does not rebuild the stored one")
    if job.closed:
        a.terms[Int(job.node)] = row
    else:
        a.open_terms[job.key] = row


def _author_term(mut st: _DagState, mut a: _Author, node: UInt32) raises LibError -> Int:
    # The worklist keeps binder entry/exit and left-to-right authoring order explicit (G2, G15).
    var jobs: List[_AuthorJob] = [_AuthorJob(node)]
    var values = List[Int]()
    var initial_binders = len(a.binders)
    var initial_frames = len(a.frames)
    try:
        while len(jobs):
            var job = jobs.pop()
            if job.after:
                var args = List[Int]()
                args.extend(values[job.base:])
                values.resize(job.base, 0)
                var row: Int
                if job.binder >= 0:
                    _ = a.binders.pop()
                    _ = a.frames.pop()
                    row = _build_expr(st, job.op, args[0], List[Int](), job.label.copy(), job.binder)
                elif job.atom >= 0:
                    row = _finish_author_spine(st, job.atom, args)
                elif job.op == _OP_APPLY:
                    var rest = List[Int]()
                    rest.extend(args[1:])
                    row = _build_expr(st, job.op, args[0], rest, String(), -1)
                elif job.op == _OP_NOT:
                    row = _build_expr(st, job.op, args[0], List[Int](), job.label.copy(), -1)
                else:
                    row = _build_expr(st, job.op, args[0], [args[1]], job.label.copy(), -1)
                _remember_author(st, a, job, row)
                values.append(row)
                continue
            var view = st.engine.w[].view()
            var loose = Int(view.node_loose(NodeId(job.node)))
            job.closed = loose == 0
            job.key = String(job.node)
            var known: Optional[Int]
            if job.closed:
                known = a.terms.get(Int(job.node))
            else:
                for i in range(max(0, len(a.binders) - loose), len(a.binders)):
                    job.key += String(":", a.binders[i])
                known = a.open_terms.get(job.key)
            if known:
                values.append(known.value())
                continue
            st.fmt_charge(1)
            var core = view.core()
            var h = view.node_head(NodeId(job.node))
            var cls = view.head_class(h)
            var kids = List[NodeId]()
            view.children(NodeId(job.node), kids)
            var row = -1
            var inputs = List[UInt32]()
            var binder_type = NONE
            var binder_body = NONE
            if job.node == core.true_ or job.node == core.false_:
                row = _atom_row(st, job.node, String("True") if job.node == core.true_ else String("False"), -1)
            elif cls == K_BOUND:
                var i = Int(view.node_payload(NodeId(job.node)))
                if i >= len(a.binders):
                    raise LibError(LibErrorKind.KERNEL, "a stored statement with a loose bound variable")
                row = a.binders[len(a.binders) - 1 - i]
            elif cls == K_LAMBDA:
                binder_type = kids[0].index
                binder_body = kids[1].index
                job.op = _OP_LAMBDA
                job.label = "λ"
            elif cls == K_APPLY:
                job.op = _OP_APPLY
                for k in kids:
                    inputs.append(k.index)
            elif cls == K_CONSTANT:
                var types = 0
                while types < len(kids) and (view.head_class(view.node_head(kids[types])) == K_TVAR
                                             or view.head_class(view.node_head(kids[types])) == K_TYPE_CONSTRUCTOR):
                    types += 1
                var terms = len(kids) - types
                var op = _connective(st, h.index)
                var spine = False
                if op == _OP_FORALL or op == _OP_EXISTS:
                    if terms == 1 and view.head_class(view.node_head(kids[types])) == K_LAMBDA:
                        var lam_kids = List[NodeId]()
                        view.children(kids[types], lam_kids)
                        binder_type = lam_kids[0].index
                        binder_body = lam_kids[1].index
                        job.op = op
                        job.label = String("∀") if op == _OP_FORALL else String("∃")
                    else:
                        spine = True
                elif op == _OP_NOT and terms == 1:
                    job.op = op
                    job.label = "¬"
                    inputs.append(kids[types].index)
                elif op >= 0 and op != _OP_NOT and terms == 2:
                    job.op = op
                    job.label = _op_label(op)
                    inputs.append(kids[types].index)
                    inputs.append(kids[types + 1].index)
                else:
                    spine = True
                if spine:
                    var type_args = List[UInt64]()
                    for i in range(types):
                        type_args.append(UInt64(kids[i].index))
                    var instance = UInt32(st.engine.instance(UInt64(h.index), Span(type_args), st.work))
                    job.atom = _atom_row(st, instance, _head_label(view, h), -1)
                    for i in range(types, len(kids)):
                        inputs.append(kids[i].index)
            elif cls == K_LITERAL:
                var read = st.engine.literal_read(UInt64(job.node), st.work)
                if not read:
                    a.unsupported = True
                    raise LibError.from_kind(ErrorKind.UNSUPPORTED, "UNSUPPORTED: a stored literal whose value the session cannot read")
                row = _atom_row(st, job.node, String(read.value().value))
            else:
                a.unsupported = True
                raise LibError.from_kind(ErrorKind.UNSUPPORTED, "UNSUPPORTED: a stored term the session cannot author (a let or a free local)")
            if row >= 0:
                _remember_author(st, a, job, row)
                values.append(row)
                continue
            if binder_type != NONE:
                job.binder = _author_binder(st, a, binder_type)
                a.binders.append(job.binder)
                inputs.append(binder_body)
            job.base = len(values)
            job.after = True
            jobs.append(job^)
            for i in range(len(inputs) - 1, -1, -1):
                jobs.append(_AuthorJob(inputs[i]))
    except e:
        a.binders.resize(initial_binders, 0)
        a.frames.resize(initial_frames, 0)
        raise e^
    return values[0]


def _finish_author_spine(mut st: _DagState, atom: Int, args: List[Int]) raises LibError -> Int:
    var instance = st.syntax[atom].node
    if len(args) == 0:
        return atom
    var takes = 0
    var t = _node_type(st, instance)
    # The instance and its type may be rows the engine made since `view` was read (a constant at a new type
    # instance): read them through the writer's current view.
    var view = st.engine.w[].view()
    var arrow = view.core().arrow
    while view.node_head(NodeId(t)).index == arrow:
        st.fmt_charge(1)
        takes += 1
        t = view.child(NodeId(t), 1).index
    if takes < 1 or len(args) <= takes:
        return _build_expr(st, _OP_APPLY, atom, args, String(), -1)
    # More operands than the binary constant takes: c(a₁, c(a₂, … c(aₙ₋₁, aₙ))).
    var acc = args[len(args) - 1]
    for i in range(len(args) - 2, -1, -1):
        acc = _build_expr(st, _OP_APPLY, atom, [args[i], acc], String(), -1)
    return acc


def _head_label(view: DagView, h: HeadId) raises LibError -> String:
    # A head's name as authored: without the engine's `const:` and `type:` prefixes (a class predicate keeps `class.`).
    var name = _pool_string(view, view.head(h).name)
    if name.startswith("const:"):
        return String(name[byte=6:])
    if name.startswith("type:"):
        return String(name[byte=5:])
    return name^


def _connective(st: _DagState, head: UInt32) -> Int:
    # The authored operation of a core connective's head, or -1.
    var names: List[String] = ["=", "Data.Bool./\\", "Data.Bool.\\/", "Data.Bool.==>", "Data.Bool.~", "Data.Bool.!",
                               "Data.Bool.?", "core.iff"]
    var ops: List[Int] = [_OP_EQ, _OP_AND, _OP_OR, _OP_IMP, _OP_NOT, _OP_FORALL, _OP_EXISTS, _OP_IFF]
    for i in range(len(names)):
        var h = st.core_heads.get(names[i])
        if h and UInt32(h.value()) == head:
            return ops[i]
    return -1


def _op_label(op: Int) -> String:
    if op == _OP_EQ:
        return String("=")
    if op == _OP_AND:
        return String("∧")
    if op == _OP_OR:
        return String("∨")
    if op == _OP_IFF:
        return String("↔")
    return String("→")


def _snapshot_decl(mut st: _DagState, name: String, what: StaticString) raises LibError -> UInt32:
    # `_prefix_fact` with its refusals typed: `UNSUPPORTED` for a name the snapshot gives a fact it could not resolve
    # (checked after its resolved names, as `_prefix_fact` checks them), `NO_MATCH` for no fact of the name, else the
    # failure's kind.
    if st.source:
        ref source = st.source.value()
        if name not in source._aliases:
            var why = source._unresolved.get(name)
            if why:
                raise LibError(LibErrorKind.UNSUPPORTED, String(what, "UNSUPPORTED: ", name, " ", why.value()))
    var d: UInt32
    try:
        d = _prefix_fact(st, name)
    except e:
        raise _failed(st, e, String(what, e))
    if d == NONE:
        raise LibError(LibErrorKind.NO_MATCH,
                       String(what, "NO_MATCH: no axiom, theorem or definition named ", name, " in the snapshot"))
    return d


def _prefix_fact(mut st: _DagState, name: String) raises LibError -> UInt32:
    # The snapshot's axiom, theorem or definition of the name, or NONE: a name the snapshot gives one first, then the
    # declarations' names, whose index is read once per session (one unit per declaration) and looked up in place,
    # then the declarations the session imported statement-only (`_imported_fact`).
    if st.source:
        # A further name the snapshot gives a fact (a library's theorem name) is its declaration's, before any
        # declaration name: a later declaration of that name cannot capture it.
        ref source = st.source.value()
        var aliased = source._aliases.get(name)
        if aliased:
            return aliased.value()
        var why = source._unresolved.get(name)
        if why:
            raise LibError.from_kind(ErrorKind.UNSUPPORTED, String("UNSUPPORTED: ", name, " ", why.value()))
    if not st.prefix_facts:
        st.prefix_facts = Optional(_prefix_fact_index(st))
    var found = st.prefix_facts.value().get(name)
    if found:
        return found.value()
    return _imported_fact(st, name)


def _imported_fact(mut st: _DagState, name: String) raises LibError -> UInt32:
    # The axiom, theorem or definition of the name among the declarations the session imported statement-only
    # (`import_theorem(s)`: the layer's stand-ins, providers and signature closure), the latest of the name; NONE when
    # there is none. The index is built once per change of the import tables, one unit per import, and looked up in
    # place.
    if not st.import_names:
        st.fmt_charge(UInt64(len(st.tables.import_version)) + 1)
        var view = st.ws[][].view()
        var index = Dict[String, UInt32]()
        for item in st.tables.import_version.items():
            var d = UInt32(item.key)
            var k = view.decl_kind(DeclId(d))
            if not (k == DECL_AXIOM or k == DECL_PROVEN or k == DECL_DEFINITION):
                continue
            var key = _pool_string(view, PoolId(view.decl_operand(DeclId(d), 0)))
            var known = index.get(key)
            if not known or d > known.value():
                index[key] = d
        st.import_names = Optional(index^)
    var found = st.import_names.value().get(name)
    return found.value() if found else UInt32(NONE)


def _prefix_fact_index(mut st: _DagState) raises LibError -> Dict[String, UInt32]:
    # The snapshot's axioms, theorems and definitions above the core by name (operand 0), one unit per declaration. A
    # later declaration of a name shadows an earlier one.
    var view = st.ws[][].view()
    var first = Int(view.counts_at(st.core_end)[T_DECL])
    var end = Int(view.counts_at(st.snapshot_seq)[T_DECL])
    st.fmt_charge(UInt64(end - first) + 1)
    var index = Dict[String, UInt32]()
    for d in range(first, end):
        var k = view.decl_kind(DeclId(UInt32(d)))
        if k == DECL_AXIOM or k == DECL_PROVEN or k == DECL_DEFINITION:
            index[_pool_string(view, PoolId(view.decl_operand(DeclId(UInt32(d)), 0)))] = UInt32(d)
    return index^


def _read_statement(mut st: _DagState, decl: UInt32) raises LibError -> UInt32:
    # An axiom's or a theorem's statement in the current signature: its axiom row's conclusion; its stored operand 1
    # for a keyed axiom (its type variables renamed, operand 2 > 0), which has no plain axiom row.
    var view = st.engine.w[].view()
    if view.decl_kind(DeclId(decl)) == DECL_AXIOM and view.decl_operand(DeclId(decl), 2) > 0:
        return view.decl_operand(DeclId(decl), 1)
    var row = UInt32(st.engine.nd_row(RULE_AXIOM, [UInt64(decl), 0], st.work))
    return _conclusion(st, row)


def _author_statement_row(state: ArcPointer[_DagState], node: UInt32, fallback_row: Int) raises LibError -> Int:
    """Re-author a closed proposition node with canonical connective/quantifier syntax, falling back on unsupported forms."""
    ref st = state[]
    var marks = _start(st)
    var a = _Author(NONE)
    try:
        a = _Author(_base_context(st))
        var row = _author_term(st, a, node)
        _settle(st)
        return row
    except e:
        _rollback(st, marks)
        if a.unsupported:
            return fallback_row
        raise _failed(st, e, String("authoring the replayed statement: ", e))


def _ensure_authored(state: ArcPointer[_DagState], decl: UInt32, part: UInt32) raises LibError:
    # A snapshot's axiom, theorem or definition (its equation), or one the session imported statement-only
    # (`import_theorem(s)`: a stand-in or a provider of the layer), has no authored statement until one is needed: it
    # is authored from its stored statement, as an operation of its own (G9), and registered. A rollback that drops
    # its rows drops the entry with them (the tables' restore), and the next use authors it again; the fact itself
    # stays valid (G6). The session's own declarations carry the rows they were authored with.
    ref st = state[]
    if _fact_key(decl, part) in st.tables.fact_rows or part != 0:
        return
    var k: UInt8
    try:
        var view = st.ws[][].view()
        var snapshot_decl = decl < view.counts_at(st.snapshot_seq)[T_DECL]
        if decl < view.counts_at(st.core_end)[T_DECL] or not (snapshot_decl or Int(decl) in st.tables.import_version):
            return
        k = view.decl_kind(DeclId(decl))
        if k != DECL_AXIOM and k != DECL_PROVEN and k != DECL_DEFINITION:
            return
    except e:
        raise _kernel_error("reading the snapshot: ", e)
    var marks = _start(st)
    var a = _Author(NONE)
    try:
        # The statement as the session's rows conclude it, read in the current signature (Definition Q-9): a
        # definition's equation `c = t` is its defining row's conclusion, an axiom's or a theorem's its axiom row's,
        # so a statement stored before a later ACU declaration or literal kind is authored as it now reads. A keyed
        # axiom (its type variables renamed) has no plain axiom row: its stored operand 1 is authored.
        var statement: UInt32
        if k == DECL_DEFINITION:
            statement = _conclusion(st, UInt32(st.engine.nd_row(RULE_DEFINE_CONST, [UInt64(decl), 0], st.work)))
        else:
            statement = _read_statement(st, decl)
        a = _Author(_base_context(st))
        var row = _author_term(st, a, statement)
        _settle(st)
        st.tables.fact_rows[_fact_key(decl, part)] = row
    except e:
        _rollback(st, marks)
        var kind = LibErrorKind.UNSUPPORTED if a.unsupported else _failure(st, e)
        raise _failed(st, e, String("authoring the snapshot's statement: ", e), kind)


def _evidence_signature(view: DagCheckView, theory: TheoryId) raises LibError -> UInt32:
    # The checked core prefix predates its root and has no SIGNATURE answers.
    if theory.index <= view.core().root:
        return view.core().root
    var signature = view.signature_of(theory.index)
    if signature == NONE:
        raise LibError(LibErrorKind.KERNEL, "an evidence signature has not been checked")
    return signature
