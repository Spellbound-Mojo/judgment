"""The bridge-rule expansion generator of the bridge-rule gate (KC1.14; sequents page, Definition Q-13).

`br_expand` reads one proof row through the checker's read interface
(`CheckView`: a `DagCheckView` over a `termbank.dag` bank, or a test bank)
and writes its
expansion as a `br_format.Macro`: the bounded list of rule instances of the
deduction page that derives the row's unified judgment `E(s) ⊩ φ`
(Definition Q-18) from its premises' judgments. It is untrusted. The
independent reference checker judges every instance, the final judgment,
the records and the bound, so a wrong expansion is reported, never
accepted. Only the bridge-rule gate and its tests compile it.

It reads the bank only. Terms it needs that the bank may not hold, such as
motives, applications of fresh locals and instantiated propositions, are
fresh raw nodes of the macro, in the bank's node encoding. The reference
certifies and normalizes them, and nothing here claims canonical form.
Claims are the expected judgments, compared only.
"""
from std.collections import Dict

from termbank.dag import DECL_AXIOM, DECL_PROVEN, DECL_SPECIFICATION, T_PROOF

from ..checker_base import DEP_LOCAL, Ref, dep_id, dep_tag
from ..checker_view import CheckView
from ..checker_scratch import Scratch, ScratchLimits
from ..checker_terms import precedes
from .br_format import (
    BR_FALSE_E, BR_FORALL_E, BR_FORALL_I, BR_HYP, BR_IMP_E, BR_IMP_I, BR_INST_TYPE, BR_OF_CLASS, BR_REFL, BR_SUBST,
    BR_SYM, BR_TRANS, BR_TRANSPORT, BR_TRUE_I, BR_USE, BR_WEAK_E, BR_XI, BR_CONG, CASE_ABS, CASE_ABS_FALSE,
    CASE_ABS_TRUE, CASE_APP, CASE_APP_FALSE, CASE_APP_TRUE, CASE_ASSUME, CASE_DEDUCT, CASE_EQ_MP, CASE_EQ_MP_FALSE,
    CASE_EQ_MP_TRUE, CASE_INST, CASE_LIFT, CASE_OF_CLASS, CASE_PROVE_HYP, CASE_REFL, CASE_SUBST, CASE_SYM,
    CASE_SYM_FALSE, CASE_SYM_TRUE, CASE_TRANS, CASE_TRANS_FALSE, CASE_TRANS_TRUE, CASE_USE, Claim, ENTRY_HYP,
    ENTRY_LOCAL, EntryRef, JRef, J_ROW, J_STEP, LocalRef, Macro, REF_BANK, REF_FRESH, REF_LOCAL, RawNode, Step,
    TermRef,
)

comptime _KIND_OF_CLASS: UInt8 = 0x17
comptime _KIND_INSTANCE: UInt8 = 0x18
comptime _KIND_CLASS_RELATION: UInt8 = 0x19
comptime _KIND_THM: UInt8 = 0x11


struct _Gen[V: CheckView & Deinitable](Movable):
    # The macro under construction, with the bank it reads.
    var view: Self.V
    var m: Macro
    var local_h: UInt32
    var app_h: UInt32
    var lam_h: UInt32
    var bvar_h: UInt32
    var eq_h: UInt32
    var imp_h: UInt32
    var forall_h: UInt32
    var arrow_h: UInt32
    var tvar_h: UInt32
    var prop: UInt32
    var true_: UInt32
    var false_: UInt32
    var propext: UInt32

    def __init__(out self, view: Self.V, seq: UInt64, line: UInt8) raises:
        self.view = view.copy()
        self.m = Macro(seq, line)
        var core = view.core()
        self.local_h = core.local
        self.app_h = core.app
        self.lam_h = core.lam
        self.bvar_h = core.bvar
        self.eq_h = core.eq
        self.imp_h = core.imp
        self.forall_h = core.forall_
        self.arrow_h = core.arrow
        self.tvar_h = core.tvar
        self.prop = core.prop
        self.true_ = core.true_
        self.false_ = core.false_
        self.propext = core.propext

    def take(deinit self) -> Macro:
        return self.m^

    # ------------------------------------------------------------------------- fresh nodes

    def node(mut self, head: UInt32, payload: UInt64, var children: List[TermRef]) -> TermRef:
        self.m.fresh_nodes.append(RawNode(head, payload, children^))
        return TermRef.fresh(len(self.m.fresh_nodes) - 1)

    def app(mut self, f: TermRef, x: TermRef) -> TermRef:
        return self.node(self.app_h, 0, [f, x])

    def eq(mut self, ty: TermRef, a: TermRef, b: TermRef) -> TermRef:
        return self.node(self.eq_h, 0, [ty, a, b])

    def imp(mut self, a: TermRef, b: TermRef) -> TermRef:
        return self.node(self.imp_h, 0, [a, b])

    def lam(mut self, ty: TermRef, body: TermRef) -> TermRef:
        return self.node(self.lam_h, 0, [ty, body])

    def bvar(mut self, i: Int) -> TermRef:
        return self.node(self.bvar_h, UInt64(i), List[TermRef]())

    def forall(mut self, ty: TermRef, body: TermRef) -> TermRef:
        # forall[τ](λ:τ. body).
        var l = self.lam(ty, body)
        return self.node(self.forall_h, 0, [ty, l])

    def arrow(mut self, a: TermRef, b: TermRef) -> TermRef:
        return self.node(self.arrow_h, 0, [a, b])

    def fresh_local(mut self, ty: TermRef) -> LocalRef:
        self.m.fresh_locals.append(ty)
        return LocalRef(REF_FRESH, UInt32(len(self.m.fresh_locals) - 1))

    def local_term(mut self, l: LocalRef) raises -> TermRef:
        # The local as a term: a fresh local by reference (REF_LOCAL), a bank local as the local head with its row.
        if l.kind == REF_FRESH:
            return TermRef(REF_LOCAL, l.index)
        return self.node(self.local_h, UInt64(l.index), List[TermRef]())

    # ------------------------------------------------------------------------- steps

    def step(mut self, rule: UInt8, var premises: List[JRef], var terms: List[TermRef], var entries: List[EntryRef],
             var decls: List[UInt32], var claim_entries: List[EntryRef], conclusion: TermRef) -> JRef:
        self.m.steps.append(Step(rule, premises^, terms^, entries^, decls^, Claim(claim_entries^, conclusion)))
        return JRef(J_STEP, UInt64(len(self.m.steps) - 1))

    def weak(mut self, p: JRef, target: List[EntryRef], conclusion: TermRef) -> JRef:
        return self.step(BR_WEAK_E, [p], List[TermRef](), target.copy(), List[UInt32](), target.copy(), conclusion)


# ----------------------------------------------------------------------------- entry sets


def _same(a: EntryRef, b: EntryRef) -> Bool:
    if a.kind != b.kind:
        return False
    if a.kind == ENTRY_LOCAL:
        return a.local.kind == b.local.kind and a.local.index == b.local.index
    return a.prop.kind == b.prop.kind and a.prop.index == b.prop.index


def _has(es: List[EntryRef], e: EntryRef) -> Bool:
    for x in es:
        if _same(x, e):
            return True
    return False


def _with(es: List[EntryRef], e: EntryRef) -> List[EntryRef]:
    var out = es.copy()
    if not _has(es, e):
        out.append(e)
    return out^


def _without(es: List[EntryRef], e: EntryRef) -> List[EntryRef]:
    var out = List[EntryRef]()
    for x in es:
        if not _same(x, e):
            out.append(x)
    return out^


def _bank_local(id: UInt32) -> EntryRef:
    return EntryRef.of_local(LocalRef(REF_BANK, id))


def _bank_hyp(n: UInt32) -> EntryRef:
    return EntryRef.of_hyp(TermRef.bank(n))


def _locals[V: CheckView & Deinitable](view: V, deps: UInt32) raises -> List[UInt32]:
    # The free locals of a dependency set, in increasing LocalId.
    var out = List[UInt32]()
    for i in range(view.dset_count(deps)):
        var item = view.dset_item(deps, i)
        if dep_tag(item) == DEP_LOCAL:
            out.append(dep_id(item))
    return out^


def _entries[V: CheckView & Deinitable](view: V, p: UInt32) raises -> List[EntryRef]:
    # E of a row: its free locals and its hypothesis set (Definition Q-18). A natural-deduction premise cited by a
    # sequent rule is closed (Definition LC-21(2)): no hypothesis set, no local.
    var out = List[EntryRef]()
    for l in _locals(view, view.proof_deps(p)):
        out.append(_bank_local(l))
    var hyps = view.proof_hyps(p)
    for i in range(view.hset_count(hyps)):
        out.append(_bank_hyp(view.hset_item(hyps, i)))
    return out^


def _row_ref(p: UInt32) -> JRef:
    return JRef(J_ROW, UInt64(p))


def _conclusion[V: CheckView & Deinitable](view: V, p: UInt32) raises -> UInt32:
    return view.proof_conclusion(p)


def _op[V: CheckView & Deinitable](view: V, pid: UInt32, i: Int) raises -> UInt32:
    return view.proof_op(pid, UInt32(i))


def _child[V: CheckView & Deinitable](view: V, n: UInt32, i: Int) raises -> UInt32:
    return view.node_child(n, UInt32(i))


# ----------------------------------------------------------------------------- the expansion


def br_expand[V: CheckView & Deinitable](view: V, seq: UInt64) raises -> Optional[Macro]:
    """Expand one proof row of a sequent rule or a declaration kind (Definition Q-13).

    Parameters:
        V: The read interface's implementation.

    Args:
        view: The bank, through the checker's read interface (a `DagCheckView` over a `termbank.dag` bank).
        seq: The row's sequence number.

    Returns:
        Its macro, or `None` for a row that is not a proof row of a kind below 0x40 (a natural-deduction row is its
        own derivation).

    Raises:
        Error: When the row is malformed for its kind; what the view raises.
    """
    var where = view.locate(seq)
    if Int(where >> 32) != T_PROOF:
        return None
    var pid = UInt32(where & 0xFFFF_FFFF)
    var k = view.proof_rule(pid)
    if k >= 0x40:
        return None
    var phi = TermRef.bank(view.proof_conclusion(pid))
    var e = _entries(view, pid)
    var core = view.core()

    # refl, betaConv, assume.
    if k == 0x00 or k == 0x05:
        var g = _Gen[V](view, seq, CASE_REFL)
        _ = g.step(BR_REFL, List[JRef](), [TermRef.bank(_op(view, pid, 0))], e.copy(), List[UInt32](), e.copy(), phi)
        return g^.take()
    if k == 0x06:
        var g = _Gen[V](view, seq, CASE_ASSUME)
        _ = g.step(BR_HYP, List[JRef](), [phi], e.copy(), List[UInt32](), e.copy(), phi)
        return g^.take()
    # sym.
    if k == 0x01:
        var p1 = _op(view, pid, 0)
        var c1 = _conclusion(view, p1)
        if c1 == core.true_:
            var g = _Gen[V](view, seq, CASE_SYM_TRUE)
            _ = g.step(BR_TRUE_I, List[JRef](), List[TermRef](), e.copy(), List[UInt32](), e.copy(), phi)
            return g^.take()
        if c1 == core.false_:
            return _false_core(view, seq, CASE_SYM_FALSE, p1, e, phi)
        var g = _Gen[V](view, seq, CASE_SYM)
        var w = g.weak(_row_ref(p1), e, TermRef.bank(c1))
        _ = g.step(BR_SYM, [w], List[TermRef](), List[EntryRef](), List[UInt32](), e.copy(), phi)
        return g^.take()
    # trans, appThm, eqMp: two premises.
    if k == 0x02 or k == 0x03 or k == 0x07:
        var p1 = _op(view, pid, 0)
        var p2 = _op(view, pid, 1)
        var c1 = _conclusion(view, p1)
        var c2 = _conclusion(view, p2)
        if k == 0x02:
            if c1 == core.false_:
                return _false_core(view, seq, CASE_TRANS_FALSE, p1, e, phi)
            if c2 == core.false_:
                return _false_core(view, seq, CASE_TRANS_FALSE, p2, e, phi)
            if c1 == core.true_ or c2 == core.true_:
                var g = _Gen[V](view, seq, CASE_TRANS_TRUE)
                var other = p2 if c1 == core.true_ else p1
                _ = g.weak(_row_ref(other), e, phi)
                return g^.take()
            var g = _Gen[V](view, seq, CASE_TRANS)
            var w1 = g.weak(_row_ref(p1), e, TermRef.bank(c1))
            var w2 = g.weak(_row_ref(p2), e, TermRef.bank(c2))
            _ = g.step(BR_TRANS, [w1, w2], List[TermRef](), List[EntryRef](), List[UInt32](), e.copy(), phi)
            return g^.take()
        if k == 0x03:
            if c2 == core.false_:
                return _false_core(view, seq, CASE_APP_FALSE, p2, e, phi)
            if c2 == core.true_:
                # W(o1); (Refl) at N(f(x)); (Subst) with P = λh:σ→τ. eq[τ](f(x), h(x)).
                var g = _Gen[V](view, seq, CASE_APP_TRUE)
                var ty = _child(view, c1, 0)
                var tau = TermRef.bank(_child(view, ty, 1))
                var f = TermRef.bank(_child(view, c1, 1))
                var x = TermRef.bank(_op(view, pid, 3))
                var w1 = g.weak(_row_ref(p1), e, TermRef.bank(c1))
                var fx = g.app(f, x)
                var refl = g.step(BR_REFL, List[JRef](), [fx], e.copy(), List[UInt32](), e.copy(), g.eq(tau, fx, fx))
                var hx = g.app(g.bvar(0), x)
                var motive = g.lam(TermRef.bank(ty), g.eq(tau, fx, hx))
                _ = g.step(BR_SUBST, [w1, refl], [motive], List[EntryRef](), List[UInt32](), e.copy(), phi)
                return g^.take()
            var g = _Gen[V](view, seq, CASE_APP)
            var w1 = g.weak(_row_ref(p1), e, TermRef.bank(c1))
            var w2 = g.weak(_row_ref(p2), e, TermRef.bank(c2))
            _ = g.step(BR_CONG, [w1, w2], List[TermRef](), List[EntryRef](), List[UInt32](), e.copy(), phi)
            return g^.take()
        # eqMp.
        if c1 == core.false_:
            return _false_core(view, seq, CASE_EQ_MP_FALSE, p1, e, phi)
        if c1 == core.true_:
            var g = _Gen[V](view, seq, CASE_EQ_MP_TRUE)
            _ = g.weak(_row_ref(p2), e, phi)
            return g^.take()
        var g = _Gen[V](view, seq, CASE_EQ_MP)
        var w1 = g.weak(_row_ref(p1), e, TermRef.bank(c1))
        var w2 = g.weak(_row_ref(p2), e, TermRef.bank(c2))
        var ident = g.lam(TermRef.bank(core.prop), g.bvar(0))
        _ = g.step(BR_SUBST, [w1, w2], [ident], List[EntryRef](), List[UInt32](), e.copy(), phi)
        return g^.take()
    # absThm.
    if k == 0x04:
        return _abs_thm(view, seq, pid, e, phi)
    # deductAntisym.
    if k == 0x08:
        var p1 = _op(view, pid, 0)
        var p2 = _op(view, pid, 1)
        var a = TermRef.bank(_conclusion(view, p1))
        var b = TermRef.bank(_conclusion(view, p2))
        var g = _Gen[V](view, seq, CASE_DEDUCT)
        var ea = _bank_hyp(a.index)
        var eb = _bank_hyp(b.index)
        var ab = g.imp(a, b)
        var ba = g.imp(b, a)
        var w2 = g.weak(_row_ref(p2), _with(e, ea), b)
        var i_ab = g.step(BR_IMP_I, [w2], [a], List[EntryRef](), List[UInt32](), _without(_with(e, ea), ea), ab)
        if _has(e, ea):
            i_ab = g.weak(i_ab, e, ab)
        var w1 = g.weak(_row_ref(p1), _with(e, eb), a)
        var i_ba = g.step(BR_IMP_I, [w1], [b], List[EntryRef](), List[UInt32](), _without(_with(e, eb), eb), ba)
        if _has(e, eb):
            i_ba = g.weak(i_ba, e, ba)
        var eq_ab = g.eq(TermRef.bank(core.prop), a, b)
        var stmt = g.imp(ab, g.imp(ba, eq_ab))
        var u = g.step(BR_USE, List[JRef](), [a, b], e.copy(), [core.propext, 0, 0], e.copy(), stmt)
        var u1 = g.step(BR_IMP_E, [u, i_ab], List[TermRef](), List[EntryRef](), List[UInt32](), e.copy(), g.imp(ba, eq_ab))
        _ = g.step(BR_IMP_E, [u1, i_ba], List[TermRef](), List[EntryRef](), List[UInt32](), e.copy(), phi)
        return g^.take()
    # proveHyp.
    if k == 0x09:
        var p1 = _op(view, pid, 0)
        var p2 = _op(view, pid, 1)
        var a = TermRef.bank(_conclusion(view, p1))
        var ea = _bank_hyp(a.index)
        var g = _Gen[V](view, seq, CASE_PROVE_HYP)
        if _has(e, ea):
            _ = g.weak(_row_ref(p2), e, phi)
            return g^.take()
        var w1 = g.weak(_row_ref(p1), e, a)
        var w2 = g.weak(_row_ref(p2), _with(e, ea), phi)
        var ab = g.imp(a, phi)
        var ii = g.step(BR_IMP_I, [w2], [a], List[EntryRef](), List[UInt32](), e.copy(), ab)
        _ = g.step(BR_IMP_E, [ii, w1], List[TermRef](), List[EntryRef](), List[UInt32](), e.copy(), phi)
        return g^.take()
    # subst (inst).
    if k == 0x0A:
        return _inst(view, seq, pid, e, phi)
    # LIFT.
    if k == 0x20:
        var p1 = _op(view, pid, 0)
        var g = _Gen[V](view, seq, CASE_LIFT)
        var images = List[TermRef]()
        for l in _locals(view, view.proof_deps(p1)):
            images.append(g.local_term(LocalRef(REF_BANK, l)))
        _ = g.step(BR_TRANSPORT, [_row_ref(p1)], images^, e.copy(), List[UInt32](), e.copy(), phi)
        return g^.take()
    # ofClass.
    if k == _KIND_OF_CLASS:
        var g = _Gen[V](view, seq, CASE_OF_CLASS)
        _ = g.step(BR_OF_CLASS, List[JRef](), [TermRef.bank(_op(view, pid, 0))], e.copy(), [_op(view, pid, 1)], e.copy(), phi)
        return g^.take()
    # The declaration kinds read as `use` (Definition Q-17), and `thm`.
    if k == 0x10 or k == _KIND_THM or (k >= 0x12 and k <= 0x19):
        var d: UInt32
        var part: UInt32
        if k == _KIND_THM:
            d = _op(view, pid, 1)
            part = 0
        else:
            d = _op(view, pid, 0)
            part = _op(view, pid, 1)
        if k == _KIND_INSTANCE:
            # use of the instance's witness: operand 3 + k of `D*T;DD`.
            var n = Int(view.decl_operand(d, 1))
            d = view.decl_operand(d, UInt32(3 + n))
            part = 0
        elif k == _KIND_CLASS_RELATION:
            d = view.decl_operand(d, 2)
            part = 0
        return _use(view, seq, pid, e, phi, d, part)
    raise Error(String("br_expand: no expansion for kind ", Int(k)))


def _false_core[V: CheckView & Deinitable](view: V, seq: UInt64, line: UInt8, p: UInt32, e: List[EntryRef], phi: TermRef) raises -> Macro:
    # W of the False premise, then (⊥E) at φ.
    var g = _Gen[V](view, seq, line)
    var w = g.weak(_row_ref(p), e, TermRef.bank(g.false_))
    _ = g.step(BR_FALSE_E, [w], [phi], List[EntryRef](), List[UInt32](), e.copy(), phi)
    return g^.take()


def _abs_thm[V: CheckView & Deinitable](view: V, seq: UInt64, pid: UInt32, e: List[EntryRef], phi: TermRef) raises -> Macro:
    var core = view.core()
    var v = _op(view, pid, 0)
    var p1 = _op(view, pid, 1)
    var c1 = _conclusion(view, p1)
    var ev = _bank_local(v)
    var retained = _has(e, ev)
    if c1 == core.true_:
        var g = _Gen[V](view, seq, CASE_ABS_TRUE)
        var u = TermRef.bank(_child(view, phi.index, 1))
        _ = g.step(BR_REFL, List[JRef](), [u], e.copy(), List[UInt32](), e.copy(), phi)
        return g^.take()
    if c1 != core.false_:
        var g = _Gen[V](view, seq, CASE_ABS)
        var with_v = _with(e, ev)
        var w = g.weak(_row_ref(p1), with_v, TermRef.bank(c1))
        var x = g.step(BR_XI, [w], List[TermRef](), [ev], List[UInt32](), _without(with_v, ev), phi)
        if retained:
            _ = g.weak(x, e, phi)
        return g^.take()
    # False: φ = Eq(F, G) at τ_v → σ. W into E ∪ {p, q, v}; (⊥E) at p(v) = q(v); (ξ) at v; (∀I) at q, then p;
    # (∀E) with F, then G (Theorem Q-28).
    var g = _Gen[V](view, seq, CASE_ABS_FALSE)
    var fun = TermRef.bank(_child(view, phi.index, 0))
    var sigma = TermRef.bank(_child(view, fun.index, 1))
    var tau_v = TermRef.bank(view.local_type(v))
    var f_side = TermRef.bank(_child(view, phi.index, 1))
    var g_side = TermRef.bank(_child(view, phi.index, 2))
    var p = g.fresh_local(fun)
    var q = g.fresh_local(fun)
    var ep = EntryRef.of_local(p)
    var eq_ = EntryRef.of_local(q)
    var base = _without(e, ev)
    var t0 = _with(_with(_with(base, ep), eq_), ev)
    var w = g.weak(_row_ref(p1), t0, TermRef.bank(core.false_))
    var vt = g.local_term(LocalRef(REF_BANK, v))
    var pv = g.app(g.local_term(p), vt)
    var qv = g.app(g.local_term(q), vt)
    var fe = g.step(BR_FALSE_E, [w], [g.eq(sigma, pv, qv)], List[EntryRef](), List[UInt32](), t0.copy(), g.eq(sigma, pv, qv))
    # λx. p x = λx. q x.
    var px = g.app(g.local_term(p), g.bvar(0))
    var qx = g.app(g.local_term(q), g.bvar(0))
    var lam_eq = g.eq(fun, g.lam(tau_v, px), g.lam(tau_v, qx))
    var t1 = _without(t0, ev)
    var xi = g.step(BR_XI, [fe], List[TermRef](), [ev], List[UInt32](), t1.copy(), lam_eq)
    # ∀q. λx. p x = λx. #1 x, then ∀p ∀q. λx. #2 x = λx. #1 x.
    var p_in = g.app(g.local_term(p), g.bvar(0))
    var q1 = g.app(g.bvar(1), g.bvar(0))
    var all_q = g.forall(fun, g.eq(fun, g.lam(tau_v, p_in), g.lam(tau_v, q1)))
    var t2 = _without(t1, eq_)
    var fq = g.step(BR_FORALL_I, [xi], List[TermRef](), [eq_], List[UInt32](), t2.copy(), all_q)
    var p2 = g.app(g.bvar(2), g.bvar(0))
    var q2 = g.app(g.bvar(1), g.bvar(0))
    var all_pq = g.forall(fun, g.forall(fun, g.eq(fun, g.lam(tau_v, p2), g.lam(tau_v, q2))))
    var fp = g.step(BR_FORALL_I, [fq], List[TermRef](), [ep], List[UInt32](), base.copy(), all_pq)
    # ∀E with F: ∀q. λx. F x = λx. q x; then with G: λx. F x = λx. G x, which is φ after β.
    var fx = g.app(f_side, g.bvar(0))
    var q1b = g.app(g.bvar(1), g.bvar(0))
    var all_q_f = g.forall(fun, g.eq(fun, g.lam(tau_v, fx), g.lam(tau_v, q1b)))
    var e1 = g.step(BR_FORALL_E, [fp], [f_side], List[EntryRef](), List[UInt32](), base.copy(), all_q_f)
    var e2 = g.step(BR_FORALL_E, [e1], [g_side], List[EntryRef](), List[UInt32](), base.copy(), phi)
    if retained:
        _ = g.weak(e2, e, phi)
    return g^.take()


def _inst[V: CheckView & Deinitable](view: V, seq: UInt64, pid: UInt32, e: List[EntryRef], phi: TermRef) raises -> Macro:
    # `J*TT;*LR;`: the premise, θ as pairs, μ as pairs.
    var p1 = _op(view, pid, 0)
    var nt = Int(_op(view, pid, 1))
    var theta = List[UInt32]()
    for i in range(2 * nt):
        theta.append(_op(view, pid, 2 + i))
    var at = 2 + 2 * nt
    var nm = Int(_op(view, pid, at))
    var mu = Dict[Int, UInt32]()
    for i in range(nm):
        mu[Int(_op(view, pid, at + 1 + 2 * i))] = _op(view, pid, at + 2 + 2 * i)
    var v1 = _locals(view, view.proof_deps(p1))
    var prem_hyps = view.proof_hyps(p1)
    if nt == 0:
        var g = _Gen[V](view, seq, CASE_SUBST)
        var images = List[TermRef]()
        for l in v1:
            var hit = mu.get(Int(l))
            images.append(TermRef.bank(hit.value()) if hit else g.local_term(LocalRef(REF_BANK, l)))
        _ = g.step(BR_TRANSPORT, [_row_ref(p1)], images^, e.copy(), List[UInt32](), e.copy(), phi)
        return g^.take()
    # (InstType) of the premise at θ, its locals renamed to fresh ℓ^θ; then (Transport) along μ.
    var g = _Gen[V](view, seq, CASE_INST)
    var rw = _Rewrite(theta^)
    var renamed = List[EntryRef]()
    var fresh = List[LocalRef]()
    for l in v1:
        var ty = rw.term(g, view.local_type(l))
        var f = g.fresh_local(ty)
        fresh.append(f)
        rw.locals[Int(l)] = f
        renamed.append(EntryRef.of_local(f))
    for i in range(view.hset_count(prem_hyps)):
        renamed.append(EntryRef.of_hyp(rw.term(g, view.hset_item(prem_hyps, i))))
    var concl = rw.term(g, view.proof_conclusion(p1))
    var pairs = List[TermRef]()
    for t in rw.theta:
        pairs.append(TermRef.bank(t))
    var it = g.step(BR_INST_TYPE, [_row_ref(p1)], pairs^, renamed.copy(), List[UInt32](), renamed.copy(), concl)
    var images = List[TermRef]()
    for i in range(len(v1)):
        var hit = mu.get(Int(v1[i]))
        images.append(TermRef.bank(hit.value()) if hit else g.local_term(LocalRef(REF_BANK, v1[i])))
    _ = g.step(BR_TRANSPORT, [it], images^, e.copy(), List[UInt32](), e.copy(), phi)
    return g^.take()


struct _Rewrite(Movable):
    # θ on type variables and the renaming of locals, as fresh raw nodes; unchanged subterms stay bank nodes.
    var theta: List[UInt32]
    var locals: Dict[Int, LocalRef]
    var memo: Dict[Int, TermRef]

    def __init__(out self, var theta: List[UInt32]):
        self.theta = theta^
        self.locals = Dict[Int, LocalRef]()
        self.memo = Dict[Int, TermRef]()

    def term[V: CheckView & Deinitable](mut self, mut g: _Gen[V], n: UInt32) raises -> TermRef:
        var hit = self.memo.get(Int(n))
        if hit:
            return hit.value()
        var head = g.view.node_head(n)
        var payload = g.view.node_payload(n)
        var out = TermRef.bank(n)
        if head == g.tvar_h:
            for i in range(len(self.theta) // 2):
                if self.theta[2 * i] == n:
                    out = TermRef.bank(self.theta[2 * i + 1])
        elif head == g.local_h:
            var l = self.locals.get(Int(payload))
            if l:
                out = g.local_term(l.value())
        else:
            var kids = List[TermRef]()
            var changed = False
            for i in range(g.view.node_arity(n)):
                var child = g.view.node_child(n, i)
                var c = self.term(g, child)
                if c.kind != REF_BANK or c.index != child:
                    changed = True
                kids.append(c)
            if changed:
                out = g.node(head, payload, kids^)
        self.memo[Int(n)] = out
        return out


@fieldwise_init
struct _Source(Copyable, Movable):
    # Where the antecedents come from: the statement's body after the cited declaration's own outer binders, their
    # count, and the specification whose constants those binders stand for (or NONE_DECL).
    var body: UInt32
    var outer: Int
    var spec: UInt32


comptime NONE_DECL: UInt32 = UInt32.MAX
"""No specification: the `spec` of a source whose binders stand for no specification's constants."""


def _source[V: CheckView & Deinitable](view: V, d: UInt32, part: UInt32) raises -> Optional[_Source]:
    # An axiom's or a Proven's statement; a specification's fact φ[c̄/v̄] read from its witness's statement
    # ∀v₁ … v_k. v₁ = t₁ → … → v_k = t_k → φ (K2.6, Definition Y-2), past the k quantifiers and equations, where
    # the bound vᵢ stands for the constant cᵢ (part i). Other parts have no antecedent order to recover.
    var kind = view.decl_kind(d)
    if kind == DECL_AXIOM or kind == DECL_PROVEN:
        return _Source(view.decl_operand(d, 1), 0, NONE_DECL)
    if kind != DECL_SPECIFICATION or part != view.decl_operand(d, 0) + 1:
        return None
    var k = Int(view.decl_operand(d, 0))
    var w = view.decl_operand(d, UInt32(1 + k))
    var wk = view.decl_kind(w)
    if wk != DECL_AXIOM and wk != DECL_PROVEN:
        return None
    var core = view.core()
    var x = view.decl_operand(w, 1)
    for _ in range(k):
        if view.node_head(x) != core.forall_ or view.node_arity(x) != 2:
            return None
        var l = view.node_child(x, 1)
        if view.node_head(l) != core.lam or view.node_arity(l) != 2:
            return None
        x = view.node_child(l, 1)
    for _ in range(k):
        if view.node_head(x) != core.imp or view.node_arity(x) != 2:
            return None
        x = view.node_child(x, 1)
    return _Source(x, k, d)


def _antecedent_order[V: CheckView & Deinitable](view: V, src: _Source, locs: List[UInt32], hyps: List[UInt32],
                                                  sig: UInt32) raises -> Optional[List[UInt32]]:
    # The hypotheses in the order of the statement's antecedents: peel its k quantifiers and n implications and give
    # each antecedent the hypothesis it becomes at the locals in binding order (and, for a specification's fact, at
    # its constants); none if they do not correspond. Every hypothesis is tried for an exact correspondence before
    # any is tried with an ACU spine's arguments as a multiset.
    var core = view.core()
    var x = src.body
    for _ in range(len(locs)):
        if view.node_head(x) != core.forall_ or view.node_arity(x) != 2:
            return None
        var l = view.node_child(x, 1)
        if view.node_head(l) != core.lam or view.node_arity(l) != 2:
            return None
        x = view.node_child(l, 1)
    var out = List[UInt32]()
    var used = List[Bool]()
    for _ in range(len(hyps)):
        used.append(False)
    for _ in range(len(hyps)):
        if view.node_head(x) != core.imp or view.node_arity(x) != 2:
            return None
        var b = view.node_child(x, 0)
        var found = -1
        for acu in range(2):
            for i in range(len(hyps)):
                if not used[i] and _matches(view, b, hyps[i], locs, 0, src, sig, acu == 1):
                    found = i
                    break
            if found >= 0:
                break
        if found < 0:
            return None
        used[found] = True
        out.append(hyps[found])
        x = view.node_child(x, 1)
    return out^


def _is_constant_of[V: CheckView & Deinitable](view: V, a: UInt32, spec: UInt32, part: Int) raises -> Bool:
    # Whether `a` is headed by the specification's part-`part` constant.
    if spec == NONE_DECL or part < 1:
        return False
    var h = view.node_head(a)
    return view.head_decl(h) == spec and Int(view.head_part(h)) == part


def _acu_head[V: CheckView & Deinitable](view: V, h: UInt32, sig: UInt32) -> Bool:
    # Whether the head's constant has an ACU operator in the signature (TD1.6 `ACU_OPERATORS`).
    try:
        var d = view.head_decl(h)
        return view.sig_acu_count(sig, d) > 0
    except:
        return False


def _matches[V: CheckView & Deinitable](view: V, b: UInt32, a: UInt32, locs: List[UInt32], d: Int, src: _Source,
                                        sig: UInt32, acu: Bool) raises -> Bool:
    # Whether the antecedent `b`, under d inner binders, becomes `a` when #(d + k − 1 − i) is the i-th local in
    # binding order (k = len(locs)) and, past those, #(d + k + m) is the specification's constant c_{outer − m}.
    # Children correspond in place; with `acu`, a spine of a constant with an ACU operator in the signature may
    # also correspond as a multiset of children, the canonical order having permuted its arguments.
    var k = len(locs)
    if Int(view.node_loose(b)) <= d:
        return b == a
    var core = view.core()
    var hb = view.node_head(b)
    if hb == core.bvar:
        var j = Int(view.node_payload(b))
        if j < d:
            return b == a
        var m = j - d
        if m < k:
            return view.node_head(a) == core.local and view.node_payload(a) == UInt64(locs[k - 1 - m])
        # A specification's bound variable: its constant, at its own type arguments.
        return _is_constant_of(view, a, src.spec, src.outer - (m - k))
    var n = Int(view.node_arity(b))
    if hb == core.app and n >= 2:
        var f = view.node_child(b, 0)
        if view.node_head(f) == core.bvar and Int(view.node_payload(f)) >= d + k:
            # vᵢ applied: the constant's spine c_i[τ̄](args), the arguments last.
            var part = src.outer - (Int(view.node_payload(f)) - d - k)
            var na = Int(view.node_arity(a))
            if not _is_constant_of(view, a, src.spec, part) or na < n - 1:
                return False
            for q in range(1, n):
                var aq = view.node_child(a, UInt32(na - (n - 1) + q - 1))
                if not _matches(view, view.node_child(b, UInt32(q)), aq, locs, d, src, sig, acu):
                    return False
            return True
    if hb != view.node_head(a) or view.node_payload(b) != view.node_payload(a):
        return False
    if n != Int(view.node_arity(a)):
        return False
    var binder = Int(view.head_binder(hb))
    var in_place = True
    for q in range(n):
        var dq = d + (binder if q == n - 1 else 0)
        if not _matches(view, view.node_child(b, UInt32(q)), view.node_child(a, UInt32(q)), locs, dq, src, sig, acu):
            in_place = False
            break
    if in_place or not acu or binder != 0 or n < 2 or not _acu_head(view, hb, sig):
        return in_place
    # The spine's children as a multiset, each used once.
    var taken = List[Bool]()
    for _ in range(n):
        taken.append(False)
    for q in range(n):
        var hit = False
        for r in range(n):
            if not taken[r] and _matches(view, view.node_child(b, UInt32(q)), view.node_child(a, UInt32(r)), locs, d,
                                         src, sig, acu):
                taken[r] = True
                hit = True
                break
        if not hit:
            return False
    return True


def _use[V: CheckView & Deinitable](view: V, seq: UInt64, pid: UInt32, e: List[EntryRef], phi: TermRef, d: UInt32, part: UInt32) raises -> Macro:
    # (Use) of the declaration's part at its own parameters, its quantifiers at the locals of V in binding order; then
    # (Hyp) and (→E) for each hypothesis in the order of the statement's antecedents (acceptance, Definition Q-2: a statement
    # may list them in any order), read from an axiom's, a Proven's or a specification's witness's statement, else
    # in structural order (Lemma Q-2(4)).
    var g = _Gen[V](view, seq, CASE_USE)
    var locs = _locals(view, view.proof_deps(pid))
    var depths = List[UInt32]()
    for l in locs:
        depths.append(view.local_depth(l))
    # Sort the locals by binding depth (insertion; V is small).
    for i in range(1, len(locs)):
        var j = i
        while j > 0 and depths[j - 1] > depths[j]:
            var ts = depths[j - 1]
            depths[j - 1] = depths[j]
            depths[j] = ts
            var tl = locs[j - 1]
            locs[j - 1] = locs[j]
            locs[j] = tl
            j -= 1
    var args = List[TermRef]()
    for l in locs:
        args.append(g.local_term(LocalRef(REF_BANK, l)))
    # The hypotheses in structural order.
    var hyps = List[UInt32]()
    var row_hyps = view.proof_hyps(pid)
    for i in range(view.hset_count(row_hyps)):
        hyps.append(view.hset_item(row_hyps, i))
    var s = Scratch(ScratchLimits(1 << 12, 1 << 20))
    s.steps = UInt64.MAX
    for i in range(1, len(hyps)):
        var j = i
        while j > 0 and precedes(view, s, Ref(hyps[j]), Ref(hyps[j - 1])):
            var t = hyps[j - 1]
            hyps[j - 1] = hyps[j]
            hyps[j] = t
            j -= 1
    if len(hyps) >= 2:
        var src = _source(view, d, part)
        if src:
            var ordered = _antecedent_order(view, src.value(), locs, hyps, view.proof_signature(pid))
            if ordered:
                hyps = ordered.value().copy()
    g.m.peel = len(hyps)
    # A₁ → … → Aₙ → φ, and its tails.
    var tails = List[TermRef]()
    tails.append(phi)
    for i in range(len(hyps) - 1, -1, -1):
        tails.append(g.imp(TermRef.bank(hyps[i]), tails[len(tails) - 1]))
    var cur = g.step(BR_USE, List[JRef](), args^, e.copy(), [d, part, 0], e.copy(), tails[len(tails) - 1])
    for i in range(len(hyps)):
        var a = TermRef.bank(hyps[i])
        var h = g.step(BR_HYP, List[JRef](), [a], e.copy(), List[UInt32](), e.copy(), a)
        cur = g.step(BR_IMP_E, [cur, h], List[TermRef](), List[EntryRef](), List[UInt32](), e.copy(),
                     tails[len(tails) - 2 - i])
    return g^.take()
