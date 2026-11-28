"""Proof steps in a session over a bank snapshot (G6, G9).

The natural-deduction steps (frames, hypothesis, →I, →E, ∀I, ∀E) and
reflexivity print their expected facts, and each refused step is refused
with its expected kind and, for a library refusal, message. The sequent
rules are checked by their accepted and refused cases; every sequent row
expands to a bridge macro the reference accepts. A failed step truncates
the workspace; a step or frame handle to a row it dropped is stale.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, ProofId, T_CONTEXT, T_PROOF
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.testing.br_expand import br_expand
from judgment_core.testing.br_format import dump
from judgment_core.testing.br_reference import br_verdict
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_handles import Expr, Frame, Step, forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _refusal(d: Session, which: Int) raises -> String:
    """The refusal of step `which`: its kind, and for a library refusal its message too."""
    var nat = d.declare_type(String("n", which))
    var p = d.symbol(String("p", which), d.prop_type())
    var q = d.symbol(String("q", which), d.prop_type())
    try:
        if which == 0:
            # →E with a premise that is not the antecedent.
            var a = d.assume(d.base(), q)
            var pp = d.imp_intro(d.assume(d.base(), p), d.hypothesis(d.assume(d.base(), p)))
            _ = d.imp_elim(pp, d.hypothesis(a))
        elif which == 1:
            # ∀E at an instance of the wrong type.
            var fx = d.fix(d.base(), String("v", which), d.prop_type())
            var a = d.assume(fx[0], fx[1])
            var all = d.forall_intro(fx[0], d.imp_intro(a, d.hypothesis(a)))
            _ = d.forall_elim(all, d.symbol(String("z", which), nat))
        else:
            # An assumption that is not a proposition.
            _ = d.assume(d.base(), d.symbol(String("z", which), nat))
    except e:
        if e.kind == LibErrorKind.KERNEL:
            return String(e.kind)
        return String(e.kind, ": ", e.message)
    return String()


def test_natural_deduction() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var dp = d.symbol("p", d.prop_type())
    var dnat = d.declare_type("nat")
    var dzero = d.symbol("zero", dnat)
    # Reflexivity.
    assert_equal(d.refl(dzero).format(), "⊢ zero = zero", "reflexivity")
    # p → p: an assumption, its hypothesis, and its discharge.
    var a = d.assume(d.base(), dp, "h")
    var dh = d.hypothesis(a)
    assert_equal(dh.format(), "h: [local] ⊢ p", "a hypothesis is local")
    var dself = d.imp_intro(a, dh)
    assert_equal(dself.format(), "⊢ p → p", "→-introduction discharges the assumption")
    # Modus ponens under a new assumption.
    var a2 = d.assume(d.base(), dp)
    var dused = d.imp_elim(dself, d.hypothesis(a2))
    assert_equal(dused.format(), "[local] ⊢ p", "→-elimination")
    # ∀q:Prop. q → q: a fixed variable, generalized; then instantiated at p.
    var fx = d.fix(d.base(), "q", d.prop_type())
    var aq = d.assume(fx[0], fx[1])
    var under = d.imp_intro(aq, d.hypothesis(aq))
    var dgeneral = d.forall_intro(fx[0], under)
    assert_equal(dgeneral.format(), "⊢ ∀q:Prop. q → q", "∀-introduction")
    assert_equal(d.forall_elim(dgeneral, dp).statement().format(), "p → p", "∀-elimination substitutes the instance")
    # A theorem from a closed step.
    var thm = d.prove("gen", UInt64(dgeneral.proof()))
    _ = thm.declaration()
    # The base frame stays non-local after a variable and a declaration move the engine's top.
    _ = d.bound_var("later", dnat)
    assert_equal(d.truth(d.base()).format(), "⊢ True", "truth at the base after a variable")
    assert_equal(d.refl(dzero).format(), "⊢ zero = zero", "reflexivity after a declaration")
    # Refusals.
    assert_equal(_refusal(d, 0), "KERNEL", "→-elimination with a premise that is not the antecedent")
    assert_equal(_refusal(d, 1), "KERNEL", "∀-elimination at an instance of the wrong type")
    assert_equal(_refusal(d, 2), "KERNEL", "an assumption that is not a proposition")
    _ = bank.committed()


def test_sequent_rules() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var a = d.symbol("a", t)
    var b = d.symbol("b", t)
    var c = d.symbol("c", t)
    var f = d.symbol("f", d.prop_type())
    var ab = d.sequent_assume(a == b)
    assert_equal(ab.format(), "a = b ⊢ a = b", "assume")
    assert_equal(d.sym(ab).format(), "a = b ⊢ b = a", "symmetry")
    var bc = d.sequent_assume(b == c)
    var ac = d.trans(ab, bc).format()
    assert_true(ac == "a = b, b = c ⊢ a = c" or ac == "b = c, a = b ⊢ a = c", String("transitivity: ", ac))
    var pf = d.sequent_assume(f)
    var ff = d.refl(f)
    assert_equal(d.eq_mp(ff, pf).format(), "f ⊢ f", "equality modus ponens")
    var x = d.bound_var("x", t)
    var lam = d.abs_thm(x, d.refl(x))
    assert_true("λx:t. x" in lam.format(), "abstraction")
    var g = d.symbol("g", d.prop_type())
    var anti = d.deduct_antisym(d.sequent_assume(f), d.sequent_assume(g))
    var fg = anti.format()
    assert_true(fg == "f, g ⊢ f = g" or fg == "g, f ⊢ f = g", String("deductAntisym: ", fg))
    # Refused: a step not authored as an equation; x free in a hypothesis (the eigenvariable condition).
    var refused = False
    try:
        _ = d.sym(pf)
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "symmetry of a non-equation")
    refused = False
    try:
        _ = d.abs_thm(x, d.sequent_assume(x == a))
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "abstraction over a variable free in a hypothesis")
    refused = False
    try:
        _ = d.trans(ab, ab)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "transitivity of unchained equations")
    # Every sequent row the session emitted expands to a bridge macro the reference judges a derivation of it
    # (KC1.14); natural-deduction rows are their own macros and are not expanded.
    var v = d._state[].ws[][].view()
    var judged = 0
    for seq in range(Int(d._state[].ws[][].prefix_seq()), Int(v.top())):
        var where = v.locate(UInt64(seq))
        if where.table != T_PROOF or v.proof_rule(ProofId(where.index)) >= 0x40:
            continue
        var m = br_expand(DagCheckView(v), UInt64(seq))
        assert_true(Bool(m), "a sequent row is expanded")
        var why = br_verdict(v, m.value())
        if why.byte_length():
            print(why)
            print(dump(m.value()))
        assert_equal(why, String(), "the bridge macro is accepted")
        judged += 1
    assert_true(judged >= 9, String("the session's sequent rows are judged: ", judged))
    _ = bank.committed()


def _both_ways(d: Session, q: Expr, r: Expr, body: Expr, qf: Frame, rf: Frame) raises -> Step:
    # ⊢ ∀q. ∀r. body → r → body, under the two fix frames.
    var a = d.assume(rf, body)
    var b = d.assume(a, r)
    var inner = d.imp_intro(a, d.imp_intro(b, d.hypothesis(a, b)))
    return d.forall_intro(qf, d.forall_intro(rf, inner))


def test_shared_syntax() raises:
    # Authored rows are shared: t_k = t_{k-1} ∧ t_{k-1} has 2^k paths in k rows. ∀-elimination substitutes through a
    # shared statement and checks capture against a shared instance visiting each row once, so it adds rows linear in
    # k, not 2^k. The kernel charges a term by its weight (Definition LC-18), which bounds k here.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top(), work=UInt64(1) << 40)
    var p = d.symbol("p", d.prop_type())
    var qf = d.fix(d.base(), "q", d.prop_type())
    var rf = d.fix(qf[0], "r", d.prop_type())
    var body = qf[1]
    var instance = p
    for _ in range(16):
        body = body & body
        instance = instance & instance
    var general = _both_ways(d, qf[1], rf[1], body, qf[0], rf[0])
    var before = len(d._state[].syntax)
    var at = d.forall_elim(general, instance)
    _ = at.proof()
    var added = len(d._state[].syntax) - before
    assert_true(added < 200, String("∀-elimination rebuilds each shared row once: ", added, " rows"))
    # Capture: instantiating q at the variable r, which the inner ∀ binds, is refused with SHAPE.
    var plain = _both_ways(d, qf[1], rf[1], qf[1], qf[0], rf[0])
    var refused = False
    try:
        _ = d.forall_elim(plain, rf[1])
    except e:
        refused = e.kind == LibErrorKind.SHAPE
    assert_true(refused, "an instance the statement's binder would capture")
    assert_equal(d.forall_elim(plain, p).format(), "⊢ ∀r:Prop. p → r → p", "the instance without capture")
    _ = bank.committed()


def test_base_after_declarations() raises:
    # A free variable and a theorem move the engine's top; a derivation over the base still exports.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var a = d.symbol("a", t)
    _ = d.bound_var("v", t)
    _ = d.prove_step("first.refl", d.refl(a))
    var fx = d.fix(d.base(), "q", d.prop_type())
    var aq = d.assume(fx[0], fx[1])
    var thm = d.prove_step("nd.self_imp", d.forall_intro(fx[0], d.imp_intro(aq, d.hypothesis(aq))))
    var out = d.export(thm, "nd.self_imp")
    assert_equal(out.name, "nd.self_imp", "a derivation over the base exports after the top moved")
    _ = bank.committed()


def test_stale_handles() raises:
    # A refused step builds rows, then is truncated (G9); step and frame handles to those rows, made at the
    # generation before, are stale (G6), and stay stale after later steps reuse the ids.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var t = d.declare_type("t")
    var a = d.symbol("a", t)
    var b = d.symbol("b", t)
    var p = d.symbol("p", d.prop_type())
    var ab = d.sequent_assume(a == b)
    var base = d.base()
    ref st = d._state[]
    var generation = st.epoch
    var mark = st.ws[][].mark()
    var refused = False
    try:
        _ = d.trans(ab, ab)
    except e:
        refused = e.kind == LibErrorKind.KERNEL
    assert_true(refused, "a = b, a = b do not chain")
    var step = Step(d._state, generation, mark.counts[T_PROOF], ab._row, List[Int](), False)
    var frame = Frame(d._state, generation, mark.counts[T_CONTEXT], 2, ab._row, True, False)
    for round in range(2):
        var stale_step = False
        try:
            _ = step.format()
        except e:
            stale_step = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
        var stale_frame = False
        try:
            _ = frame.context()
        except e:
            stale_frame = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
        assert_true(stale_step, "a step handle to a truncated row is stale")
        assert_true(stale_frame, "a frame handle to a truncated row is stale")
        if round == 0:
            # Later steps reuse the dropped ids.
            var later = d.assume(base, p)
            assert_equal(later.context(), mark.counts[T_CONTEXT], "the dropped context id is reused")
            assert_equal(d.hypothesis(later).proof(), mark.counts[T_PROOF], "the dropped proof id is reused")
    _ = bank.committed()


def test_step_scope() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var p = d.true_()
    var captured = d.base()
    var truth = d.truth(captured)
    var derived = d.prove_step("early", truth)
    d._require_step_scope(d.cite(derived), captured)
    var a = d.assume(captured, p)
    var b = d.assume(captured, d.false_())
    var h = d.hypothesis(a)
    d._require_step_scope(h, d.assume(a, p))
    var late = d.cite(d.axiom("late", p))
    for i in range(2):
        var refused = False
        try:
            d._require_step_scope(h if i == 0 else late, b if i == 0 else captured)
        except e:
            refused = e.kind == LibErrorKind.SHAPE
        assert_true(refused, "sibling assumptions and later axioms cannot supply a captured goal")
    # The sequent citation was constructed while the sibling assumption was active. Its closed claim is
    # available at the new base, which includes the axiom.
    d._require_step_scope(late, d.base())


def main() raises:
    test_step_scope()
    test_natural_deduction()
    test_sequent_rules()
    test_shared_syntax()
    test_base_after_declarations()
    test_stale_handles()
    print("test_ws_session_steps: ok")
