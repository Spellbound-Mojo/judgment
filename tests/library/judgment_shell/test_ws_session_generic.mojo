"""Generic declarations with builders in a session over a bank snapshot (K2.6, K2.7; G6).

`subset(name)` gives a builder: with a parameter `r`, the predicate
`λl:lst(r). l = l` and a proved witness `∃m:lst(t). m = m` over its own
variable (a theorem, in key form),
`pointed_list(r)` is defined; its law prints over the parameter, its
constructor gives `pointed_list(N)`, and its law is cited. A builder
without parameters is refused, as is a repeated parameter.
`instance_definition(op)` gives a builder: with a parameter `g`,
`op[lst(g)] := append[g]` is declared; a parameter missing from the type
arguments is refused `SHAPE`, also when the argument is a shared type of
exponentially many paths (bounded); a
parameter made in a discarded transaction is stale at finish. An axiom may
witness a generic subset, its key compared (K2.6), also when stated over
variables in another order; a witness of another statement is refused;
the laws' rows check with the reference checker.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, ProofId
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_derived import exists_intro
from judgment_core.testing.reference_checker import reference_check
from judgment_shell._ws_handles import Expr, Fact, SubsetBuilder, dag_arrow, dag_exists, dag_lambda
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def test_generic_subset() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var N = d.declare_type("N")
    var lst = d.type_constructor("lst", 1)
    # The witness, proved: ⊢ ∃m:lst(t). m = m by nil[t], a theorem in key form (Definition I-5), as the type
    # definition's pass requires of a generic witness.
    var tt = d.type_var("t")
    var nb = d.type_var("n")
    _ = d.symbol("nil", lst.apply([nb]))
    var nil_t = d.import_symbol("nil", [tt])
    var m = d.bound_var("m", lst.apply([tt]))
    var evidence = d.eq_refl(d.base(), nil_t)
    var inhabited = d.prove_step("list_inhabited", exists_intro(d, d.base(), m, m == m, nil_t, evidence))
    var sb = d.subset("pointed_list")
    var r = sb.type_var("r")
    var lv = sb.bound_var("l", lst.apply([r]))
    var sub = sb.finish(dag_lambda(lv, lv == lv), inhabited)
    assert_equal(sub.kind().format(), "pointed_list(r)", "a generic subset is its constructor at the parameters")
    var law = sub.abs_rep().format()
    assert_true("∀value:pointed_list(r). pointed_list_abs(pointed_list_rep(value)) = value" in law,
                String("its law, generic: ", law))
    assert_equal(sub.constructor().apply([N]).format(), "pointed_list(N)", "the constructor at N")
    _ = d.cite(sub.abs_rep())
    # Refusals: no parameters; a repeated one.
    var kinds = List[Int]()
    var empty = d.subset("Empty")
    var x = d.bound_var("xe", N)
    try:
        _ = empty.finish(dag_lambda(x, x == x), inhabited)
    except e:
        kinds.append(Int(e.kind.code))
    var twice = d.subset("Twice")
    _ = twice.type_var("q")
    try:
        _ = twice.type_var("q")
    except e:
        kinds.append(Int(e.kind.code))
    assert_equal(len(kinds), 2, "two refusals")
    for k in kinds:
        assert_equal(k, Int(LibErrorKind.SHAPE.code), "SHAPE")
    _ = bank.committed()


def _subset_kind(d: Session, name: String, var sb: SubsetBuilder, predicate: Expr,
                 inhabited: Fact) -> Int:
    try:
        _ = sb.finish(predicate, inhabited)
        return -1
    except e:
        return Int(e.kind.code)


def test_axiom_witness() raises:
    # A generic subset's witness may be an axiom, stored as stated: the pass compares its key (K2.6). An axiom stated
    # over type variables made in another order is a renaming, accepted; one of another statement is refused. The
    # laws' rows check with the reference checker too (G16).
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var lst = d.type_constructor("lst", 1)
    var pair = d.type_constructor("pair", 2)
    var tt = d.type_var("t")
    var m = d.bound_var("m", lst.apply([tt]))
    var inhabited = d.axiom("list_inhabited", dag_exists(m, m == m))
    var sb = d.subset("pointed_list")
    var r = sb.type_var("r")
    var lv = sb.bound_var("l", lst.apply([r]))
    var sub = sb.finish(dag_lambda(lv, lv == lv), inhabited)
    assert_true("axioms: list_inhabited" in sub.abs_rep().format(), "its laws assume the witness")
    ref st = d._state[]
    for part in range(3, 5):
        var p = st.engine.nd_row(0x14, [UInt64(sub._decl), UInt64(part)], st.work)
        _ = d.snapshot()
        assert_true(reference_check(st.engine.w[].view(), ProofId(p)), String("law ", part, ": reference_check"))
    # Another order: the witness's variables v, u made before the parameters', and in the other order.
    var v = d.type_var("v")
    var u = d.type_var("u")
    var pm = d.bound_var("pm", pair.apply([v, u]))
    var swapped = d.axiom("pair_inhabited", dag_exists(pm, pm == pm))
    var pb = d.subset("pointed_pair")
    var a = pb.type_var("a")
    var b = pb.type_var("b")
    var pv = pb.bound_var("pv", pair.apply([a, b]))
    _ = pb.finish(dag_lambda(pv, pv == pv), swapped)
    # Another statement: refused by the pass (MISMATCH), KERNEL in the session.
    var nm = d.bound_var("nm", lst.apply([tt]))
    var other = d.axiom("not_inhabited", dag_exists(nm, ~(nm == nm)))
    var ob = d.subset("bad_list")
    var q = ob.type_var("q")
    var qv = ob.bound_var("qv", lst.apply([q]))
    assert_equal(_subset_kind(d, "bad_list", ob^, dag_lambda(qv, qv == qv), other), Int(LibErrorKind.KERNEL.code),
                 "a witness of another statement")
    _ = bank.committed()


def test_instance_definition_builder() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var N = d.declare_type("N")
    var cb = d.class_("C")
    var a = cb.type_var("a")
    var op = cb.parameter("op", dag_arrow(a, dag_arrow(a, a)))
    _ = cb.finish(d.true_())
    var lst = d.type_constructor("lst", 1)
    var b = d.type_var("b")
    _ = d.symbol("append", dag_arrow(lst.apply([b]), dag_arrow(lst.apply([b]), lst.apply([b]))))
    var ib = d.instance_definition(op)
    var g = ib.type_var("g")
    var eq = ib.finish([lst.apply([g])], d.import_symbol("append", [g]))
    assert_equal(eq.format(), "[g] ⊢ op = append", "a generic instance definition")
    # A parameter missing from the type arguments.
    var unused = d.instance_definition(op)
    _ = unused.type_var("u")
    var plus = d.symbol("plus", dag_arrow(N, dag_arrow(N, N)))
    var kind = -1
    try:
        _ = unused.finish([N], plus)
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.SHAPE.code), "every parameter must occur in the type arguments")
    # Bounded (G3): a type argument that is a depth-40 tower τᵢ₊₁ = pair(τᵢ, τᵢ) over N has 2^40 paths and 41 distinct
    # nodes; the unused parameter is looked for over the nodes, so the refusal comes at once.
    var pair = d.type_constructor("pair", 2)
    var tower = N
    for _ in range(40):
        tower = pair.apply([tower, tower])
    var towered = d.instance_definition(op)
    _ = towered.type_var("v")
    var tk = -1
    try:
        _ = towered.finish([tower], d.bound_var("tw", tower))
    except e:
        tk = Int(e.kind.code)
    assert_equal(tk, Int(LibErrorKind.SHAPE.code), "a shared type argument is walked over its distinct nodes")
    # A parameter made in a discarded transaction is stale at finish (G6).
    var late = d.instance_definition(op)
    var tx = d.transaction()
    var gone = late.type_var("gone")
    tx.discard()
    var sk = -1
    try:
        _ = late.finish([lst.apply([gone])], d.import_symbol("append", [N]))
    except e:
        sk = Int(e.kind.code)
    assert_equal(sk, Int(LibErrorKind.KERNEL.code), "a parameter made in a discarded transaction")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_generic_subset()
    test_axiom_witness()
    test_instance_definition_builder()
    print("test_ws_session_generic: ok")


def main() raises:
    run()
