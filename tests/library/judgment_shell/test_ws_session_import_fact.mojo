"""A snapshot's facts in a session over it: `import_fact(name)` (P5.2, the approved table's K row; G6, G9).

A theorem sealed into a snapshot is imported by name in a session over the
longer snapshot; its statement is authored from the stored one, so `cite`
and `use` take it, printed with its connectives, quantifiers and
constants. A sealed class resolves by name. The imported fact stays valid across the session's rollback,
re-authored when next used, while a fact the session declared after the
checkpoint goes stale. An unknown name is `NO_MATCH`. A failed authoring
leaves nothing behind; authoring makes no engine variable, so a fork made
before it merges; an imported axiom outlives a discarded transaction.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_NODE
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_proof import dag_theorem
from judgment_shell._ws_snapshots import Snapshot, _snapshot
from judgment_shell._ws_state import _Marks, _rollback
from judgment_shell._ws_handles import dag_arrow, dag_exists, dag_lambda, forall, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _library() raises -> Snapshot:
    # A snapshot holding a type, two constants, an axiom and a theorem proved from it.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var core_end = UInt64(bank.committed())
    var d = Session.open(_snapshot(bank^, w, 0, core_end))
    var t = d.declare_type("T")
    var z = d.symbol("z", t)
    var f = d.symbol("f", dag_arrow(t, t))
    var x = d.bound_var("x", t)
    var y = d.bound_var("y", t)
    _ = d.axiom("f_fixes", forall(x, implies(x == z, f(x) == x)))
    _ = d.axiom("inhabited", dag_exists(y, (y == z) & ~(y == f(z)) | d.true_()))
    # A generic axiom over a type constructor.
    var lst = d.type_constructor("lst", 1)
    var al = d.type_var("a")
    _ = d.symbol("app", dag_arrow(lst.apply([al]), dag_arrow(lst.apply([al]), lst.apply([al]))))
    var l = d.bound_var("l", lst.apply([al]))
    var app = d.import_symbol("app", [al])
    _ = d.axiom("app_self", forall(l, app(l, l) == l))
    # A transparent definition.
    var dv = d.bound_var("v", t)
    _ = d.define("twice", dag_lambda(dv, f(f(dv))))
    # A class.
    var cb = d.class_("Pointed")
    _ = cb.type_var("a")
    _ = cb.finish(d.true_())
    var fy = d.fix(d.base(), "w", t)
    _ = d.prove_step("refl_all", d.forall_intro(fy[0], d.eq_refl(fy[0], fy[1])))
    return d.seal()


def test_import_and_cite() raises:
    var lib = _library()
    var d = Session.open(lib)
    var ax = d.import_fact("f_fixes")
    var cited = d.cite(ax).format()
    # Binders are named x·k, k counting the statement's binders: no user variable takes such a name.
    assert_true("∀x·1:T. x·1 = z → f(x·1) = x·1" in cited, cited)
    var other = d.cite(d.import_fact("inhabited")).format()
    assert_true("∃" in other and "¬" in other and "True" in other, other)
    var thm = d.cite(d.import_fact("refl_all")).format()
    assert_true("∀x·1:T. x·1 = x·1" in thm, thm)
    # Authoring registers no name: the user's own x is still free to make.
    _ = d.bound_var("x", d.import_type("T"))
    # A generic axiom, cited at a type.
    var generic = d.import_fact("app_self")
    var at_t = d.cite(generic, [d.import_type("T")]).format()
    assert_true(":lst(T). app(" in at_t and ") = " in at_t, at_t)
    # A definition's equation, by its constant's name.
    var eq = d.cite(d.import_fact("twice")).format()
    assert_true("twice" in eq and "λ" in eq and "f(f(" in eq, eq)
    # `use` at a term: the statement's universal instantiated.
    var z = d.import_symbol("z")
    var at_z = d.use(d.base(), ax, [z]).statement().format()
    assert_equal(at_z, "z = z → f(z) = z", "use at z")
    # A type constructor of the snapshot, by name, with its arity.
    var lst = d.import_type_constructor("lst")
    assert_equal(lst.arity(), 1, "its arity")
    assert_equal(lst.apply([d.import_type("T")]).format(), "lst(T)", "applied")
    # A class of the snapshot resolves by name after the open adopts it.
    var pointed = d.import_class("Pointed")
    assert_equal(pointed.name(), "Pointed", "an adopted class")
    _ = d.of_class(d.type_var("p", [pointed]), pointed)
    var missing = -1
    try:
        _ = d.import_type_constructor("no_such_type")
    except e:
        missing = Int(e.kind.code)
    assert_equal(missing, Int(LibErrorKind.NO_MATCH.code), "an unknown constructor")
    var kind = -1
    try:
        _ = d.import_fact("no_such_fact")
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.NO_MATCH.code), "an unknown name")


def test_rollback_keeps_imports() raises:
    var lib = _library()
    var d = Session.open(lib)
    var mark = d.snapshot()
    # Imported after the checkpoint: the rollback drops its authored statement with the session's rows.
    var ax = d.import_fact("f_fixes")
    var own = d.axiom("own", d.true_())
    var before = d.cite(ax).format()
    d.checkout(mark)
    # The imported fact is the snapshot's: still valid, its statement authored again when next cited.
    var again = d.cite(ax).format()
    assert_equal(again, before, "authored again, the same text")
    _ = d.use(d.base(), ax, [d.import_symbol("z")])
    # The session's own fact made after the checkpoint is stale.
    var stale = False
    try:
        _ = d.cite(own)
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "a fact declared after the checkpoint is stale (G6)")


def test_rollback_drops_authoring() raises:
    # A snapshot fact first authored inside an operation that an outer rollback undoes loses its authored rows: the
    # next use authors it again, at nodes the session still has.
    var lib = _library()
    var d = Session.open(lib)
    var marks = _Marks(d._state[].ws[][].mark(), d._state[].engine.mark())
    var first = d.cite(d.import_fact("f_fixes")).format()
    _rollback(d._state[], marks)
    _ = d.axiom("after", d.true_())
    assert_equal(d.cite(d.import_fact("f_fixes")).format(), first, "authored again after the rollback")


def test_failure_and_forks() raises:
    var lib = _library()
    var d = Session.open(lib)
    # An authoring the allowance cannot pay for fails (LIMIT), leaving no row, name or entry: it succeeds once paid.
    var saved = d._state[].budget.remaining
    d._state[].budget.remaining = 2
    var kind = -1
    try:
        _ = d.import_fact("f_fixes")
    except e:
        kind = Int(e.kind.code)
    assert_equal(kind, Int(LibErrorKind.LIMIT.code), "an authoring the allowance cannot pay for")
    d._state[].budget.remaining = saved
    _ = d.bound_var("x·1", d.import_type("T"))
    assert_true("f(x·1)" in d.cite(d.import_fact("f_fixes")).format(), "authored once paid")
    # Authoring makes no engine variable: a fork made before it still merges.
    var f = d.fork()
    _ = d.cite(d.import_fact("refl_all")).format()
    _ = f.declare_type("U")
    d.merge(f)
    _ = d.import_type("U")
    # An imported axiom's handle outlives a discarded transaction; a definition's equation is authored again after a
    # checkout.
    var tx = d.transaction()
    var inside = d.import_fact("inhabited")
    tx.discard()
    _ = d.cite(inside)
    var mark = d.snapshot()
    var eq = d.cite(d.import_fact("twice")).format()
    d.checkout(mark)
    assert_equal(d.cite(d.import_fact("twice")).format(), eq, "a definition's equation after a checkout")


def test_registered_name_shadowed() raises:
    # A name registered for a snapshot declaration that a later snapshot declaration of the same name shadows, as a
    # reopened session's registration is: `fact(name)` reads the registered declaration, not the name again.
    var lib = _library()
    var earlier = Session.open(lib).import_fact("f_fixes")._decl
    var b = Session.open(lib)
    _ = b.axiom("f_fixes", b.true_())
    var longer = b.seal()
    var by_name = Session.open(longer)
    var later = by_name.import_fact("f_fixes")
    assert_true(later._decl != earlier, "the later declaration shadows the name")
    assert_true("∀" not in by_name.cite(later).format(), "the later statement")
    var d = Session.open(longer)
    d._state[].tables.names["f_fixes"] = earlier
    var registered = d.fact("f_fixes")
    assert_equal(Int(registered._decl), Int(earlier), "the registered declaration")
    var cited = d.cite(registered).format()
    assert_true("∀x·1:T. x·1 = z → f(x·1) = x·1" in cited, cited)
    assert_true(d.snapshot_fact("f_fixes")._decl != earlier, "the name alone resolves to the later declaration")


def _acu_library() raises -> Snapshot:
    # A snapshot declaring an axiom over `add` BEFORE `add` becomes an ACU operator.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var core_end = UInt64(bank.committed())
    var d = Session.open(_snapshot(bank^, w, 0, core_end))
    var t = d.declare_type("T")
    var add = d.symbol("add", dag_arrow(t, dag_arrow(t, t)))
    var zero = d.symbol("zero", t)
    var x = d.bound_var("x", t)
    var y = d.bound_var("y", t)
    var z = d.bound_var("z", t)
    var assoc = d.axiom("assoc", forall(x, forall(y, forall(z, add(add(x, y), z) == add(x, add(y, z))))))
    var comm = d.axiom("comm", forall(x, forall(y, add(x, y) == add(y, x))))
    var unit = d.axiom("unit", forall(x, add(zero, x) == x))
    # Stored before `add` is ACU: nested spine with unit folds to a fresh node once authored post-ACU.
    _ = d.axiom("pre_acu", forall(x, forall(y, add(add(x, zero), y) == add(y, x))))
    _ = d.acu_operator(add, zero, assoc, comm, unit)
    return d.seal()


def test_post_acu_snapshot_statement_after_truncation() raises:
    # 1. A failed lookup records a truncation (`epoch > 0`), and a new symbol advances `T_THEORY`.
    #    Importing a pre-ACU snapshot fact afterward interns a fresh ACU-canonical node at `st.epoch`,
    #    whose `statement()` must remain live at `st.epoch` (never falsely stamped with `generation = 0`).
    var snap = _acu_library()
    var d = Session.open(snap)
    var missed = False
    try:
        _ = d.import_symbol("no_such_symbol")
    except e:
        missed = e.kind == LibErrorKind.NO_MATCH
    assert_true(missed, "missing symbol lookup records a truncation")
    _ = d.symbol("extra", d.import_type("T"))

    var f = d.import_fact("pre_acu")
    var stmt = f.statement()
    assert_true(stmt.node() > 0, "freshly authored post-ACU statement is live")
    var proof = dag_theorem(d, "alias_pre_acu", stmt)
    proof.exact(f)
    _ = proof.finish()

    # Same via `snapshot_fact` on a fresh session after rollback.
    var d2 = Session.open(snap)
    var mark = d2.snapshot()
    var f_pre = d2.snapshot_fact("pre_acu")
    var e_before = f_pre.statement()
    assert_true(e_before.node() > 0)
    d2.checkout(mark)
    # 2. Checkout dropped the authored post-ACU node: `e_before` MUST be stale (G6), while `f_pre` stays live.
    var e_stale = False
    try:
        _ = e_before.node()
    except e:
        e_stale = e.kind == LibErrorKind.KERNEL
    assert_true(e_stale, "rollback past an authored post-ACU statement invalidates its Expr (G6)")
    var e_after = f_pre.statement()
    var proof2 = dag_theorem(d2, "alias_after_checkout", e_after)
    proof2.exact(f_pre)
    _ = proof2.finish()

    # 3. Importing a pre-ACU snapshot fact inside a discarded transaction:
    #    its `Expr` handle goes stale on discard (G6), while the `Fact` itself keeps its immutable
    #    snapshot `statement_node` and re-authors cleanly after discard.
    var d3 = Session.open(snap)
    var tx = d3.transaction()
    _ = d3.symbol("tx_sym", d3.import_type("T"))
    var inside_f = d3.import_fact("pre_acu")
    var inside_e = inside_f.statement()
    tx.discard()
    var tx_e_stale = False
    try:
        _ = inside_e.node()
    except e:
        tx_e_stale = e.kind == LibErrorKind.KERNEL
    assert_true(tx_e_stale, "statement() returned inside a discarded transaction is stale (G6)")
    assert_true(inside_f.statement_node() < d3._state[].ws[][].view().counts_at(d3._state[].snapshot_seq)[T_NODE])
    assert_equal(len(inside_f.type_params()), 0, "Fact.type_params stays live after transaction discard")
    var after_tx_e = inside_f.statement()
    var proof3 = dag_theorem(d3, "alias_after_tx_discard", after_tx_e)
    proof3.exact(inside_f)
    _ = proof3.finish()

    # 4. Non-ACU snapshot fact whose node survived in the snapshot, first authored inside a rolled-back
    #    transaction that advanced `T_THEORY`: `_truncate` must drop the stale-signature `fact_rows` entry
    #    so a later `statement()` re-authors under the live signature and survives a subsequent epoch bump.
    var lib = _library()
    var d4 = Session.open(lib)
    var tx4 = d4.transaction()
    _ = d4.symbol("rolled_back_sym", d4.import_type("T"))
    var non_acu_f = d4.import_fact("f_fixes")
    _ = non_acu_f.statement()
    tx4.discard()
    var live_e = non_acu_f.statement()
    # Bump epoch via a failed lookup so `Expr._check` also validates `T_THEORY` (`generation != epoch`).
    try:
        _ = d4.import_symbol("another_missing")
    except _err:
        pass
    assert_true(live_e.node() > 0, "re-authored statement after signature rollback survives next epoch bump")


def run() raises:
    """Run the test's checks."""
    test_import_and_cite()
    test_rollback_keeps_imports()
    test_rollback_drops_authoring()
    test_failure_and_forks()
    test_registered_name_shadowed()
    test_post_acu_snapshot_statement_after_truncation()
    print("test_ws_session_import_fact: ok")


def main() raises:
    run()
