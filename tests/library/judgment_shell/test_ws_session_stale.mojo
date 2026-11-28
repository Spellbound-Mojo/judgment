"""Stale and foreign handles of a session over a bank snapshot, for every handle kind (G6).

The kinds are expression, type, fact, step and frame. Each test makes one handle of each kind and uses it after:

1. its transaction is discarded: each is stale (`KERNEL`), and stays stale once the parent reuses the dropped ids;
2. its transaction is committed without retaining it: each is stale, while the type and step the commit retains are
   reissued and usable in the parent (a frame cannot be retained);
3. it is passed to another session, a fork either way and a dropped fork's: each is foreign (`WRONG_KERNEL`).

A failed operation's truncation is covered per kind in `test_ws_session_expr`, `_axioms` and `_steps`.
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Class, Definition, Expr, Fact, Frame, Step
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


struct _Handles(Copyable):
    # One handle of each kind, made in one session.
    var expr: Expr
    var type: TypeExpr
    var fact: Fact
    var step: Step
    var frame: Frame

    def __init__(out self, d: Session, tag: String) raises:
        self.type = d.declare_type(String("t_", tag))
        self.expr = d.symbol(String("p_", tag), d.prop_type())
        self.fact = d.axiom(String("ax_", tag), d.true_())
        self.frame = d.assume(d.base(), self.expr)
        self.step = d.hypothesis(self.frame)


comptime _OK = -1


def _stale_kinds(h: _Handles) -> List[Int]:
    # Each kind's own reader: `_OK`, or the refusal's kind code, `-3` for a refusal that is not G6's.
    var out = List[Int]()
    for k in range(5):
        try:
            if k == 0:
                _ = h.expr.format()
            elif k == 1:
                _ = h.type.format()
            elif k == 2:
                _ = h.fact.declaration()
            elif k == 3:
                _ = h.step.proof()
            else:
                _ = h.frame.context()
            out.append(_OK)
        except e:
            out.append(Int(e.kind.code) if "stale handle (G6)" in String(e) else -3)
    return out^


def _foreign_kinds(f: Session, h: _Handles) -> List[Int]:
    # Each kind passed to an operation of session `f`: `_OK`, or the refusal's kind code.
    var out = List[Int]()
    for k in range(5):
        try:
            if k == 0:
                _ = f.refl(h.expr)
            elif k == 1:
                _ = f.symbol("foreign_c", h.type)
            elif k == 2:
                _ = f.cite(h.fact)
            elif k == 3:
                _ = f.prove_step("foreign_step", h.step)
            else:
                _ = f.truth(h.frame)
            out.append(_OK)
        except e:
            out.append(Int(e.kind.code))
    return out^


comptime _NAMES: List[StaticString] = ["expression", "type", "fact", "step", "frame"]


def _expect(got: List[Int], want: List[Int], what: String) raises:
    var names = materialize[_NAMES]()
    for k in range(5):
        assert_equal(got[k], want[k], String(what, ": the ", names[k], " handle"))


def _all(code: Int) -> List[Int]:
    return [code, code, code, code, code]


def test_discarded() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var before = _Handles(d, "before")
    var tx = d.transaction()
    var inside = _Handles(d, "inside")
    _expect(_stale_kinds(inside), _all(_OK), "live inside its transaction")
    _expect(_stale_kinds(before), _all(_OK), "a parent handle inside a transaction")
    tx.discard()
    var kernel = Int(LibErrorKind.KERNEL.code)
    _expect(_stale_kinds(inside), _all(kernel), "made inside a discarded transaction")
    # Session operations refuse them the same way.
    var d_ops = _foreign_kinds(d, inside)
    _expect(d_ops, _all(kernel), "passed to the session after the discard")
    # The parent reuses the dropped ids; the handles stay stale and the parent's own stay live.
    _ = _Handles(d, "after")
    _expect(_stale_kinds(inside), _all(kernel), "after the parent reuses their ids")
    _expect(_stale_kinds(before), _all(_OK), "a parent handle after the discard")
    _ = bank.committed()


def test_committed() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var tx = d.transaction()
    var inside = _Handles(d, "inside")
    var kept = tx.commit(types=[inside.type], steps=[inside.step])
    var kernel = Int(LibErrorKind.KERNEL.code)
    _expect(_stale_kinds(inside), _all(kernel), "made inside a committed transaction and not reissued")
    _expect(_foreign_kinds(d, inside), _all(kernel), "passed to the session after the commit")
    # The reissued type and step are usable in the parent.
    assert_equal(kept.types()[0].format(), "t_inside", "the retained type")
    _ = d.symbol("c_kept", kept.types()[0])
    d._premise(kept.steps()[0])
    _ = kept.steps()[0].proof()
    _ = kept.steps()[0].format()
    _ = bank.committed()


def _from_dropped_fork(d: Session) raises -> _Handles:
    # Handles of a fork that is dropped on return.
    var g = d.fork()
    return _Handles(g, "dropped")


def test_foreign() raises:
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    var mine = _Handles(d, "mine")
    var wrong = Int(LibErrorKind.WRONG_KERNEL.code)
    var f = d.fork()
    var theirs = _Handles(f, "theirs")
    _expect(_foreign_kinds(f, mine), _all(wrong), "the original's handle passed to the fork")
    _expect(_foreign_kinds(d, theirs), _all(wrong), "the fork's handle passed to the original")
    # A dropped fork's handles keep its state, stay readable, and stay foreign.
    var dropped = _from_dropped_fork(d)
    _expect(_stale_kinds(dropped), _all(_OK), "a dropped fork's handle read on its own")
    _expect(_foreign_kinds(d, dropped), _all(wrong), "a dropped fork's handle passed to the original")
    # An unrelated session over another bank.
    var bank2 = DagBank()
    var w2 = ArcPointer(bank2.writer())
    checked_bank(bank2, w2)
    var view2 = w2[].view()
    var e = Session._over(bank2, view2, 0, view2.top())
    _expect(_foreign_kinds(e, mine), _all(wrong), "a handle passed to a session of another bank")
    # The original still works with its own.
    _expect(_stale_kinds(mine), _all(_OK), "the original's own handles")
    _ = bank.committed()
    _ = bank2.committed()


def _declarations(d: Session, tag: String) raises -> Tuple[Definition, Class]:
    # A definition and a class, made in one session.
    var defn = d.define(String("def_", tag), d.true_())
    var cb = d.class_(String("Cls_", tag))
    _ = cb.type_var(String("a_", tag))
    return (defn, cb.finish(d.true_()))


def _declaration_kinds(d: Session, h: Tuple[Definition, Class]) -> List[Int]:
    # Each handle read, then passed to `d`: `_OK`, or the refusal's kind code.
    var out = List[Int]()
    for k in range(4):
        try:
            if k == 0:
                _ = h[0].symbol()
            elif k == 1:
                _ = h[1].name()
            elif k == 2:
                _ = d.cite(h[0].equation())
            else:
                _ = d.of_class(d.type_var("probe", [h[1]]), h[1])
            out.append(_OK)
        except e:
            out.append(Int(e.kind.code))
    return out^


def test_declarations() raises:
    # The M3 handles (a definition, a class) follow G6 as the others do: stale after a discard, a checkout below them
    # and a merge of their fork; foreign to another session.
    var bank = DagBank()
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var view = w[].view()
    var d = Session._over(bank, view, 0, view.top())
    _ = d.declare_type("t")
    var kernel = Int(LibErrorKind.KERNEL.code)
    var wrong = Int(LibErrorKind.WRONG_KERNEL.code)
    var four: List[Int] = [kernel, kernel, kernel, kernel]
    var tx = d.transaction()
    var inside = _declarations(d, "tx")
    tx.discard()
    var got = _declaration_kinds(d, inside)
    for k in range(4):
        assert_equal(got[k], four[k], String("a discarded transaction's declaration handle ", k))
    var snap = d.snapshot()
    var later = _declarations(d, "later")
    d.checkout(snap)
    got = _declaration_kinds(d, later)
    for k in range(4):
        assert_equal(got[k], four[k], String("a declaration handle after a checkout below it ", k))
    var mine = _declarations(d, "mine")
    var f = d.fork()
    var theirs = _declarations(f, "theirs")
    got = _declaration_kinds(d, theirs)
    for k in range(2):
        assert_equal(got[k], _OK, String("a fork's declaration handle read on its own ", k))
    for k in range(2, 4):
        assert_equal(got[k], wrong, String("a fork's declaration handle passed to the parent ", k))
    d.merge(f)
    got = _declaration_kinds(d, theirs)
    for k in range(2):
        assert_equal(got[k], kernel, String("a merged fork's declaration handle ", k))
    got = _declaration_kinds(d, mine)
    for k in range(4):
        assert_equal(got[k], _OK, String("the parent's own declaration handle ", k))
    # A class builder holding a type variable made in a discarded transaction is stale (S2's review).
    var cb = d.class_("Builder")
    var btx = d.transaction()
    _ = cb.type_var("b_builder")
    btx.discard()
    var stale = False
    try:
        _ = cb.finish(d.true_())
    except e:
        stale = e.kind == LibErrorKind.KERNEL and "stale handle (G6)" in String(e)
    assert_true(stale, "a builder whose type variable was discarded is stale")
    _ = bank.committed()


def run() raises:
    """Run the test's checks."""
    test_discarded()
    test_committed()
    test_foreign()
    test_declarations()
    print("test_ws_session_stale: ok")


def main() raises:
    run()
