"""ACU operators, literal kinds and literals in a session over a bank snapshot (P5.2; Scalar port X2's session side).

`acu_operator`, `literal_kind` and `literal` take the old `Declaration`'s shapes with session handles. After an ACU
declaration the session's terms are canonical for it (spines flattened); after a literal kind its literals evaluate.
Each refusal leaves the session as it was, and a declaration handle goes stale with its row (G6).
"""
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from apn_mojo import Integer
from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_DECL
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp, LiteralValue
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._ws_snapshots import Snapshot, _snapshot
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Declaration, Expr, Fact, dag_arrow, forall, dag_iff, implies, dag_lambda
from judgment_shell.ws_session import Session

from library.judgment_shell.ws_literal_fixture import _Int, _binds
from library.support.dag_identity import checked_bank

def _decls(d: Session) raises -> Int:
    var v = d._state[].ws[][].view()
    return Int(v.counts_at(v.top())[T_DECL])


def _session(mut bank: DagBank) raises -> Session:
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    return Session._over(bank, bv, 0, bv.top())


def test_acu_and_literals() raises:
    var bank = DagBank()
    var z = _Int(_session(bank))
    var laws = z.literal_laws()
    var al = z.acu_laws(z.add, z.zero, "add")
    var ml = z.acu_laws(z.mul, z.one, "mul")
    var before = (z.add(z.add(z.x, z.y), z.w)).node() == (z.add(z.x, z.add(z.y, z.w))).node()
    assert_true(not before, "before the ACU declaration the two groupings differ")
    _ = z.d.acu_operator(z.add, z.zero, al[0], al[1], al[2])
    _ = z.d.acu_operator(z.mul, z.one, ml[0], ml[1], ml[2])
    assert_equal((z.add(z.add(z.x, z.y), z.w)).node(), (z.add(z.x, z.add(z.y, z.w))).node(), "the session's spines are flattened")
    var binds: List[Tuple[LiteralOp, Expr]] = [
        (LiteralOp.ZERO, z.zero), (LiteralOp.ONE, z.one), (LiteralOp.ADD, z.add), (LiteralOp.MUL, z.mul),
        (LiteralOp.NEG, z.neg), (LiteralOp.LT, z.lt), (LiteralOp.LE, z.le),
    ]
    var kind = z.d.literal_kind("intlit", LiteralImpl.EXACT_INTEGER, z.t, None, binds, laws)
    var two = z.d.literal(kind, LiteralValue(Integer(2)))
    var four = z.d.literal(kind, LiteralValue(Integer(4)))
    assert_equal(two.format(), "2", "a literal is written as its value")
    assert_equal(z.add(two, two).node(), four.node(), "add(2, 2) is the literal 4")
    assert_equal(z.lt(z.zero, two).node(), z.d.true_().node(), "lt(0, 2) evaluates to True")
    _ = z.d.axiom("four", z.add(two, two) == z.mul(two, two))
    # The kind by its name gives the same declaration; an unknown name is NO_MATCH.
    var named = z.d.literal_kind_named("intlit")
    assert_equal(named.declaration(), kind.declaration(), "the kind by name")
    assert_equal(z.d.literal(named, LiteralValue(Integer(2))).node(), two.node(), "a literal through the named kind")
    var missing = -1
    try:
        _ = z.d.literal_kind_named("nolit")
    except e:
        missing = Int(e.kind.code)
    assert_equal(missing, Int(LibErrorKind.NO_MATCH.code), "an unknown literal kind")


def test_refusals_change_nothing() raises:
    var bank = DagBank()
    var z = _Int(_session(bank))
    var al = z.acu_laws(z.add, z.zero, "add")
    var decls = _decls(z.d)
    var kinds = List[LibErrorKind]()
    # A unit without its law.
    try:
        _ = z.d.acu_operator(z.add, z.zero, al[0], al[1], None)
    except e:
        kinds.append(e.kind)
    # The commutativity law in associativity's place: the kernel refuses the declaration.
    try:
        _ = z.d.acu_operator(z.add, z.zero, al[1], al[0], al[2])
    except e:
        kinds.append(e.kind)
    # A law that does not exist.
    try:
        _ = z.d.literal_kind("bad", LiteralImpl.EXACT_INTEGER, z.t, None, List[Tuple[LiteralOp, Expr]](),
                             [(LiteralLaw(0, 9), al[0])])
    except e:
        kinds.append(e.kind)
    assert_equal(_decls(z.d), decls, "the first refusals declared nothing")
    # A literal of a declaration that is not a literal kind.
    var acu = z.d.acu_operator(z.add, z.zero, al[0], al[1], al[2])
    decls = _decls(z.d)
    try:
        _ = z.d.literal(acu, LiteralValue(Integer(1)))
    except e:
        kinds.append(e.kind)
    # A handle of another session.
    var bank2 = DagBank()
    var other = _Int(_session(bank2))
    try:
        _ = other.d.acu_operator(z.mul, z.one, al[0], al[1], al[2])
    except e:
        kinds.append(e.kind)
    assert_equal(len(kinds), 5, "every call is refused")
    assert_true(kinds[0] == LibErrorKind.SHAPE, "a unit without its law is SHAPE")
    assert_true(kinds[1] == LibErrorKind.KERNEL, "a wrong law is the kernel's refusal")
    assert_true(kinds[2] == LibErrorKind.SHAPE, "a law that does not exist is SHAPE")
    assert_true(kinds[3] == LibErrorKind.SHAPE, "a literal of an ACU declaration is SHAPE")
    assert_true(kinds[4] == LibErrorKind.WRONG_KERNEL, "a foreign handle is WRONG_KERNEL")
    assert_equal(_decls(z.d), decls, "the refusals declared nothing")


def test_parts_are_not_laws() raises:
    # A specification's law states associativity, but it is a part of the specification's declaration: refused up
    # front as SHAPE, here and among a literal kind's laws.
    var bank = DagBank()
    var z = _Int(_session(bank))
    var al = z.acu_laws(z.add, z.zero, "add")
    var v = z.d.bound_var("v", z.t)
    var x = z.x
    var y = z.y
    var w = z.w
    var f = z.add
    var assoc = forall(x, forall(y, forall(w, f(f(x, y), w) == f(x, f(y, w)))))
    var witness = z.d.axiom("witness", forall(v, implies(v == z.zero, assoc)))
    var spec = z.d.specification(["chosen"], witness)
    var part = spec.law()
    var decls = _decls(z.d)
    var kinds = List[LibErrorKind]()
    try:
        _ = z.d.acu_operator(z.add, z.zero, part, al[1], al[2])
    except e:
        kinds.append(e.kind)
    try:
        _ = z.d.acu_operator(z.add, z.zero, al[0], al[1], part)
    except e:
        kinds.append(e.kind)
    try:
        _ = z.d.literal_kind("bad", LiteralImpl.EXACT_INTEGER, z.t, None, List[Tuple[LiteralOp, Expr]](),
                             [(LiteralLaw(0, 6), part)])
    except e:
        kinds.append(e.kind)
    assert_equal(len(kinds), 3, "every call is refused")
    for k in kinds:
        assert_true(k == LibErrorKind.SHAPE, "a declaration's part is not a law here: SHAPE")
    assert_equal(_decls(z.d), decls, "the refusals declared nothing")


def test_declarations_go_stale() raises:
    var bank = DagBank()
    var z = _Int(_session(bank))
    var al = z.acu_laws(z.add, z.zero, "add")
    var tx = z.d.transaction()
    var acu = z.d.acu_operator(z.add, z.zero, al[0], al[1], al[2])
    _ = acu.declaration()
    tx.discard()
    var stale = False
    try:
        _ = acu.declaration()
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "a declaration made in a discarded transaction is stale (G6)")
    stale = False
    try:
        _ = z.d.literal(acu, LiteralValue(Integer(1)))
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "a stale kind is refused as stale")


def test_kind_through_commit() raises:
    # A literal kind declared inside a transaction: the commit retains its handle, and the name finds it after.
    var bank = DagBank()
    var z = _Int(_session(bank))
    var laws = z.literal_laws()
    var al = z.acu_laws(z.add, z.zero, "add")
    var ml = z.acu_laws(z.mul, z.one, "mul")
    var tx = z.d.transaction()
    _ = z.d.acu_operator(z.add, z.zero, al[0], al[1], al[2])
    _ = z.d.acu_operator(z.mul, z.one, ml[0], ml[1], ml[2])
    var binds: List[Tuple[LiteralOp, Expr]] = [
        (LiteralOp.ZERO, z.zero), (LiteralOp.ONE, z.one), (LiteralOp.ADD, z.add), (LiteralOp.MUL, z.mul),
        (LiteralOp.NEG, z.neg), (LiteralOp.LT, z.lt), (LiteralOp.LE, z.le),
    ]
    var inside = z.d.literal_kind("intlit", LiteralImpl.EXACT_INTEGER, z.t, None, binds, laws)
    var kept = tx.commit(declarations=[inside]).declarations().copy()
    var stale = False
    try:
        _ = z.d.literal(inside, LiteralValue(Integer(3)))
    except e:
        stale = e.kind == LibErrorKind.KERNEL
    assert_true(stale, "the handle made inside the transaction is stale after its commit (G6)")
    var three = z.d.literal(kept[0], LiteralValue(Integer(3)))
    assert_equal(three.format(), "3", "the retained kind makes literals")
    assert_equal(z.d.literal(z.d.literal_kind_named("intlit"), LiteralValue(Integer(3))).node(), three.node(),
                 "and the kind by name is the same")


def _defined_before_kind(var d: Session) raises -> _Int:
    # A definition whose body holds the operations, made before the ACU declarations and the literal kind that make
    # its equation canonical otherwise.
    var z = _Int(d^)
    var laws = z.literal_laws()
    var al = z.acu_laws(z.add, z.zero, "add")
    var ml = z.acu_laws(z.mul, z.one, "mul")
    var v = z.d.bound_var("v", z.t)
    z.defs.append(z.d.define("succ2", dag_lambda(v, z.add(z.add(v, z.one), z.one))).equation())
    z.defs.append(z.d.define("two", z.add(z.one, z.one)).equation())
    _ = z.d.acu_operator(z.add, z.zero, al[0], al[1], al[2])
    _ = z.d.acu_operator(z.mul, z.one, ml[0], ml[1], ml[2])
    _ = z.d.literal_kind("intlit", LiteralImpl.EXACT_INTEGER, z.t, None, _binds(z), laws)
    return z^


def test_laws_before_declarations() raises:
    # Axioms stated before the ACU declarations and the literal kind that rewrite them, cited after: each axiom row
    # concludes its statement as read in the row's signature.
    var bank = DagBank()
    var z = _Int(_session(bank))
    var laws = z.literal_laws()
    var al = z.acu_laws(z.add, z.zero, "add")
    var ml = z.acu_laws(z.mul, z.one, "mul")
    var distributes = z.d.axiom("distributes", forall(z.x, z.mul(z.add(z.one, z.one), z.x) == z.add(z.x, z.x)))
    _ = z.d.acu_operator(z.add, z.zero, al[0], al[1], al[2])
    _ = z.d.acu_operator(z.mul, z.one, ml[0], ml[1], ml[2])
    _ = z.d.literal_kind("intlit", LiteralImpl.EXACT_INTEGER, z.t, None, _binds(z), laws)
    for law in [al[0], al[1], al[2], ml[0], laws[1][1], laws[5][1]]:
        _ = z.d.cite(law)
    _ = z.d.cite(distributes)
    _ = z.d.use(z.d.base(), distributes, [z.zero])
    # Over a sealed snapshot: the laws are authored as they read after the declarations (`import_fact`).
    var lib = DagBank()
    var w = ArcPointer(lib.writer())
    checked_bank(lib, w)
    var core_end = UInt64(lib.committed())
    var built = _Int(Session.open(_snapshot(lib^, w, 0, core_end)))
    var ls = built.literal_laws()
    var bl = built.acu_laws(built.add, built.zero, "add")
    var bm = built.acu_laws(built.mul, built.one, "mul")
    _ = built.d.acu_operator(built.add, built.zero, bl[0], bl[1], bl[2])
    _ = built.d.acu_operator(built.mul, built.one, bm[0], bm[1], bm[2])
    _ = built.d.literal_kind("intlit", LiteralImpl.EXACT_INTEGER, built.t, None, _binds(built), ls)
    var r = Session.open(built.d.seal())
    for name in ["add.assoc", "add.comm", "add.unit", "mul.assoc", "int.law1", "int.law5"]:
        _ = r.cite(r.import_fact(name))
    _ = r.use(r.base(), r.import_fact("add.comm"), [r.import_symbol("zero"), r.import_symbol("one")])


def test_definition_before_kind() raises:
    # A definition's equation cited after a literal kind that rewrites its body: in the session, and over a sealed
    # snapshot (`import_fact`).
    var bank = DagBank()
    var z = _defined_before_kind(_session(bank))
    var two = z.d.cite(z.defs[1]).format()
    assert_true("two" in two, two)
    _ = z.d.cite(z.defs[0])
    var lib = DagBank()
    var w = ArcPointer(lib.writer())
    checked_bank(lib, w)
    var core_end = UInt64(lib.committed())
    var built = _defined_before_kind(Session.open(_snapshot(lib^, w, 0, core_end)))
    var sealed = built.d.seal()
    var r = Session.open(sealed)
    var again = r.cite(r.import_fact("two")).format()
    assert_true("two" in again, again)
    _ = r.cite(r.import_fact("succ2"))


def main() raises:
    test_acu_and_literals()
    test_refusals_change_nothing()
    test_parts_are_not_laws()
    test_declarations_go_stale()
    test_kind_through_commit()
    test_definition_before_kind()
    test_laws_before_declarations()
    print("test_ws_session_x2: ok")
