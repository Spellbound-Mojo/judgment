"""Law bundles over the bank session (`bundles`).

Ring, field, polynomial, class and failure cases with session handles. Every ring and field law
is stated here independently of judgment_shell, and the kernel confirms them
by accepting them as a literal kind's laws; the standard schemas validate
them, a law in another slot, a wrong ACU declaration or unit, a mistyped
constant, a duplicate or missing slot, a short budget and another session
are refused. Polynomial evaluation laws validate and refuse rotation. A
class ring fills a bundle at a concrete and a sorted carrier. Generic
bundles check type arguments, liveness and law kinds.
"""
from std.collections import Dict
from std.memory import ArcPointer
from std.testing import assert_equal, assert_true

from termbank import Budget
from termbank.dag import DagBank, DagWriter, T_PROOF
from judgment_core import LiteralImpl, LiteralLaw, LiteralOp
from judgment_core.checker import DagCheckView, check_dag_chunk, core_prefix, rows_verdict
from judgment_core.checker.theory import check_theory
from judgment_core.checker_base import Chunk
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_shell.errors import LibErrorKind
from judgment_shell._dag_bundle_records import BundleSchema, LawBundle
from judgment_shell._dag_bundles import (
    _governed, _same_authored, acu_declaration, bundle_from_instance, schemas, validate,
)
from judgment_shell._dag_matching import _acu_declarations
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import Class, Declaration, Expr, Fact, dag_arrow, forall, dag_iff, implies
from judgment_shell.ws_session import Session
from library.support.dag_identity import checked_bank


def _proofs(d: Session) raises -> Int:
    # The workspace's proof rows: what a refused operation must not leave behind (authored syntax goes stale instead).
    var view = d._state[].ws[][].view()
    return Int(view.counts_at(view.top())[T_PROOF])


def _session(mut bank: DagBank) raises -> Session:
    var w = ArcPointer(bank.writer())
    checked_bank(bank, w)
    var bv = w[].view()
    return Session._over(bank, bv, 0, bv.top())


def _imps(parts: List[Expr]) raises -> Expr:
    var result = parts[len(parts) - 1]
    for i in range(len(parts) - 2, -1, -1):
        result = implies(parts[i], result)
    return result


def _all(xs: List[Expr], body: Expr) raises -> Expr:
    var result = body
    for i in range(len(xs) - 1, -1, -1):
        result = forall(xs[i], result)
    return result


def _guard(dom: Optional[Expr], xs: List[Expr], body: Expr) raises -> Expr:
    # `D x₁ → … → D xₙ → body` for a kind with a domain.
    if not dom:
        return body
    var parts = List[Expr]()
    for x in xs:
        parts.append(dom.value()(x))
    parts.append(body)
    return _imps(parts)


def _acu(d: Session, f: Expr, unit: Expr, a: Expr, b: Expr, c: Expr,
         tag: String) raises -> Declaration:
    var assoc = d.axiom(String(tag, ".assoc"), _all([a, b, c], f(f(a, b), c) == f(a, f(b, c))))
    var comm = d.axiom(String(tag, ".comm"), _all([a, b], f(a, b) == f(b, a)))
    var unit_law = d.axiom(String(tag, ".unit"), forall(a, f(unit, a) == a))
    return d.acu_operator(f, unit, assoc, comm, unit_law)


def _validates(d: Session, bundle: LawBundle, schema: BundleSchema) raises:
    var budget = Budget(100_000_000)
    validate(d, bundle, schema, budget)


def _refused(d: Session, bundle: LawBundle, schema: BundleSchema, kind: LibErrorKind,
             text: String) raises -> Bool:
    var budget = Budget(100_000_000)
    try:
        validate(d, bundle, schema, budget)
    except e:
        return e.kind == kind and text in e.message
    return False


def _ring_case(field: Bool, domain: Bool, acu_first: Bool) raises:
    var bank = DagBank()
    var d = _session(bank)
    var t = d.declare_type("T")
    var prop = d.prop_type()
    var tt = dag_arrow(t, t)
    var ttt = dag_arrow(t, tt)
    var ttp = dag_arrow(t, dag_arrow(t, prop))
    var zero = d.symbol("zero", t)
    var one = d.symbol("one", t)
    var add = d.symbol("add", ttt)
    var mul = d.symbol("mul", ttt)
    var neg = d.symbol("neg", tt)
    var inv: Optional[Expr] = None
    if field:
        inv = d.symbol("inv", tt)
    var lt = d.symbol("lt", ttp)
    var le = d.symbol("le", ttp)
    var dom: Optional[Expr] = None
    if domain:
        dom = d.symbol("dom", dag_arrow(t, prop))
    var x = d.bound_var("x", t)
    var u = d.bound_var("u", t)
    var v = d.bound_var("v", t)
    var r = d.bound_var("r", t)
    var s = d.bound_var("s", t)
    var w = d.bound_var("w", t)
    var add_acu: Optional[Declaration] = None
    var mul_acu: Optional[Declaration] = None
    if acu_first:
        add_acu = _acu(d, add, zero, u, v, w, "add")
        mul_acu = _acu(d, mul, one, u, v, w, "mul")
    # The laws a literal kind needs (Definition C-5), stated independently of judgment_shell.
    var stmts = List[Tuple[Int, Int, Expr]]()
    if dom:
        var dm = dom.value()
        stmts.append((0, 1, dm(zero)))
        stmts.append((0, 2, dm(one)))
        stmts.append((0, 3, _all([u, v], _guard(dom, [u, v], dm(add(u, v))))))
        stmts.append((0, 4, _all([u, v], _guard(dom, [u, v], dm(mul(u, v))))))
        stmts.append((0, 5, _all([x], _guard(dom, [x], dm(neg(x))))))
    stmts.append((0, 6, _all([x], _guard(dom, [x], add(x, neg(x)) == zero))))
    stmts.append((0, 7, _all([r, s, w], _guard(dom, [r, s, w], mul(r, add(s, w)) == add(mul(r, s), mul(r, w))))))
    stmts.append((1, 1, _all([x], _guard(dom, [x], ~lt(x, x)))))
    stmts.append((1, 2, _all([r, s, w], _guard(dom, [r, s, w], _imps([lt(r, s), lt(s, w), lt(r, w)])))))
    stmts.append((1, 3, _all([u, v], _guard(dom, [u, v], lt(u, v) | ((u == v) | lt(v, u))))))
    var mono = implies(lt(r, s), lt(add(r, w), add(s, w)))
    stmts.append((1, 4, _all([r, s, w], _guard(dom, [r, s, w], mono))))
    var pos = _imps([lt(zero, u), lt(zero, v), lt(zero, mul(u, v))])
    stmts.append((1, 5, _all([u, v], _guard(dom, [u, v], pos))))
    stmts.append((1, 6, lt(zero, one)))
    stmts.append((1, 7, _all([u, v], _guard(dom, [u, v], dag_iff(le(u, v), lt(u, v) | (u == v))))))
    if field:
        var nonzero = ~(x == zero)
        if dom:
            stmts.append((2, 1, _all([x], _guard(dom, [x], implies(nonzero, dom.value()(inv.value()(x)))))))
        stmts.append((2, 2, _all([x], _guard(dom, [x], implies(nonzero, mul(x, inv.value()(x)) == one)))))
    var families: List[String] = ["R", "O", "F"]
    var cited = List[Tuple[LiteralLaw, Fact]]()
    var laws = List[Tuple[String, Fact]]()
    for st in stmts:
        var name = String(families[st[0]], st[1])
        var fact = d.axiom(String("laws.", name), st[2])
        cited.append((LiteralLaw(UInt8(st[0]), UInt8(st[1])), fact))
        if field or st[0] == 0:
            laws.append((name, fact))
    if not acu_first:
        # Laws authored before their operators became ACU are compared canonical for the current signature.
        add_acu = _acu(d, add, zero, u, v, w, "add")
        mul_acu = _acu(d, mul, one, u, v, w, "mul")
    var binds: List[Tuple[LiteralOp, Expr]] = [
        (LiteralOp.ZERO, zero), (LiteralOp.ONE, one), (LiteralOp.ADD, add), (LiteralOp.MUL, mul),
        (LiteralOp.NEG, neg), (LiteralOp.LT, lt), (LiteralOp.LE, le),
    ]
    if field:
        binds.append((LiteralOp.INV, inv.value()))
    var implementation = LiteralImpl.EXACT_RATIONAL if field else LiteralImpl.EXACT_INTEGER
    _ = d.literal_kind("lit", implementation, t, dom, binds, cited)
    # `True` is a wrong law: the literal kind evaluates O6, `lt(zero, one)`, to `True`, but validation compares the
    # statements as written.
    var wrong = d.axiom("wrong", d.true_())
    var constants: List[Tuple[String, Expr]] = [
        ("zero", zero), ("one", one), ("add", add), ("mul", mul), ("neg", neg),
    ]
    if field:
        constants.extend([("inv", inv.value()), ("lt", lt), ("le", le)])
    if dom:
        constants.append(("domain", dom.value()))
    var acus: List[Tuple[String, Declaration]] = [("add_acu", add_acu.value()), ("mul_acu", mul_acu.value())]
    var standard = schemas()
    ref schema = standard[1 if field else 0]
    var bundle = LawBundle(d, schema.name, constants^, laws^, acus^)
    _validates(d, bundle, schema)
    if dom:
        # An ACU operator's operands written in another order state the same law: one canonical node (Scalar's R3,
        # authored from an instantiated clause).
        var dm = dom.value()
        var flipped = d.axiom("laws.R3_flipped", _all([u, v], _guard(dom, [u, v], dm(add(v, u)))))
        var reordered = bundle.copy()
        for i in range(len(reordered.laws)):
            if reordered.laws[i][0] == "R3":
                reordered.laws[i] = ("R3", flipped)
        _validates(d, reordered, schema)
        # A curried application `add(u)(v)` is the spine `add(u, v)` (Scalar's R3, authored by instantiating a
        # clause), in either order.
        var curried = d.axiom("laws.R3_curried", _all([u, v], _guard(dom, [u, v], dm(add(u)(v)))))
        var curried_flipped = d.axiom("laws.R3_curried_flipped", _all([u, v], _guard(dom, [u, v], dm(add(v)(u)))))
        for law in [curried, curried_flipped]:
            var spine = bundle.copy()
            for i in range(len(spine.laws)):
                if spine.laws[i][0] == "R3":
                    spine.laws[i] = ("R3", law)
            _validates(d, spine, schema)
    var budget = Budget(100_000_000)
    var found = acu_declaration(d, add, budget)
    assert_true(Bool(found) and found.value().declaration() == add_acu.value().declaration(),
                "the governing ACU declaration of an operator")
    assert_true(not acu_declaration(d, neg, budget), "no ACU declaration for neg")
    var swapped = bundle.copy()
    swapped.acu_laws[0] = ("add_acu", mul_acu.value())
    assert_true(_refused(d, swapped, schema, LibErrorKind.SHAPE, "add_acu"),
                "another valid ACU declaration cannot fill this operator's slot")
    var wrong_unit = bundle.copy()
    wrong_unit.constants[0] = ("zero", one)
    assert_true(_refused(d, wrong_unit, schema, LibErrorKind.SHAPE, "add_acu"),
                "ACU validation compares the specialized unit")
    for i in range(len(bundle.laws)):
        var bad = bundle.copy()
        var slot = bad.laws[i][0]
        bad.laws[i] = (slot, wrong)
        assert_true(_refused(d, bad, schema, LibErrorKind.SHAPE, slot), "each misstated law names its slot")
    for i in range(len(bundle.acu_laws)):
        var bad = bundle.copy()
        var slot = bad.acu_laws[i][0]
        _ = bad.acu_laws.pop(i)
        bad.laws.append((slot, wrong))
        assert_true(_refused(d, bad, schema, LibErrorKind.SHAPE, slot), "a fact does not fill an ACU slot")
    var moved = bundle.copy()
    _ = moved.laws.pop(len(moved.laws) - 1)
    var last = bundle.laws[len(bundle.laws) - 1][0]
    moved.acu_laws.append((last, add_acu.value()))
    assert_true(_refused(d, moved, schema, LibErrorKind.SHAPE, last), "an ACU declaration states no law")
    for i in range(len(bundle.constants)):
        var bad = bundle.copy()
        var name = bad.constants[i][0]
        # Swap the constant for a differently typed one.
        bad.constants[i] = (name, neg if name == "zero" or name == "one" else d.true_())
        assert_true(_refused(d, bad, schema, LibErrorKind.SHAPE, ""), "constant types are checked")
    var term = bundle.copy()
    term.constants[0] = ("zero", neg(one))
    assert_true(_refused(d, term, schema, LibErrorKind.SHAPE, "zero"), "a constant slot holds a constant")
    var duplicate = bundle.copy()
    duplicate.constants.append(duplicate.constants[0].copy())
    assert_true(_refused(d, duplicate, schema, LibErrorKind.FORMAT, ""), "duplicate slots are FORMAT")
    var missing = bundle.copy()
    _ = missing.laws.pop()
    assert_true(_refused(d, missing, schema, LibErrorKind.FORMAT, ""), "missing required laws are FORMAT")
    var short = Budget(0)
    var limited = False
    try:
        validate(d, bundle, schema, short)
    except e:
        limited = e.kind == LibErrorKind.LIMIT
    assert_true(limited, "validation spends the shared budget")
    var other_bank = DagBank()
    var other = _session(other_bank)
    assert_true(_refused(other, bundle, schema, LibErrorKind.WRONG_KERNEL, ""), "bundle ownership is checked")
    _ = bank.committed()


def test_ring_and_field() raises:
    for domain in range(2):
        for field in range(2):
            _ring_case(Bool(field), Bool(domain), domain == 0)


def test_polynomial() raises:
    var bank = DagBank()
    var d = _session(bank)
    var poly = d.declare_type("Poly")
    var scalar = d.declare_type("Scalar")
    var base = d.declare_type("Base")
    var prop = d.prop_type()
    var environment = dag_arrow(scalar, scalar)
    var slots: List[Tuple[String, TypeExpr]] = [
        ("zero", poly), ("one", poly), ("add", dag_arrow(poly, dag_arrow(poly, poly))),
        ("mul", dag_arrow(poly, dag_arrow(poly, poly))), ("neg", dag_arrow(poly, poly)),
        ("coeff", dag_arrow(base, poly)), ("pow", dag_arrow(poly, dag_arrow(base, poly))),
        ("peval", dag_arrow(poly, dag_arrow(environment, scalar))),
        ("X", dag_arrow(scalar, poly)), ("pconst", dag_arrow(scalar, poly)),
        ("scalar_zero", scalar), ("scalar_add", dag_arrow(scalar, dag_arrow(scalar, scalar))),
        ("scalar_mul", dag_arrow(scalar, dag_arrow(scalar, scalar))),
        ("integer", dag_arrow(scalar, prop)), ("finite", dag_arrow(scalar, prop)),
        ("finite_real", dag_arrow(scalar, prop)),
    ]
    var constants = List[Tuple[String, Expr]]()
    var terms = List[Expr]()
    for slot in slots:
        terms.append(d.symbol(slot[0], slot[1]))
        constants.append((slot[0], terms[len(terms) - 1]))
    var pa = d.bound_var("pa", poly)
    var pb = d.bound_var("pb", poly)
    var rho = d.bound_var("rho", environment)
    var sv = d.bound_var("sv", scalar)
    var i = d.bound_var("i", scalar)
    var names: List[String] = ["eval_add", "eval_mul", "eval_X", "eval_pconst"]
    var laws = List[Tuple[String, Fact]]()
    for n in range(4):
        var statement: Expr
        if n < 2:
            var lhs = terms[7](terms[2 + n](pa, pb), rho)
            var rhs = terms[11 + n](terms[7](pa, rho), terms[7](pb, rho))
            var guard = forall(i, implies(terms[13](i), terms[14](rho(i))))
            statement = _all([pa, pb, rho], implies(guard, lhs == rhs))
        else:
            var lhs = terms[7](terms[6 + n](sv), rho)
            var rhs = rho(sv) if n == 2 else sv
            var guard = terms[13 if n == 2 else 15](sv)
            statement = _all([sv, rho], implies(guard, lhs == rhs))
        laws.append((names[n], d.axiom(String("law.", names[n]), statement)))
    var standard = schemas()
    var bundle = LawBundle(d, "PolynomialEvaluation", constants^, laws^)
    _validates(d, bundle, standard[2])
    for k in range(4):
        var bad = bundle.copy()
        var slot = bad.laws[k][0]
        bad.laws[k] = (slot, bundle.laws[(k + 1) % 4][1])
        assert_true(_refused(d, bad, standard[2], LibErrorKind.SHAPE, slot), "each evaluation mismatch names its slot")
    _ = bank.committed()


def test_classes() raises:
    var bank = DagBank()
    var d = _session(bank)
    var concrete = d.declare_type("Concrete")
    var cb = d.class_("Ring")
    var a = cb.type_var("a")
    var names: List[String] = ["zero", "one", "add", "mul", "neg"]
    for k in range(len(names)):
        var type = a if k < 2 else dag_arrow(a, dag_arrow(a, a)) if k < 4 else dag_arrow(a, a)
        _ = cb.parameter(String("class.", names[k]), type)
    var ring = cb.finish(d.true_())
    d.instance(concrete, ring, d.axiom("member", ring.membership(concrete)))
    var sorted = d.type_var("a", [ring])
    var zero = d.import_symbol("class.zero", [sorted])
    var one = d.import_symbol("class.one", [sorted])
    var add = d.import_symbol("class.add", [sorted])
    var mul = d.import_symbol("class.mul", [sorted])
    var neg = d.import_symbol("class.neg", [sorted])
    var x = d.bound_var("x", sorted)
    var y = d.bound_var("y", sorted)
    var z = d.bound_var("z", sorted)
    _ = _acu(d, add, zero, x, y, z, "class.add")
    _ = _acu(d, mul, one, x, y, z, "class.mul")
    _ = d.axiom("class.R6", forall(x, add(x, neg(x)) == zero))
    _ = d.axiom("class.R7", _all([x, y, z], mul(x, add(y, z)) == add(mul(x, y), mul(x, z))))
    var standard = schemas()
    var budget = Budget(100_000_000)
    var carriers: List[TypeExpr] = [concrete, sorted]
    for carrier in carriers:
        var bundle = bundle_from_instance(d, standard[0], carrier, [("class", ring)], budget)
        assert_true(len(bundle.constants) == 5 and len(bundle.laws) == 2 and len(bundle.acu_laws) == 2,
                    "a class ring fills all required slots without a domain")
        var memo_zero = bundle.constant(d, "zero", budget)
        assert_equal(memo_zero.node(), d.import_symbol("class.zero", [carrier]).node(),
                     "overloaded constants are instantiated at the requested carrier")
        assert_true(len(bundle.law_type_args) == 2 and bundle.law_type_args[0][1][0].node() == carrier.node(),
                    "class theorem substitutions are explicit in the returned bundle")
        validate(d, bundle, standard[0], budget)
    var outside = False
    try:
        _ = bundle_from_instance(d, standard[0], d.prop_type(), [("class", ring)], budget)
    except e:
        outside = e.kind == LibErrorKind.SHAPE
    assert_true(outside, "class filling checks sort admissibility first")
    var unmapped = False
    var rows = _proofs(d)
    try:
        _ = bundle_from_instance(d, standard[0], concrete, [("missing", ring)], budget)
    except e:
        unmapped = e.kind == LibErrorKind.FORMAT and "zero" in e.message
    assert_true(unmapped, "mapping errors name the missing slot")
    assert_equal(_proofs(d), rows, "a refused filling leaves no proof rows (G9)")
    _ = bank.committed()


def test_generic() raises:
    var bank = DagBank()
    var d = _session(bank)
    var t = d.declare_type("T")
    var cb = d.class_("C")
    _ = cb.type_var("c")
    var cls = cb.finish(d.true_())
    d.instance(t, cls, d.axiom("T_in_C", cls.membership(t)))
    var c0 = d.symbol("c0", t)
    var alpha = d.type_var("alpha", [cls])
    var g = d.bound_var("g", alpha)
    var refl = d.axiom("refl", forall(g, g == g))
    var standard = schemas()
    var generic = LawBundle(d, "Generic", [], [("refl", refl)])
    _validates(d, generic, standard[3])
    var good: List[TypeExpr] = [t]
    generic.law_type_args = [("refl", good^)]
    _validates(d, generic, standard[3])
    var bad: List[TypeExpr] = [d.prop_type()]
    generic.law_type_args = [("refl", bad^)]
    assert_true(_refused(d, generic, standard[3], LibErrorKind.KERNEL, "refl"),
                "Generic still checks type substitution admissibility")
    var definition = d.define("c1", c0)
    var not_a_law = LawBundle(d, "Generic", [], [("not_a_law", definition.equation())])
    assert_true(_refused(d, not_a_law, standard[3], LibErrorKind.SHAPE, "not_a_law"),
                "a definition's equation does not fill a law slot")
    var other_bank = DagBank()
    var other = _session(other_bank)
    var foreign = LawBundle(d, "Generic", [("foreign", other.true_())], [])
    assert_true(_refused(d, foreign, standard[3], LibErrorKind.WRONG_KERNEL, "foreign"),
                "individual slot ownership is checked")
    var tx = d.transaction()
    var temporary = d.axiom("temporary", d.true_())
    var stale = LawBundle(d, "Generic", [], [("temporary", temporary)])
    _validates(d, stale, standard[3])
    tx.discard()
    assert_true(_refused(d, stale, standard[3], LibErrorKind.KERNEL, "temporary"),
                "a bundle's handles are valid while their rows are (G6)")
    _ = bank.committed()


def test_acu_instances() raises:
    # A polymorphic constant made ACU at T only: its operands match as a multiset at T, in order at U.
    var bank = DagBank()
    var d = _session(bank)
    var t = d.declare_type("T")
    var u_type = d.declare_type("U")
    var alpha = d.type_var("alpha")
    _ = d.symbol("pop", dag_arrow(alpha, dag_arrow(alpha, alpha)))
    _ = d.symbol("pz", alpha)
    var pt = d.import_symbol("pop", [t])
    var a = d.bound_var("a", t)
    var b = d.bound_var("b", t)
    var c = d.bound_var("c", t)
    _ = _acu(d, pt, d.import_symbol("pz", [t]), a, b, c, "pop")
    var pu = d.import_symbol("pop", [u_type])
    var p = d.symbol("p", t)
    var q = d.symbol("q", t)
    var r = d.symbol("r", u_type)
    var s = d.symbol("s", u_type)
    var budget = Budget(100_000_000)
    var acu = _acu_declarations(d, budget)
    var at_t = pt(p, q)
    var flipped_t = pt(q, p)
    var governed_t = _governed(d, acu, at_t._row, flipped_t._row, budget)
    assert_true(_same_authored(d._state[], at_t._row, flipped_t._row, governed_t, budget), "ACU at T: a multiset")
    var at_u = pu(r, s)
    var flipped_u = pu(s, r)
    var governed_u = _governed(d, acu, at_u._row, flipped_u._row, budget)
    assert_true(not _same_authored(d._state[], at_u._row, flipped_u._row, governed_u, budget), "not ACU at U: in order")


def test_scoped_binders() raises:
    # A binder that reuses an enclosing variable pairs it in its body only: after `∀x. Q x`, the outer `x` is still
    # paired with `a`, so `∀x. ((∀x. Q x) ∧ R x)` is `∀a. ((∀b. Q b) ∧ R a)`, and not `∀a. ((∀b. Q a) ∧ R a)`.
    var bank = DagBank()
    var d = _session(bank)
    var t = d.declare_type("T")
    var q = d.symbol("Q", dag_arrow(t, d.prop_type()))
    var r = d.symbol("R", dag_arrow(t, d.prop_type()))
    var x = d.bound_var("x", t)
    var a = d.bound_var("a", t)
    var b = d.bound_var("b", t)
    var shadowing = forall(x, forall(x, q(x)) & r(x))
    var renamed = forall(a, forall(b, q(b)) & r(a))
    var budget = Budget(100_000_000)
    var none = Dict[UInt32, Bool]()
    assert_true(_same_authored(d._state[], shadowing._row, renamed._row, none, budget), "the outer pairing restored")
    var crossed = forall(a, forall(b, q(a)) & r(a))
    assert_true(not _same_authored(d._state[], shadowing._row, crossed._row, none, budget), "the inner pairing holds")


def test_shared_authored_comparison() raises:
    var bank = DagBank()
    var d = _session(bank)
    var t = d.declare_type("sharing.T")
    var f = d.symbol("sharing.f", dag_arrow(t, dag_arrow(t, t)))
    var x = d.bound_var("sharing.x", t)
    var y = d.bound_var("sharing.y", t)
    var left = x
    var right = y
    for _ in range(14):
        left = f(left, left)
        right = f(right, right)
    var a = forall(x, left == x)
    var b = forall(y, right == y)
    var acu = Dict[UInt32, Bool]()
    var small = Budget(2000)
    assert_true(_same_authored(d._state[], a._row, b._row, acu, small), "shared bodies compare up to binder renaming")
    var outside = Budget(2000)
    assert_true(not _same_authored(d._state[], left._row, right._row, acu, outside), "the same pair is unequal outside its binders")
    # Within one comparison, reuse the body pair under its binder and then free. The environment must be in the key.
    var mixed_a = implies(a, left == left)
    var mixed_b = implies(b, right == right)
    var mixed_budget = Budget(4000)
    assert_true(not _same_authored(d._state[], mixed_a._row, mixed_b._row, acu, mixed_budget))
    var tiny = Budget(0)
    var refused = False
    try:
        _ = _same_authored(d._state[], a._row, b._row, acu, tiny)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)


def run() raises:
    """Run the test's checks."""
    test_shared_authored_comparison()
    test_ring_and_field()
    test_acu_instances()
    test_scoped_binders()
    test_polynomial()
    test_classes()
    test_generic()
    print("test_dag_bundles: ok")


def main() raises:
    run()
