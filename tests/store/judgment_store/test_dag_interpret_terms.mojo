"""IN-1 transport across independent sessions: source syntax is never target authority."""
from std.testing import assert_equal, assert_true
from apn_mojo import Integer
from termbank import Budget
from judgment_core import LiteralImpl, LiteralValue
from judgment_shell import (
    Expr, Fact, LibErrorKind, Session, Snapshot, TermView, arrow, forall, implies, lambda_, let_, open_binder,
    shared_base, transport_fix, view,
)
from judgment_store import TypeImage, transport_term, transport_type

from store.judgment_store.dag_interpret_fixture import (
    _Int, _binary_base, _core, _decls, _literal_bindings, _literal_laws, _top,
)

def test_cross_session_proposition() raises:
    var initial = Session.open(_core())
    _ = initial.symbol("shared_q", initial.prop_type())
    var base = initial.seal()
    var source = Session.open(base)
    var target = Session.open(base)
    var x = source.symbol("source_x", source.prop_type())
    var y = target.symbol("target_y", target.prop_type())
    var z = target.symbol("target_z", target.prop_type())
    var image = y & z
    var proposition = implies(x, source.import_symbol("shared_q"))
    var original = proposition.node()
    # Independent target construction; its declaration positions intentionally differ.
    var expected = implies(y & z, target.import_symbol("shared_q"))
    var budget = Budget(100000)
    var translated = transport_term(source, target, base, proposition, [(x, image)], budget)
    assert_equal(translated.node(), expected.node(), "closed compound image across sessions")
    assert_equal(proposition.node(), original, "source is still usable")
    assert_true(shared_base(source, target, base, budget) > 0)
    _ = source.symbol("source_after", source.prop_type())
    _ = target.symbol("target_after", target.prop_type())


def run() raises:
    test_cross_session_proposition()
    test_types()
    test_type_refusals()
    test_polymorphic_image_and_sharing()
    test_shadowing_and_let()
    test_literal_correspondence()
    test_constant_parts()
    test_failures_are_atomic()
    test_type_failure_handles()
    print("PASS ST4 type/term transport: cross-session, mappings, binders, lets, literals, parts and atomic refusals")


def test_types() raises:
    var initial = Session.open(_core())
    _ = initial.declare_type("shared_type")
    var builder = initial.class_("C")
    _ = builder.type_var("a")
    _ = builder.finish(initial.true_())
    var base = initial.seal()
    var source = Session.open(base)
    var target = Session.open(base)
    var budget = Budget(1000000)
    var alpha = source.type_var("alpha", [source.import_class("C")])
    var target_alpha = target.type_var("alpha", [target.import_class("C")])
    var shared = source.import_type("shared_type")
    var expected_shared = arrow(target_alpha, target.import_type("shared_type"))
    var translated_shared = transport_type(source, target, base, arrow(alpha, shared), [], budget)
    assert_equal(translated_shared.node(), expected_shared.node(), "base type, sorted variable and arrow")

    var k = source.type_constructor("K", 3)
    var zero = source.type_constructor("Zero", 0)
    var p = target.type_var("p")
    var q = target.type_var("q")
    var unused = target.type_var("unused")
    # Parameters are permuted, q is repeated and unused is erased.
    var template = arrow(q, arrow(p, q))
    var images: List[TypeImage] = [TypeImage(k, [p, q, unused], template), TypeImage(zero, [], target.prop_type())]
    var input = k.apply([alpha, shared, zero.apply([])])
    var expected = arrow(target.import_type("shared_type"), arrow(target_alpha, target.import_type("shared_type")))
    var translated = transport_type(source, target, base, input, images, budget)
    assert_equal(translated.node(), expected.node(), "simultaneous repeated/permuted/unused arguments")
    var erased = transport_type(source, target, base, zero.apply([]), images, budget)
    assert_equal(erased.node(), target.prop_type().node(), "zero-arity constructor image")
    var overlap = source.type_constructor("Overlap", 2)
    var source_q = source.type_var("q")
    var overlap_image: List[TypeImage] = [TypeImage(overlap, [p, q], arrow(p, q))]
    var overlap_result = transport_type(source, target, base, overlap.apply([source_q, source.prop_type()]),
                                        overlap_image, budget)
    assert_equal(overlap_result.node(), arrow(q, target.prop_type()).node(),
                 "simultaneous substitution does not substitute inside replacements")


def test_type_refusals() raises:
    var base = _core()
    var source = Session.open(base)
    var target = Session.open(base)
    var other = Session.open(_core())
    var budget = Budget(100000)
    assert_equal(source.prop_type().node(), other.prop_type().node(), "unrelated banks have coincident positions")
    var code = -1
    try:
        _ = transport_type(source, other, base, source.prop_type(), [], budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.WRONG_KERNEL.code), "unrelated storage cannot be a common base")
    var constructor = source.type_constructor("binary", 2)
    var p = target.type_var("p")
    var images: List[TypeImage] = [TypeImage(constructor, [p], p)]
    code = -1
    try:
        _ = transport_type(source, target, base, source.prop_type(), images, budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "wrong image arity is rejected even when unused")
    var q = target.type_var("q")
    var stray = target.type_var("stray")
    images = [TypeImage(constructor, [p, q], stray)]
    code = -1
    try:
        _ = transport_type(source, target, base, source.prop_type(), images, budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.SHAPE.code), "undesignated image variable")
    _ = source.symbol("source_after_types", source.prop_type())
    _ = target.symbol("target_after_types", target.prop_type())


def test_polymorphic_image_and_sharing() raises:
    var base = _binary_base()
    var source = Session.open(base)
    var target = Session.open(base)
    var a = source.type_var("a")
    var target_a = target.type_var("a")
    var f = source.symbol("f", arrow(a, a))
    var h = target.symbol("h", arrow(target_a, target_a))
    var u = target.bound_var("u", target_a)
    var image = lambda_(u, h(u))
    var x = source.bound_var("x", source.prop_type())
    var shared = source.import_symbol("f", [source.prop_type()])(x)
    var term = lambda_(x, source.import_symbol("g")(shared, shared))
    var expected_x = target.bound_var("expected_x", target.prop_type())
    var expected_shared = target.import_symbol("h", [target.prop_type()])(expected_x)
    var expected = lambda_(expected_x, target.import_symbol("g")(expected_shared, expected_shared))
    var budget = Budget(1000000)
    var translated = transport_term(source, target, base, term, [(f, image)], budget)
    assert_equal(translated.node(), expected.node(), "polymorphic lambda-valued image")
    var opened = open_binder(target, target.base(), translated, "check", budget, internal=True)
    var viewed = view(target, opened[2], budget)
    assert_equal(viewed.apply()[1][0].node(), viewed.apply()[1][1].node(), "shared target subterm under one binder")


def test_shadowing_and_let() raises:
    var base = _binary_base()
    var source = Session.open(base)
    var target = Session.open(base)
    var budget = Budget(1000000)
    # Internal fixes deliberately have the same display name; their local identities differ.
    var outer = transport_fix(source, source.base(), source.prop_type(), budget)
    var inner = transport_fix(source, outer[0], source.prop_type(), budget)
    var nested = lambda_(outer[1], lambda_(inner[1], source.import_symbol("g")(outer[1], inner[1])))
    var a = target.bound_var("a", target.prop_type())
    var b = target.bound_var("b", target.prop_type())
    var expected = lambda_(a, lambda_(b, target.import_symbol("g")(a, b)))
    var translated = transport_term(source, target, base, nested, [], budget)
    assert_equal(translated.node(), expected.node(), "same-name binders are not captured")
    var p = source.symbol("source_p", source.prop_type())
    var q = target.symbol("target_q", target.prop_type())
    var let_val = let_(source, outer[1], p, source.import_symbol("g")(outer[1], outer[1]), budget)
    var expected_let = let_(target, a, q, target.import_symbol("g")(a, a), budget)
    var translated_let = transport_term(source, target, base, let_val, [(p, q)], budget)
    assert_equal(translated_let.node(), expected_let.node(), "let value and body are translated")
    var viewed = view(target, translated_let, budget)
    assert_equal(viewed.kind(), TermView.LET, "exact let form is retained")


def test_literal_correspondence() raises:
    # Reuse the independent checked integer-law fixture; do not install a Scalar profile.
    var setup = _Int(Session.open(_core(), work=10000000))
    _ = setup.literal_laws()
    var add = setup.acu_laws(setup.add, setup.zero, "add")
    var mul = setup.acu_laws(setup.mul, setup.one, "mul")
    _ = setup.d.acu_operator(setup.add, setup.zero, add[0], add[1], add[2])
    _ = setup.d.acu_operator(setup.mul, setup.one, mul[0], mul[1], mul[2])
    var base = setup.d.seal()
    var source = Session.open(base, work=10000000)
    var target = Session.open(base, work=10000000)
    var source_kind = source.literal_kind("source_int", LiteralImpl.EXACT_INTEGER, source.import_type("int"), None,
                                          _literal_bindings(source), _literal_laws(source))
    var target_kind = target.literal_kind("target_int", LiteralImpl.EXACT_INTEGER, target.import_type("int"), None,
                                          _literal_bindings(target), _literal_laws(target))
    var two = source.literal(source_kind, LiteralValue(Integer(2)))
    var expected = target.literal(target_kind, LiteralValue(Integer(2)))
    var budget = Budget(1000000)
    var code = -1
    var reason = String()
    try:
        _ = transport_term(source, target, base, two, [], budget)
    except error:
        code = Int(error.kind.code)
        reason = String(error)
    assert_equal(code, Int(LibErrorKind.UNSUPPORTED.code), "a non-base literal requires explicit correspondence")
    assert_true("binding correspondence" in reason, "literal refusal explains the missing correspondence")
    var translated = transport_term(source, target, base, two, [], budget,
                                    literal_images=[(source_kind, target_kind)])
    assert_equal(translated.node(), expected.node(), "established target literal binding")
    var later = source.seal()
    var left = Session.open(later)
    var right = Session.open(later)
    var shared_two = left.literal(left.literal_kind_named("source_int"), LiteralValue(Integer(2)))
    var shared_expected = right.literal(right.literal_kind_named("source_int"), LiteralValue(Integer(2)))
    var shared_result = transport_term(left, right, later, shared_two, [], budget)
    assert_equal(shared_result.node(), shared_expected.node(), "base literal correspondence is identity")


def test_constant_parts() raises:
    var base = _binary_base()
    var source = Session.open(base)
    var target = Session.open(base)
    var p = source.symbol("p", source.prop_type())
    var q = source.symbol("q", source.prop_type())
    var x = source.bound_var("x", source.prop_type())
    var y = source.bound_var("y", source.prop_type())
    var statement = forall(x, forall(y, implies(x == p, implies(y == q, (x == p) & (y == q)))))
    var specification = source.specification(["c", "d"], source.axiom("witness", statement))
    var parts = specification.constants()
    var u = target.symbol("u", target.prop_type())
    var v = target.symbol("v", target.prop_type())
    var term = source.import_symbol("g")(parts[0], parts[1])
    var budget = Budget(1000000)
    var left = view(source, parts[0], budget)
    var right = view(source, parts[1], budget)
    assert_equal(left._constant_id(), right._constant_id(), "two constant parts share one declaration")
    assert_true(not left.constant()[0].same_as(right.constant()[0]), "typed heads distinguish generated parts")
    var result = transport_term(source, target, base, term, [(parts[0], u), (parts[1], v)], budget)
    assert_equal(result.node(), target.import_symbol("g")(u, v).node(), "declaration parts have independent images")
    var code = -1
    try:
        _ = transport_term(source, target, base, term, [(parts[0], u)], budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.NO_MATCH.code), "one part's image does not supply another's")
    _ = source.axiom("saved_term", term)
    var later = source.seal()
    var first = Session.open(later)
    var second = Session.open(later)
    var common_term = first.cite(first.import_fact("saved_term")).statement()
    var expected = second.cite(second.import_fact("saved_term")).statement()
    var common = transport_term(first, second, later, common_term, [], budget)
    assert_equal(common.node(), expected.node(), "base identity preserves both exact constant heads")


def _refusal(source: Session, target: Session, base: Snapshot, term: Expr,
             images: List[Tuple[Expr, Expr]], expected: LibErrorKind, work: UInt64 = 1000000) raises:
    var before_source = _top(source)
    var before_target = _top(target)
    var source_decls = _decls(source)
    var target_decls = _decls(target)
    var budget = Budget(work)
    var code = -1
    try:
        _ = transport_term(source, target, base, term, images, budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(expected.code), String("expected precise transport refusal; allowance=", work))
    assert_equal(_top(source), before_source, "failed source readback is discarded")
    assert_equal(_top(target), before_target, "failed target work is discarded")
    assert_equal(_decls(source), source_decls, "failure publishes no source declaration")
    assert_equal(_decls(target), target_decls, "failure publishes no target declaration")
    _ = source.true_()
    _ = target.true_()


def test_failures_are_atomic() raises:
    var base = _binary_base()
    var source = Session.open(base, work=10000000)
    var target = Session.open(base, work=10000000)
    var foreign = Session.open(base)
    var p = source.symbol("p", source.prop_type())
    var q = target.symbol("q", target.prop_type())
    var r = foreign.symbol("r", foreign.prop_type())
    var open_ = target.bound_var("open", target.prop_type())
    var wrong_type = lambda_(open_, open_)
    _refusal(source, target, base, r, [(p, q)], LibErrorKind.WRONG_KERNEL)
    _refusal(source, target, base, p, [(p, r)], LibErrorKind.WRONG_KERNEL)
    _refusal(source, target, base, p, [(r, q)], LibErrorKind.WRONG_KERNEL)
    _refusal(source, target, base, p, [(p, wrong_type)], LibErrorKind.SHAPE)
    _refusal(source, target, base, p, [(p, open_)], LibErrorKind.SHAPE)
    _refusal(source, target, base, p, [], LibErrorKind.NO_MATCH)
    var tx = source.transaction()
    var stale = source.symbol("stale", source.prop_type())
    tx.discard()
    _refusal(source, target, base, stale, [(p, q)], LibErrorKind.KERNEL)
    _refusal(source, target, base, p, [(stale, q)], LibErrorKind.KERNEL)
    var ty = target.transaction()
    var stale_image = target.symbol("stale_image", target.prop_type())
    ty.discard()
    _refusal(source, target, base, p, [(p, stale_image)], LibErrorKind.KERNEL)
    for allowance in [UInt64(0), UInt64(2), UInt64(40)]:
        _refusal(source, target, base, source.import_symbol("g")(p, p), [(p, q)], LibErrorKind.LIMIT, allowance)
    var probe_budget = Budget(1000000)
    var compound = source.import_symbol("g")(p, p)
    _ = transport_term(source, target, base, compound, [(p, q)], probe_budget)
    var required = UInt64(1000000) - probe_budget.remaining
    _refusal(source, target, base, compound, [(p, q)], LibErrorKind.LIMIT, required - 1)
    var alpha = target.type_var("extra")
    var value = target.symbol("value", alpha)
    var predicate = target.symbol("predicate", arrow(alpha, target.prop_type()))
    _refusal(source, target, base, p, [(p, predicate(value))], LibErrorKind.SHAPE)
    var budget = Budget(1000000)
    var before = _top(source)
    var source_decls = _decls(source)
    var target_decls = _decls(target)
    var result = transport_term(source, target, base, p, [(p, q)], budget)
    assert_equal(result.node(), q.node(), "both sessions remain usable after every refusal")
    assert_equal(_top(source), before, "successful source readback is discarded too")
    assert_equal(_decls(source), source_decls)
    assert_equal(_decls(target), target_decls)
    # One session uses one transaction; its returned handle survives that scope.
    var same = transport_term(source, source, base, p, [(p, source.true_())], budget)
    assert_equal(same.node(), source.true_().node(), "same-session translation remains usable")
    # Session allowances are independent of the caller's traversal budget.
    # Opening a binder requires fresh checked rows; an already-read closed atom
    # may legitimately need no additional source-session allowance.
    var budget_local = source.bound_var("budget_local", source.prop_type())
    var demanding = lambda_(budget_local, source.import_symbol("g")(p, budget_local))
    for which in range(2):
        var saved_source = source._state[].budget.remaining
        var saved_target = target._state[].budget.remaining
        var source_top = _top(source)
        var target_top = _top(target)
        if which == 0:
            source._state[].budget.remaining = 1
        else:
            target._state[].budget.remaining = 1
        var code = -1
        try:
            _ = transport_term(source, target, base, demanding, [(p, q)], budget)
        except error:
            code = Int(error.kind.code)
        source._state[].budget.remaining = saved_source
        target._state[].budget.remaining = saved_target
        assert_equal(code, Int(LibErrorKind.LIMIT.code), String("session allowance is enforced; side=", which))
        assert_equal(_top(source), source_top, "session exhaustion rolls back source")
        assert_equal(_top(target), target_top, "session exhaustion rolls back target")
        _ = source.true_()
        _ = target.true_()


def test_type_failure_handles() raises:
    var base = _core()
    var source = Session.open(base)
    var target = Session.open(base)
    var foreign = Session.open(base)
    var tx = source.transaction()
    var stale = source.declare_type("stale")
    tx.discard()
    var budget = Budget(100000)
    var before_source = _top(source)
    var before_target = _top(target)
    var code = -1
    try:
        _ = transport_type(source, target, base, foreign.prop_type(), [], budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.WRONG_KERNEL.code), "foreign source type")
    code = -1
    try:
        _ = transport_type(source, target, base, stale, [], budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "stale source type")
    assert_equal(_top(source), before_source)
    assert_equal(_top(target), before_target)
    var known = source.declare_type("missing")
    code = -1
    try:
        _ = transport_type(source, target, base, known, [], budget)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.NO_MATCH.code), "missing constructor image")
    _ = source.true_()
    _ = target.true_()


def main() raises:
    run()
