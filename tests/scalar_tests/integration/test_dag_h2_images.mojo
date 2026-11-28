"""Small unconditional H-2 equation-resolution controls; the full checked-judgment_mathlib gate remains separate.

The image helper depends on Store, so this fixture runs with Store enabled, without loading a judgment_mathlib artifact.
Its definitions are local test functions, not substitutes for Scalar's mathematical definitions or native roots.
"""
from std.testing import TestSuite, assert_equal, assert_true

from judgment_shell import (
    Expr, Fact, LibErrorKind, Session, arrow as dag_arrow, lambda_ as dag_lambda,
)
from judgment_store import TypeImage as DagTypeImage, reuse as dag_reuse
from scalar._dag_classical import _DagProfile
from scalar_tests.support.bridge_state import BridgeState
from scalar_tests.support.h2_positive_images import H2Images, h2_definition_equation, h2_positive, h2_retain_images
from scalar_tests.support.h2_positive_images import _transport as _h2_transport
from library.judgment_shell.ws_session_fixture import _core
from termbank import Budget


def _unregistered(d: Session, name: String) raises:
    var refused = False
    try:
        _ = d.fact(name)
    except e:
        refused = e.kind == LibErrorKind.NO_MATCH
    assert_true(refused, "a session definition's equation is not registered as a named fact")


def _refused(d: Session, profile: _DagProfile, role: String, constant: Expr, kind: LibErrorKind,
             expected: Optional[UInt32] = None) raises:
    var before = BridgeState(d)
    var budget = Budget(UInt64.MAX)
    var refused = False
    try:
        _ = h2_definition_equation(d, profile, role, constant, budget, expected)
    except e:
        refused = e.kind == kind
    assert_true(refused, "invalid captured evidence is refused before an image can use it")
    before.unchanged(d)


def test_h2_captured_definition_equations() raises:
    var d = Session(work=10000000)
    var budget = Budget(UInt64.MAX)
    var truth = d.define("h2.fixture.truth", d.true_(), transparent=False)
    var A = d.type_var("A")
    var x = d.bound_var("x", A)
    var identity = d.define("h2.fixture.identity", dag_lambda(x, x), transparent=False)
    var profile = _DagProfile()
    profile.record("truth", "h2.fixture.truth", truth.equation())
    profile.record("identity", "h2.fixture.identity", identity.equation())
    _unregistered(d, "h2.fixture.truth")
    _unregistered(d, "h2.fixture.identity")
    var symbol = truth.symbol()
    var fact = h2_definition_equation(d, profile, "truth", symbol, budget, Optional(truth.equation().declaration()))
    assert_equal(fact.declaration(), truth.equation().declaration())
    assert_equal(d.cite(fact).statement().node(), (symbol == d.true_()).node())
    assert_equal(len(fact.axioms()), 0)
    # A generic equation is retained uninstantiated; its actual constant pins the same declaration at Prop.
    var actual = identity.symbol([d.prop_type()])
    fact = h2_definition_equation(d, profile, "identity", actual, budget)
    assert_equal(fact.declaration(), identity.equation().declaration())
    var applied = d.congruence(d.cite(fact, [d.prop_type()]), [d.eq_refl(d.base(), d.true_())])
    var expected = actual(d.true_()) == d.true_()
    var checked = d.convert(applied, expected)
    assert_equal(checked.statement().node(), expected.node())
    assert_equal(len(checked.axioms()), 0)
    _unregistered(d, "h2.fixture.truth")
    _unregistered(d, "h2.fixture.identity")


def test_h2_equation_refusals_and_retry() raises:
    var d = Session(work=10000000)
    var remote = Session(work=10000000)
    var left = d.define("h2.left", d.true_(), transparent=False)
    var foreign = remote.define("h2.left", remote.false_(), transparent=False)
    assert_equal(left.equation().declaration(), foreign.equation().declaration(),
                 "owner validation must precede comparison of coincident declaration numbers")
    var right = d.define("h2.right", d.false_(), transparent=False)
    var good = _DagProfile()
    good.record("left", "h2.left", left.equation())
    var swapped = _DagProfile()
    swapped.record("left", "h2.left", right.equation())
    var wrong_owner = _DagProfile()
    wrong_owner.record("left", "h2.left", foreign.equation())
    var actual = left.symbol()
    var budget = Budget(UInt64.MAX)
    var remote_before = BridgeState(remote)
    _refused(d, swapped, "left", actual, LibErrorKind.SHAPE)
    assert_equal(h2_definition_equation(d, good, "left", actual, budget).declaration(), left.equation().declaration())
    _refused(d, wrong_owner, "left", actual, LibErrorKind.WRONG_KERNEL)
    assert_equal(h2_definition_equation(d, good, "left", actual, budget).declaration(), left.equation().declaration())
    _refused(d, good, "left", foreign.symbol(), LibErrorKind.WRONG_KERNEL)
    _refused(d, good, "left", actual, LibErrorKind.SHAPE, Optional(right.equation().declaration()))
    remote_before.unchanged(remote)
    for index in [-1, len(good.entries)]:
        var malformed = good.copy()
        malformed.roles["left"] = index
        _refused(d, malformed, "left", actual, LibErrorKind.SHAPE)
    assert_equal(h2_definition_equation(d, good, "left", actual, budget).declaration(), left.equation().declaration())

    var tx = d.transaction()
    var dropped = d.define("h2.reused", d.true_(), transparent=False)
    var stale_symbol = dropped.symbol()
    var stale = _DagProfile()
    stale.record("reused", "h2.reused", dropped.equation())
    var old_declaration = dropped.equation().declaration()
    tx.discard()
    var replacement = d.define("h2.reused", d.false_(), transparent=False)
    assert_equal(replacement.equation().declaration(), old_declaration, "exercise both name and declaration-ID reuse")
    var replaced = _DagProfile()
    replaced.record("reused", "h2.reused", replacement.equation())
    var live_symbol = replacement.symbol()
    _refused(d, stale, "reused", live_symbol, LibErrorKind.KERNEL)
    _refused(d, replaced, "reused", stale_symbol, LibErrorKind.KERNEL)
    var fact = h2_definition_equation(d, replaced, "reused", live_symbol, budget, Optional(old_declaration))
    assert_equal(d.cite(fact).statement().node(), (live_symbol == d.false_()).node())
    _unregistered(d, "h2.reused")
    var before = BridgeState(d)
    var short = Budget(0)
    var refused = False
    try:
        _ = h2_definition_equation(d, replaced, "reused", live_symbol, short)
    except e:
        refused = e.kind == LibErrorKind.LIMIT
    assert_true(refused)
    before.unchanged(d)
    assert_equal(h2_definition_equation(d, replaced, "reused", live_symbol, budget).declaration(), old_declaration)


def test_h2_retained_images_and_replay_depth() raises:
    var base = _core()
    var source = Session.open(base, work=UInt64.MAX)
    var target = Session.open(base, work=UInt64.MAX)
    var constructor = source.type_constructor("h2.fixture.Box", 1)
    var definition = source.define("h2.fixture.origin", source.true_())
    var p = definition.symbol()
    var equation = definition.equation()
    var theorem = source.prove_step("h2.fixture.source", source.convert(source.truth(source.base()), p, [p]))
    var foreign_type = source.type_var("h2.fixture.foreign")
    var source_before = BridgeState(source)
    var setup = target.transaction()
    var alpha = target.type_var("h2.fixture.alpha")
    var alias = target.define("h2.fixture.alias", target.true_(), transparent=False)
    var q = alias.symbol()
    var old_equation = alias.equation()
    var images = H2Images([(p, q)], [(equation, old_equation)],
        [DagTypeImage(constructor, [alpha], dag_arrow(alpha, alpha))], [(q, old_equation)], q, target.true_())
    var before = BridgeState(target)
    var budget = Budget(UInt64.MAX)
    for mode in range(3):
        var foreign = images.copy()
        if mode == 0:
            foreign.constants[0] = (p, p)
        elif mode == 1:
            foreign.types[0].parameters[0] = foreign_type
        else:
            foreign.proofs[0] = (equation, equation)
        var refused = False
        try:
            _ = h2_retain_images(setup, foreign^, budget)
        except e:
            refused = e.kind == LibErrorKind.WRONG_KERNEL
        assert_true(refused, "target expression, type and fact slots authenticate their owner before commit")
        before.unchanged(target)
        source_before.unchanged(source)
    for mode in range(2):
        var work = Budget(0 if mode == 0 else UInt64.MAX)
        var grant = target.work_remaining()
        if mode == 1:
            target.spend(grant - 1)
        var refused = False
        try:
            _ = h2_retain_images(setup, images.copy(), work)
        except e:
            refused = e.kind == LibErrorKind.LIMIT
        if mode == 1:
            target.add_work(grant - target.work_remaining())
        assert_true(refused, "caller or adoption LIMIT leaves the same preparation scope retryable")
        before.unchanged(target)
        source_before.unchanged(source)
    images = h2_retain_images(setup, images^, budget)
    source_before.unchanged(source)
    assert_equal(len(images.constants), 1)
    assert_equal(len(images.proofs), 1)
    assert_equal(len(images.types), 1)
    assert_equal(len(images.backward), 1)
    assert_true(images.constants[0][0].same_as(p), "source expression slot is unchanged")
    assert_equal(images.proofs[0][0].declaration(), equation.declaration(), "source equation slot is unchanged")
    assert_equal(images.types[0].constructor.arity(), 1)
    assert_true(images.types[0].constructor.apply([source.prop_type()]).same_as(constructor.apply([source.prop_type()])),
                "source constructor slot is unchanged")
    assert_equal(len(images.types[0].parameters), 1)
    var retained_alpha = images.types[0].parameters[0]
    assert_true(retained_alpha.same_as(target.type_var("h2.fixture.alpha")))
    assert_true(images.types[0].body.same_as(dag_arrow(retained_alpha, retained_alpha)), "type template retained")
    assert_true(images.constants[0][1].same_as(images.backward[0][0]))
    assert_true(images.alias_goal.same_as(images.constants[0][1]))
    assert_true(images.actual_goal.same_as(target.true_()))
    assert_equal(images.proofs[0][1].declaration(), images.backward[0][1].declaration())
    assert_equal(target.cite(images.proofs[0][1]).statement().node(), (images.alias_goal == target.true_()).node())
    for mode in range(3):
        var stale = False
        try:
            if mode == 0:
                _ = q.node()
            elif mode == 1:
                _ = alpha.node()
            else:
                _ = old_equation.declaration()
        except e:
            stale = e.kind == LibErrorKind.KERNEL
        assert_true(stale, "commit requires the returned expression/type/fact replacements")

    # Prepared replay no longer opens a target transaction for every translated operand: three outer scopes plus
    # dag_reuse's own.
    var prepared_source = BridgeState(source)
    var prepared_target = BridgeState(target)
    var old_setup = target.transaction()
    var old_measure = target.transaction()
    var old_helper = target.transaction()
    var reused = dag_reuse(source, target, base, theorem, "h2.fixture.depth", images.constants, images.proofs,
                           budget, images.types)
    assert_equal(reused.statement_node(), images.alias_goal.node())
    assert_equal(len(reused.axioms()), 0)
    assert_equal(len(target.cite(reused).hypotheses()), 0)
    assert_equal(target.fact("h2.fixture.depth").declaration(), reused.declaration())
    old_helper.discard()
    old_measure.discard()
    old_setup.discard()
    prepared_source.unchanged(source)
    prepared_target.unchanged(target)
    _unregistered(target, "h2.fixture.depth")
    _unregistered(target, "h2.fixture.depth.aliases")

    # One further outer scope: a workspace opens any number of children (TD1.12), so the
    # replay succeeds at this depth too. Its work stays bounded by the sessions' allowances (G3), not by nesting, and
    # discarding the scopes leaves both sessions as they were.
    var capacity_setup = target.transaction()
    var capacity_measure = target.transaction()
    var capacity_helper = target.transaction()
    var capacity_extra = target.transaction()
    var deeper = dag_reuse(source, target, base, theorem, "h2.fixture.depth", images.constants, images.proofs, budget,
                           images.types)
    assert_equal(deeper.statement_node(), images.alias_goal.node(), "a deeper replay states the same theorem")
    assert_equal(len(deeper.axioms()), 0)
    capacity_extra.discard()
    capacity_helper.discard()
    capacity_measure.discard()
    capacity_setup.discard()
    prepared_source.unchanged(source)
    prepared_target.unchanged(target)
    _unregistered(target, "h2.fixture.depth")
    _unregistered(target, "h2.fixture.depth.aliases")

    # Retained preparation: measurement + helper + prepared replay.
    var trial_source = BridgeState(source)
    var trial_target = BridgeState(target)
    var trial = target.transaction()
    var measured = h2_positive(source, target, base, theorem, images, "h2.fixture.depth", budget)
    assert_equal(measured.statement_node(), images.actual_goal.node())
    assert_equal(len(measured.axioms()), 0)
    assert_equal(len(target.cite(measured).hypotheses()), 0)
    trial.discard()
    trial_source.unchanged(source)
    trial_target.unchanged(target)
    _unregistered(target, "h2.fixture.depth")
    _unregistered(target, "h2.fixture.depth.aliases")
    var publication = target.transaction()
    var retry = h2_positive(source, target, base, theorem, images, "h2.fixture.depth", budget)
    var retained = publication.commit(facts=[retry]).facts()[0]
    assert_equal(retained.statement_node(), images.actual_goal.node())
    assert_equal(target.fact("h2.fixture.depth").declaration(), retained.declaration())
    assert_equal(len(retained.axioms()), 0)
    assert_equal(source.fact("h2.fixture.source").declaration(), theorem.declaration())


def test_h2_transported_definition_image_replay() raises:
    # IN-1/IN-2: a checked equation image remains usable after the real H2
    # producer transports its proposition through the generic equality walker.
    var base = _core()
    var source = Session.open(base, work=10000000)
    var target = Session.open(base, work=10000000)
    var definition = source.define("h2.shape.source", source.true_())
    var p = definition.symbol()
    var equation = definition.equation()
    var theorem = source.prove_step("h2.shape.theorem",
        source.convert(source.truth(source.base()), p, [p]))
    var alias = target.define("h2.shape.alias", target.true_(), transparent=False)
    var q = alias.symbol()
    var direct = alias.equation()
    var expected_equation = q == target.true_()
    var budget = Budget(10000000)
    var constants: List[Tuple[Expr, Expr]] = [(p, q)]
    var direct_images: List[Tuple[Fact, Fact]] = [(equation, direct)]
    var before_source = BridgeState(source)
    var control = dag_reuse(source, target, base, theorem, "h2.shape.direct", constants,
                            direct_images, budget)
    assert_equal(control.statement_node(), q.node(), "the direct defining-equation image replays")
    assert_equal(len(control.axioms()), 0)
    assert_equal(len(target.cite(control).hypotheses()), 0)
    before_source.unchanged(source)

    # Empty replacements isolate the producer's generic reconstruction from
    # mathematical rewriting. No new axiom or conversion registration is used.
    var replacements = List[Tuple[Expr, Fact]]()
    var transported = _h2_transport(target, target.cite(direct), replacements, budget)
    assert_equal(transported.statement().node(), expected_equation.node(),
                 "transport preserves the independently stated equation")
    assert_equal(len(transported.hypotheses()), 0)
    assert_equal(len(transported.axioms()), 0)
    var image = target.prove_step("h2.shape.transported_equation", transported)
    assert_equal(image.statement_node(), expected_equation.node())
    var checked_image = target.cite(image)
    assert_equal(checked_image.statement().node(), expected_equation.node(),
                 "the published image cites checked equality evidence")
    assert_equal(len(checked_image.hypotheses()), 0)
    assert_equal(len(checked_image.axioms()), 0)
    var images: List[Tuple[Fact, Fact]] = [(equation, image)]

    # Strict acceptance through the same nonbase-CONVERT replay path as
    # positive_infinity. Do not special-case the image's authored representation.
    var replayed = dag_reuse(source, target, base, theorem, "h2.shape.transported", constants, images, budget)
    assert_equal(replayed.statement_node(), q.node(), "the transported equation image must replay")
    assert_equal(len(replayed.axioms()), 0)
    var checked = target.cite(replayed)
    assert_equal(checked.statement().node(), q.node())
    assert_equal(len(checked.hypotheses()), 0)
    assert_equal(len(checked.axioms()), 0)
    assert_equal(target.fact("h2.shape.transported").declaration(), replayed.declaration())
    assert_equal(len(target._state[].scopes), 0, "replay closes its internal transaction")
    before_source.unchanged(source)


def main() raises:
    var suite = TestSuite()
    suite.test[test_h2_captured_definition_equations]()
    suite.test[test_h2_equation_refusals_and_retry]()
    suite.test[test_h2_retained_images_and_replay_depth]()
    suite.test[test_h2_transported_definition_image_replay]()
    suite^.run()
