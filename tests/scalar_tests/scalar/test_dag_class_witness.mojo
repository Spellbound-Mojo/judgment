"""H-8's private witness boundary: opaque wrappers, captured evidence, retention and atomic refusal.

The small library is checked and sealed locally; no Store artifact or native model batch is needed. Its arbitrary
opaque wrapper duplicates the old class-witness oracle, with exactly the supplied operation law as its axiom.
"""
from std.testing import TestSuite, assert_equal, assert_true
from termbank import Budget
from judgment_shell import (
    Class, DependencyClass, Expr, Fact, Frame, LibError, LibErrorKind, Session, Snapshot, Step,
    TypeExpr, arrow as dag_arrow, exists_intro as _exists_intro, forall as dag_forall, lambda_ as dag_lambda,
)
from scalar._dag_class_witness import _dag_class_witness
from scalar_tests.support.bridge_state import BridgeState


def _library(depth: Int = 0) raises -> Snapshot:
    var d = Session(work=1_000_000_000)
    var alpha = d.type_var("wrapper.a")
    var function = d.bound_var("f", dag_arrow(alpha, alpha))
    var x = d.bound_var("x", alpha)
    var wrapper = d.define("arbitrary.law_wrapper", dag_lambda(function, dag_forall(x, function(x) == x)),
                           transparent=False)
    for i in range(depth):
        wrapper = d.define(String("arbitrary.nested.", i),
                           dag_lambda(function, wrapper.symbol([alpha])(function)), transparent=False)
    var builder = d.class_("arbitrary.class")
    var parameter = builder.type_var("class.a")
    var operation = builder.parameter("test.operation", dag_arrow(parameter, parameter)).symbol([parameter])
    var wrapped = wrapper.symbol([parameter])(operation)
    _ = builder.finish(wrapped & wrapped)
    var empty = d.class_("arbitrary.empty")
    _ = empty.type_var("empty.a")
    _ = empty.finish(d.true_())
    return d.seal()


@fieldwise_init
struct _Case(Copyable, Movable):
    var carrier: TypeExpr
    var class_: Class
    var law: Fact
    var unrelated: Fact
    var operations: List[Tuple[Expr, Fact]]
    var before_operations: Frame
    var frame: Frame
    var target: Expr


def _case(d: Session, carrier: TypeExpr) raises -> _Case:
    var class_ = d.import_class("arbitrary.class")
    var actual = d.symbol("test.actual", dag_arrow(carrier, carrier))
    var y = d.bound_var("y", carrier)
    var law = d.axiom("test.operation_law", dag_forall(y, actual(y) == y))
    var unrelated = d.prove_step("test.unrelated", d.truth(d.base()))
    var before_operations = d.base()
    var formal = d._import_formal_overloaded("test.operation")
    var equation = d.instance_definition(formal, [carrier], actual)
    var operation = d.import_symbol("test.operation", [carrier])
    var target = class_.membership(carrier)
    return _Case(carrier, class_, law, unrelated, [(operation, equation)], before_operations, d.base(), target)


def _witness(d: Session, fixture: _Case, mut budget: Budget) raises LibError -> Step:
    return _dag_class_witness(d, fixture.frame, fixture.carrier, fixture.class_, [fixture.law], fixture.operations, budget)


def _oracle(d: Session, fixture: _Case, proof: Step) raises:
    assert_true(proof.statement().same_as(fixture.target), "the exact original opaque membership")
    d._require_step_scope(proof, fixture.frame)
    assert_equal(len(proof.hypotheses()), 0)
    assert_equal(proof.axioms(), [String("test.operation_law")])
    var equation_seen = False
    for dependency in proof.dependencies():
        assert_true(dependency.cls != DependencyClass.INSTANCE, "no instance can justify its own witness")
        assert_true(dependency.cls != DependencyClass.IMPORTED_STATEMENT)
        equation_seen = equation_seen or dependency.declaration == fixture.operations[0][1].declaration()
    assert_true(equation_seen, "the opaque operation equation is explicit evidence")
    assert_equal(len(d._state[].scopes), 0, "the retained Step outlives its owning transaction")


def _refused(d: Session, fixture: _Case, laws: List[Fact], operations: List[Tuple[Expr, Fact]],
             expected: LibErrorKind, allowance: UInt64 = UInt64.MAX, frame: Optional[Frame] = None,
             class_: Optional[Class] = None, stage: String = "") raises:
    var captured = fixture.frame if not frame else frame.value()
    var goal_class = fixture.class_ if not class_ else class_.value()
    var before = BridgeState(d)
    var budget = Budget(allowance)
    var refused = False
    try:
        _ = _dag_class_witness(d, captured, fixture.carrier, goal_class, laws, operations, budget)
    except e:
        refused = True
        assert_equal(e.kind, expected)
        if stage.byte_length():
            assert_true(e.message.startswith(stage), "the failure occurs at the measured late stage")
    assert_true(refused)
    before.unchanged(d)
    _ = fixture.law.declaration()
    _ = fixture.operations[0][1].declaration()


def test_wrapped_class_and_retention() raises:
    var snapshot = _library()
    var d = Session.open(snapshot, work=1_000_000_000)
    var fixture = _case(d, d.declare_type("test.Carrier"))
    var budget = Budget(UInt64.MAX)
    var proof = _witness(d, fixture, budget)
    _oracle(d, fixture, proof)
    var witness = d.prove_step("test.witness", proof)
    var refused = False
    try:
        _ = d.of_class(fixture.carrier, fixture.class_)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.KERNEL)
    assert_true(refused, "a proof of membership has not admitted an instance")
    d.instance(fixture.carrier, fixture.class_, witness)
    assert_true(d.of_class(fixture.carrier, fixture.class_).statement().same_as(fixture.target))
    # The previously retained witness is still usable, with its original pre-instance dependencies.
    _oracle(d, fixture, proof)
    assert_true(not witness.trusted_class_layer())
    var circular = d.prove_step("test.circular", d.of_class(fixture.carrier, fixture.class_))
    _refused(d, fixture, [circular], fixture.operations, LibErrorKind.SHAPE)


def test_all_inputs_checked_and_captured() raises:
    var snapshot = _library()
    var d = Session.open(snapshot, work=1_000_000_000)
    var wrong_carrier = d.declare_type("test.Other")
    var fixture = _case(d, d.declare_type("test.Carrier"))
    var empty = d.import_class("arbitrary.empty")
    _refused(d, fixture, [fixture.unrelated], fixture.operations, LibErrorKind.SHAPE)
    _refused(d, fixture, [fixture.law], [], LibErrorKind.SHAPE)
    _refused(d, fixture, [fixture.law], [(fixture.operations[0][0], fixture.unrelated)], LibErrorKind.SHAPE)
    _refused(d, fixture, [fixture.law], fixture.operations, LibErrorKind.SHAPE, frame=fixture.before_operations)
    # An unused bad operation still fails when True proves the empty class immediately.
    _refused(d, fixture, [fixture.law], [fixture.operations[0], (fixture.operations[0][0], fixture.unrelated)],
             LibErrorKind.SHAPE, class_=empty)
    var wrong_operation = d.import_symbol("test.operation", [wrong_carrier])
    _refused(d, fixture, [fixture.law], [(wrong_operation, fixture.operations[0][1])], LibErrorKind.SHAPE)
    var derived = d.prove_step("test.derived_law", d.cite(fixture.law))
    var derived_budget = Budget(UInt64.MAX)
    var derived_proof = _dag_class_witness(d, fixture.frame, fixture.carrier, fixture.class_, [derived],
                                          fixture.operations, derived_budget)
    _oracle(d, fixture, derived_proof)
    var law_seen = False
    for dependency in derived_proof.dependencies():
        law_seen = law_seen or dependency.declaration == fixture.law.declaration()
        assert_true(dependency.declaration != derived.declaration(),
                    "placement expands a later closed theorem to its captured derivation")
    assert_true(law_seen, "a later closed derived law remains checked evidence at the captured frame")
    var generic = d.theorem("test.generic")
    _ = generic.type_var("unused")
    generic.goal(d.true_())
    generic.exact(d.truth(d.base()))
    var generic_fact = generic.finish()
    assert_equal(len(generic_fact.type_params()), 1)
    _refused(d, fixture, [fixture.law, generic_fact], fixture.operations, LibErrorKind.SHAPE, class_=empty)
    var later = d.axiom("test.later", d.true_())
    _refused(d, fixture, [fixture.law, later], fixture.operations, LibErrorKind.SHAPE, class_=empty)
    var later_derived = d.prove_step("test.later_derived", d.cite(later))
    _refused(d, fixture, [fixture.law, later_derived], fixture.operations, LibErrorKind.SHAPE, class_=empty)
    _ = d.symbol("test.unrelated_after_capture", d.prop_type())
    var budget = Budget(UInt64.MAX)
    # Imported equations are checked back at the captured frame, despite unrelated non-PROVEN declarations.
    _oracle(d, fixture, _witness(d, fixture, budget))
    # The same later-derived provider remains admissible after unrelated declarations too. Its own checked
    # dependency must survive closing the result; using the old axiom in its place would lose this assertion.
    var retry_budget = Budget(UInt64.MAX)
    var retried = _dag_class_witness(d, fixture.frame, fixture.carrier, fixture.class_, [derived],
                                    fixture.operations, retry_budget)
    _oracle(d, fixture, retried)
    var retained_law = False
    for dependency in retried.dependencies():
        retained_law = retained_law or dependency.declaration == fixture.law.declaration()
        assert_true(dependency.declaration != derived.declaration())
    assert_true(retained_law, "the later provider survives an unrelated-declaration retry")


def test_foreign_and_stale_operands() raises:
    var snapshot = _library()
    var d = Session.open(snapshot, work=1_000_000_000)
    var other = Session.open(snapshot, work=1_000_000_000)
    var fixture = _case(d, d.declare_type("test.Carrier"))
    var foreign = _case(other, other.declare_type("test.Carrier"))
    var empty = d.import_class("arbitrary.empty")
    _refused(d, fixture, [fixture.law, foreign.law], fixture.operations, LibErrorKind.WRONG_KERNEL, class_=empty)
    _refused(d, fixture, [fixture.law], [fixture.operations[0], foreign.operations[0]], LibErrorKind.WRONG_KERNEL,
             class_=empty)
    _refused(d, fixture, [fixture.law], [(fixture.operations[0][0], foreign.operations[0][1])],
             LibErrorKind.WRONG_KERNEL)
    _refused(d, fixture, [fixture.law], fixture.operations, LibErrorKind.WRONG_KERNEL, frame=foreign.frame)
    _refused(d, fixture, [fixture.law], fixture.operations, LibErrorKind.WRONG_KERNEL, class_=foreign.class_)
    var child = d.transaction()
    var stale = d.prove_step("test.stale", d.truth(d.base()))
    var stale_operation = d.import_symbol("test.operation", [fixture.carrier])
    var stale_frame = d.assume(d.base(), d.true_())
    child.discard()
    _refused(d, fixture, [fixture.law, stale], fixture.operations, LibErrorKind.KERNEL, class_=empty)
    _refused(d, fixture, [fixture.law], [fixture.operations[0], (stale_operation, fixture.operations[0][1])],
             LibErrorKind.KERNEL, class_=empty)
    _refused(d, fixture, [fixture.law], fixture.operations, LibErrorKind.KERNEL, frame=stale_frame)
    var budget = Budget(UInt64.MAX)
    _oracle(d, fixture, _witness(d, fixture, budget))


def test_deep_wrappers_limit_and_retry() raises:
    var snapshot = _library(depth=24)
    var d = Session.open(snapshot, work=1_000_000_000)
    var fixture = _case(d, d.declare_type("test.Carrier"))
    var original = BridgeState(d)
    var trial = d.transaction()
    var measured = Budget(UInt64.MAX)
    _ = _witness(d, fixture, measured)
    var cost = UInt64.MAX - measured.remaining
    assert_true(cost > 1)
    trial.discard()
    original.unchanged(d)
    _refused(d, fixture, [fixture.law], fixture.operations, LibErrorKind.LIMIT, allowance=0)
    _refused(d, fixture, [fixture.law], fixture.operations, LibErrorKind.LIMIT, allowance=cost // 2)
    # The final caller charge follows all folding/scope checks, so cost-1 fails late, before retaining the Step.
    _refused(d, fixture, [fixture.law], fixture.operations, LibErrorKind.LIMIT, allowance=cost - 1,
             stage="retaining class witness:")
    var grant = d.work_remaining()
    var before = BridgeState(d)
    d.spend(grant)
    var session_refused = False
    var entrance_budget = Budget(UInt64.MAX)
    try:
        _ = _witness(d, fixture, entrance_budget)
    except e:
        session_refused = True
        assert_equal(e.kind, LibErrorKind.LIMIT)
    d.add_work(grant - d.work_remaining())
    assert_true(session_refused, "session-work exhaustion at transaction entrance")
    before.unchanged(d)
    var budget = Budget(UInt64.MAX)
    _oracle(d, fixture, _witness(d, fixture, budget))


def test_subset_constructor_admission() raises:
    var snapshot = _library()
    var d = Session.open(snapshot, work=1_000_000_000)
    var base = d.base()
    var fixed = d.fix(base, "singleton.value", d.prop_type())
    var body = fixed[1] == d.true_()
    var predicate = dag_lambda(fixed[1], body)
    var exists = _exists_intro(d, base, fixed[1], body, d.true_(), d.eq_refl(base, d.true_()))
    var inhabited = d.prove_step("test.inhabited", exists)
    var subset = d.subset("test.Subset", predicate, inhabited)
    var fixture = _case(d, subset.kind())
    var budget = Budget(UInt64.MAX)
    var proof = _witness(d, fixture, budget)
    _oracle(d, fixture, proof)
    var witness = d.prove_step("test.subset_witness", proof)
    var refused = False
    try:
        d.instance(subset.kind(), fixture.class_, witness)
    except e:
        refused = True
        assert_equal(e.kind, LibErrorKind.SHAPE)
    assert_true(refused, "the convenience overload requires a declared type constructor")
    d.instance(subset.constructor(), List[List[Class]](), fixture.class_, witness)
    assert_true(d.of_class(subset.kind(), fixture.class_).statement().same_as(fixture.target))
    _oracle(d, fixture, proof)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
