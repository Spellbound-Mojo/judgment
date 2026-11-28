"""Remaining X7 session edges: handle validation, settings, cut admission and retained numeric payloads.

The existing early-phase test covers ordinary assignments and outcomes. This fixture checks unused foreign/stale
assignments, documented refusals, three generated log-cut points and three generated infinity classes. The filter
payload oracle is independent rational evaluation of z and w, with their input assignment order reversed. Numeric
results add no declarations or proof authority. No Store artifact or elementary theorem replay is needed.
"""
from apn_mojo import Rational
from apn_mojo.ball import Ball
from apn_mojo.complex_ball import ComplexBall, contains, overlaps
from judgment_core import LiteralValue
from judgment_shell import Expr, LibError, LibErrorKind, Session
from library.support.dag_identity import decl_count
from scalar import ExactValue, FilterConfig, FilterVerdict, GuardDecision, InfiniteClass, NumericValue, ScalarAtom, ScalarRelation
from scalar._dag_classical import _dag_build_classical
from scalar._dag_elementary import _elementary_definitions_into
from scalar._dag_filter import _dag_refute
from scalar._dag_numeric import _dag_decide, _dag_evaluate
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._dag_x2 import _dag_build_x2
from scalar._dag_x3 import _dag_build_x3
from scalar._primitive_tags import _ONE, _TIMES, _DINF, _EXP
from std.testing import TestSuite, assert_equal, assert_true


def _logical_state(d: Session) raises -> List[Int]:
    # Compilation may author syntax and cache a literal kind; it cannot publish declarations or proof authority.
    ref st = d._state[]
    return [decl_count(d), Int(st.engine.top), len(st.scopes), st.proofs, st.tables.imports, len(st.tables.claims)]


def _point_call(d: Session, mut p: _DagProofs, one: Expr, truth: Expr, constant: Expr,
                operation: Int) raises LibError:
    var constants: List[Expr] = [constant]
    var values: List[ExactValue] = [ExactValue(Rational(2))]
    if operation == 0:
        _ = _dag_evaluate(d, p, one, constants, values, 40, 40)
    elif operation == 1:
        _ = _dag_decide(d, p, ScalarAtom.FINITE, [one], ScalarRelation.EQ.code, None, constants, values, 40, 40)
    else:
        _ = _dag_refute(d, p, one, one, truth, constants, FilterConfig(random_points=0, precision=40, max_precision=40))


def _point_refusals(d: Session, mut p: _DagProofs, one: Expr, truth: Expr, constant: Expr,
                    expected: LibErrorKind) raises:
    var before = _logical_state(d)
    for operation in range(3):
        var refused = False
        try:
            _point_call(d, p, one, truth, constant, operation)
        except e:
            assert_equal(e.kind, expected, "even unused assignment handles are authenticated (X7.1)")
            refused = True
        assert_true(refused)
        assert_equal(_logical_state(d), before)
        _ = one.node()


def _assignment_handles(d: Session, mut p: _DagProofs, one: Expr, truth: Expr) raises:
    var other = Session()
    var foreign_type = other.declare_type("foreign.Scalar")
    var foreign = other.symbol("foreign.assignment", foreign_type)
    # The new library checks ownership itself: WRONG_KERNEL. A stale checked handle remains KERNEL.
    # dag_view documents this mapping; old test_evaluate checks the corresponding kernel causes.
    _point_refusals(d, p, one, truth, foreign, LibErrorKind.WRONG_KERNEL)
    var tx = d.transaction()
    var stale = d.symbol("edges.temporary", p.s.scalar)
    tx.discard()
    _point_refusals(d, p, one, truth, stale, LibErrorKind.KERNEL)
    var replacement = d.symbol("edges.temporary", p.s.scalar)
    _point_refusals(d, p, one, truth, stale, LibErrorKind.KERNEL)
    var value = _dag_evaluate(d, p, replacement, [replacement], [ExactValue(Rational(2))], 40, 40)
    assert_equal(value.kind, NumericValue.BALL)
    assert_true(contains(value.ball.value(), ComplexBall(2)), "the replacement is usable without reviving the old handle")


def _precision_call(d: Session, mut p: _DagProofs, one: Expr, truth: Expr,
                    operation: Int, precision: Int, maximum: Int) raises LibError:
    if operation == 0:
        _ = _dag_evaluate(d, p, one, [], [], precision, maximum)
    elif operation == 1:
        _ = _dag_decide(d, p, ScalarAtom.FINITE, [one], ScalarRelation.EQ.code, None, [], [], precision, maximum)
    else:
        _ = _dag_refute(d, p, one, one, truth, [],
                        FilterConfig(random_points=0, precision=precision, max_precision=maximum))


def _same_config(actual: FilterConfig, expected: FilterConfig) raises:
    assert_equal(actual.workers, expected.workers)
    assert_equal(actual.seed, expected.seed)
    assert_equal(actual.random_points, expected.random_points)
    assert_equal(actual.precision, expected.precision)
    assert_equal(actual.max_precision, expected.max_precision)
    assert_equal(actual.max_undecided_fraction, expected.max_undecided_fraction)
    assert_equal(len(actual.scales), len(expected.scales))
    for i in range(len(actual.scales)):
        assert_equal(actual.scales[i].to_string(), expected.scales[i].to_string())


def _settings(d: Session, mut p: _DagProofs, one: Expr, truth: Expr) raises:
    # numeric/filter's retained public contracts classify malformed settings as SHAPE.
    var before = _logical_state(d)
    var precisions: List[Tuple[Int, Int]] = [(1, 40), (40, 20), (40, Int.MAX)]
    for pair in precisions:
        for operation in range(3):
            var refused = False
            try:
                _precision_call(d, p, one, truth, operation, pair[0], pair[1])
            except e:
                assert_equal(e.kind, LibErrorKind.SHAPE)
                refused = True
            assert_true(refused, "invalid precision refuses before numeric allocation")
            assert_equal(_logical_state(d), before)
    var configs: List[FilterConfig] = [
        FilterConfig(random_points=-1), FilterConfig(scales=[]), FilterConfig(scales=[Rational(0)]),
        FilterConfig(scales=[Rational(-1)]), FilterConfig(max_undecided_fraction=-0.1),
        FilterConfig(max_undecided_fraction=1.1), FilterConfig(workers=-1), FilterConfig(workers=65),
    ]
    for config in configs:
        var original = config.copy()
        var refused = False
        try:
            _ = _dag_refute(d, p, one, one, truth, [], config)
        except e:
            assert_equal(e.kind, LibErrorKind.SHAPE)
            refused = True
        assert_true(refused)
        _same_config(config, original)
        assert_equal(_logical_state(d), before)
    assert_equal(_dag_evaluate(d, p, one, [], [], 40, 40).kind, NumericValue.BALL, "valid settings still work")


def _atom_refusal(d: Session, mut p: _DagProofs, kind: UInt8, operands: List[Expr], relation: UInt8,
                  function: Optional[String], expected: LibErrorKind) raises:
    var before = _logical_state(d)
    var refused = False
    try:
        _ = _dag_decide(d, p, kind, operands, relation, function, [], [], 40, 40)
    except e:
        assert_equal(e.kind, expected)
        refused = True
    assert_true(refused, "F-5 validates the atom before returning numeric evidence")
    assert_equal(_logical_state(d), before)


def _atoms(d: Session, mut p: _DagProofs, z: Expr, one: Expr, truth: Expr) raises:
    var eq = ScalarRelation.EQ.code
    var shape = LibErrorKind.SHAPE
    _atom_refusal(d, p, UInt8(255), [z], eq, None, shape)
    _atom_refusal(d, p, ScalarAtom.FINITE, [], eq, None, shape)
    _atom_refusal(d, p, ScalarAtom.REAL, [truth], eq, None, shape)
    _atom_refusal(d, p, ScalarAtom.OFFCUT, [z], eq, None, shape)
    _atom_refusal(d, p, ScalarAtom.REAL, [z], eq, Optional(String("log")), shape)
    _atom_refusal(d, p, ScalarAtom.RE, [z, one], UInt8(255), None, shape)
    _atom_refusal(d, p, ScalarAtom.OFFCUT, [z], eq, Optional(String("plus")), LibErrorKind.UNSUPPORTED)
    var two = d.literal(d.literal_kind_named("scalar.rationals"), LiteralValue(Rational(2)))
    var pi = d.import_symbol(p.profile.name("pi"))
    var two_pi = p.s.op(_TIMES, [two, pi])
    var pi_squared = p.s.op(_TIMES, [pi, pi])
    _atom_refusal(d, p, ScalarAtom.RE, [z, z], eq, None, shape)
    _atom_refusal(d, p, ScalarAtom.RE, [z, pi_squared], eq, None, shape)
    var before = _logical_state(d)
    var assigned: List[ExactValue] = [ExactValue(Rational(1), Rational(2))]
    assert_equal(_dag_decide(d, p, ScalarAtom.RE, [z, two], ScalarRelation.LT.code, None,
                            [z], assigned, 40, 40).code, GuardDecision.HOLDS.code)
    assert_equal(_dag_decide(d, p, ScalarAtom.IM, [z, two], eq, None,
                            [z], assigned, 40, 40).code, GuardDecision.HOLDS.code)
    assigned[0] = ExactValue(Rational(1), Rational(1))
    assert_equal(_dag_decide(d, p, ScalarAtom.IM, [z, two], eq, None,
                            [z], assigned, 40, 40).code, GuardDecision.FAILS.code)
    assigned[0] = ExactValue(pi_im=Rational(2))
    assert_equal(_dag_decide(d, p, ScalarAtom.IM, [z, two_pi], eq, None,
                            [z], assigned, 40, 40).code, GuardDecision.HOLDS.code)

    # Generated inputs, independent F-1 classification: log's cut is the nonpositive real ray.
    var data: String
    with open("tests/scalar_tests/reference/numeric_reference.tsv", "r") as file:
        data = file.read()
    var count = 0
    for line in data.split("\n"):
        if not line.startswith("cut\tlog\t"):
            continue
        var parts = line.split("\t")
        var point = ExactValue(Rational.parse(String(parts[2])), Rational.parse(String(parts[3])))
        assert_true(point.re.sign() < 0, "the selected generated log cases have negative real coordinate")
        var expected = GuardDecision.FAILS if point.im.sign() == 0 else GuardDecision.HOLDS
        assert_equal(_dag_decide(d, p, ScalarAtom.OFFCUT, [z], eq, Optional(String("log")),
                                [z], [point.copy()], 40, 160).code, expected.code)
        count += 1
    assert_equal(count, 3, "the on-cut point and both neighboring sides are mandatory")
    assert_equal(_logical_state(d), before)


def _infinite_payloads(d: Session, mut p: _DagProofs, z: Expr) raises:
    var expression = p.s.op(_EXP, [p.s.op(_DINF, [z])])
    var before = _logical_state(d)
    var data: String
    with open("tests/scalar_tests/reference/numeric_infinity.tsv", "r") as file:
        data = file.read()
    var count = 0
    var classes = 0
    for line in data.split("\n"):
        if not line.startswith("exp\t"):
            continue
        var parts = line.split("\t")
        var case_index = String(parts[1])
        if case_index != "0" and case_index != "2" and case_index != "4":
            continue
        var classification = String(parts[4])
        assert_true(classification == "directed" or classification == "complex_infinity" or classification == "indeterminate")
        var expected = InfiniteClass.DIRECTED if classification == "directed" else (
            InfiniteClass.COMPLEX_INFINITY if classification == "complex_infinity" else InfiniteClass.INDETERMINATE)
        var point = ExactValue(Rational.parse(String(parts[2])), Rational.parse(String(parts[3])))
        var value = _dag_evaluate(d, p, expression, [z], [point.copy()], 80, 320)
        assert_equal(value.kind, NumericValue.INFINITE)
        assert_true(not value.ball, "a classified infinity has no finite payload")
        assert_equal(value.reason, "", "indeterminate is a carrier value, not missing numeric information")
        assert_true(Bool(value.infinite))
        ref infinite = value.infinite.value()
        assert_equal(infinite.kind, expected)
        assert_equal(Bool(infinite.direction), expected == InfiniteClass.DIRECTED)
        if expected == InfiniteClass.DIRECTED:
            var direction = ComplexBall(Ball(String(parts[5]), precision=240), Ball(String(parts[6]), precision=240))
            assert_true(contains(infinite.direction.value(), direction), "the generated F-2 direction is enclosed")
        classes |= 1 << Int(expected)
        count += 1
        assert_equal(_logical_state(d), before)
    assert_equal(count, 3)
    assert_equal(classes, 7, "all three infinite payload variants are exercised")


def _same_exact(actual: ExactValue, expected: ExactValue) raises:
    assert_equal(actual.re.to_string(), expected.re.to_string())
    assert_equal(actual.im.to_string(), expected.im.to_string())
    assert_equal(actual.pi_re.to_string(), expected.pi_re.to_string())
    assert_equal(actual.pi_im.to_string(), expected.pi_im.to_string())
    assert_equal(len(actual.roots), len(expected.roots))
    for i in range(len(actual.roots)):
        assert_equal(actual.roots[i][0].to_string(), expected.roots[i][0].to_string())
        assert_equal(actual.roots[i][1].to_string(), expected.roots[i][1].to_string())


def _rational_ball(value: ExactValue) raises -> ComplexBall:
    # Independent evaluation of a variable at an exact rational point; never call the numeric evaluator here.
    assert_equal(value.pi_re.sign(), 0)
    assert_equal(value.pi_im.sign(), 0)
    assert_equal(len(value.roots), 0)
    return ComplexBall(Ball(value.re.to_string(), precision=160), Ball(value.im.to_string(), precision=160))


def _ordered_counterexample(d: Session, mut p: _DagProofs, z: Expr, w: Expr, truth: Expr) raises:
    var before = _logical_state(d)
    var config = FilterConfig(random_points=8, precision=40, max_precision=40)
    # Expression order is z,w; assignment order is w,z. Unequal coordinates make a swap observable.
    var verdict = _dag_refute(d, p, z, w, truth, [w, z], config)
    assert_equal(verdict.kind, FilterVerdict.REFUTED)
    assert_true(Bool(verdict.witness) and Bool(verdict.lhs) and Bool(verdict.rhs))
    var saved = verdict.witness.value().copy()
    assert_equal(len(saved), 2)
    var expected_z = _rational_ball(saved[1])
    var expected_w = _rational_ball(saved[0])
    assert_true(not overlaps(expected_z, expected_w), "the witness has distinct exact coordinates")
    assert_equal(verdict.lhs.value().kind, NumericValue.BALL)
    assert_equal(verdict.rhs.value().kind, NumericValue.BALL)
    assert_true(contains(verdict.lhs.value().ball.value(), expected_z), "lhs z uses assignment slot one")
    assert_true(contains(verdict.rhs.value().ball.value(), expected_w), "rhs w uses assignment slot zero")
    assert_true(not contains(verdict.lhs.value().ball.value(), expected_w))
    assert_true(not contains(verdict.rhs.value().ball.value(), expected_z))
    assert_true(not overlaps(verdict.lhs.value().ball.value(), verdict.rhs.value().ball.value()))
    assert_true(verdict.total > 0 and verdict.points >= 0 and verdict.undecided >= 0)
    assert_true(verdict.points + verdict.undecided < verdict.total, "the refuting attempt is neither checked nor undecided")
    var again = _dag_refute(d, p, z, w, truth, [w, z], config)
    assert_equal(again.kind, verdict.kind)
    assert_equal(again.points, verdict.points)
    assert_equal(again.total, verdict.total)
    assert_equal(again.undecided, verdict.undecided)
    assert_equal(len(again.witness.value()), 2)
    for i in range(2):
        _same_exact(again.witness.value()[i], saved[i])
        _same_exact(verdict.witness.value()[i], saved[i])
    assert_equal(again.lhs.value().kind, NumericValue.BALL)
    assert_equal(again.rhs.value().kind, NumericValue.BALL)
    assert_true(contains(again.lhs.value().ball.value(), expected_z))
    assert_true(contains(again.rhs.value().ball.value(), expected_w))
    assert_true(contains(verdict.lhs.value().ball.value(), expected_z), "later calls preserve the first retained result")
    assert_true(contains(verdict.rhs.value().ball.value(), expected_w))
    assert_equal(_logical_state(d), before)


def test_numeric_edges() raises:
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x2(d, _dag_build_x1(d, _dag_build_classical(d)), False)
    profile = _dag_build_x3(d, profile^)
    var definitions = _DagProofs(d, profile, "edges.elementary")
    _elementary_definitions_into(d, definitions, profile)
    var p = _DagProofs(d, profile, "edges.numeric")
    var z = d.symbol("edges.a", p.s.scalar)
    var w = d.symbol("edges.b", p.s.scalar)
    var one = p.s.op(_ONE, [])
    var truth = d.true_()
    _assignment_handles(d, p, one, truth)
    _settings(d, p, one, truth)
    _atoms(d, p, z, one, truth)
    _infinite_payloads(d, p, z)
    _ordered_counterexample(d, p, z, w, truth)
    assert_equal(d.import_symbol("edges.a").node(), z.node(), "the caller's original handle remains usable")
    assert_equal(d.import_symbol("edges.b").node(), w.node())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
