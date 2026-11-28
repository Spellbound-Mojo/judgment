"""Approved item-6 point/witness packaging over `Session`, with independent rational enclosures and public X1 API."""
from apn_mojo import Rational
from apn_mojo.ball import Ball
from apn_mojo.complex_ball import ComplexBall, contains, overlaps
from judgment_shell import Expr, LibError, LibErrorKind, Session
from library.support.dag_identity import decl_count
from scalar import (
    ExactPoint, ExactValue, FilterConfig, FilterVerdict, GuardDecision, InfiniteClass, NumericValue, ProfileLevel, ScalarAtom,
    ScalarRelation, build_scalar, decide, evaluate, refute, session,
)
from scalar._dag_classical import _dag_build_classical
from scalar._dag_numeric_api import (
    _dag_decide_at, _dag_evaluate_at, _dag_refute_at, _witness_point,
)
from scalar._dag_proofs import _DagProofs
from scalar._dag_x1_axioms import _dag_build_x1
from scalar._primitive_tags import _CINF, _DINF, _ONE, _PLUS, _ZERO
from std.testing import TestSuite, assert_equal, assert_true
from termbank import Budget


def _state(d: Session) raises -> List[Int]:
    # Syntax inspection may cache receipts, but numeric operations cannot publish declarations or proof authority.
    ref st = d._state[]
    return [decl_count(d), Int(st.engine.top), len(st.scopes), st.proofs, st.tables.imports, len(st.tables.claims)]


def _exact(actual: ExactValue, expected: ExactValue) raises:
    assert_equal(actual.re.to_string(), expected.re.to_string())
    assert_equal(actual.im.to_string(), expected.im.to_string())
    assert_equal(actual.pi_re.to_string(), expected.pi_re.to_string())
    assert_equal(actual.pi_im.to_string(), expected.pi_im.to_string())
    assert_equal(len(actual.roots), len(expected.roots))
    for i in range(len(actual.roots)):
        assert_equal(actual.roots[i][0].to_string(), expected.roots[i][0].to_string())
        assert_equal(actual.roots[i][1].to_string(), expected.roots[i][1].to_string())


def _point(constant: Expr, value: ExactValue) -> ExactPoint:
    var assignment = List[Tuple[Expr, ExactValue]]()
    assignment.append((constant, value.copy()))
    return ExactPoint(assignment^)


def _rational(value: ExactValue) raises -> ComplexBall:
    assert_equal(value.pi_re.sign(), 0)
    assert_equal(value.pi_im.sign(), 0)
    assert_equal(len(value.roots), 0)
    return ComplexBall(Ball(value.re.to_string(), precision=160), Ball(value.im.to_string(), precision=160))


def _encloses(value: NumericValue, expected: ComplexBall) raises:
    assert_equal(value.kind, NumericValue.BALL)
    assert_true(Bool(value.ball) and not value.infinite)
    assert_equal(value.reason, "")
    assert_true(contains(value.ball.value(), expected))


def _public_and_independent(d: Session, mut p: _DagProofs, z: Expr, w: Expr, one: Expr,
                            truth: Expr) raises:
    # Public X1 profile via build_scalar + session checks parity with low-level _dag_*_at adapters.
    var budget = Budget(100_000_000)
    var pub = build_scalar(budget, ProfileLevel.FOUNDATION)
    var ps = session(pub, ["numeric.api.z", "numeric.api.w"], work=100_000_000)
    var pz = ps.import_symbol("numeric.api.z")
    var pw = ps.import_symbol("numeric.api.w")
    var half = ExactValue(Rational(1, 2), Rational(-1, 4))
    var pub_point = ExactPoint([(pz, half.copy())])
    var point = _point(z, half)
    var original = point.copy()
    var sum = p.s.op(_PLUS, [z, one])
    var pub_sum = pub.constant(ps, "plus")(pz, pub.constant(ps, "one"))
    var expected = ComplexBall(Ball("1.5"), Ball("-0.25"))
    _encloses(_dag_evaluate_at(d, p, sum, point, 40, 40), expected)
    _encloses(evaluate(ps, pub, pub_sum, pub_point, 40, 40), expected)
    var actual_decision = _dag_decide_at(d, p, ScalarAtom.REAL, [z], ScalarRelation.EQ.code, None,
                                         point, 40, 40)
    var pub_decision = decide(ps, pub, ScalarAtom(ScalarAtom.REAL, [pz]), pub_point, 40, 40)
    assert_equal(actual_decision.code, pub_decision.code)
    assert_equal(actual_decision.code, GuardDecision.FAILS.code, "the nonzero imaginary coordinate is not real")
    assert_true(point.assignment[0][0].same_as(z))
    _exact(point.assignment[0][1], original.assignment[0][1])

    # All exact coordinate fields survive point copying and projection, including both signs of root radicand.
    var roots: List[Tuple[Rational, Rational]] = [(Rational(1, 2), Rational(4)), (Rational(-1, 3), Rational(-9))]
    var rich = ExactValue(Rational(2), Rational(3), Rational(1, 4), Rational(-1, 2), roots^)
    var rich_point = _point(z, rich)
    var rich_copy = rich_point.copy()
    var rich_pub = ExactPoint([(pz, rich.copy())])
    var rich_value = _dag_evaluate_at(d, p, z, rich_point, 80, 80)
    var rich_reference = evaluate(ps, pub, pz, rich_pub, 80, 80)
    assert_equal(rich_value.kind, NumericValue.BALL)
    assert_equal(rich_reference.kind, NumericValue.BALL)
    assert_true(contains(rich_value.ball.value(), rich_reference.ball.value()))
    assert_true(contains(rich_reference.ball.value(), rich_value.ball.value()))
    rich_point.assignment.clear()
    assert_equal(len(rich_copy.assignment), 1)
    assert_true(rich_copy.assignment[0][0].same_as(z))
    _exact(rich_copy.assignment[0][1], rich)

    # Expression order z,w differs from assignment order w,z. A swap changes both the handle and the enclosure.
    var config = FilterConfig(random_points=8, precision=40, max_precision=40)
    var actual = _dag_refute_at(d, p, z, w, truth, [w, z], config)
    var reference = refute(ps, pub, pz, pw, ps.true_(), [pw, pz], config)
    assert_equal(actual.kind, FilterVerdict.REFUTED)
    assert_equal(actual.kind, reference.kind)
    assert_equal(actual.points, reference.points)
    assert_equal(actual.undecided, reference.undecided)
    assert_equal(actual.total, reference.total)
    assert_true(Bool(actual.witness) and Bool(actual.lhs) and Bool(actual.rhs))
    var saved = actual.witness.value().copy()
    assert_equal(len(saved.assignment), 2)
    assert_true(saved.assignment[0][0].same_as(w))
    assert_true(saved.assignment[1][0].same_as(z))
    assert_true(reference.witness.value().assignment[0][0].same_as(pw))
    assert_true(reference.witness.value().assignment[1][0].same_as(pz))
    for i in range(2):
        _exact(saved.assignment[i][1], reference.witness.value().assignment[i][1])
    var expected_z = _rational(saved.assignment[1][1])
    var expected_w = _rational(saved.assignment[0][1])
    assert_true(not overlaps(expected_z, expected_w), "distinct exact witness coordinates expose permutation")
    _encloses(actual.lhs.value(), expected_z)
    _encloses(actual.rhs.value(), expected_w)
    _encloses(reference.lhs.value(), expected_z)
    _encloses(reference.rhs.value(), expected_w)
    _encloses(_dag_evaluate_at(d, p, z, actual.witness.value(), 40, 40), expected_z)
    _encloses(_dag_evaluate_at(d, p, w, actual.witness.value(), 40, 40), expected_w)
    var again = _dag_refute_at(d, p, z, w, truth, [w, z], config)
    assert_equal(again.kind, actual.kind)
    assert_equal(again.points, actual.points)
    assert_equal(again.undecided, actual.undecided)
    assert_equal(again.total, actual.total)
    for i in range(2):
        assert_true(again.witness.value().assignment[i][0].same_as(saved.assignment[i][0]))
        _exact(again.witness.value().assignment[i][1], saved.assignment[i][1])
        _exact(actual.witness.value().assignment[i][1], saved.assignment[i][1])
    _encloses(actual.lhs.value(), expected_z)
    _encloses(actual.rhs.value(), expected_w)


def _payloads(d: Session, mut p: _DagProofs, z: Expr, zero: Expr, one: Expr,
               truth: Expr, falsehood: Expr) raises:
    var empty = ExactPoint()
    assert_equal(len(empty.assignment), 0)
    _encloses(_dag_evaluate_at(d, p, one, empty, 40, 40), ComplexBall(1))
    var unknown = _dag_evaluate_at(d, p, z, empty, 40, 40)
    assert_equal(unknown.kind, NumericValue.INCONCLUSIVE)
    assert_true(not unknown.ball and not unknown.infinite)
    assert_true(unknown.reason.byte_length() > 0)
    assert_equal(_dag_decide_at(d, p, ScalarAtom.NONZERO, [z], ScalarRelation.EQ.code, None,
                                empty, 40, 40).code, GuardDecision.UNDECIDED.code)
    var config = FilterConfig(random_points=0, precision=40, max_precision=40)
    var closed = _dag_refute_at(d, p, zero, one, truth, [], config)
    assert_equal(closed.kind, FilterVerdict.REFUTED)
    assert_true(Bool(closed.witness), "a closed refutation has a present empty point")
    assert_equal(len(closed.witness.value().assignment), 0)
    assert_equal(closed.points, 0)
    assert_equal(closed.undecided, 0)
    assert_equal(closed.total, 1)
    _encloses(closed.lhs.value(), ComplexBall(0))
    _encloses(closed.rhs.value(), ComplexBall(1))
    _encloses(_dag_evaluate_at(d, p, zero, closed.witness.value(), 40, 40), ComplexBall(0))
    for directed in [False, True]:
        var infinite = p.s.op(_DINF, [one]) if directed else p.s.op(_CINF, [])
        var value = _dag_refute_at(d, p, infinite, one, truth, [], config)
        assert_equal(value.kind, FilterVerdict.REFUTED)
        assert_equal(value.points, 0)
        assert_equal(value.undecided, 0)
        assert_equal(value.total, 1)
        assert_true(Bool(value.witness))
        assert_equal(len(value.witness.value().assignment), 0)
        ref left = value.lhs.value()
        assert_equal(left.kind, NumericValue.INFINITE)
        assert_true(not left.ball and Bool(left.infinite))
        assert_equal(left.reason, "")
        assert_equal(left.infinite.value().kind,
                     InfiniteClass.DIRECTED if directed else InfiniteClass.COMPLEX_INFINITY)
        assert_equal(Bool(left.infinite.value().direction), directed)
        if directed:
            assert_true(contains(left.infinite.value().direction.value(), ComplexBall(1)))
        _encloses(value.rhs.value(), ComplexBall(1))
    for mode in range(3):
        var value = _dag_refute_at(d, p, z if mode == 2 else one, one,
                                   falsehood if mode == 1 else truth, [], config)
        assert_equal(value.kind, FilterVerdict.PASSED if mode == 0 else FilterVerdict.INCONCLUSIVE)
        assert_equal(value.points, 1 if mode == 0 else 0)
        assert_equal(value.undecided, 1 if mode == 2 else 0)
        assert_equal(value.total, 1)
        assert_true(not value.witness and not value.lhs and not value.rhs,
                    "nonrefutations preserve absence of every counterexample payload")


def _point_call(d: Session, mut p: _DagProofs, one: Expr, truth: Expr, point: ExactPoint,
                operation: Int) raises LibError:
    if operation == 0:
        _ = _dag_evaluate_at(d, p, one, point, 40, 40)
    elif operation == 1:
        _ = _dag_decide_at(d, p, ScalarAtom.FINITE, [one], ScalarRelation.EQ.code, None, point, 40, 40)
    else:
        var variables = List[Expr]()
        for pair in point.assignment:
            variables.append(pair[0])
        _ = _dag_refute_at(d, p, one, one, truth, variables,
                            FilterConfig(random_points=0, precision=40, max_precision=40))


def _refused_point(d: Session, mut p: _DagProofs, one: Expr, truth: Expr, point: ExactPoint,
                   expected: LibErrorKind) raises:
    var before = _state(d)
    for operation in range(3):
        var refused = False
        try:
            _point_call(d, p, one, truth, point, operation)
        except e:
            assert_equal(e.kind, expected, "unused assignments are still validated by the numeric operation")
            refused = True
        assert_true(refused)
        assert_equal(_state(d), before)


def _assignments(d: Session, mut p: _DagProofs, z: Expr, one: Expr, truth: Expr) raises:
    var other = Session()
    var foreign = other.symbol("numeric.api.foreign", other.declare_type("foreign.Scalar"))
    var bad = _point(foreign, ExactValue())  # Construction itself must not inspect any handle.
    assert_equal(len(bad.assignment), 1)
    _refused_point(d, p, one, truth, bad, LibErrorKind.WRONG_KERNEL)
    var tx = d.transaction()
    var temporary = d.symbol("numeric.api.temporary", p.s.scalar)
    var stale_point = _point(temporary, ExactValue(Rational(2)))
    tx.discard()
    _refused_point(d, p, one, truth, stale_point, LibErrorKind.KERNEL)
    var replacement = d.symbol("numeric.api.temporary", p.s.scalar)
    _refused_point(d, p, one, truth, stale_point, LibErrorKind.KERNEL)
    var copied_stale = stale_point.copy()
    _refused_point(d, p, one, truth, copied_stale, LibErrorKind.KERNEL)
    _encloses(_dag_evaluate_at(d, p, replacement, _point(replacement, ExactValue(Rational(2))), 40, 40),
              ComplexBall(2))
    var duplicate = _point(z, ExactValue())
    duplicate.assignment.append((z, ExactValue(Rational(1))))
    _refused_point(d, p, one, truth, duplicate, LibErrorKind.SHAPE)
    _refused_point(d, p, one, truth, _point(one, ExactValue()), LibErrorKind.SHAPE)
    _refused_point(d, p, one, truth, _point(truth, ExactValue()), LibErrorKind.SHAPE)
    assert_equal(len(duplicate.assignment), 2, "delegation must not silently deduplicate the caller's point")


def _settings_call(d: Session, mut p: _DagProofs, one: Expr, truth: Expr,
                   operation: Int, precision: Int, maximum: Int) raises LibError:
    var point = ExactPoint()
    if operation == 0:
        _ = _dag_evaluate_at(d, p, one, point, precision, maximum)
    elif operation == 1:
        _ = _dag_decide_at(d, p, ScalarAtom.FINITE, [one], ScalarRelation.EQ.code, None,
                            point, precision, maximum)
    else:
        _ = _dag_refute_at(d, p, one, one, truth, [],
                            FilterConfig(random_points=0, precision=precision, max_precision=maximum))


def _settings(d: Session, mut p: _DagProofs, one: Expr, truth: Expr) raises:
    var before = _state(d)
    var settings: List[Tuple[Int, Int]] = [(1, 40), (40, 39), (40, Int.MAX)]
    for pair in settings:
        for operation in range(3):
            var refused = False
            try:
                _settings_call(d, p, one, truth, operation, pair[0], pair[1])
            except e:
                assert_equal(e.kind, LibErrorKind.SHAPE)
                refused = True
            assert_true(refused)
            assert_equal(_state(d), before)
    var configs: List[FilterConfig] = [FilterConfig(random_points=-1), FilterConfig(scales=[]),
                                       FilterConfig(scales=[Rational(-1)])]
    for config in configs:
        var refused = False
        try:
            _ = _dag_refute_at(d, p, one, one, truth, [], config)
        except e:
            assert_equal(e.kind, LibErrorKind.SHAPE)
            refused = True
        assert_true(refused)
        assert_equal(_state(d), before)
    var bad_atom = False
    try:
        _ = _dag_decide_at(d, p, UInt8(255), [one], ScalarRelation.EQ.code, None, ExactPoint(), 40, 40)
    except e:
        assert_equal(e.kind, LibErrorKind.SHAPE)
        bad_atom = True
    assert_true(bad_atom)
    assert_equal(_state(d), before)
    _encloses(_dag_evaluate_at(d, p, one, ExactPoint(), 40, 40), ComplexBall(1))


def _pairing_limit(d: Session, z: Expr, w: Expr) raises:
    var values: List[ExactValue] = [ExactValue(Rational(3)), ExactValue(Rational(-2), Rational(1, 4))]
    var saved = d.work_remaining()
    var before = _state(d)
    d.spend(saved)
    var refused = False
    try:
        _ = _witness_point(d, [w, z], values.copy())
    except e:
        assert_equal(e.kind, LibErrorKind.LIMIT)
        refused = True
    assert_true(refused)
    assert_equal(d.work_remaining(), UInt64(0))
    d.add_work(saved)
    assert_equal(_state(d), before)
    var retry = _witness_point(d, [w, z], values.copy())
    assert_equal(len(retry.assignment), 2)
    assert_true(retry.assignment[0][0].same_as(w))
    assert_true(retry.assignment[1][0].same_as(z))
    for i in range(2):
        _exact(retry.assignment[i][1], values[i])
    assert_equal(_state(d), before)


def test_numeric_api() raises:
    var d = Session(work=1_000_000_000)
    var profile = _dag_build_x1(d, _dag_build_classical(d))
    var p = _DagProofs(d, profile, "numeric.api")
    var z = d.symbol("numeric.api.z", p.s.scalar)
    var w = d.symbol("numeric.api.w", p.s.scalar)
    var zero = p.s.op(_ZERO, [])
    var one = p.s.op(_ONE, [])
    var truth = d.true_()
    var falsehood = d.false_()
    var before = _state(d)
    _public_and_independent(d, p, z, w, one, truth)
    _payloads(d, p, z, zero, one, truth, falsehood)
    _settings(d, p, one, truth)
    _pairing_limit(d, z, w)
    assert_equal(_state(d), before)
    _assignments(d, p, z, one, truth)
    assert_true(not p.rationals, "point packaging does not invent X2 capabilities")
    assert_true(d.import_symbol("numeric.api.z").same_as(z))
    assert_true(d.import_symbol("numeric.api.w").same_as(w))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
