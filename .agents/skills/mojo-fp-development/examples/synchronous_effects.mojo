"""Deferred synchronous IO and native resource scopes with typed cleanup errors."""
from fp.algebra import pure
from fp.effects import IO, EffectFailure, canceled, delay, fold_outcome, lift_resource, resource, run_io
from fp.functions import pipeline
from std.testing import assert_equal, assert_true


@fieldwise_init
struct PhaseError(Movable):
    var phase: String


def success(var value: Int) -> String:
    return "ok:" + String(value)


def failure(var errors: EffectFailure[PhaseError]) -> String:
    # Consume and report every error in its original order.
    var text = String("canceled-error") if errors.canceled else String("error")
    for issue in errors^.into_errors():
        text += ":" + issue.phase
    return text


def stopped() -> String:
    return "canceled"


def twice(var value: Int) -> Int:
    return value * 2


def retain(value: Int) -> IO[PhaseError].Pure[Int]:
    return pure[IO[PhaseError]](value)


def check_io() raises:
    var reads = 0
    var releases = 0

    def read() {mut reads} -> Int:
        reads += 1
        return 21

    def finish() {mut releases} -> NoneType:
        releases += 1
        return None

    def failed_read() raises PhaseError {mut reads} -> Int:
        reads += 1
        raise PhaseError("read")

    def failed_finish() raises PhaseError {mut releases} -> NoneType:
        releases += 1
        raise PhaseError("release")

    var program = (
        pipeline(delay[PhaseError](read))
        .map(twice)
        .guarantee(delay[PhaseError](finish))
    )
    assert_equal(reads, 0)
    assert_equal(releases, 0)
    assert_equal(fold_outcome(program^.run_io(), success, failure, stopped), "ok:42")
    assert_equal(reads, 1)
    assert_equal(releases, 1)

    var failed = pipeline(delay[PhaseError](failed_read)).guarantee(delay[PhaseError](finish))
    assert_equal(fold_outcome(failed^.run_io(), success, failure, stopped), "error:read")
    assert_equal(reads, 2)
    assert_equal(releases, 2)

    var canceled_program = (
        pipeline(canceled[PhaseError]())
        .map(canceled_value)
        .guarantee(delay[PhaseError](finish))
    )
    assert_equal(fold_outcome(canceled_program^.run_io(), success, failure, stopped), "canceled")
    assert_equal(reads, 2)
    assert_equal(releases, 3)

    var canceled_with_error = (
        pipeline(canceled[PhaseError]())
        .map(canceled_value)
        .guarantee(delay[PhaseError](failed_finish))
    )
    assert_equal(fold_outcome(canceled_with_error^.run_io(), success, failure, stopped), "canceled-error:release")
    assert_equal(reads, 2)
    assert_equal(releases, 4)


def canceled_value(var unit: NoneType) raises PhaseError -> Int:
    # Test sentinel: cancellation must skip this callback.
    raise PhaseError("canceled callback ran")


def check_resource(acquire_fail: Bool, use_fail: Bool, release_fail: Bool, deferred: Bool) raises:
    # Each callback borrows separate mutable test state. No aliased captures.
    var acquired = 0
    var used = 0
    var released = 0

    def acquire() raises PhaseError {mut acquired, acquire_fail} -> Int:
        acquired += 1
        if acquire_fail:
            raise PhaseError("acquire")
        return 7

    def use(value: Int) raises PhaseError {mut used, use_fail} -> Int:
        used += 1
        if use_fail:
            raise PhaseError("use")
        return value * 2

    def release(var value: Int) raises PhaseError {mut released, release_fail} -> NoneType:
        released += 1
        if release_fail:
            raise PhaseError("release")
        return None

    var scope = resource[PhaseError](acquire, release)
    assert_equal(acquired, 0)
    assert_equal(used, 0)
    assert_equal(released, 0)
    var message: String
    if deferred:
        # Lift the same native scope to compose it into a deferred IO program.
        # .map adapts the native body; lifted .use expects an IO-returning body.
        var program = lift_resource(scope^).map(use).use(retain)
        assert_equal(acquired, 0)
        var outcome = run_io(program^)
        assert_true(Bool(outcome), "this fixture does not request cancellation")
        message = outcome.take().fold_owned(success, failure)
    else:
        # Native .use executes immediately and returns Result, not an IO recipe.
        message = scope^.use(use).fold_owned(success, failure)
    if acquire_fail:
        assert_equal(acquired, 1)
        assert_equal(used, 0)
        assert_equal(released, 0)
        assert_equal(message, "error:acquire")
    else:
        assert_equal(acquired, 1)
        assert_equal(used, 1)
        assert_equal(released, 1)
        var expected = String("error") if use_fail or release_fail else String("ok:14")
        if use_fail:
            expected += ":use"
        if release_fail:
            expected += ":release"
        assert_equal(message, expected)


def main() raises:
    check_io()
    for acquire_fail in [False, True]:
        for use_fail in [False, True]:
            for release_fail in [False, True]:
                check_resource(acquire_fail, use_fail, release_fail, False)
                check_resource(acquire_fail, use_fail, release_fail, True)
