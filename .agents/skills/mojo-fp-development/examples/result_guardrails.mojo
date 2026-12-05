"""Use typed Result guardrails and a consuming method chain."""
from fp.data import Result, Ok, Err, ok, err
from fp.functions import pipeline
from std.testing import assert_equal, assert_true


@fieldwise_init
struct LimitError(Movable):
    var rejected: Int
    var maximum: Int


def in_range(value: Int) -> Bool:
    return value >= 1 and value <= 1024


def invalid(value: Int) -> LimitError:
    return LimitError(value, 1024)


def double_checked(var value: Int) -> Result[Int, LimitError]:
    # Check before multiplication, so even an arbitrary Int input is safe.
    if value < 1 or value > 512:
        return Err(LimitError(value, 512))
    return Ok(value * 2)


def label(var value: Int) -> String:
    return "capacity=" + String(value)


def prepare(value: Int) -> Result[String, LimitError]:
    return (
        ok[LimitError](value)
        .ensure(in_range, invalid)
        .flat_map(double_checked)
        .map(label)
    )


def keep_label(var text: String) -> String:
    return text^


def explain(var error: LimitError) -> String:
    # Presentation boundary: preserve structured errors until this point.
    return "rejected=" + String(error.rejected) + ";maximum=" + String(error.maximum)


def allow_empty(var error: LimitError) -> Result[String, LimitError]:
    # Explicit caller policy: accept zero as an empty capacity, retain other errors.
    if error.rejected == 0:
        return Ok("capacity=0")
    return Err(error^)


def render_whole(var result: Result[String, LimitError]) -> String:
    return result^.fold_owned(keep_label, explain)


@fieldwise_init
struct NativeFault(Movable):
    var code: Int


def raise_native(var value: Int) raises NativeFault -> String:
    raise NativeFault(31)


# Test-only sentinels: execution is a test failure, not a domain rejection.
def unexpected_predicate(value: Int) raises -> Bool:
    raise Error("predicate must be skipped on Err")


def unexpected_error(value: Int) raises -> LimitError:
    raise Error("error factory must be skipped")


def unexpected_next(var value: Int) raises -> Result[Int, LimitError]:
    raise Error("dependent computation must be skipped on Err")


def unexpected_map(var value: Int) raises -> String:
    raise Error("success transformation must be skipped on Err")


def main() raises:
    assert_equal(prepare(8).fold_owned(keep_label, explain), "capacity=16")
    assert_equal(prepare(0).fold_owned(keep_label, explain), "rejected=0;maximum=1024")
    assert_equal(prepare(768).fold_owned(keep_label, explain), "rejected=768;maximum=512")

    var failed = err[Int](LimitError(-3, 17))
    var skipped = (
        failed^
        .ensure(unexpected_predicate, unexpected_error)
        .flat_map(unexpected_next)
        .map(unexpected_map)
    )
    assert_equal(skipped^.fold_owned(keep_label, explain), "rejected=-3;maximum=17")

    var accepted = (
        ok[LimitError](8)
        .ensure(in_range, unexpected_error)
        .map(label)
    )
    assert_equal(accepted^.fold_owned(keep_label, explain), "capacity=8")

    assert_equal(prepare(0).or_else(allow_empty).fold_owned(keep_label, explain), "capacity=0")
    assert_equal(prepare(768).or_else(allow_empty).fold_owned(keep_label, explain), "rejected=768;maximum=512")
    assert_equal(prepare(768).map_err(explain).fold_owned(keep_label, keep_label), "rejected=768;maximum=512")

    # .then handles the whole carrier, even when it is Err.
    assert_equal(pipeline(prepare(0)).then(render_whole).get(), "rejected=0;maximum=1024")

    var native_escaped = False
    try:
        _ = ok[LimitError](8).map(raise_native).or_else(allow_empty)
    except error:
        comptime assert type_of(error) == NativeFault
        assert_equal(error.code, 31)
        native_escaped = True
    assert_true(native_escaped)
