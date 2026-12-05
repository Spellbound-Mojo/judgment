# error-regex: abandoned without being explicitly destroyed
"""A throwing assertion cannot abandon a linear TestControl."""
from fp.effects.async_runtime import IO, TestControl
from std.testing import assert_true


def main() raises:
    var control = TestControl(IO[Int, Int].pure(1))
    control.tick_all()
    assert_true(control.is_completed())
    _ = control^.results()
