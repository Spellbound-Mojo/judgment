"""Preserve a stateless checker refusal at a library's typed error boundary."""

from std.testing import assert_equal, assert_true
from judgment_core import Refusal, RefusalKind
from judgment_shell import LibError, LibErrorKind, from_refusal


def checked_step() raises LibError:
    """Wrap a stateless checker refusal as a typed library error."""
    raise from_refusal(Refusal(RefusalKind.MISMATCH, 1, 0, 0, 0))


def main() raises:
    var refused = False
    try:
        checked_step()
    except error:
        assert_equal(error.kind, LibErrorKind.KERNEL)
        assert_true(Bool(error.refusal))
        assert_equal(error.refusal.value().kind, RefusalKind.MISMATCH)
        assert_true(error.message.byte_length() > 0)
        print(error.kind, "/", error.refusal.value().kind)
        refused = True
    assert_true(refused)
