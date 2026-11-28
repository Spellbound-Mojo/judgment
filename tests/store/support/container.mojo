"""Container test assertions and corpus byte loading."""
from std.testing import assert_equal, assert_true
from judgment_store import ContainerLimits, ContainerReader, StoreErrorKind
from termbank import Budget


comptime COMMIT = "0123456789abcdef0123456789abcdef01234567"
"""The informational revision in independent container fixtures."""


def read_bytes(path: String) raises -> List[UInt8]:
    """Read arbitrary bytes without UTF-8 interpretation."""
    with open(path, "r") as file:
        return file.read_bytes()


def assert_bytes(actual: Span[UInt8, _], expected: Span[UInt8, _]) raises:
    """Compare complete byte sequences independently of their ownership."""
    assert_equal(len(actual), len(expected))
    for i in range(len(actual)):
        assert_equal(actual[i], expected[i])


def expect_error(data: Span[UInt8, _], kind: StoreErrorKind, offset: Int, limits: ContainerLimits = ContainerLimits(), steps: UInt64 = 10000000) raises:
    """Require an exact error category and byte offset."""
    var budget = Budget(steps)
    var caught = False
    try:
        _ = ContainerReader.open(data, budget, limits)
    except error:
        caught = True
        assert_equal(error.kind, kind)
        assert_true(Bool(error.offset))
        assert_equal(error.offset.value(), offset)
    assert_true(caught)
