"""A `KERNEL` refusal carries the kernel kind of its cause; library kinds carry none."""
from std.testing import TestSuite, assert_equal, assert_true
from judgment_core import ErrorKind
from judgment_shell import LibError, LibErrorKind, Session, arrow


def _refusal(e: LibError, kind: LibErrorKind, kernel: Optional[ErrorKind], what: String) raises:
    assert_equal(e.kind, kind, what)
    assert_equal(Bool(e.kernel_kind), Bool(kernel), String(what, ": ", e))
    if kernel:
        assert_equal(e.kernel_kind.value(), kernel.value(), String(what, ": ", e))


def test_redeclared_names_are_name_clashes() raises:
    var s = Session()
    var T = s.declare_type("T")
    _ = s.symbol("c", T)
    var refused = False
    try:
        _ = s.symbol("c", T)
    except e:
        _refusal(e, LibErrorKind.KERNEL, ErrorKind.NAME_CLASH, "a constant declared twice")
        refused = True
    assert_true(refused)
    refused = False
    try:
        _ = s.declare_type("T")
    except e:
        _refusal(e, LibErrorKind.KERNEL, ErrorKind.NAME_CLASH, "a type declared twice")
        refused = True
    assert_true(refused)


def test_ill_typed_application() raises:
    var s = Session()
    var T = s.declare_type("T")
    var U = s.declare_type("U")
    var f = s.symbol("f", arrow(T, T))
    var u = s.symbol("u", U)
    var refused = False
    try:
        _ = f(u)
    except e:
        _refusal(e, LibErrorKind.KERNEL, ErrorKind.ILL_TYPED, "a function applied to an argument of another type")
        refused = True
    assert_true(refused)


def test_library_kinds_carry_no_kernel_kind() raises:
    var s = Session()
    var T = s.declare_type("T")
    var K = s.type_constructor("K", 1)
    var refused = False
    try:
        _ = K.apply([T, T])
    except e:
        _refusal(e, LibErrorKind.SHAPE, None, "a constructor given too many arguments")
        refused = True
    assert_true(refused)
    s.spend(s.work_remaining())
    refused = False
    try:
        _ = s.symbol("d", T)
    except e:
        _refusal(e, LibErrorKind.LIMIT, None, "an exhausted allowance")
        refused = True
    assert_true(refused)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
