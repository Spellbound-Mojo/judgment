"""Specification headers preserve authored order and erased law parameters (Y-2; G3, G6, G9)."""
from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind
from judgment_shell._ws_rows import TypeExpr
from judgment_shell._ws_handles import forall, implies
from judgment_shell.ws_session import Session
from library.judgment_shell.ws_session_fixture import _core, _type_names


def test_headers() raises:
    var session = Session.open(_core(), work=50000000)
    var pair = session.type_constructor("Pair", 2)
    var a = session.type_var("A")
    var b = session.type_var("B")
    var unused = session.type_var("Unused")
    var z = session.symbol("z", pair(a, b))
    var o = session.symbol("o", a)
    var x = session.bound_var("x", pair(a, b))
    var y = session.bound_var("y", a)
    var body = forall(x, forall(y, implies(x == z, implies(y == o, (x == z) & (y == o)))))
    var header: List[TypeExpr] = [b, a, unused]
    var witness = session.axiom("witness", body, header_params=header.copy())
    var spec = session.specification(["first", "second"], witness)
    assert_equal(_type_names(spec.symbol_type_params(0)), "B;A;", "filter while retaining witness order")
    assert_equal(_type_names(spec.symbol_type_params(1)), "A;", "each symbol has its own filtered header")
    assert_equal(_type_names(spec.law().type_params()), "B;A;Unused;")
    var read = spec.symbol_type_params(0)
    _ = read.pop()
    assert_equal(len(spec.symbol_type_params(0)), 2, "independent header reads")
    var constants = spec.constants()
    _ = constants.pop()
    assert_equal(len(spec.constants()), 2, "independent constant reads")
    for index in [-1, 2]:
        var code = -1
        try:
            _ = spec.symbol_type_params(index)
        except error:
            code = Int(error.kind.code)
        assert_equal(code, Int(LibErrorKind.SHAPE.code))
    session.spend(session.work_remaining())
    session.add_work(2)
    var code = -1
    try:
        _ = spec.constants()
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.LIMIT.code), "precharge list plus both elements")
    session.add_work(50000000)
    assert_equal(spec.constants()[0].format(), "first")

    # Truncation compares the declaration, not the part bits in the metadata key.
    var snapshot = session.snapshot()
    _ = session.declare_type("Dropped")
    session.checkout(snapshot)
    assert_equal(_type_names(spec.symbol_type_params(0)), "B;A;")
    assert_equal(_type_names(spec.law().type_params()), "B;A;Unused;")

    # The law has no remaining type variables; its declaration still binds the witness's header.
    var outer = session.transaction()
    var inner = session.transaction()
    var trivial = forall(x, forall(y, implies(x == z, implies(y == o, session.true_()))))
    var true_witness = session.axiom("true_witness", trivial, header_params=header.copy())
    var truth = session.specification(["truth_first", "truth_second"], true_witness)
    assert_equal(_type_names(truth.symbol_type_params(0)), "B;A;")
    assert_equal(_type_names(truth.law().type_params()), "B;A;Unused;")
    var kept = inner.commit(facts=[truth.law()])
    var retained = outer.commit(facts=kept.facts()).facts()[0]
    assert_equal(_type_names(retained.type_params()), "B;A;Unused;", "part header survives nested translation")
    assert_true("True" in session.cite(retained).format())
    code = -1
    try:
        _ = truth.symbol_type_params(0)
    except error:
        code = Int(error.kind.code)
    assert_equal(code, Int(LibErrorKind.KERNEL.code), "old specification handle closes with its scope")


def run() raises:
    test_headers()
    print("PASS specification symbol/law headers, True law, nested retention and bounded independent reads")


def main() raises:
    run()
