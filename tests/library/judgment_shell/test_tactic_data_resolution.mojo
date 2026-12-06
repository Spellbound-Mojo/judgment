"""Operand resolution preserves diagnostic order, pruning work and atomic failure (G1, G9, LG6).

Costs were captured from the preceding interpreter with Mojo 1.2.0 and the
pinned FP revision; construction and formatting are outside the attempt.
"""
from std.testing import assert_equal

from judgment_shell import ExprData, LibErrorKind, Session, TacticData, TypeData, arrow, forall


def test_resolution_order() raises:
    var costs: List[UInt64] = [195, 12, 199, 225, 256, 14, 195, 216, 13, 13, 362, 199, 14, 200, 229, 195]
    var numeral = String("a numeral in a data program needs an operand of known type")
    var messages: List[String] = [
        "", "rational numerals in data programs are not supported yet", "", "", "", numeral,
        "a numeral is not a function", "a binder's body is not a numeral", numeral, numeral,
        "", "", numeral, "", "", "",
    ]
    var missing = ExprData.name("absent")
    var rational = ExprData.rational(1, 2)
    var deep = rational
    for _ in range(64):
        deep = ExprData.prefix("¬", deep)
    var cases: List[ExprData] = [
        ExprData.infix("=", missing, rational),
        ExprData.infix("=", rational, missing),
        ExprData.forall("x", TypeData.name("AbsentType"), rational),
        ExprData.forall("x", TypeData.name("T"), missing),
        ExprData.forall("x", TypeData.name("T"), ExprData.forall("y", TypeData.name("T"), missing)),
        ExprData.infix("=", ExprData.integer(1), ExprData.integer(2)),
        ExprData.app(ExprData.integer(1), [ExprData.name("P")]),
        ExprData.forall("x", TypeData.name("T"), ExprData.integer(1)),
        ExprData.prefix("?", ExprData.integer(1)),
        ExprData.power(ExprData.integer(1), -1),
        ExprData.infix("=", ExprData.name("P"), ExprData.name("P")),
        ExprData.forall("", TypeData.name("AbsentType"), rational),
        ExprData.app(ExprData.integer(1), [ExprData.integer(2)]),
        ExprData.forall("x", TypeData.arrow(TypeData.name("AbsentType"), TypeData.name("P")), rational),
        ExprData.forall("x", TypeData.name("T"), ExprData.forall("y", TypeData.name("AbsentType"), rational)),
        ExprData.infix("=", missing, deep),
    ]
    for i in range(len(cases)):
        var session = Session(work=UInt64(1) << 40)
        var P = session.prop("P")
        _ = session.declare_type("T")
        var proof = session.theorem("resolution", P == P)
        var program = proof.compile(TacticData.have("h", cases[i]))
        var draft = proof.format()
        var rows = session._state[].ws[][].view().top()
        var before = proof.work_remaining()
        var raised = False
        var kind = LibErrorKind.SHAPE
        var message = String()
        var status = String()
        var changed = False
        var goals = String()
        var spent = UInt64(0)
        try:
            var result = proof.by(program)
            status = result.status()
            changed = result.changed()
            goals = String(result.goals())
            spent = result.work_spent()
        except error:
            raised = True
            kind = error.kind
            message = error.message.copy()
        var delta = before - proof.work_remaining()
        var context = String("resolution case ", i)
        assert_equal(delta, costs[i], context)
        assert_equal(raised, messages[i].byte_length() != 0, context)
        if raised:
            assert_equal(kind, LibErrorKind.UNSUPPORTED if i == 1 else LibErrorKind.SHAPE, context)
            assert_equal(message, messages[i], context)
        else:
            assert_equal(status, "progress" if i == 10 else "no_match", context)
            assert_equal(changed, i == 10, context)
            assert_equal(spent, costs[i], context)
            assert_equal(goals, "[[claim, h], []]" if i == 10 else "[]", context)
        if i != 10:
            assert_equal(proof.format(), draft, "refusal preserves the draft")
            assert_equal(session._state[].ws[][].view().top(), rows, "refusal leaves no rows (G9)")


def test_nested_binder_restores_outer_name() raises:
    var session = Session(work=UInt64(1) << 40)
    var T = session.declare_type("T")
    var R = session.symbol("R", arrow(T, session.prop_type()))
    var P = session.prop("P")
    var proof = session.theorem("scopes", P == P)
    var outer = proof.bound_var("outer", T)
    var inner = proof.bound_var("inner", T)
    var expected = forall(outer, forall(inner, R(inner)) & R(outer))
    var name = ExprData.name("x")
    var use = ExprData.app(ExprData.name("R"), [name])
    var data = ExprData.forall("x", TypeData.name("T"),
        ExprData.infix("∧", ExprData.forall("x", TypeData.name("T"), use), use))
    var report = proof.by(proof.compile(TacticData.have("h", data)))
    assert_equal(report.status(), "progress")
    var claim = proof.select([String("claim"), String("h")])
    assert_equal(claim.target().same_as(expected), True, "the right sibling resolves the outer binder")


def test_integer_partner_and_error_precedence() raises:
    var session = Session(work=UInt64(1) << 40)
    var S = session.declare_type("S")
    var binary = arrow(S, arrow(S, S))
    var one = session.symbol("one", S)
    _ = session.arithmetic(S, zero=session.symbol("zero", S), one=one,
                          add=session.symbol("add", binary), mul=session.symbol("mul", binary))
    var a = session.symbol("a", S)
    var P = session.prop("P")
    for reversed in range(2):
        var left = ExprData.name("a") if reversed else ExprData.integer(1)
        var right = ExprData.integer(1) if reversed else ExprData.name("a")
        var proof = session.theorem(String("partner", reversed), P == P)
        var report = proof.by(proof.compile(TacticData.have("h", ExprData.infix("=", left, right))))
        assert_equal(report.status(), "progress")
        var claim = proof.select([String("claim"), String("h")])
        var expected = a == one if reversed else one == a
        assert_equal(claim.target().same_as(expected), True, "either operand supplies the integer's type")

        var untyped = session.theorem(String("untyped", reversed), P == P)
        left = ExprData.name("P") if reversed else ExprData.integer(1)
        right = ExprData.integer(1) if reversed else ExprData.name("P")
        var before = untyped.format()
        var rows = session._state[].ws[][].view().top()
        var raised = False
        try:
            _ = untyped.by(untyped.compile(TacticData.have("h", ExprData.infix("?", left, right))))
        except error:
            raised = error.kind == LibErrorKind.UNSUPPORTED
        assert_equal(raised, True, "numeric materialization precedes operator validation")
        assert_equal(untyped.format(), before)
        assert_equal(session._state[].ws[][].view().top(), rows)


def main() raises:
    test_resolution_order()
    test_nested_binder_restores_outer_name()
    test_integer_partner_and_error_precedence()
