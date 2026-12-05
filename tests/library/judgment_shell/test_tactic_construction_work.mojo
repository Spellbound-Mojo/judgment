"""Primitive data compilation preserves its public byte and operand work charges."""
from std.testing import assert_equal
from judgment_shell import ExprData, Session, TacticData, TypeData


def main() raises:
    # Names need not resolve until execution. Unicode contributes UTF-8 bytes;
    # expression and type descriptions each contribute one operand, regardless
    # of their eventual interpretation. This protects existing budget behavior.
    var expr = ExprData.name("unresolved")
    var programs: List[TacticData] = [
        TacticData.intro("λ"), TacticData.intro_var("xyz"),
        TacticData.split(), TacticData.choose_left(), TacticData.choose_right(),
        TacticData.witness(expr), TacticData.cases("h", "left", "right"),
        TacticData.obtain("h", "w", "hw"), TacticData.have("claim", expr),
        TacticData.define("def", expr), TacticData.exact("fact"),
        TacticData.apply("thm", [TypeData.prop(), TypeData.name("A")], [expr, expr], [String("h"), String("long")]),
        TacticData.rfl(), TacticData.assumption(), TacticData.rw("eq"),
        TacticData.change(expr, [String("d"), String("long")]), TacticData.unfold("def"),
        TacticData.sorry(), TacticData.skip(),
    ]
    # One node-entry charge and one primitive-construction charge per program.
    var expected: List[UInt64] = [4, 5, 2, 2, 2, 3, 12, 6, 8, 6, 6, 14, 2, 2, 4, 8, 5, 2, 2]
    var session = Session()
    var P = session.prop("P")
    var proof = session.theorem("compile_work", P)
    for i in range(len(programs)):
        var before = proof.work_remaining()
        _ = proof.compile(programs[i])
        assert_equal(before - proof.work_remaining(), expected[i])
        # Compilation borrows the program; reusing it must cost the same.
        before = proof.work_remaining()
        _ = proof.compile(programs[i])
        assert_equal(before - proof.work_remaining(), expected[i])
