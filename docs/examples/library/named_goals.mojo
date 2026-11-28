"""Select nested branches by stable names and literal path components."""

from std.testing import assert_equal, assert_true
from judgment_shell import LibErrorKind, Session, implies


def main() raises:
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var target = implies(P & Q, (Q & P) & (P & Q))
    var proof = s.theorem("nested_pairs", target)
    var pair = proof.intro("pair")
    _ = proof.split()
    var left = proof.select("left")
    var right = proof.select("right")
    _ = left.split()
    _ = right.split()

    # Both halves now contain a left goal. An ambiguous short name is refused.
    var ambiguous = False
    try:
        _ = proof.select("left")
    except error:
        ambiguous = error.kind == LibErrorKind.SHAPE
    assert_true(ambiguous)
    print("Ambiguous short name refused:", ambiguous)

    var last = proof.select(["right", "right"])
    last.sorry()
    var part = proof.select(["left", "left"])
    part.exact(part.right(pair))
    part = proof.select(["left", "right"])
    part.exact(part.left(pair))
    part = proof.select(["right", "left"])
    part.exact(part.left(pair))

    var remaining = proof.obligations()[0]
    var path = remaining.path()
    print("Remaining branch:", path[0], "/", path[1])
    last = proof.select(remaining.path())
    last.resume()
    last.exact(last.right(pair))
    var theorem = proof.finish()
    assert_true(theorem.statement().same_as(target))
    assert_equal(len(theorem.axioms()), 0)
    print(theorem)
