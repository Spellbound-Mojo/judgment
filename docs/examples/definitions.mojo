"""Compare transparent and opaque definitions and save a proven equation."""

from std.testing import assert_true
from judgment import Session
from judgment_shell import LibErrorKind


def main() raises:
    var s = Session()
    var truth = s.true_()

    var absent = False
    try:
        _ = s.fact("Hidden")
    except e:
        absent = e.kind == LibErrorKind.NO_MATCH
    assert_true(absent)

    var visible = s.define("Visible", truth, transparent=True)
    var hidden = s.define("Hidden", truth, transparent=False)
    var visible_term = visible.symbol()
    var hidden_term = hidden.symbol()

    assert_true(not visible_term.same_as(truth))

    # A transparent definition unfolds during explicit conversion.
    var by_conv = s.theorem("visible_is_true", visible_term == truth)
    by_conv.change(truth == truth, unfold=[visible])
    by_conv.rfl()
    var visible_fact = by_conv.finish()
    assert_true(visible_fact.statement().same_as(visible_term == truth))

    # Without explicit unfolding, and for opaque definitions, conversion refuses.
    var no_unfold = False
    try:
        var blocked = s.theorem("visible_no_unfold", visible_term == truth)
        blocked.change(truth == truth)
    except e:
        no_unfold = e.kind == LibErrorKind.KERNEL or e.kind == LibErrorKind.SHAPE
    assert_true(no_unfold)

    var opaque_blocked = False
    try:
        var blocked = s.theorem("hidden_by_conv", hidden_term == truth)
        blocked.change(truth == truth, unfold=[hidden])
    except e:
        opaque_blocked = e.kind == LibErrorKind.KERNEL or e.kind == LibErrorKind.SHAPE
    assert_true(opaque_blocked)

    # Even an opaque definition supplies a checked defining equation.
    var equation = hidden.equation()
    var expected = hidden_term == truth
    assert_true(equation.statement().same_as(expected))
    var saved_proof = s.theorem("hidden_is_true", expected)
    saved_proof.exact(equation)
    var saved = saved_proof.finish()
    var reused = s.fact("hidden_is_true")
    assert_true(saved.statement().same_as(expected))
    assert_true(reused.statement().same_as(expected))
    assert_true(len(reused.axioms()) == 0)
    print("Transparent definition: equal by conversion")
    print("Opaque definition: equation proved, saved, and reused")
