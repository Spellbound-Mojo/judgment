"""Compare transparent and opaque definitions and save a proven equation."""

from judgment import Session, JudgmentError
from judgment import LibErrorKind


def main():
    s = Session()
    truth = s.true_()

    absent = False
    try:
        _ = s.fact("Hidden")
    except JudgmentError as e:
        absent = e.kind == LibErrorKind.NO_MATCH
    assert absent

    visible = s.define("Visible", truth, transparent=True)
    hidden = s.define("Hidden", truth, transparent=False)
    visible_term = visible.symbol()
    hidden_term = hidden.symbol()

    assert not visible_term.same_as(truth)

    # A transparent definition unfolds during explicit conversion.
    by_conv = s.theorem("visible_is_true", visible_term == truth)
    by_conv.change(truth == truth, unfold=[visible])
    by_conv.rfl()
    visible_fact = by_conv.finish()
    assert visible_fact.statement().same_as(visible_term == truth)

    # Without explicit unfolding, and for opaque definitions, conversion refuses.
    no_unfold = False
    try:
        blocked = s.theorem("visible_no_unfold", visible_term == truth)
        blocked.change(truth == truth)
    except JudgmentError as e:
        no_unfold = e.kind == LibErrorKind.KERNEL or e.kind == LibErrorKind.SHAPE
    assert no_unfold

    opaque_blocked = False
    try:
        blocked = s.theorem("hidden_by_conv", hidden_term == truth)
        blocked.change(truth == truth, unfold=[hidden])
    except JudgmentError as e:
        opaque_blocked = e.kind == LibErrorKind.KERNEL or e.kind == LibErrorKind.SHAPE
    assert opaque_blocked

    # Even an opaque definition supplies a checked defining equation.
    equation = hidden.equation()
    expected = hidden_term == truth
    assert equation.statement().same_as(expected)
    saved_proof = s.theorem("hidden_is_true", expected)
    saved_proof.exact(equation)
    saved = saved_proof.finish()
    reused = s.fact("hidden_is_true")
    assert saved.statement().same_as(expected)
    assert reused.statement().same_as(expected)
    assert len(reused.axioms()) == 0
    print("Transparent definition: equal by conversion")
    print("Opaque definition: equation proved, saved, and reused")


if __name__ == "__main__":
    main()
