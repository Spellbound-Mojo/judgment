"""Build a lambda and reuse a quantified theorem at different types."""

from judgment import Session, arrow, forall, lambda_, JudgmentError
from judgment import LibErrorKind


def main():
    s = Session()
    alpha = s.type_var("a")
    bx = s.bound_var("x", alpha)
    identity = lambda_(bx, bx)

    proof = s.theorem("identity_refl")
    a = proof.type_var("a")
    x = proof.var("x", a)
    v = proof.bound_var("v", a)
    id_a = lambda_(v, v)
    applied = id_a(x)
    assert applied.same_as(x)
    proof.goal(applied == x)
    proof.rfl()
    saved = proof.finish()
    params = saved.type_params()
    assert len(params) == 1
    assert len(saved.axioms()) == 0
    py = s.bound_var("y", params[0])
    assert saved.statement().same_as(forall(py, py == py))

    root = s.base()
    prop = s.prop_type()
    truth = s.true_()
    instance = s.use(root, saved, terms=[truth], type_args=[prop])
    assert instance.statement().same_as(truth == truth)

    functions = arrow(alpha, alpha)
    at_function = s.use(root, saved, terms=[identity], type_args=[functions])
    assert at_function.statement().same_as(identity == identity)

    rejected = False
    try:
        _ = s.use(root, saved, terms=[truth])
    except JudgmentError as e:
        rejected = e.kind == LibErrorKind.KERNEL or e.kind == LibErrorKind.SHAPE
    assert rejected
    print("Lambda application: (lambda x. x)(x) = x")
    print("Saved scheme: for every x of type a, x = x")
    print("Reused at Prop and at a function type")
    print("Missing type argument: rejected")


if __name__ == "__main__":
    main()
