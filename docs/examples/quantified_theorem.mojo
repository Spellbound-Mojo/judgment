"""Build a lambda and reuse a quantified theorem at different types."""

from std.testing import assert_true
from judgment import Session, arrow, forall, lambda_
from judgment_shell import LibErrorKind


def main() raises:
    var s = Session()
    var alpha = s.type_var("a")
    var bx = s.bound_var("x", alpha)
    var identity = lambda_(bx, bx)

    var proof = s.theorem("identity_refl")
    var a = proof.type_var("a")
    var x = proof.var("x", a)
    var v = proof.bound_var("v", a)
    var id_a = lambda_(v, v)
    var applied = id_a(x)
    assert_true(applied.same_as(x))
    proof.goal(applied == x)
    proof.rfl()
    var saved = proof.finish()
    var params = saved.type_params()
    assert_true(len(params) == 1)
    assert_true(len(saved.axioms()) == 0)
    var py = s.bound_var("y", params[0])
    assert_true(saved.statement().same_as(forall(py, py == py)))

    var root = s.base()
    var prop = s.prop_type()
    var truth = s.true_()
    var instance = s.use(root, saved, terms=[truth], type_args=[prop])
    assert_true(instance.statement().same_as(truth == truth))

    var functions = arrow(alpha, alpha)
    var at_function = s.use(root, saved, terms=[identity], type_args=[functions])
    assert_true(at_function.statement().same_as(identity == identity))

    var rejected = False
    try:
        _ = s.use(root, saved, terms=[truth])
    except e:
        rejected = e.kind == LibErrorKind.KERNEL or e.kind == LibErrorKind.SHAPE
    assert_true(rejected)
    print("Lambda application: (lambda x. x)(x) = x")
    print("Saved scheme: for every x of type a, x = x")
    print("Reused at Prop and at a function type")
    print("Missing type argument: rejected")
