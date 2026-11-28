"""Existential elimination refuses invalid evidence, scope escape, and inactive goals."""

from judgment_shell import LibErrorKind, Session, arrow, exists, implies
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_obtain_failures")
    var s = Session()
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var zero = s.symbol("zero", T)
    var one = s.symbol("one", T)
    var add = s.symbol("add", arrow(T, arrow(T, T)))
    var mul = s.symbol("mul", arrow(T, arrow(T, T)))
    _ = s.arithmetic(T, zero, one, add, mul)
    var generic = s.theorem("generic")
    var A = generic.type_var("A")
    var parameter = generic.var("parameter", A)
    var gx = generic.bound_var("x", A)
    generic.goal(exists(gx, gx == parameter))
    generic.witness(parameter)
    generic.rfl()
    var generic_fact = generic.finish()

    var foreign = Session()
    var foreign_P = foreign.prop("P")
    var foreign_proof = foreign.proof()
    var foreign_fact = foreign_proof.assume(foreign_P)

    var proof = s.theorem("safe")
    var x = proof.bound_var("x", T)
    var some = exists(x, x == a)
    var h = proof.given("h", some)
    proof.goal(a == a)
    var ordinary = proof.refl(a)
    var target = proof.target()
    var selected = proof._goal
    for operation in range(8):
        var expected = LibErrorKind.SHAPE
        try:
            if operation == 0:
                _ = proof.obtain(ordinary)
            elif operation == 1:
                expected = LibErrorKind.WRONG_KERNEL
                _ = proof.obtain(foreign_fact)
            elif operation == 2:
                _ = proof.obtain(generic_fact)
            elif operation == 3:
                _ = proof.obtain(h, "")
            elif operation == 4:
                _ = proof.obtain(h, "Prop")
            elif operation == 5:
                _ = proof.obtain(h, "a")
            elif operation == 6:
                _ = proof.obtain(h, "h")
            else:
                proof.sorry()
                _ = proof.obtain(h)
            c.check(False, "invalid obtain succeeded")
        except error:
            c.check(error.kind == expected, "obtain checks evidence, names, and active state")
        if operation == 7:
            proof.resume()
        c.check(proof._goal == selected and proof.target().same_as(target), "refusal preserves selection and target")
    var old_focus = proof.lhs()
    var (w, hw) = proof.obtain(h)
    c.check(w.format() == "w", "failed attempts leave the witness name available")
    try:
        _ = old_focus.expression()
        c.check(False, "old focus stayed active after obtain")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "context transition invalidates the old focus")
    try:
        _ = proof.obtain(h, "w")
        c.check(False, "active witness name was reused")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "active witnesses reserve their names")
    try:
        proof.exact(hw)
        c.check(False, "witness property replaced the fixed target")
    except error:
        c.check(error.kind == LibErrorKind.KERNEL, "kernel refuses a property different from the original proof obligation")
    proof.sorry()
    try:
        _ = proof.finish()
        c.check(False, "sorry after obtain produced evidence")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "deferred witness branches block completion")
    proof.resume()
    proof.rfl()
    try:
        _ = proof.obtain(h, "v")
        c.check(False, "solved branch accepted obtain")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "solved goals reject context changes")
    _ = proof.finish()
    try:
        _ = proof.obtain(h, "v")
        c.check(False, "finished proof accepted obtain")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "finished proofs reject obtain")

    var header = s.theorem("header")
    try:
        _ = header.obtain(h)
        c.check(False, "header accepted obtain without a target")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "obtain needs a declared target")
    var forward = s.proof()
    var forward_h = forward.assume(some)
    try:
        _ = forward.obtain(forward_h)
        c.check(False, "forward proof obtained an escaping witness")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "forward obtain requires a separate continuation design")

    var siblings = s.theorem("siblings", implies(some, a == a) & (a == a))
    var branches = siblings.split()
    var left_h = branches[0].intro()
    try:
        _ = branches[1].obtain(left_h)
        c.check(False, "sibling evidence accepted")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE or error.kind == LibErrorKind.KERNEL, "existential evidence must be visible in the selected branch")
    var (local, property) = branches[0].obtain(left_h)
    for operation in range(5):
        try:
            if operation == 0:
                _ = branches[1].refl(local)
            elif operation == 1:
                _ = branches[1].refl(local**0)
            elif operation == 2:
                branches[1].exact(property)
            elif operation == 3:
                _ = s.define("escape", local**0)
            else:
                _ = s.axiom("escape", local**0 == one)
            c.check(False, "witness escaped its elimination scope")
        except error:
            c.check(error.kind == LibErrorKind.SHAPE or error.kind == LibErrorKind.KERNEL, "even computationally erased witnesses stay scoped")
    branches[0].rfl()
    branches[1].rfl()
    _ = siblings.finish()

    var snapshot = s.theorem("snapshot", a == a)
    var future = s.axiom("future", some)
    try:
        _ = snapshot.obtain(future)
        c.check(False, "later existential evidence entered an older proof")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE or error.kind == LibErrorKind.KERNEL, "obtain respects the proof theory snapshot")
    snapshot.rfl()
    _ = snapshot.finish()

    var specialized = s.theorem("specialized", a == a)
    _ = specialized.obtain(specialized.use(generic_fact, type_args=[T], terms=[a]))
    specialized.rfl()
    c.check(len(specialized.finish().axioms()) == 0, "explicit specialization makes a generic existential usable")
    c.finish()
