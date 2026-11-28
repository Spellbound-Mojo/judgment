"""Conversion cannot import assumptions, definitions, or scope from elsewhere."""

from judgment_shell import Calculation, Definition, Expr, LibErrorKind, Session, implies
from library.support.authoring_numbers import numeric_setup
from library.support.check import Checker


def refused(mut c: Checker, mut chain: Calculation, to: Expr, kind: LibErrorKind, unfold: List[Definition] = List[Definition]()) raises:
    var before = chain.format()
    var current = chain.current()
    try:
        chain.change(to, unfold=unfold, label="must not appear")
        c.check(False, "invalid conversion was accepted")
    except error:
        if error.kind != kind:
            print("Unexpected refusal:", error)
        c.check(error.kind == kind, "conversion reports the expected typed refusal")
    c.check(chain.format() == before and chain.current().same_as(current), "refusal preserves every step, label, and endpoint")


def main() raises:
    var c = Checker("authoring_calculation_change_failures")
    var s = Session()
    var P = s.prop("P")
    var Q = s.prop("Q")
    var alias = s.define("Alias", P)
    var opaque = s.define("Opaque", P, transparent=False)
    var proof = s.theorem("host", alias.symbol() == P)
    var chain = proof.calc(alias.symbol())
    refused(c, chain, P, LibErrorKind.KERNEL)
    refused(c, chain, Q, LibErrorKind.KERNEL, [alias])
    refused(c, chain, P, LibErrorKind.KERNEL, [opaque])
    var other = Session()
    var foreign = other.prop("Foreign")
    var foreign_def = other.define("ForeignDef", foreign)
    refused(c, chain, foreign, LibErrorKind.WRONG_KERNEL)
    refused(c, chain, P, LibErrorKind.WRONG_KERNEL, [foreign_def])
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var typed = s.theorem("typed", P == P)
    var typed_chain = typed.calc(P)
    refused(c, typed_chain, a, LibErrorKind.KERNEL)
    var later = s.define("Later", P)
    proof.refresh()
    refused(c, chain, P, LibErrorKind.KERNEL, [later])
    refused(c, chain, later.symbol(), LibErrorKind.KERNEL)
    chain.change(P, unfold=[alias])
    proof.exact(chain.finish())
    _ = proof.finish()

    var local = s.theorem("local", P == P)
    var captured = local.calc(P)
    var x = local.define("x", P)
    refused(c, captured, x, LibErrorKind.SHAPE)
    var inside = local.calc(x)
    refused(c, inside, P, LibErrorKind.KERNEL)
    inside.eq(P, using=local.defining_eq(x))
    inside.change(P)
    c.check(inside.finish().statement().same_as(x == P), "local definitions require their checked equation rather than implicit unfolding")
    var external = s.proof()
    var B = external.type_var("B")
    var escaped = external.var("escaped", B)
    refused(c, captured, escaped, LibErrorKind.SHAPE)

    var siblings = s.theorem("siblings", implies(P == Q, P == Q) & (P == P))
    var branches = siblings.split()
    var own = branches[0].calc(P)
    var h = branches[0].intro("h")
    refused(c, own, Q, LibErrorKind.KERNEL)
    var sibling = branches[1].calc(P)
    refused(c, sibling, Q, LibErrorKind.KERNEL)
    branches[0].exact(h)
    branches[1].rfl()
    _ = siblings.finish()

    var pending = s.theorem("pending", P == P)
    var work = pending.calc(P)
    var step = work.step("unfinished", to=P)
    step.sorry()
    var saved = work.obligations()[0]
    var focus = pending.lhs()
    work.change(P, label="reflexive")
    c.check(work.select(saved)._goal == step._goal and focus.expression().same_as(P), "append preserves outstanding identities and parent selections")
    try:
        _ = work.finish()
        c.check(False, "coincident endpoints bypassed an unfinished step")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "deferred steps still block finish")
    step.resume()
    step.rfl()
    pending.exact(work.finish())
    _ = pending.finish()

    var region = s.transaction()
    var temporary = s.define("Temporary", P)
    var draft = s.theorem("temporary", P == P)
    var expired = draft.calc(P)
    region.discard()
    refused(c, typed_chain, P, LibErrorKind.KERNEL, [temporary])
    try:
        expired.change(P)
        c.check(False, "expired calculation accepted a conversion")
    except error:
        c.check(error.kind == LibErrorKind.KERNEL, "expired context refuses conversion without a step")

    var n = Session()
    var setup = numeric_setup(n, "Z", False)
    a = n.symbol("a", setup.kind)
    var b = n.symbol("b", setup.kind)
    var d = n.symbol("d", setup.kind)
    var old = n.theorem("old", (a + b)**2 == (a + b)**2)
    var algebra = old.calc((a + b)**2)
    refused(c, algebra, a**2 + 2 * a * b + b**2, LibErrorKind.KERNEL)
    var assoc = old.calc((a + b) + d)
    refused(c, assoc, a + (b + d), LibErrorKind.KERNEL)
    var numbers = setup.numbers.integers("Z.literals", setup.lt, setup.le, setup.laws)
    try:
        old.refresh()
        c.check(False, "refresh changed the proof's canonical signature")
    except error:
        c.check(error.kind == LibErrorKind.SHAPE, "refresh cannot grant an old proof the upgraded signature")
    refused(c, algebra, (a + b) * (a + b), LibErrorKind.SHAPE)
    var newer = n.theorem("newer", numbers.number(2) + 3 == numbers.number(5))
    var fresh = newer.calc(numbers.number(2) + 3)
    refused(c, fresh, numbers.number(6), LibErrorKind.KERNEL)
    fresh.change(numbers.number(5))
    c.check(len(fresh.finish().axioms()) == 15, "only a fresh calculation can use the upgraded signature")
    c.finish()
