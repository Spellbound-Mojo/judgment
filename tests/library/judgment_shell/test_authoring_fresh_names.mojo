"""Opt-in fresh names under nested binders and repeated introductions.

With `fresh=True`, intro, intro_var, and obtain use the first of `name`,
`name_1`, `name_2`, ... that no visible name uses. The expected names follow
from the visible names alone; the expected targets are built independently from
the variables found by those names.
"""

from judgment_shell import LibErrorKind, Session, arrow, exists, forall, implies
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_fresh_names")
    var s = Session()
    var P = s.prop("P")

    # Nested universals: repeat(intro_var("x", fresh=True)) gives x, x_1, x_2.
    var nested = s.theorem("nested_fresh")
    var A = nested.type_var("A")
    var F = nested.var("F", arrow(A, s.prop_type()))
    var a = nested.bound_var("a", A)
    var b = nested.bound_var("b", A)
    var d = nested.bound_var("d", A)
    nested.goal(forall(a, forall(b, forall(d, implies(F(d), F(a))))))
    var t = nested.tactics()
    c.check(nested.by(t.intro_var("x", fresh=True).repeat()).status() == "progress", "fresh intro_var opens every nested universal")
    var x = nested.variable("x")
    var x1 = nested.variable("x_1")
    var x2 = nested.variable("x_2")
    c.check(nested.target().same_as(implies(F(x2), F(x))), "the variables are x, x_1, x_2, outermost first")
    c.check(not x.same_as(x1) and not x1.same_as(x2), "each fresh name denotes its own variable")
    var missing = False
    try:
        _ = nested.variable("x_3")
    except error:
        missing = error.kind == LibErrorKind.NO_MATCH
    c.check(missing, "no further name is generated than binders opened")
    _ = nested.intro("h")
    c.check(nested.by(t.intro_var("x", fresh=True)).status() == "no_match", "fresh does not change when the step matches")

    # Without fresh, a repeated name is refused and the draft is unchanged (LG6).
    var plain = s.theorem("nested_plain")
    var B = plain.type_var("B")
    var G = plain.var("G", arrow(B, s.prop_type()))
    var u = plain.bound_var("u", B)
    var v = plain.bound_var("v", B)
    plain.goal(forall(u, forall(v, implies(G(v), G(v)))))
    var before = plain.current_goal().format()
    var refused = False
    try:
        _ = plain.by(plain.tactics().intro_var("x").repeat())
    except error:
        refused = error.kind == LibErrorKind.SHAPE
    c.check(refused and plain.current_goal().format() == before and len(plain.obligations()) == 1,
            "a repeated name without fresh is a SHAPE error and the draft is unchanged")
    var direct_refused = False
    _ = plain.intro_var("x")
    try:
        _ = plain.intro_var("x")
    except error:
        direct_refused = error.kind == LibErrorKind.SHAPE
    c.check(direct_refused, "the direct step also refuses a repeated name without fresh")
    var y = plain.intro_var("x", fresh=True)
    c.check(y.same_as(plain.variable("x_1")), "the direct step with fresh uses the next free name")
    var hy = plain.intro("h")
    plain.exact(hy)
    _ = plain.finish()

    # Header names and global declarations are skipped.
    var T = s.declare_type("T")
    _ = s.symbol("y", T)
    var skipping = s.theorem("skips_used_names")
    var H = skipping.var("H", arrow(T, s.prop_type()))
    _ = skipping.var("y_1", T)
    var p = skipping.bound_var("p", T)
    var q = skipping.bound_var("q", T)
    skipping.goal(forall(p, forall(q, implies(H(q), H(q)))))
    c.check(skipping.by(skipping.tactics().intro_var("y", fresh=True).repeat()).status() == "progress", "fresh names skip used names")
    var y2 = skipping.variable("y_2")
    var y3 = skipping.variable("y_3")
    c.check(skipping.target().same_as(implies(H(y3), H(y3))) and not y2.same_as(y3),
            "a global y and a header y_1 make the names y_2 and y_3")

    # Sibling goals are independent: each half of a split gets the same first name.
    var siblings = s.theorem("sibling_fresh")
    var C = siblings.type_var("C")
    var K = siblings.var("K", arrow(C, s.prop_type()))
    var m = siblings.bound_var("m", C)
    var n = siblings.bound_var("n", C)
    siblings.goal(forall(m, implies(K(m), K(m))) & forall(n, implies(K(n), K(n))))
    t = siblings.tactics()
    c.check(siblings.by(t.split().then(t.intro_var("z", fresh=True)).then(t.intro("h", fresh=True)).then(t.exact("h"))).status() == "solved",
            "both halves open their universal as z and their premise as h")
    _ = siblings.finish()

    # Repeated intro with fresh keeps fact(name) unambiguous.
    var premises = s.theorem("premises_fresh", implies(P, implies(P, P)))
    c.check(premises.by(premises.tactics().intro("h", fresh=True).repeat()).status() == "progress", "fresh intro opens both premises")
    var h = premises.fact("h")
    var h1 = premises.fact("h_1")
    c.check(h.statement().same_as(P) and h1.statement().same_as(P), "the premises are h and h_1, each found uniquely")
    premises.exact(h1)
    _ = premises.finish()
    var ambiguous = s.theorem("premises_plain", implies(P, implies(P, P)))
    _ = ambiguous.by(ambiguous.tactics().intro("h").repeat())
    var duplicate = False
    try:
        _ = ambiguous.fact("h")
    except error:
        duplicate = error.kind == LibErrorKind.SHAPE
    c.check(duplicate, "without fresh, two intro(h) make fact(h) ambiguous, as documented")

    # Obtain freshens the witness, then the property, which also avoids the witness's name.
    var obtained = s.theorem("obtain_fresh")
    var D = obtained.type_var("D")
    var R = obtained.var("R", arrow(D, s.prop_type()))
    var w = obtained.bound_var("w", D)
    obtained.goal(implies(exists(w, R(w)), implies(exists(w, R(w)), exists(w, R(w)))))
    t = obtained.tactics()
    var opened = t.intro("e", fresh=True).then(t.obtain("e", "k", "rk", fresh=True)).then(t.intro("e", fresh=True)).then(t.obtain("e_1", "k", "rk", fresh=True))
    c.check(obtained.by(opened).status() == "progress", "two fresh obtains open both existentials")
    var k1 = obtained.variable("k_1")
    c.check(obtained.fact("rk_1").statement().same_as(R(k1)) and obtained.fact("rk").statement().same_as(R(obtained.variable("k"))),
            "the second witness and property are k_1 and rk_1")
    c.check(obtained.by(t.witness("k_1").then(t.exact("rk_1"))).status() == "solved", "later steps find the fresh names")
    _ = obtained.finish()
    var same = s.theorem("obtain_same_names")
    var E = same.type_var("E")
    var S = same.var("S", arrow(E, s.prop_type()))
    var o = same.bound_var("o", E)
    same.goal(implies(exists(o, S(o)), exists(o, S(o))))
    var e = same.intro("e")
    var pair = same.obtain(e, "m", "m", fresh=True)
    c.check(pair[0].same_as(same.variable("m")) and same.fact("m_1").statement().same_as(S(pair[0])),
            "with fresh, a property named like the witness becomes m_1")
    same.witness(pair[0])
    same.exact(pair[1])
    _ = same.finish()

    # Identical drafts produce identical names and displays (G1, LG3).
    var displays = List[String]()
    for _ in range(2):
        var session = Session()
        var draft = session.theorem("deterministic")
        var Z = draft.type_var("Z")
        var J = draft.var("J", arrow(Z, session.prop_type()))
        var i = draft.bound_var("i", Z)
        var j = draft.bound_var("j", Z)
        draft.goal(forall(i, forall(j, implies(J(i), J(j)))))
        var tactics = draft.tactics()
        _ = draft.by(tactics.intro_var("i", fresh=True).repeat().then(tactics.intro("h", fresh=True)))
        displays.append(draft.format())
    c.check(displays[0] == displays[1], "two identical drafts give identical fresh names")

    # Empty and reserved names stay refused.
    var invalid = 0
    var empty = s.theorem("fresh_invalid")
    var I = empty.type_var("I")
    var l = empty.bound_var("l", I)
    empty.goal(forall(l, l == l))
    for name in ["", "Prop"]:
        try:
            _ = empty.intro_var(name, fresh=True)
        except error:
            invalid += 1 if error.kind == LibErrorKind.SHAPE else 0
    c.check(invalid == 2 and len(empty.obligations()) == 1, "fresh does not repair an empty or reserved name")
    c.finish()
