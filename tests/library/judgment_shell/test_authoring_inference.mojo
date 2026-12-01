"""Unambiguous arguments are inferred without specializing rigid parameters."""

from judgment_shell import LibErrorKind, Session, arrow, forall, implies, lambda_
from library.support.check import Checker


def main() raises:
    var c = Checker("authoring_inference")
    var s = Session()
    var refl = s.theorem("reflexivity")
    var A = refl.type_var("A")
    var x = refl.var("x", A)
    refl.goal(x == x)
    refl.rfl()
    var reflexivity = refl.finish()
    var P = s.prop("P")
    var T = s.declare_type("T")
    var a = s.symbol("a", T)
    var f = s.symbol("f", arrow(T, T))
    var consumer = s.theorem("consumer", P == P)
    consumer.exact(consumer.use(reflexivity, terms=[P]))
    c.check(len(consumer.finish().axioms()) == 0, "type argument is inferred at Prop")
    var function = s.theorem("function", f == f)
    function.exact(function.use(reflexivity, terms=[f]))
    _ = function.finish()
    c.check(True, "type inference accepts a function type")
    var inferred = s.theorem("inferred", a == a)
    c.check(len(inferred.apply(reflexivity)) == 0, "apply infers both type and term arguments from the goal")
    _ = inferred.finish()
    var generic = s.theorem("generic")
    var B = generic.type_var("B")
    var b = generic.var("b", B)
    generic.goal(b == b)
    _ = generic.apply(reflexivity)
    c.check(len(generic.finish().type_params()) == 1, "inference preserves the consumer's rigid type parameter")

    var join = s.theorem("join")
    var ps = join.props("p q")
    var hp = join.given("hp", ps[0])
    var hq = join.given("hq", ps[1])
    join.goal(ps[0] & ps[1])
    join.exact(join.conjoin(hp, hq))
    var conjunction = join.finish()
    var use_join = s.theorem("use_join", implies(P, P & P))
    _ = use_join.intro()
    var premises = use_join.apply(conjunction)
    c.check(len(premises) == 2, "inferred application exposes every missing premise")
    premises[0].assumption()
    premises[1].assumption()
    _ = use_join.finish()

    var mismatch = s.theorem("mismatch", a == f(a))
    var rejected = False
    try:
        _ = mismatch.apply(reflexivity)
    except error:
        rejected = True
    c.check(rejected and len(mismatch.obligations()) == 1, "conflicting repeated arguments fail atomically")
    var unused = s.theorem("unused")
    _ = unused.type_var("U")
    unused.goal(P == P)
    unused.rfl()
    var unused_fact = unused.finish()
    var ambiguous = s.theorem("ambiguous", P == P)
    rejected = False
    try:
        _ = ambiguous.use(unused_fact)
    except error:
        rejected = True
    c.check(rejected, "unused type arguments still require an explicit choice")
    ambiguous.exact(ambiguous.use(unused_fact, type_args=[T]))
    _ = ambiguous.finish()

    # Shared type DAG (depth 12 -> 2^12 paths if unmemoized): charged work stays bounded.
    var sd = Session(work=10000000)
    var ST = sd.declare_type("T")
    var sa = sd.symbol("a", ST)
    var sf = sd.symbol("f", arrow(ST, ST))
    var shared_type = sd.theorem("shared_type")
    var TA = shared_type.type_var("A")
    var pt = TA
    for _ in range(12):
        pt = arrow(pt, pt)
    var tx = shared_type.var("x", pt)
    shared_type.goal(tx == tx)
    shared_type.rfl()
    var shared_type_fact = shared_type.finish()

    var ct = ST
    for _ in range(12):
        ct = arrow(ct, ct)
    var cg = sd.symbol("cg", ct)
    var type_consumer = sd.theorem("type_consumer", cg == cg)
    var before_type_budget = sd._state[].budget.remaining
    _ = type_consumer.apply(shared_type_fact)
    var spent_type = before_type_budget - sd._state[].budget.remaining
    c.check(spent_type < 2000, "shared depth-12 type inference stays bounded instead of unfolding 2^12 paths")
    _ = type_consumer.finish()

    # Conflicting shared type DAG still rejects with NO_MATCH atomically and within bounded work.
    var ct_left = ST
    var ct_right = sd.prop_type()
    for _ in range(11):
        ct_left = arrow(ct_left, ct_left)
        ct_right = arrow(ct_right, ct_right)
    var bad_ct = arrow(ct_left, ct_right)
    var bad_cg = sd.symbol("bad_cg", bad_ct)
    var bad_type_consumer = sd.theorem("bad_type_consumer", bad_cg == bad_cg)
    var bad_type_budget = sd._state[].budget.remaining
    var bad_type_rows = sd._state[].ws[][].view().top()
    var bad_type_no_match = False
    try:
        _ = bad_type_consumer.apply(shared_type_fact)
    except error:
        bad_type_no_match = error.kind == LibErrorKind.NO_MATCH
    var bad_type_spent = bad_type_budget - sd._state[].budget.remaining
    var bad_type_rows_after = sd._state[].ws[][].view().top()
    c.check(
        bad_type_no_match
        and bad_type_rows_after == bad_type_rows
        and bad_type_spent < 2000
        and len(bad_type_consumer.obligations()) == 1,
        "conflicting shared type DAG rejects with NO_MATCH atomically and bounded work",
    )

    # Identical compound type containing a session type parameter still binds and detects conflicts.
    var SA = sd.type_var("SA")
    var sf_poly = sd.symbol("sf_poly", arrow(SA, SA))
    var sx_poly = sd.bound_var("h", arrow(SA, SA))
    var sx_elem = sd.bound_var("z", SA)
    var poly_id = sd.axiom("poly_id", forall(sx_poly, sx_poly == sx_poly))
    var poly_same = sd.theorem("poly_same", sf_poly == sf_poly)
    _ = poly_same.apply(poly_id)
    _ = poly_same.finish()
    var poly_pair = sd.axiom("poly_pair", forall(sx_poly, forall(sx_elem, implies(sx_poly == sx_poly, sx_elem == sx_elem))))
    var poly_conflict = sd.theorem("poly_conflict", implies(sf_poly == sf_poly, sa == sa))
    var h_poly = poly_conflict.intro()
    var poly_conflict_no_match = False
    try:
        _ = poly_conflict.apply(poly_pair, using=[h_poly])
    except error:
        poly_conflict_no_match = error.kind == LibErrorKind.NO_MATCH
    c.check(
        poly_conflict_no_match and len(poly_conflict.obligations()) == 1,
        "identical compound type with session parameter binds and catches later conflict",
    )

    # Shared authored-expression DAG (depth 12 -> 2^12 paths if unmemoized): charged work stays bounded.
    var op = sd.symbol("op", arrow(ST, arrow(ST, ST)))
    var shared_expr = sd.theorem("shared_expr")
    var ex = shared_expr.var("x", ST)
    var pe = ex
    for _ in range(12):
        pe = op(pe, pe)
    shared_expr.goal(pe == pe)
    shared_expr.rfl()
    var shared_expr_fact = shared_expr.finish()

    var ce = sa
    for _ in range(12):
        ce = op(ce, ce)
    var expr_consumer = sd.theorem("expr_consumer", ce == ce)
    var before_expr_budget = sd._state[].budget.remaining
    _ = expr_consumer.apply(shared_expr_fact)
    var spent_expr = before_expr_budget - sd._state[].budget.remaining
    c.check(spent_expr < 4000, "shared depth-12 authored-expression inference stays bounded")
    _ = expr_consumer.finish()

    # Conflicting shared authored-expression DAG still rejects with NO_MATCH atomically and bounded work.
    var ce_left = sa
    var ce_right = sf(sa)
    for _ in range(11):
        ce_left = op(ce_left, ce_left)
        ce_right = op(ce_right, ce_right)
    var bad_ce = op(ce_left, ce_right)
    var bad_expr_consumer = sd.theorem("bad_expr_consumer", bad_ce == bad_ce)
    var bad_expr_budget = sd._state[].budget.remaining
    var bad_expr_rows = sd._state[].ws[][].view().top()
    var bad_expr_no_match = False
    try:
        _ = bad_expr_consumer.apply(shared_expr_fact)
    except error:
        bad_expr_no_match = error.kind == LibErrorKind.NO_MATCH
    var bad_expr_spent = bad_expr_budget - sd._state[].budget.remaining
    var bad_expr_rows_after = sd._state[].ws[][].view().top()
    c.check(
        bad_expr_no_match
        and bad_expr_rows_after == bad_expr_rows
        and bad_expr_spent < 4000
        and len(bad_expr_consumer.obligations()) == 1,
        "conflicting shared authored-expression DAG rejects with NO_MATCH atomically",
    )

    # First-wins authored representative determinism (A, B, A; B, A, B; asymmetric A, B; explicit terms=[...]).
    var Q = sd.symbol("Q", arrow(ST, sd.prop_type()))
    var rep_thm = sd.theorem("rep_thm")
    var rx = rep_thm.var("x", ST)
    var rep_pat = op(rx, op(rx, rx))
    rep_thm.goal(implies(Q(rx), rep_pat == rep_pat))
    _ = rep_thm.intro()
    rep_thm.rfl()
    var rep_fact = rep_thm.finish()

    var pair_thm = sd.theorem("pair_thm")
    var px = pair_thm.var("x", ST)
    var pair_pat = op(px, px)
    pair_thm.goal(implies(Q(px), pair_pat == pair_pat))
    _ = pair_thm.intro()
    pair_thm.rfl()
    var pair_fact = pair_thm.finish()

    var y = sd.bound_var("y", ST)
    var alt_a = lambda_(y, y)(sa)
    c.check(alt_a.node() == sa.node() and alt_a.format() != sa.format(), "canonical equality with distinct authored rows")

    var aba_goal = op(sa, op(alt_a, sa))
    var aba = sd.theorem("aba", implies(Q(sa), aba_goal == aba_goal))
    var aba_h = aba.intro()
    var aba_subs = aba.apply(rep_fact)
    c.check(len(aba_subs) == 1, "ABA match produces the expected single premise subgoal")
    c.check(aba_subs[0].target().format() == "Q(a)", "first-wins selects A in A, B, A")
    aba_subs[0].exact(aba_h)
    _ = aba.finish()

    var bab_goal = op(alt_a, op(sa, alt_a))
    var bab = sd.theorem("bab", implies(Q(alt_a), bab_goal == bab_goal))
    var bab_h = bab.intro()
    var bab_subs = bab.apply(rep_fact)
    c.check(len(bab_subs) == 1, "BAB match produces the expected single premise subgoal")
    c.check(bab_subs[0].target().format() == Q(alt_a).format(), "first-wins selects B in B, A, B")
    bab_subs[0].exact(bab_h)
    _ = bab.finish()

    var ab_goal = op(sa, alt_a)
    var ab = sd.theorem("ab", implies(Q(sa), ab_goal == ab_goal))
    var ab_h = ab.intro()
    var ab_subs = ab.apply(pair_fact)
    c.check(len(ab_subs) == 1 and ab_subs[0].target().format() == "Q(a)", "left-to-right first-wins picks A in op(A, B)")
    ab_subs[0].exact(ab_h)
    _ = ab.finish()

    var ba_goal = op(alt_a, sa)
    var ba = sd.theorem("ba", implies(Q(alt_a), ba_goal == ba_goal))
    var ba_h = ba.intro()
    var ba_subs = ba.apply(pair_fact)
    c.check(
        len(ba_subs) == 1 and ba_subs[0].target().format() == Q(alt_a).format(),
        "left-to-right first-wins picks B in op(B, A)",
    )
    ba_subs[0].exact(ba_h)
    _ = ba.finish()

    var explicit_rep = sd.theorem("explicit_rep", implies(Q(alt_a), ab_goal == ab_goal))
    var exp_h = explicit_rep.intro()
    var exp_subs = explicit_rep.apply(pair_fact, terms=[alt_a])
    c.check(
        len(exp_subs) == 1 and exp_subs[0].target().format() == Q(alt_a).format(),
        "explicit terms=[alt_a] representative is preserved by first-wins",
    )
    exp_subs[0].exact(exp_h)
    _ = explicit_rep.finish()

    # Budget exhaustion sweep through shared-DAG inference leaves obligations and rows unchanged until success.
    var tight = sd.theorem("tight", ce == ce)
    var saved_budget = sd._state[].budget.remaining
    var rows_before = sd._state[].ws[][].view().top()
    var saw_limit = False
    var eventually_solved = False
    for allowance in range(0, Int(spent_expr) + 64, 17):
        sd._state[].budget.remaining = UInt64(allowance)
        try:
            _ = tight.apply(shared_expr_fact)
            eventually_solved = True
            break
        except error:
            sd._state[].budget.remaining = saved_budget
            c.check(
                error.kind == LibErrorKind.LIMIT
                and sd._state[].ws[][].view().top() == rows_before
                and len(tight.obligations()) == 1,
                "every mid-inference budget exhaustion fails with LIMIT atomically",
            )
            saw_limit = True
    sd._state[].budget.remaining = saved_budget
    c.check(saw_limit and eventually_solved, "budget sweep hits LIMIT mid-inference and succeeds once funded")
    _ = tight.finish()
    c.finish()
