"""The closures' refusals and limits, and K's invariances, in the checker (Proposition Q-3c, Theorem Q-3a).

Over the test theory's bank:

- a `use` row (an `axiom` row) whose V holds two locals at one depth, or a
  local off the deepest one's chain, is refused `SCOPE`; one whose hypotheses
  have one closed form is refused `MISMATCH`, in `_use` before the records;
  K, which a `Proven` declaration's check computes, refuses the same
  sequents alike; none of them is `INTERNAL`;
- K with an allowance below its work is refused `LIMIT`, and with enough it
  completes;
- a deep twin class, 200 unused locals of one type on one chain, is searched
  on the explicit stack and completes, and K is that of the same sequent
  over other locals;
- K is the same for sequents that are renamings of each other: another
  binding order of the same locals, other locals, other type variables, and
  a symmetric hypothesis set with its locals exchanged.
"""
from std.testing import assert_equal, assert_true, assert_false

from checker_support import World, MemView
from termbank import Budget
from judgment_core.checker_base import (
    Ref, Refusal, RefusalKind, NONE, DEP_DECL, DEP_LOCAL, dep_item, RULE_AXIOM, ENTRY_FIX, DETAIL_HYPS,
)
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_rules import check_proof, produce_closure


def _row(mut w: World, rule: UInt8, ops: List[UInt32], conclusion: UInt32, hyps: List[UInt32], deps: List[UInt64],
         ctx: UInt32) -> UInt64:
    var items = List[UInt64]()
    for h in hyps:
        items.append(UInt64(h))
    var hs = w.bank[].hset(items^)
    var ds = w.bank[].dset(deps.copy())
    _ = w.bank[].proof(rule, ops, conclusion, hs, ds, ctx, w.thy, w.thy)
    return w.bank[].top() - 1


def _check(w: World, seq: UInt64) raises -> Optional[Refusal]:
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var budget = Budget(UInt64.MAX)
    var r = check_proof(w.view(), seq, budget, s)
    if r.is_ok():
        return None
    return r^._take_err()


def _local(mut w: World, name: String, type: UInt32, parent: UInt32) -> Tuple[UInt32, UInt32, UInt32]:
    # A local fixed over `parent`: the local, its fix frame and its atom.
    var l = w.bank[].local(name, type)
    var f = w.bank[].frame(parent, w.thy, ENTRY_FIX, l)
    return (l, f, w.bank[].leaf(w.local_head, UInt64(l)))


def _k(w: World, mut s: Scratch, locals: List[UInt32], hyps: List[UInt32], conclusion: UInt32) raises -> Ref:
    # K in a scratch the comparisons share: a scratch node is canonical within its scratch only.
    s.steps = UInt64.MAX
    s.out_locals.clear()
    s.out_hyps.clear()
    for l in locals:
        s.out_locals.append(dep_item(DEP_LOCAL, l))
    for h in hyps:
        s.out_hyps.append(Ref(h))
    s.out_conclusion = Ref(conclusion)
    var reserved = s.temporary_bytes
    var result = produce_closure(w.view(), s, w.thy)
    assert_equal(s.temporary_bytes, reserved, "completed searches release their frame indexes")
    return result


def _k_refusal(w: World, locals: List[UInt32], hyps: List[UInt32], conclusion: UInt32, steps: UInt64 = UInt64.MAX) raises -> RefusalKind:
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    s.steps = steps
    for l in locals:
        s.out_locals.append(dep_item(DEP_LOCAL, l))
    for h in hyps:
        s.out_hyps.append(Ref(h))
    s.out_conclusion = Ref(conclusion)
    try:
        _ = produce_closure(w.view(), s, w.thy)
    except e:
        assert_equal(s.temporary_bytes, UInt64(0), "refused searches release their frame indexes")
        return e.kind
    raise Error("K completed where a refusal was expected")


def test_refusals() raises:
    var w = World()
    var px = w.spine(w.p, [w.x])
    var cd = w.eq(w.nat, w.c, w.d)
    # z at x's depth on a sibling frame; z2 below z, off x's chain.
    var z = _local(w, "z", w.nat, w.base_frame)
    var z2 = _local(w, "z2", w.nat, z[1])
    var same_depth: List[UInt64] = [dep_item(DEP_DECL, w.ax_d), dep_item(DEP_LOCAL, w.x_local), dep_item(DEP_LOCAL, z[0])]
    var off_chain: List[UInt64] = [dep_item(DEP_DECL, w.ax_d), dep_item(DEP_LOCAL, w.x_local), dep_item(DEP_LOCAL, z2[0])]
    var r1 = _row(w, RULE_AXIOM, [w.ax_d, 0], px, [cd], same_depth, w.x_frame)
    var r2 = _row(w, RULE_AXIOM, [w.ax_d, 0], px, [cd], off_chain, w.x_frame)
    # P(x + c) and P(c + x): one of them is not canonical, and their closed forms coincide.
    var xc = w.bank[].node(w.add_head, 0, [w.x, w.c])
    var cx = w.bank[].node(w.add_head, 0, [w.c, w.x])
    var pxc = w.spine(w.p, [xc])
    var pcx = w.spine(w.p, [cx])
    var vx: List[UInt64] = [dep_item(DEP_DECL, w.ax_d), dep_item(DEP_LOCAL, w.x_local)]
    var r3 = _row(w, RULE_AXIOM, [w.ax_d, 0], px, [pxc, pcx], vx, w.x_frame)
    var f1 = _check(w, r1)
    var f2 = _check(w, r2)
    var f3 = _check(w, r3)
    assert_true(Bool(f1) and Bool(f2) and Bool(f3), "each row is refused")
    assert_equal(UInt8(f1.value().kind.code), UInt8(RefusalKind.SCOPE.code), "two locals at one depth: SCOPE")
    assert_equal(UInt8(f2.value().kind.code), UInt8(RefusalKind.SCOPE.code), "a local off the chain: SCOPE")
    assert_equal(UInt8(f3.value().kind.code), UInt8(RefusalKind.MISMATCH.code), "one closed form: MISMATCH")
    assert_equal(f3.value().detail, DETAIL_HYPS, "in the closure, before the records")
    # K refuses the same sequents alike.
    assert_equal(UInt8(_k_refusal(w, [w.x_local, z[0]], [cd], px).code), UInt8(RefusalKind.SCOPE.code), "K: SCOPE")
    assert_equal(UInt8(_k_refusal(w, [w.x_local, z2[0]], [cd], px).code), UInt8(RefusalKind.SCOPE.code), "K: SCOPE")
    assert_equal(UInt8(_k_refusal(w, [w.x_local], [pxc, pcx], px).code), UInt8(RefusalKind.MISMATCH.code), "K: MISMATCH")


def test_limit() raises:
    # {x, y}; {lt x y, lt y x} ⊢ lt x x needs a search; a short allowance stops it with LIMIT, and no closure.
    var w = World()
    var lxy = w.spine(w.lt, [w.x, w.y])
    var lyx = w.spine(w.lt, [w.y, w.x])
    var lxx = w.spine(w.lt, [w.x, w.x])
    assert_equal(UInt8(_k_refusal(w, [w.x_local, w.y_local], [lxy, lyx], lxx, steps=40).code),
                 UInt8(RefusalKind.LIMIT.code), "a short allowance: LIMIT")
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    _ = _k(w, s, [w.x_local, w.y_local], [lxy, lyx], lxx)
    # Refuse at later stages as well, after search frames can hold orbit indexes.
    for amount in [s.charged // 2, s.charged * 3 // 4, s.charged - 1]:
        assert_equal(_k_refusal(w, [w.x_local, w.y_local], [lxy, lyx], lxx, steps=amount), RefusalKind.LIMIT)


def test_invariance() raises:
    var w = World()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    # Other locals u, v on a chain of their own, and s, t of type a, s2, t2 of type b.
    var u = _local(w, "u", w.nat, w.base_frame)
    var v = _local(w, "v", w.nat, u[1])
    var beta = w.bank[].node(w.bank[].core.tvar, UInt64(w.bank[].name("b")), List[UInt32]())
    var s1 = _local(w, "s", w.alpha, w.base_frame)
    var t1 = _local(w, "t", w.alpha, s1[1])
    var s2 = _local(w, "s2", beta, w.base_frame)
    var t2 = _local(w, "t2", beta, s2[1])
    var lxy = w.spine(w.lt, [w.x, w.y])
    var lyx = w.spine(w.lt, [w.y, w.x])
    var luv = w.spine(w.lt, [u[2], v[2]])
    var lvu = w.spine(w.lt, [v[2], u[2]])
    var k_xy = _k(w, s, [w.x_local, w.y_local], List[UInt32](), lxy)
    assert_true(_k(w, s, [w.x_local, w.y_local], List[UInt32](), w.spine(w.lt, [w.x, w.x])) != k_xy,
                "a sequent that is no renaming has another K")
    # ∀∀ lt #1 #0 and ∀∀ lt #0 #1 sources: the other binding order of the same locals.
    assert_equal(_k(w, s, [w.x_local, w.y_local], List[UInt32](), lyx), k_xy, "another binding order")
    assert_equal(_k(w, s, [u[0], v[0]], List[UInt32](), luv), k_xy, "other locals")
    assert_equal(_k(w, s, [u[0], v[0]], List[UInt32](), lvu), k_xy, "other locals, other order")
    # Other type variables: eq[a](s, t) and eq[b](t2, s2).
    var est = w.eq(w.alpha, s1[2], t1[2])
    var ets = w.eq(beta, t2[2], s2[2])
    assert_equal(_k(w, s, [s1[0], t1[0]], List[UInt32](), est),
                 _k(w, s, [s2[0], t2[0]], List[UInt32](), ets), "other type variables")
    # A symmetric hypothesis set, its locals exchanged: one K.
    var lxx = w.spine(w.lt, [w.x, w.x])
    var lyy = w.spine(w.lt, [w.y, w.y])
    assert_equal(_k(w, s, [w.x_local, w.y_local], [lxy, lyx], lxx), _k(w, s, [w.x_local, w.y_local], [lyx, lxy], lyy),
                 "a symmetric hypothesis set with x and y exchanged")
    assert_equal(_k(w, s, [w.x_local, w.y_local], [lxy, lyx], lxx), _k(w, s, [u[0], v[0]], [luv, lvu], w.spine(w.lt, [v[2], v[2]])),
                 "and over other locals")


def test_deep_twins() raises:
    # x and 200 unused locals of x's type, each fixed over the last: one twin class per level, so the search is 200
    # deep. It runs on the explicit stack, not native recursion, and completes; another chain of 200 gives one K.
    var w = World()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    var px = w.spine(w.p, [w.x])
    var chains = List[List[UInt32]]()
    for tag in ["u", "v"]:
        var locals: List[UInt32] = [w.x_local]
        var frame = w.x_frame
        for i in range(200):
            var l = _local(w, String(tag, i), w.nat, frame)
            locals.append(l[0])
            frame = l[1]
        chains.append(locals^)
    var k1 = _k(w, s, chains[0], List[UInt32](), px)
    assert_equal(_k(w, s, chains[1], List[UInt32](), px), k1, "another deep chain: one K")


def run() raises:
    """Run the test's checks."""
    test_refusals()
    test_limit()
    test_deep_twins()
    test_invariance()


def main() raises:
    run()
