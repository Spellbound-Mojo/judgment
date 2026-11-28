"""The checker's construction engine: β, abstraction, ACU spines and literal evaluation built in scratch (KC1.8).

Expected terms are built directly in the test bank as the canonical forms
of Definition C-3 prescribe; the engine's results must map to them by id,
or, for a term the bank lacks, be scratch nodes (`LOOKUP_MISS` at a row).
"""
from std.testing import assert_equal, assert_true, assert_false

from checker_support import World, MemView
from judgment_core.checker_base import Ref, is_scratch, NONE
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_engine import canonical_app, instantiate, abstract, make_spine, rebuild
from judgment_core.checker_terms import make_node, compare_refs


def _scratch(v: MemView) raises -> Scratch:
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    s.below_node = v.count(2, v.top())
    s.below_pool = v.count(0, v.top())
    return s^


def test_acu_flatten_sort() raises:
    var w = World()
    var cd = w.spine(w.add, [w.c, w.d])
    var dc = w.spine(w.add, [w.d, w.c])
    # The canonical one of the two: the order of c and d by the structural order.
    var v = w.view()
    var s = _scratch(v)
    var first = w.c if compare_refs(v, s, Ref(w.c), Ref(w.d)) < 0 else w.d
    var canonical = cd if first == w.c else dc
    var ccd_c = w.spine(w.add, [w.c, w.c, w.d]) if first == w.c else w.spine(w.add, [w.d, w.c, w.c])
    v = w.view()
    s = _scratch(v)
    s.refs.append(Ref(w.d))
    s.refs.append(Ref(w.c))
    var r = canonical_app(v, s, w.thy, Ref(w.add), 0)
    assert_equal(r, Ref(canonical))
    # add(c, add(c, d)) flattens and sorts.
    s.refs.append(Ref(w.c))
    s.refs.append(Ref(canonical))
    r = canonical_app(v, s, w.thy, Ref(w.add), 0)
    assert_equal(r, Ref(ccd_c))
    # The unit is removed: add(zero, c) = c.
    s.refs.append(Ref(w.zero))
    s.refs.append(Ref(w.c))
    r = canonical_app(v, s, w.thy, Ref(w.add), 0)
    assert_equal(r, Ref(w.c))
    assert_equal(len(s.refs), 0)


def test_literals() raises:
    var w = World()
    var two = w.lit(2)
    var three = w.lit(3)
    var five = w.lit(5)
    var v = w.view()
    var s = _scratch(v)
    s.refs.append(Ref(two))
    s.refs.append(Ref(three))
    var r = canonical_app(v, s, w.thy, Ref(w.add), 0)
    assert_equal(r, Ref(five))
    # lt(2, 3) evaluates to True; lt(3, 2) to False.
    s.refs.append(Ref(two))
    s.refs.append(Ref(three))
    r = canonical_app(v, s, w.thy, Ref(w.lt), 0)
    assert_equal(r, Ref(w.true_))
    s.refs.append(Ref(three))
    s.refs.append(Ref(two))
    r = canonical_app(v, s, w.thy, Ref(w.lt), 0)
    assert_equal(r, Ref(w.false_))
    # eq[nat](2, 2) is True and eq[nat](2, 3) False: `EQ` at the carrier.
    s.refs.append(Ref(w.nat))
    s.refs.append(Ref(two))
    s.refs.append(Ref(two))
    r = make_spine(v, s, w.thy, w.eq_head, 0)
    assert_equal(r, Ref(w.true_))
    s.refs.append(Ref(w.nat))
    s.refs.append(Ref(two))
    s.refs.append(Ref(three))
    r = make_spine(v, s, w.thy, w.eq_head, 0)
    assert_equal(r, Ref(w.false_))
    # 2 + 2 = 4 is not in the bank: a scratch literal.
    s.refs.append(Ref(two))
    s.refs.append(Ref(two))
    r = canonical_app(v, s, w.thy, Ref(w.add), 0)
    assert_true(is_scratch(r))
    # In the root theory's signature add is not ACU and not bound: a plain spine.
    s.refs.append(Ref(two))
    s.refs.append(Ref(three))
    r = canonical_app(v, s, w.root, Ref(w.add), 0)
    assert_true(is_scratch(r))


def test_beta_and_abstract() raises:
    var w = World()
    # λ:nat. f(#0), applied to c, is f(c).
    var b0 = w.bank[].leaf(w.bank[].core.bvar, 0)
    var body = w.spine(w.f, [b0])
    var lam = w.n(w.lam, [w.nat, body])
    var fc = w.spine(w.f, [w.c])
    var fx = w.spine(w.f, [w.x])
    var v = w.view()
    var s = _scratch(v)
    s.refs.append(Ref(w.c))
    var r = canonical_app(v, s, w.thy, Ref(lam), 0)
    assert_equal(r, Ref(fc))
    assert_equal(instantiate(v, s, w.thy, Ref(body), Ref(w.c)), Ref(fc))
    # abs⁰_x f(x) is f(#0).
    assert_equal(abstract(v, s, w.thy, Ref(fx), UInt64(w.x_local)), Ref(body))
    # β under a binder: λ:nat. (λ:nat. f(#0)) #0 rebuilds to λ:nat. f(#0).
    var inner = w.n(w.app, [lam, b0])
    var outer = w.n(w.lam, [w.nat, inner])
    assert_equal(rebuild(v, s, w.thy, Ref(outer)), Ref(lam))
    # A ACU spine whose arguments the rebuild sorts: add(d, c) raw.
    var raw = w.spine(w.add, [w.d, w.c])
    var sorted = rebuild(v, s, w.thy, Ref(raw))
    s.refs.append(Ref(w.c))
    s.refs.append(Ref(w.d))
    assert_equal(sorted, canonical_app(v, s, w.thy, Ref(w.add), 0))


def run() raises:
    """Run the test's checks."""
    test_acu_flatten_sort()
    test_literals()
    test_beta_and_abstract()
    print("test_checker_engine: ok")


def main() raises:
    run()
