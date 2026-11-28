"""Statement keys: statements up to a sort-preserving renaming of their type variables (Definition I-5)."""
from std.testing import assert_equal, assert_true, assert_false

from checker_support import World, MemView
from judgment_core.checker_base import Ref, is_scratch
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_keys import statement_key, type_params


def _scratch(v: MemView) raises -> Scratch:
    var s = Scratch(ScratchLimits(1 << 16, 1 << 28))
    s.below_node = v.count(2, v.top())
    s.below_pool = v.count(0, v.top())
    return s^


def test_keys() raises:
    var w = World()
    var tvar = w.bank[].core.tvar
    var arrow = w.bank[].core.arrow
    var a = w.alpha
    var b = w.bank[].node(tvar, UInt64(w.bank[].name("b")), List[UInt32]())
    var aba = w.n(arrow, [a, w.n(arrow, [b, a])])
    var bab = w.n(arrow, [b, w.n(arrow, [a, b])])
    var aab = w.n(arrow, [a, w.n(arrow, [a, b])])
    var v = w.view()
    var s = _scratch(v)
    # First occurrence, left to right, each variable once.
    assert_equal(type_params(v, s, Ref(aba)), 2)
    assert_equal(s.words[0], UInt64(a))
    assert_equal(s.words[1], UInt64(b))
    s.words.clear()
    # A ground statement is its own key.
    var k0 = statement_key(v, s, w.thy, Ref(w.prop))
    assert_equal(k0.node, Ref(w.prop))
    assert_equal(k0.count, 0)
    # Renamings of one another share a key; the order names each one's own variables.
    var k1 = statement_key(v, s, w.thy, Ref(aba))
    var o1 = (s.words[k1.order_start], s.words[k1.order_start + 1])
    var k2 = statement_key(v, s, w.thy, Ref(bab))
    var o2 = (s.words[k2.order_start], s.words[k2.order_start + 1])
    assert_equal(k1.count, 2)
    assert_equal(k1.node, k2.node)
    assert_true(is_scratch(k1.node))
    assert_equal(o1[0], o2[1])
    assert_equal(o1[1], o2[0])
    # A statement that is not a renaming has another key.
    var k3 = statement_key(v, s, w.thy, Ref(aab))
    assert_true(k3.node != k1.node)
    # Keying is deterministic: a fresh scratch gives the same order.
    var s2 = _scratch(v)
    var k4 = statement_key(v, s2, w.thy, Ref(bab))
    assert_equal(s2.words[k4.order_start], o2[0])
    assert_equal(s2.words[k4.order_start + 1], o2[1])


def run() raises:
    test_keys()
    print("test_checker_keys: ok")


def main() raises:
    run()
