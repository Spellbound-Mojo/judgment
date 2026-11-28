"""Exact indexed lookup, bounded sorting and Y-12a worklist regressions."""
from std.testing import assert_equal, assert_true

from checker_support import World
from judgment_core.checker_answers import _WitnessGraph, has_sort
from judgment_core.checker_base import (Ref, RefusalKind, DEP_DECL, dep_item, DECL_CLASS, DECL_INSTANCE,
    DECL_TYPE_CONSTRUCTOR, K_CLASS, K_TYPE_CONSTRUCTOR, PAYLOAD_NONE)
from judgment_core.checker_closure import _sort_words, _Orbit, _orbit_root, _in_orbit, CanonicalClosure
from judgment_core.checker_sorts import check_sort_atoms
from judgment_core.checker.sorts import _PairMemo, _Path, _TargetPaths, _union_index
from judgment_core.checker_engine import J_SUBSTITUTE, J_TYPES, new_map_job, subst_type, _local_image
from judgment_core.checker_facts import sort_unique_words
from judgment_core.checker_scratch import Scratch, ScratchLimits
from judgment_core.checker_terms import compare_refs, sort_refs, make_node


def test_span_collisions_and_rewind() raises:
    var s = Scratch(ScratchLimits(1 << 16, 1 << 24))
    s.lit = [1, 2]
    assert_equal(s.add_span(7), UInt64(0))
    var mark = s.mark()
    s.lit = [3, 4]
    assert_equal(s.add_span(7), UInt64(1))
    s.lit = [1, 2]
    assert_equal(s.add_span(7), UInt64(0))
    s.truncate(mark)
    s.lit = [5, 6]
    assert_equal(s.add_span(7), UInt64(1))
    s.lit = [3, 4]
    assert_equal(s.add_span(7), UInt64(2))
    s.lit = [1, 2]
    assert_equal(s.add_span(7), UInt64(0))
    s.reset()
    s.lit = [3, 4]
    assert_equal(s.add_span(7), UInt64(0))


def test_word_sort_suffix_and_work() raises:
    var s = Scratch(ScratchLimits(1 << 16, 1 << 24))
    s.set_words.append(9999)
    for i in range(2047, -1, -1):
        s.set_words.append(UInt64(i))
        s.set_words.append(UInt64(i))
    sort_unique_words(s, 1)
    assert_equal(len(s.set_words), 2049)
    assert_equal(s.set_words[0], UInt64(9999))
    for i in range(2048):
        assert_equal(s.set_words[i + 1], UInt64(i))
    assert_true(s.charged < 4096 * 45, "sorting work grows with n log n")
    var before = s.charged
    sort_unique_words(s, 1)
    assert_equal(s.charged - before, UInt64(4096))
    sort_unique_words(s, len(s.set_words))
    assert_equal(len(s.sort_buffer), 0)


def test_index_and_sort_capacity() raises:
    var s = Scratch(ScratchLimits(0, 24))
    s.lit = [1, 2]
    var refused = False
    try:
        _ = s.add_span(7)
    except e:
        refused = e.kind == RefusalKind.CAPACITY
    assert_true(refused)
    assert_equal(len(s.spans), 0, "refused insertion installs no bucket entry")
    s.set_words = [2, 1]
    refused = False
    try:
        sort_unique_words(s, 0)
    except e:
        refused = e.kind == RefusalKind.CAPACITY
    assert_true(refused)
    assert_equal(len(s.sort_buffer), 0, "refused sort allocates no merge buffer")
    s.limits.max_bytes = 1 << 20
    sort_unique_words(s, 0)
    assert_equal(s.set_words[0], UInt64(1))
    assert_equal(s.add_span(7), UInt64(0))


def test_reference_sort_runs() raises:
    var w = World()
    var v = w.view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 24))
    var a = Ref(w.c)
    var b = Ref(w.d)
    if compare_refs(v, s, b, a) < 0:
        swap(a, b)
    s.refs = [Ref(w.zero), b, b, a, a, b, a, b]
    sort_refs(v, s, 1)
    assert_equal(s.refs[0], Ref(w.zero))
    for i in range(1, 4):
        assert_equal(s.refs[i], a)
    for i in range(4, 8):
        assert_equal(s.refs[i], b)
    sort_refs(v, s, len(s.refs))
    sort_refs(v, s, len(s.refs) - 1)
    assert_equal(len(s.sort_buffer), 0)


def test_map_namespaces_and_rewind() raises:
    var w = World()
    var v = w.view()
    var s = Scratch(ScratchLimits(1 << 16, 1 << 24))
    var mark = s.mark()
    # A type variable and a local may have the same numeric id.
    s.words = [Ref(w.alpha), Ref(w.nat), Ref(w.alpha), Ref(w.prop)]
    var job = new_map_job(s, J_SUBSTITUTE, 0, 1, 1)
    assert_equal(subst_type(v, s, job, Ref(w.alpha)), Ref(w.nat))
    assert_equal(_local_image(s, job, Ref(w.alpha)), Ref(w.prop))
    s.truncate(mark)
    s.words = [Ref(w.alpha), Ref(w.prop), Ref(w.alpha), Ref(w.nat)]
    job = new_map_job(s, J_TYPES, 0, 2, 0)
    assert_equal(subst_type(v, s, job, Ref(w.alpha)), Ref(w.prop), "first pair wins after job id reuse")


def test_witness_scan_order_and_cycles() raises:
    var s = Scratch(ScratchLimits(1 << 16, 1 << 24))
    var g = _WitnessGraph()
    for i in range(4):
        _ = g.intern(s, [UInt32(i)])
    assert_equal(g.intern(s, [UInt32(1)]), 1)
    g.add(s, 0, 0, [2])
    g.add(s, 0, 1, [1])
    g.add(s, 1, 0, List[Int]())
    g.add(s, 2, 0, [1, 1])
    g.add(s, 3, 0, [3])
    var choice = g.solve(s)
    assert_equal(choice[0], 0, "both candidates ready next round, so constructor zero wins")
    assert_equal(choice[1], 2)
    assert_equal(choice[2], 3, "both copies of the dependency are discharged")
    assert_equal(choice[3], -1, "an unsupported cycle has no witness")


def test_witness_worklist_against_scan() raises:
    var random: UInt64 = 123
    for _ in range(128):
        var s = Scratch(ScratchLimits(1 << 16, 1 << 24))
        var g = _WitnessGraph()
        for i in range(8):
            _ = g.intern(s, [UInt32(i)])
        for i in range(8):
            for k in range(3):
                random = random * 6364136223846793005 + 1
                var components = List[Int]()
                var count = Int((random >> 32) % 4)
                for _ in range(count):
                    random = random * 6364136223846793005 + 1
                    components.append(Int((random >> 32) % 8))
                g.add(s, i, k, components^)
        # An independent ascending fixed-point scan over the same hypergraph.
        var expected = List[Int](length=8, fill=-1)
        var changed = True
        while changed:
            changed = False
            for i in range(8):
                if expected[i] >= 0:
                    continue
                for k in range(3):
                    var candidate = 3 * i + k
                    var ready = True
                    for component in g.components[candidate]:
                        ready = ready and expected[component] >= 0
                    if ready:
                        expected[i] = candidate
                        changed = True
                        break
        var actual = g.solve(s)
        assert_equal(actual, expected)


def test_member_shared_dag_and_rollback() raises:
    var w = World()
    var c = w.bank[].decl(DECL_CLASS, w.root_segment, 1001, 0)
    w.bank[].d_ops[Int(c)] = [0, 0]
    var ch = w.bank[].head("member.C", PAYLOAD_NONE, 0, 0, K_CLASS, c)
    var atom = w.bank[].node(ch, 0, [])
    var sort = w.bank[].node(w.bank[].core.tvar, 0, [atom])
    var k = w.bank[].decl(DECL_TYPE_CONSTRUCTOR, w.root_segment, 1002, 0)
    var kh = w.bank[].head("member.K", PAYLOAD_NONE, 0, 0, K_TYPE_CONSTRUCTOR, k)
    var pair = w.bank[].decl(DECL_INSTANCE, w.root_segment, 1003, 0)
    w.bank[].d_ops[Int(pair)] = [k, 2, sort, sort, c]
    var nat_decl = w.bank[].h_decl[Int(w.bank[].n_head[Int(w.nat)])]
    var base = w.bank[].decl(DECL_INSTANCE, w.root_segment, 1004, 0)
    w.bank[].d_ops[Int(base)] = [nat_decl, 0, c]
    var theory = UInt64(w.bank[].theory([(UInt64(w.root_segment) << 32) | 1004]))
    var node = w.nat
    for _ in range(16):
        node = w.bank[].node(kh, 0, [node, node])
    var s = Scratch(ScratchLimits(0, 1 << 24))
    s.set_words = [777]
    assert_true(has_sort(w.view(), s, theory, UInt64(node), UInt64(sort)))
    # T_0 = nat and T_(d+1) = K(T_d,T_d): only d+1 distinct obligations.
    assert_equal(len(s.set_words), 18)
    assert_equal(s.set_words[0], UInt64(777))
    for i in range(1, 17):
        assert_equal(s.set_words[i], dep_item(DEP_DECL, pair))
    assert_equal(s.set_words[17], dep_item(DEP_DECL, base))
    assert_equal(s.temporary_bytes, UInt64(0))
    # Equal unfolded shapes have equal logical weight even when only one has shared subtrees.
    var leaves = List[UInt32]()
    for i in range(16):
        var name = w.bank[].name(String("member.leaf.", i))
        leaves.append(w.bank[].node(w.bank[].core.tvar, UInt64(name), [atom]))
    var shared = leaves[0]
    for _ in range(4):
        shared = w.bank[].node(kh, 0, [shared, shared])
        var parents = List[UInt32]()
        for i in range(len(leaves) // 2):
            parents.append(w.bank[].node(kh, 0, [leaves[2 * i], leaves[2 * i + 1]]))
        leaves = parents^
    var weighted = Scratch(ScratchLimits(0, 1 << 20))
    assert_true(has_sort(w.view(), weighted, theory, UInt64(shared), UInt64(sort)))
    var shared_weight = weighted.charged
    assert_equal(len(weighted.set_words), 4)
    weighted.reset()
    assert_true(has_sort(w.view(), weighted, theory, UInt64(leaves[0]), UInt64(sort)))
    assert_equal(weighted.charged, shared_weight, "memo hits charge the full completed-pair weight")
    assert_equal(len(weighted.set_words), 15)
    # A successful shared child followed by an inadmissible sibling rolls back the whole answer.
    var bad = w.bank[].node(kh, 0, [node, w.prop])
    s.set_words = [777]
    assert_true(not has_sort(w.view(), s, theory, UInt64(bad), UInt64(sort)))
    assert_equal(s.set_words, [UInt64(777)])
    # The same type under a different sort is a distinct key.
    var other = w.bank[].decl(DECL_CLASS, w.root_segment, 1005, 0)
    w.bank[].d_ops[Int(other)] = [0, 0]
    var oh = w.bank[].head("member.D", PAYLOAD_NONE, 0, 0, K_CLASS, other)
    var oa = w.bank[].node(oh, 0, [])
    var os = w.bank[].node(w.bank[].core.tvar, 0, [oa])
    w.bank[].d_ops[Int(pair)] = [k, 2, sort, os, c]
    var mixed = w.bank[].node(kh, 0, [w.nat, w.nat])
    assert_true(not has_sort(w.view(), s, theory, UInt64(mixed), UInt64(sort)))
    assert_equal(s.set_words, [UInt64(777)])
    # A unary chain tests explicit-stack depth without exponential logical weight.
    w.bank[].d_ops[Int(pair)] = [k, 1, sort, c]
    node = w.nat
    for _ in range(4096):
        node = w.bank[].node(kh, 0, [node])
    assert_true(has_sort(w.view(), s, theory, UInt64(node), UInt64(sort)))
    assert_equal(len(s.set_words), 4098)
    assert_equal(s.temporary_bytes, UInt64(0))
    s.refs = [UInt64(w.nat)]
    var scratch_type = make_node(w.view(), s, kh, 0, 0, 0)
    s.refs = [UInt64(atom)]
    var scratch_sort = make_node(w.view(), s, w.bank[].core.tvar, 0, 0, 0)
    s.set_words = [777]
    assert_true(has_sort(w.view(), s, theory, scratch_type, scratch_sort))
    assert_equal(s.set_words, [UInt64(777), dep_item(DEP_DECL, pair), dep_item(DEP_DECL, base)])
    var empty = w.bank[].node(w.bank[].core.tvar, 0, [])
    var before = s.charged
    assert_true(has_sort(w.view(), s, theory, UInt64(w.prop), UInt64(empty)))
    assert_equal(s.charged, before, "empty-sort membership needs no descent")
    assert_true(has_sort(w.view(), s, theory, UInt64(sort), UInt64(sort)), "a variable carries its sort")
    s.set_words = [777]
    s.limits.max_bytes = 8
    var refused = False
    try:
        _ = has_sort(w.view(), s, theory, UInt64(node), UInt64(sort))
    except e:
        refused = e.kind == RefusalKind.CAPACITY
    assert_true(refused)
    assert_equal(s.set_words, [UInt64(777)])
    assert_equal(s.temporary_bytes, UInt64(0))
    s.limits.max_bytes = 1 << 24
    s.steps = 10
    refused = False
    try:
        _ = has_sort(w.view(), s, theory, UInt64(node), UInt64(sort))
    except e:
        refused = e.kind == RefusalKind.LIMIT
    assert_true(refused)
    assert_equal(s.set_words, [UInt64(777)])
    assert_equal(s.temporary_bytes, UInt64(0))


def test_closure_multiset_sort() raises:
    var s = Scratch(ScratchLimits(0, 1 << 20))
    var words: List[UInt64] = [9999]
    for i in range(1023, -1, -1):
        words.append(UInt64(i))
        words.append(UInt64(i))
    _sort_words(s, words, 1)
    assert_equal(words[0], UInt64(9999))
    assert_equal(len(words), 2049)
    for i in range(2048):
        assert_equal(words[i + 1], UInt64(i // 2))
    assert_true(s.charged <= 2048 * 34, "eleven merge passes plus the ordered-input scan")
    assert_equal(len(s.sort_buffer), 0)
    _sort_words(s, words, len(words))
    s.limits.max_bytes = 0
    words = [9999, 2, 1]
    var refused = False
    try:
        _sort_words(s, words, 1)
    except e:
        refused = e.kind == RefusalKind.CAPACITY
    assert_true(refused)
    assert_equal(words, [UInt64(9999), UInt64(2), UInt64(1)])


def test_coregularity_target_and_union_indexes() raises:
    var s = Scratch(ScratchLimits(0, 1 << 24))
    var paths: List[_Path] = [_Path(2, 0, 0, 0, 0, False), _Path(1, 0, 0, 0, 0, False),
                              _Path(2, 1, 1, 0, 0, True), _Path(1, 2, 1, 0, 0, True)]
    var targets = _TargetPaths(s, paths)
    assert_equal(targets.heads.get(2, -1), 0)
    assert_equal(targets.next[0], 2)
    assert_equal(targets.next[2], -1)
    assert_equal(targets.heads.get(1, -1), 1)
    assert_equal(targets.next[1], 3)
    assert_equal(targets.heads.get(3, -1), -1)
    var memo = _PairMemo()
    for i in range(128):
        var key: List[UInt64] = [UInt64(i), (UInt64(1) << 32) | UInt64(i + 1)]
        assert_equal(_union_index(s, memo, key), i)
    for i in range(127, -1, -1):
        var key: List[UInt64] = [UInt64(i), (UInt64(1) << 32) | UInt64(i + 1)]
        assert_equal(_union_index(s, memo, key), i)
    assert_equal(len(memo.unions), 128)
    assert_equal(_union_index(s, memo, []), 128)
    assert_equal(_union_index(s, memo, [UInt64(0)]), 129)
    assert_equal(len(memo.below), 130)
    assert_equal(len(memo.done), 130)
    assert_equal(s.charged, UInt64(8 + 256 * 3 + 1 + 2), "charges are independent of hash collisions")


def test_sort_antichain_walk() raises:
    var w = World()
    var root = w.bank[].decl(DECL_CLASS, w.root_segment, 2000, 0)
    w.bank[].d_ops[Int(root)] = [0, 0]
    var rh = w.bank[].head("sort.root", PAYLOAD_NONE, 0, 0, K_CLASS, root)
    var ra = w.bank[].node(rh, 0, [])
    var s = Scratch(ScratchLimits(0, 1 << 24))
    for i in range(128):
        var c = w.bank[].decl(DECL_CLASS, w.root_segment, UInt32(2001 + i), 0)
        w.bank[].d_ops[Int(c)] = [0, 1, root]
        var h = w.bank[].head(String("sort.child.", i), PAYLOAD_NONE, 0, 0, K_CLASS, c)
        s.refs.append(Ref(w.bank[].node(h, 0, [])))
    sort_refs(w.view(), s, 0)
    var atoms = List[UInt32]()
    for r in s.refs:
        atoms.append(UInt32(r))
    var sort = w.bank[].node(w.bank[].core.tvar, 0, atoms)
    s.refs.clear()
    s.charged = 0
    check_sort_atoms(w.view(), s, Ref(sort))
    assert_true(s.charged < 128 * 100, "128 siblings share one ancestor walk, not pairwise searches")
    assert_equal(s.temporary_bytes, UInt64(0))
    # Adding their common ancestor violates the antichain, regardless of order.
    for a in atoms:
        s.refs.append(Ref(a))
    s.refs.append(Ref(ra))
    sort_refs(w.view(), s, 0)
    atoms.clear()
    for r in s.refs:
        atoms.append(UInt32(r))
    var bad = w.bank[].node(w.bank[].core.tvar, 0, atoms)
    s.refs.clear()
    var refused = False
    try:
        check_sort_atoms(w.view(), s, Ref(bad))
    except e:
        refused = e.kind == RefusalKind.ILL_TYPED
    assert_true(refused)
    assert_equal(s.temporary_bytes, UInt64(0), "refusal releases the walk")
    s.limits.max_bytes = 1
    refused = False
    try:
        check_sort_atoms(w.view(), s, Ref(sort))
    except e:
        refused = e.kind == RefusalKind.CAPACITY
    assert_true(refused)
    assert_equal(s.temporary_bytes, UInt64(0))


def test_incremental_orbit_paths() raises:
    var s = Scratch(ScratchLimits(0, 1 << 24))
    var st = CanonicalClosure([], [], Ref(0), False)
    var parent = _Orbit()
    var root = _orbit_root(s, parent, 0)
    parent.visited[root] = True
    assert_true(not _in_orbit(s, st, parent, [], 2))
    st.auto_pairs.append([0, 1, 1, 0])
    assert_true(_in_orbit(s, st, parent, [], 1))
    st.auto_pairs.append([1, 2, 2, 1])
    assert_true(_in_orbit(s, st, parent, [], 2), "new descendant maps merge visited components")
    var child = _Orbit()
    root = _orbit_root(s, child, 0)
    child.visited[root] = True
    assert_true(not _in_orbit(s, st, child, [1], 2), "a longer path excludes both parent maps")
    st.auto_pairs.append([0, 2, 2, 0])
    assert_true(_in_orbit(s, st, child, [1], 2), "a new map fixes the child's entire path")
    for i in range(1000):
        st.auto_pairs.append([i + 10, i + 11, i + 11, i + 10])
    assert_true(_in_orbit(s, st, parent, [], 2))
    var before = s.charged
    for _ in range(100):
        assert_true(_in_orbit(s, st, parent, [], 2))
    assert_true(s.charged - before < 1000, "unchanged automorphisms are never replayed")


def run() raises:
    test_sort_antichain_walk()
    test_incremental_orbit_paths()
    test_span_collisions_and_rewind()
    test_word_sort_suffix_and_work()
    test_index_and_sort_capacity()
    test_reference_sort_runs()
    test_map_namespaces_and_rewind()
    test_witness_scan_order_and_cycles()
    test_witness_worklist_against_scan()
    test_member_shared_dag_and_rollback()
    test_closure_multiset_sort()
    test_coregularity_target_and_union_indexes()


def main() raises:
    run()
