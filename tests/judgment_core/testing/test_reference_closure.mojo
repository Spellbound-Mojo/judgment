"""Definition Q-3d: the reference closure reproduces tests/reference/closure_vectors.txt (G16).

`judgment_core.testing.reference_closure` loads each vector file's heads,
`LOCAL` rows and nodes into its own store, recomputes every case's search
and compares, case by case: each visited leaf's π, σ, ν and candidate in
visiting order, the number of recorded automorphisms, `K`, λ* and θ*. The
`weak_hash` build reads closure_vectors_weak.txt. The expected values come
from the independent Python reference (tests/reference/closure_reference.py).
"""

from std.collections import Dict
from std.sys import get_defined_string
from std.testing import assert_equal, assert_true

from support.vectors import parse_bytes, parse_hex
from judgment_core.testing.reference_closure import (
    KIND_IMMEDIATE, KIND_NONE, KIND_POOLED, ClosureTerms, canonical_closure,
)


def _file() -> String:
    comptime if get_defined_string["TEST_VARIANT", ""]() == "weak_hash":
        return "tests/reference/closure_vectors_weak.txt"
    return "tests/reference/closure_vectors.txt"


def _build() -> String:
    comptime if get_defined_string["TEST_VARIANT", ""]() == "weak_hash":
        return "weak_hash"
    return "production"


def _bytes(s: String) -> List[UInt8]:
    var out = List[UInt8]()
    for b in s.as_bytes():
        out.append(b)
    return out^


def _ints(f: List[String], mut at: Int, num: Dict[Int, Int]) raises -> List[Int]:
    # A counted list of node numbers, as store nodes.
    var n = Int(f[at])
    at += 1
    var out = List[Int]()
    for _ in range(n):
        out.append(num[Int(f[at])])
        at += 1
    return out^


def _same(a: List[Int], b: List[Int]) -> Bool:
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if a[i] != b[i]:
            return False
    return True


def test_closure_vectors() raises:
    """Every case of the build's vector file: leaves, automorphism count, K, λ* and θ*."""
    var text: String
    with open(_file(), "r") as fh:
        text = fh.read()
    var t = ClosureTerms()
    var num = Dict[Int, Int]()
    var rows = Dict[Int, Int]()
    var cases = 0
    var name = String()
    var locals = List[Int]()
    var hyps = List[Int]()
    var phi = -1
    var leaves = List[List[String]]()
    var key_line = List[String]()
    for raw in text.split("\n"):
        if raw.byte_length() == 0:
            continue
        var f = List[String]()
        for x in raw.split(" "):
            f.append(String(x))
        var tag = f[0]
        if tag == "closure-vectors":
            assert_equal(f[2], _build(), "the vector file's build")
        elif tag == "head":
            var kind = KIND_NONE
            if f[3] == "immediate":
                kind = KIND_IMMEDIATE
            elif f[3] == "pooled":
                kind = KIND_POOLED
            var h = t.add_head(_bytes(f[2]), kind, Int(f[4]), Int(f[5]), f[6] == "1")
            assert_equal(h, Int(f[1]), "heads in order")
            if f[2] == "bvar":
                t.bvar = h
            elif f[2] == "local":
                t.local = h
            elif f[2] == "tvar":
                t.tvar = h
            elif f[2] == "lam":
                t.lam = h
            elif f[2] == "const:core.forall":
                t.forall_ = h
            elif f[2] == "const:core.imp":
                t.imp = h
        elif tag == "local":
            rows[Int(f[1])] = t.add_local(UInt64(Int(f[2])), _bytes(f[3]), num[Int(f[4])])
        elif tag == "node":
            var head = Int(f[2])
            var p = f[3]
            var value: UInt64 = 0
            var data = List[UInt8]()
            if p.startswith("i:"):
                value = parse_hex(String(p[byte = 2 :]))
                if head == t.local:
                    value = UInt64(rows[Int(value)])
            elif p.startswith("p:"):
                data = parse_bytes(String(p[byte = 2 :]))
            var ks = List[Int]()
            for q in range(Int(f[4])):
                ks.append(num[Int(f[5 + q])])
            num[Int(f[1])] = t.node(head, value, data, ks)
        elif tag == "case":
            name = f[1]
            leaves = List[List[String]]()
        elif tag == "sequent":
            var at = 1
            locals = _ints(f, at, num)
            hyps = _ints(f, at, num)
            phi = num[Int(f[at])]
        elif tag == "leaf":
            leaves.append(f.copy())
        elif tag == "key":
            key_line = f.copy()
        elif tag == "end":
            cases += 1
            var r = canonical_closure(t, locals, hyps, phi)
            assert_equal(len(r.leaf_candidate), len(leaves), String(name, ": visited leaves"))
            for j in range(len(leaves)):
                var at = 3 + Int(leaves[j][2])
                var pi = _ints(leaves[j], at, num)
                var sigma = _ints(leaves[j], at, num)
                var nu = _ints(leaves[j], at, num)
                var cand = num[Int(leaves[j][at])]
                assert_true(_same(r.leaf_pi[j], pi), String(name, ": leaf ", j, "'s π"))
                assert_true(_same(r.leaf_sigma[j], sigma), String(name, ": leaf ", j, "'s σ"))
                assert_true(_same(r.leaf_nu[j], nu), String(name, ": leaf ", j, "'s ν"))
                assert_equal(r.leaf_candidate[j], cand, String(name, ": leaf ", j, "'s candidate"))
            assert_equal(r.autos, Int(f[3]), String(name, ": recorded automorphisms"))
            assert_equal(r.key, num[Int(key_line[1])], String(name, ": K"))
            assert_equal(r.best, Int(key_line[2]), String(name, ": λ*"))
            var at = 3
            var theta = _ints(key_line, at, num)
            assert_true(_same(r.theta, theta), String(name, ": θ*"))
            # Without automorphism pruning the least candidate is the same (Lemma Q-2g).
            if len(leaves) <= 5:
                var u = canonical_closure(t, locals, hyps, phi, prune=False)
                assert_equal(u.key, r.key, String(name, ": K without automorphism pruning"))
    assert_true(cases >= 29, "every case of the vector file")


def run() raises:
    """Run the test's checks."""
    test_closure_vectors()


def main() raises:
    run()
