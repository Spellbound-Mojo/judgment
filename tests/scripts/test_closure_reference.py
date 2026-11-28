"""The canonical-closure reference (tests/reference/closure_reference.py) against Theorems Q-3a and Q-3e.

Expected values come from the theorems of the theory of sequents and from
brute force over every order of the locals and hypotheses, not from the
reference's own search.
"""
from itertools import permutations
from pathlib import Path
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests' / 'reference'))
import closure_reference as cr  # noqa: E402


def renamed(bank, s, rng, rename_tvars=True):
    """A renaming of s (Lemma Q-2b(6)): new names and depths for V, and θ on type variables."""
    alphas = bank.tvars(cr.closure(bank, s, cr.binding_order(bank, s), s.hyps))
    names = [f'r{rng.randrange(10 ** 6)}' for _ in alphas]
    theta = {a: bank.tvar(n, bank.args(a)) for a, n in zip(alphas, names)} if rename_tvars else {}
    depths = rng.sample(range(1, 4 * len(s.locals) + 2), len(s.locals))
    rho = {}
    for x, d in zip(s.locals, depths):
        _, _, type_ = bank.local_of(x)
        rho[x] = bank.local(d, f'n{rng.randrange(10 ** 6)}', bank.rename_tvars(type_, theta))

    def part(p):
        raw = bank.map_raw(p, lambda x: rho.get(x) if bank.is_local(x) else theta.get(x) if bank.is_tvar(x) else None)
        return bank.normalize(raw)
    hyps = [part(h) for h in s.hyps]
    rng.shuffle(hyps)
    locs = list(rho.values())
    rng.shuffle(locs)
    return cr.Sequent(tuple(locs), tuple(hyps), part(s.concl))


def random_sequent(bank, rng, max_locals=3, max_hyps=3, tvars=True):
    """A small random sequent over one chain, with ACU spines, type variables and unused locals."""
    nat = bank.tcon('Nat')
    types = [nat, bank.tcon('Bool')] + ([bank.tvar('a'), bank.tvar('b')] if tvars else [])
    k = rng.randrange(max_locals + 1)
    locs = [bank.local(i + 1, f'x{i}', rng.choice(types[:2] if rng.randrange(3) else types)) for i in range(k)]
    nats = [x for x in locs if bank.local_of(x)[2] == nat]

    def nat_term(depth):
        r = rng.randrange(6)
        if depth == 0 or r < 2:
            return rng.choice(nats) if nats and r else bank.const('z')
        if r == 2:
            return bank.const('g', (), (nat_term(depth - 1), nat_term(depth - 1)))
        if r == 3:
            return bank.const('times', (nat,), (nat_term(depth - 1), nat_term(depth - 1)), acu=True)
        return bank.const('plus', (nat,), [nat_term(depth - 1) for _ in range(rng.randrange(2, 4))], acu=True)

    def prop():
        r = rng.randrange(5)
        if r == 0:
            return bank.const('E', (), (nat_term(1), nat_term(1)))
        if r == 1 and locs:
            x = rng.choice(locs)
            return bank.const('Is', (bank.local_of(x)[2],), (x,))
        if r == 2:
            return bank.const('C')
        return bank.const('P', (), (nat_term(2),))
    hyps = []
    for _ in range(rng.randrange(max_hyps + 1)):
        h = prop()
        if h not in hyps:
            hyps.append(h)
    return cr.Sequent(tuple(locs), tuple(hyps), prop())


def symmetric_sequent(bank, rng, max_locals=4):
    """A sequent closed under a random permutation of its locals: hypotheses and summands are orbits."""
    nat, alpha = bank.tcon('Nat'), bank.tvar('a')
    k = rng.randrange(2, max_locals + 1)
    types = [rng.choice((nat, nat, alpha, bank.tvar(f't{i}'))) for i in range(k)]
    locs = [bank.local(i + 1, f'x{i}', types[i]) for i in range(k)]
    perm = list(range(k))
    rng.shuffle(perm)

    def image(xs, times):
        for _ in range(times):
            xs = [perm[i] for i in xs]
        return xs

    def atom(xs):
        ts = [types[i] for i in xs]
        r = rng.randrange(3) if len(xs) == 2 else 3
        if r == 0:
            return bank.const('E2', tuple(ts), tuple(locs[i] for i in xs))
        if r == 1 and ts[0] == ts[1]:
            return bank.const('mul', (ts[0],), tuple(locs[i] for i in xs), acu=True)
        return bank.const('F' + str(len(xs)), tuple(ts), tuple(locs[i] for i in xs))
    seeds = [rng.sample(range(k), rng.choice((1, 2)) if k > 1 else 1) for _ in range(rng.randrange(1, 3))]
    orbits = []
    for seed in seeds:
        orbit = []
        for n in range(k):
            xs = image(seed, n)
            if xs not in orbit:
                orbit.append(xs)
        orbits.append(orbit)
    hyps, summands = [], []
    for orbit in orbits:
        mode = rng.randrange(2)
        state = rng.getstate()
        for xs in orbit:
            rng.setstate(state)
            term = atom(xs)
            if mode == 0:
                h = bank.const('H', (bank.args(term)[0] if bank.head_of(term).ntype else nat,), (term,)) \
                    if not bank.head_of(term).name.startswith('const:F') else term
                if h not in hyps:
                    hyps.append(h)
            else:
                summands.append(bank.const('W', (), (term,)))
    concl = bank.const('S', (), (bank.const('sum', (), summands, acu=True),)) if summands else bank.const('C')
    return cr.Sequent(tuple(locs), tuple(hyps), concl)


def seven_tvar_spine(bank, rng):
    """Two to four locals of Nat, each under one or more of seven type variables in an ACU spine."""
    nat = bank.tcon('Nat')
    k = rng.choice((2, 3, 4))
    tv = [bank.tvar(''.join(rng.choice('abcxyz') for _ in range(2)) + str(i)) for i in range(7)]
    locs = [bank.local(i + 1, f'x{i}', nat) for i in range(k)]
    summands = [bank.const('G', (tv[i],), (locs[i % k],)) for i in range(7)]
    return cr.Sequent(tuple(locs), (), bank.const('S', (), (bank.const('sum', (), summands, acu=True),)))


def brute_key(bank, s):
    """The least I5(cl_{π,σ}(s)) over every order: a complete invariant of renamings."""
    return bank.least(cr.all_order_closures(bank, s))


class ClosureReferenceTests(unittest.TestCase):
    def test_vector_files_are_current(self):
        result = subprocess.run([sys.executable, '-I', str(ROOT / 'tests' / 'reference' / 'closure_reference.py'),
                                 '--check'], cwd=ROOT, capture_output=True, text=True, timeout=600)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_named_cases(self):
        for build in cr.BUILDS:
            bank = cr.Bank(build)
            named = dict(cr.cases(bank))
            K = lambda name: cr.K(bank, named[name])
            with self.subTest(build=build):
                self.assertEqual(K('review_R_x_y'), K('review_R_x_y_swapped'))
                self.assertEqual(K('binding_order_s1'), K('binding_order_s2'))
                self.assertEqual(K('imp_in_conclusion'), K('imp_as_hypothesis'))
                key = K('review_R_x_y')
                self.assertEqual(cr.statement_key(bank, key)[0], key)
                # P(g(x0,y0) + g(x1,y1)): refinement excludes orders, one of which closes smaller.
                s = named['review_P_g_sum_2']
                self.assertLess(bank.compare(brute_key(bank, s), K('review_P_g_sum_2')), 0)
                self.assertIn(K('review_P_g_sum_2'), cr.all_order_closures(bank, s))
                # Lemma Q-2e: one leaf for k ≤ 1 and n ≤ 1.
                for name in ('one_local_one_hyp', 'closed', 'imp_in_conclusion', 'binding_order_s1'):
                    self.assertEqual(len(cr.canonical_closure(bank, named[name]).leaves), 1, name)

    def test_leaf_counts_with_pruning(self):
        # Without pruning m!·... leaves; with it 1 + m(m − 1)/2 for the sums and 1 + k(k − 1)/2 for
        # distinct type variables (7.7). Both ways of recording automorphisms find them.
        for build in cr.BUILDS:
            bank = cr.Bank(build)
            named = dict(cr.cases(bank))
            for name in ('sum_g_6', 'sum_products_6', 'distinct_tvars_6'):
                for record in ('first', 'all'):
                    with self.subTest(build=build, case=name, record=record):
                        self.assertEqual(len(cr.canonical_closure(bank, named[name], record=record).leaves), 16)
            # m 3-cycles: 1 + m(m + 1)/2, automorphisms recorded from every equal earlier leaf.
            for m, count in ((1, 2), (2, 4), (4, 11)):
                r = cr.canonical_closure(bank, named[f'three_cycles_{m}'])
                self.assertEqual(len(r.leaves), count, (build, m))

    def test_more_than_six_type_variables(self):
        # With m > 6 the search individualizes type variables (7.5): pruning keeps K, K does not
        # depend on the names of locals or type variables (Theorem Q-3a), and K(open(K(s))) = K(s)
        # (Theorem Q-3e(2)), on the named cases and on random ACU spines over seven type variables.
        rng = random.Random(5)
        for build in cr.BUILDS:
            bank = cr.Bank(build)
            named = dict(cr.cases(bank))
            samples = [named['seven_tvars'], named['seven_tvars_acu']]
            samples += [seven_tvar_spine(bank, rng) for _ in range(40)]
            counts = []
            for s in samples:
                r = cr.canonical_closure(bank, s)
                counts.append(len(r.leaves))
                self.assertEqual(cr.K(bank, s, prune=False), r.key)
                for _ in range(5):
                    self.assertEqual(cr.K(bank, renamed(bank, s, rng)), r.key)
                o = cr.open_statement(bank, r.key, len(s.locals), len(s.hyps), depth0=1 + rng.randrange(5))
                self.assertEqual(cr.K(bank, o), r.key)
            self.assertEqual(counts[:2], [22, 7], build)

    def test_pruning_keeps_K(self):
        # Lemmas Q-2d and Q-2g: twin and automorphism pruning change the leaves, not their least candidate.
        rng = random.Random(1)
        for build in cr.BUILDS:
            bank = cr.Bank(build)
            for name, s in cr.cases(bank):
                if name in ('sum_g_6', 'sum_products_6', 'distinct_tvars_6', 'seven_tvars', 'seven_tvars_acu',
                            'three_cycles_4'):
                    continue
                with self.subTest(build=build, case=name):
                    key = cr.K(bank, s)
                    self.assertEqual(cr.K(bank, s, prune=False), key)
                    self.assertEqual(cr.K(bank, s, record='first'), key)
            for i in range(300):
                s = random_sequent(bank, rng) if i % 2 else symmetric_sequent(bank, rng)
                key = cr.K(bank, s)
                self.assertEqual(cr.K(bank, s, prune=False), key)
                self.assertEqual(cr.K(bank, s, record='first'), key)

    def test_renaming_and_rebinding(self):
        # Theorem Q-3a: K(s′) = K(s) for a renaming of locals (names, depths, binding order)
        # and of at most six type variables.
        rng = random.Random(2)
        for build in cr.BUILDS:
            bank = cr.Bank(build)
            named = [s for name, s in cr.cases(bank)]
            samples = named + [random_sequent(bank, rng) for _ in range(150)]
            samples += [symmetric_sequent(bank, rng) for _ in range(150)]
            for s in samples:
                key = cr.K(bank, s)
                for _ in range(2):
                    self.assertEqual(cr.K(bank, renamed(bank, s, rng)), key, bank.show(key))

    def test_key_form_and_idempotence(self):
        # Theorem Q-3e: I5(K(s)) = K(s) for one to six type variables, and K(o) = K(s) for o
        # opening K(s) at k binders and n antecedents.
        rng = random.Random(3)
        for build in cr.BUILDS:
            bank = cr.Bank(build)
            samples = [s for name, s in cr.cases(bank)]
            samples += [random_sequent(bank, rng) for _ in range(150)]
            samples += [symmetric_sequent(bank, rng) for _ in range(150)]
            for s in samples:
                key = cr.K(bank, s)
                if len(bank.tvars(key)) <= 6:
                    self.assertEqual(cr.statement_key(bank, key)[0], key)
                o = cr.open_statement(bank, key, len(s.locals), len(s.hyps),
                                      depth0=1 + rng.randrange(5))
                self.assertEqual(cr.K(bank, o), key)

    def test_completeness_by_brute_force(self):
        # K is a candidate, and with equal k and n, K(s) = K(t) exactly when s and t are renamings,
        # which the least closure over every order decides.
        rng = random.Random(4)
        for build in cr.BUILDS:
            bank = cr.Bank(build)
            pool = []
            for i in range(160):
                s = random_sequent(bank, rng, max_locals=3, max_hyps=2) if i % 2 else symmetric_sequent(bank, rng, 3)
                pool.append(s)
                pool.append(renamed(bank, s, rng))
            keys = [(len(s.locals), len(s.hyps), cr.K(bank, s), brute_key(bank, s)) for s in pool]
            for s, (_, _, key, _) in zip(pool, keys):
                self.assertIn(key, cr.all_order_closures(bank, s))
            by_k = {}
            by_b = {}
            for k, n, key, brute in keys:
                by_k.setdefault((k, n, key), set()).add(brute)
                by_b.setdefault((k, n, brute), set()).add(key)
            for group in (by_k, by_b):
                for value in group.values():
                    self.assertEqual(len(value), 1)

    def test_twins_and_orbits_are_automorphisms(self):
        # Twins swap to s itself; each recorded map is a renaming of s onto itself (Lemma Q-2g(1)).
        for build in cr.BUILDS:
            bank = cr.Bank(build)
            for name, s in cr.cases(bank):
                if name.startswith('seven_tvars'):
                    continue
                r = cr.canonical_closure(bank, s)
                for cls in r.twin_classes:
                    for a, b in zip(cls, cls[1:]):
                        self.assertTrue(cr._swaps_to_itself(bank, s, a, b))
                for _, _, m in r.autos:
                    rho = {x: y for x, y in m.items() if bank.is_local(x)}
                    hyps = {x: y for x, y in m.items() if not bank.is_local(x)}
                    alphas = bank.tvars(cr.closure(bank, s, cr.binding_order(bank, s), s.hyps))
                    found = False
                    for p in permutations(alphas):
                        theta = dict(zip(alphas, p))
                        if any(bank.args(a) != bank.args(theta[a]) for a in alphas):
                            continue
                        def both(t):
                            return bank.rename_tvars(bank.rename_locals(t, rho), theta)
                        if both(s.concl) == s.concl and {both(h) for h in s.hyps} == set(s.hyps) and \
                                all(both(h) == hyps.get(h, h) for h in s.hyps):
                            found = True
                            break
                    self.assertTrue(found, (build, name))


if __name__ == '__main__':
    unittest.main()
