"""KC1.14 / Obligation BR-O / G16: every corpus row's bridge-rule macro, judged by the independent reference.

For every article that convert-dag accepts under the classical profile in `table.tsv`, `build/br_rows`
(bench/br_rows.mojo) reads two banks, the converted library and the producer's own bank, and for each sequent and
declaration row runs `br_expand` and then `br_verdict` (src/judgment_core/testing/br_reference.mojo). The verdict
checks every rule instance against its claim, the final judgment against the row's `E(s) ⊩ φ`, the records
(declarations within the row's, home within the row's, sort hypotheses the row's or redundant) and the step count
against `bound(line, peel)`.

The test fails on any refused macro. A row the reference does not support raises `UNSUPPORTED`, and an article the
producer cannot write without the profile is `SKIPPED`; both are pinned in `br_unsupported.tsv` (article, bank, rule,
reason, count), and the test fails when an entry is new or its count grows. A shrinking count passes; rewrite the
pinned list with `python tests/store/dual_run/test_br_rows.py --write`.

It also asserts the independence the gate rests on (K1.13): `br_reference` imports only the standard library,
`termbank`, the interchange format and the reference checker; the reference checker imports only the standard library
and `termbank`; the format imports nothing.
"""
from pathlib import Path
import concurrent.futures
import os
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
BINARY = ROOT / 'build' / 'br_rows'
SOURCE = ROOT / 'bench' / 'br_rows.mojo'
TABLE = ROOT / 'tests' / 'store' / 'dual_run' / 'table.tsv'
PINNED = ROOT / 'tests' / 'store' / 'dual_run' / 'br_unsupported.tsv'
TESTING = ROOT / 'src' / 'judgment_core' / 'testing'
HEADER = ('article', 'bank', 'rule', 'reason', 'count')
LINE = re.compile(r'^(LIBRARY|PRODUCED) (ROWS|ACCEPTED|REFUSED|UNSUPPORTED|SKIPPED)\b ?(.*)$')
sys.path.insert(0, str(ROOT / 'scripts'))
from commands import cpu_jobs


def accepted_articles():
    """The articles convert-dag accepts under the classical profile in the pinned dual-run table, present here."""
    out = []
    for line in TABLE.read_text().splitlines()[1:]:
        f = line.split('\t')
        if len(f) >= 4 and f[1] == 'classical' and f[3] == 'accept' and (ROOT / f[0]).exists():
            out.append(f[0])
    return sorted(out)


def build():
    # A binary older than its source or than any package it links is rebuilt (as test_reference_rows's).
    inputs = [SOURCE, *(p for p in (ROOT / 'build').glob('*.mojoc') if p.exists())]
    if BINARY.exists() and all(BINARY.stat().st_mtime >= p.stat().st_mtime for p in inputs):
        return None
    r = subprocess.run(['mojo', 'build', '--Werror', '-I', 'build', '-I', 'tests', str(SOURCE), '-o', str(BINARY)],
                       cwd=ROOT, capture_output=True, text=True)
    return None if r.returncode == 0 else r.stdout + r.stderr


def run_one(article):
    """(article, refused lines, {(bank, rule, reason): count}, {bank: (rows, accepted)}, error)."""
    with tempfile.TemporaryDirectory(prefix='br_rows.') as scratch:
        empty = Path(scratch) / 'empty.art'
        empty.write_text('6\nversion\n')
        r = subprocess.run([str(BINARY), scratch, str(empty), str(ROOT / article)], cwd=ROOT, capture_output=True,
                           text=True, timeout=1800, env={**os.environ, 'TMPDIR': scratch})
    refused, unsupported, counts = [], {}, {}
    for line in r.stdout.splitlines():
        m = LINE.match(line)
        if not m:
            continue
        bank, what, rest = m.groups()
        if what == 'REFUSED':
            refused.append(line)
        elif what == 'UNSUPPORTED':
            rule, _, reason = rest.partition(' | ')
            unsupported[(bank, rule, reason)] = unsupported.get((bank, rule, reason), 0) + 1
        elif what == 'SKIPPED':
            key = (bank, '(skipped)', rest.partition('| ')[2])
            unsupported[key] = unsupported.get(key, 0) + 1
        else:
            rows, accepted = counts.get(bank, (0, 0))
            counts[bank] = (int(rest), accepted) if what == 'ROWS' else (rows, int(rest))
    error = None if r.returncode == 0 else 'exit %s: %s' % (r.returncode, (r.stdout + r.stderr)[-1500:])
    return article, refused, unsupported, counts, error


def run_all():
    jobs = int(os.environ.get('DUAL_RUN_JOBS', str(cpu_jobs())))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        return sorted(pool.map(run_one, accepted_articles()))


def render(results):
    rows = [(a, bank, rule, reason, str(n)) for a, _, u, _, _ in results for (bank, rule, reason), n in sorted(u.items())]
    return '\n'.join('\t'.join(r) for r in [HEADER] + rows) + '\n'


def read_pinned():
    pinned = {}
    for line in PINNED.read_text().splitlines()[1:]:
        if line:
            a, bank, rule, reason, n = line.split('\t')
            pinned[(a, bank, rule, reason)] = int(n)
    return pinned


def imports(path):
    """The modules a Mojo source imports, as written (`.br_format`, `termbank.dag`, ...)."""
    out = []
    for line in path.read_text().splitlines():
        m = re.match(r'^\s*(?:from\s+(\S+)\s+import|import\s+(\S+))', line)
        if m:
            out.append(m.group(1) or m.group(2))
    return out


class BridgeRuleRowsTests(unittest.TestCase):
    def test_independence(self):
        def std_or_termbank(m):
            return m.startswith('std.') or m == 'termbank' or m.startswith('termbank.')
        for m in imports(TESTING / 'br_reference.mojo'):
            self.assertTrue(std_or_termbank(m) or m in ('.br_format', '.reference_checker'),
                            'br_reference imports %s' % m)
        for m in imports(TESTING / 'reference_checker.mojo'):
            self.assertTrue(std_or_termbank(m) or m == '.reference_closure', 'reference_checker imports %s' % m)
        for m in imports(TESTING / 'reference_closure.mojo'):
            self.assertTrue(std_or_termbank(m), 'reference_closure imports %s' % m)
        self.assertEqual(imports(TESTING / 'br_format.mojo'), [], 'br_format imports nothing')

    def test_every_macro_judged_and_unsupported_pinned(self):
        error = build()
        self.assertIsNone(error, error)
        results = run_all()
        self.assertTrue(results, 'no accepted articles found in table.tsv')
        problems = []
        pinned = read_pinned()
        totals = {}
        for article, refused, unsupported, counts, err in results:
            for bank, (rows, accepted) in counts.items():
                t = totals.get(bank, (0, 0))
                totals[bank] = (t[0] + rows, t[1] + accepted)
            if err:
                problems.append('%s: %s' % (article, err))
            problems += ['%s: %s' % (article, line) for line in refused]
            for (bank, rule, reason), n in unsupported.items():
                allowed = pinned.get((article, bank, rule, reason), 0)
                if n > allowed:
                    problems.append('%s: %s %s | %s: %d rows, %d pinned' % (article, bank, rule, reason, n, allowed))
        for bank, (rows, accepted) in sorted(totals.items()):
            print('br_rows %s: %d articles, %d rows, %d accepted' % (bank, len(results), rows, accepted))
        self.assertTrue(totals.get('PRODUCED', (0, 0))[1] > 0, 'no macro was judged')
        self.assertEqual(problems, [], '\n'.join(problems))


if __name__ == '__main__':
    if '--write' in sys.argv:
        error = build()
        if error:
            sys.exit(error)
        PINNED.write_text(render(run_all()))
        print('wrote', PINNED)
    else:
        unittest.main()
