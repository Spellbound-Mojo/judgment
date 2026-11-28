"""Independent reference verdicts and batch parity over the accepted corpus libraries.

For every article that convert-dag accepts under the classical profile in `table.tsv` (the dual run's pinned
verdicts), `build/reference_rows` (bench/reference_rows.mojo) converts it, loads the library back and runs
`reference_check` on each of its sequent and declaration rows, and `reference_proven` on each of its `Proven`
declarations (K of the proof's sequent and its type parameters, 7.7 and 7.8). The test fails on any refused row or
declaration: the reference checker and the checker must agree. A row the reference checker does not support raises `UNSUPPORTED` with a reason;
those are pinned in `reference_unsupported.tsv` (article, rule, reason, count), and the test fails when an entry is
new or its count grows, so a new unsupported kind cannot slip by. A shrinking count passes; rewrite the pinned list
with `python tests/store/dual_run/test_reference_rows.py --write`.

One --audit invocation per article also compares cached and fresh reference verdicts, and checks cached
Proven verdicts against the kernel. Both test methods reuse the same run within this process.
"""
from pathlib import Path
from typing import NamedTuple
import concurrent.futures
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
BINARY = ROOT / 'build' / 'reference_rows'
SOURCE = ROOT / 'bench' / 'reference_rows.mojo'
TABLE = ROOT / 'tests' / 'store' / 'dual_run' / 'table.tsv'
PINNED = ROOT / 'tests' / 'store' / 'dual_run' / 'reference_unsupported.tsv'
HEADER = ('article', 'rule', 'reason', 'count')
sys.path.insert(0, str(ROOT / 'scripts'))
from commands import cpu_jobs


class ArticleResult(NamedTuple):
    article: str
    refused: list
    unsupported: dict
    rows: int
    same: int
    provens: int
    same_provens: int
    mismatches: list
    error: str | None


def accepted_articles():
    """The articles convert-dag accepts under the classical profile in the pinned dual-run table, present here."""
    out = []
    for line in TABLE.read_text().splitlines()[1:]:
        f = line.split('\t')
        if len(f) >= 4 and f[1] == 'classical' and f[3] == 'accept' and (ROOT / f[0]).exists():
            out.append(f[0])
    return sorted(out)


def build():
    # A binary older than its source or than any package it links is rebuilt (as test_br_rows's).
    inputs = [SOURCE, *(p for p in (ROOT / 'build').glob('*.mojoc') if p.exists())]
    if BINARY.exists() and all(BINARY.stat().st_mtime >= p.stat().st_mtime for p in inputs):
        return None
    r = subprocess.run(['mojo', 'build', '--Werror', '-I', 'build', '-I', 'tests', str(SOURCE), '-o', str(BINARY)],
                       cwd=ROOT, capture_output=True, text=True)
    return None if r.returncode == 0 else r.stdout + r.stderr


def parse_output(article, result):
    """Retain both reference-verdict and parity evidence from one native audit."""
    refused, unsupported, mismatches, counts = [], {}, [], {}
    for line in result.stdout.splitlines():
        if line.startswith('REFUSED'):
            refused.append(line)
        elif line.startswith('MISMATCH'):
            mismatches.append(line)
        elif line.startswith('UNSUPPORTED '):
            rule, _, reason = line[len('UNSUPPORTED '):].partition(' | ')
            unsupported[(rule, reason)] = unsupported.get((rule, reason), 0) + 1
        else:
            fields = line.split()
            if len(fields) == 2 and fields[0] in ('ROWS', 'SAME', 'PROVENS', 'SAME_PROVENS'):
                if fields[0] in counts:
                    raise ValueError('duplicate audit counter: ' + fields[0])
                counts[fields[0]] = int(fields[1])
    error = None if result.returncode == 0 else 'exit %s: %s' % (
        result.returncode, (result.stdout + result.stderr)[-1500:])
    missing = {'ROWS', 'SAME', 'PROVENS', 'SAME_PROVENS'} - counts.keys()
    if missing and error is None:
        error = 'incomplete audit: missing ' + ', '.join(sorted(missing))
    return ArticleResult(article, refused, unsupported, counts.get('ROWS', 0), counts.get('SAME', 0),
                         counts.get('PROVENS', 0), counts.get('SAME_PROVENS', 0), mismatches, error)


def run_one(article):
    with tempfile.TemporaryDirectory(prefix='reference_rows.') as scratch:
        empty = Path(scratch) / 'empty.art'
        empty.write_text('6\nversion\n')
        result = subprocess.run([str(BINARY), '--audit', scratch, str(empty), str(ROOT / article)],
                                cwd=ROOT, capture_output=True, text=True, timeout=1800,
                                env={**os.environ, 'TMPDIR': scratch})
    return parse_output(article, result)


def run_all():
    jobs = int(os.environ.get('DUAL_RUN_JOBS', str(cpu_jobs())))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        return sorted(pool.map(run_one, accepted_articles()))


def render(results):
    rows = [(r.article, rule, reason, str(n)) for r in results
            for (rule, reason), n in sorted(r.unsupported.items())]
    return '\n'.join('\t'.join(r) for r in [HEADER] + rows) + '\n'


def read_pinned():
    pinned = {}
    for line in PINNED.read_text().splitlines()[1:]:
        if line:
            a, rule, reason, n = line.split('\t')
            pinned[(a, rule, reason)] = int(n)
    return pinned


class ReferenceRowsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.build_error = build()
        cls.results = run_all() if cls.build_error is None else []

    def test_every_row_decided_and_unsupported_pinned(self):
        self.assertIsNone(self.build_error, self.build_error)
        results = self.results
        self.assertTrue(results, 'no accepted articles found in table.tsv')
        problems = []
        pinned = read_pinned()
        total = 0
        for result in results:
            article, refused, unsupported, rows = result[:4]
            err = result.error
            total += rows
            if err:
                problems.append('%s: %s' % (article, err))
            problems += ['%s: %s' % (article, line) for line in refused]
            for (rule, reason), n in unsupported.items():
                allowed = pinned.get((article, rule, reason), 0)
                if n > allowed:
                    problems.append('%s: UNSUPPORTED %s | %s: %d rows, %d pinned' % (article, rule, reason, n, allowed))
        print('reference_rows: %d articles, %d rows' % (len(results), total))
        self.assertEqual(problems, [], '\n'.join(problems))

    def test_batch_verdicts_are_reference_check_verdicts(self):
        self.assertIsNone(self.build_error, self.build_error)
        self.assertTrue(self.results, 'no accepted articles found in table.tsv')
        problems = []
        for result in self.results:
            if result.error:
                problems.append('%s: %s' % (result.article, result.error))
            problems += ['%s: %s' % (result.article, line) for line in result.mismatches]
            if result.same != result.rows:
                problems.append('%s: %d rows, %d the same' % (result.article, result.rows, result.same))
            if result.same_provens != result.provens:
                problems.append('%s: %d Proven declarations, %d the same' % (
                    result.article, result.provens, result.same_provens))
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
