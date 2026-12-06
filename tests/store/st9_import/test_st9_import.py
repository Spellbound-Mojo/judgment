"""ST7.2 / ST9.1 / Rule L1: a library's theorems imported selectively.

`build/st9_import` (bench/st9_import.mojo) on bool-int's library, at corpus scale:

1. **Import.** (The prefix loader, `--prefix`: the writer writes format 2.2, with a declaration index.) bool-int is converted with the classical profile and cut into three sub-partitions. `--list` names the
   providers without loading a row. `--import` of an early theorem loads only the first sub-partition, and of a late
   one all three; each resolves to its provider, and from each the construction engine proves a new theorem
   (cited by Rule L1, instantiated when it has a type variable, `deductAntisym`, `thm`). The kernel checks every
   row: none refused.
   **Indexed import.** The same library imports each theorem statement-only (I2) through its declaration index: one partition read, early or late, and the new theorem checks; `--prefix` still loads the prefix.
"""
from pathlib import Path
import subprocess
import tempfile
import unittest
import sys

ROOT = Path(__file__).resolve().parents[3]
BINARY = ROOT / 'build' / 'st9_import'
SOURCE = ROOT / 'bench' / 'st9_import.mojo'
BOOL_INT = ROOT / '.cache' / 'opentheory' / 'bool-int-1.18' / 'bool-int.art'
SOURCE_TAG = 'HOL Light|bool-int-1.18|bool-1.37|bool-int'


def build():
    inputs = [SOURCE, *(p for p in (ROOT / 'build').glob('*.mojoc') if p.exists())]
    if BINARY.exists() and all(BINARY.stat().st_mtime >= p.stat().st_mtime for p in inputs):
        return None
    r = subprocess.run(['mojo', 'build', '--Werror', '-I', 'build', '-I', 'tests', str(SOURCE), '-o', str(BINARY)],
                       cwd=ROOT, capture_output=True, text=True)
    return None if r.returncode == 0 else r.stdout + r.stderr


def run(*args):
    r = subprocess.run([str(BINARY), *map(str, args)], cwd=ROOT, capture_output=True, text=True, timeout=1800)
    return r.returncode, r.stdout + r.stderr


def lines(out, tag):
    return [l.split() for l in out.splitlines() if l.startswith(tag + ' ')]


class St9ImportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(ROOT / 'scripts'))
        from store import fixtures
        fixtures.require([str(Path(__file__).relative_to(ROOT))], ROOT)
        error = build()
        if error:
            raise AssertionError(error)

    def test_import(self):
        with tempfile.TemporaryDirectory(prefix='st9_import.') as scratch:
            lib = Path(scratch) / 'bool-int'
            code, out = run('--convert', '--out', lib, '--profile', 'classical', '--sub-bytes', 65536,
                            '--source', SOURCE_TAG, BOOL_INT)
            self.assertEqual(code, 0, out)
            code, listing = run('--list', lib)
            self.assertEqual(code, 0, listing)
            parts = lines(listing, 'PART')
            self.assertEqual(len(parts), 3, listing)
            stmts = [s for s in lines(listing, 'STMT') if s[3] != 'profile']
            self.assertEqual(len(stmts), 82, 'bool-int provides 82 theorems')
            early = next(s[1] for s in stmts if s[3] == '0')
            late = [s[1] for s in stmts if s[3] == '2'][-1]
            for sid, want in ((early, 1), (late, 3)):
                code, out = run('--import', lib, 'classical', '--workers', 4, '--prefix', '--sid', sid)
                self.assertEqual(code, 0, out)
                loaded = lines(out, 'LOADED')[0]
                self.assertEqual(int(loaded[1]), want, 'the prefix the statement needs: ' + out)
                self.assertTrue(lines(out, 'RESOLVED') and lines(out, 'RESOLVED')[0][1] == sid, out)
                self.assertTrue(any(l[1] == 'deductAntisym' for l in lines(out, 'NEW')), out)
                self.assertEqual(lines(out, 'CHECKED')[0][2:4], ['rows;', '0'], out)
                self.assertEqual(lines(out, 'PEAK_RSS')[0][0], 'PEAK_RSS', out)

    def test_import_indexed(self):
        # The statement-only import (I2) through the version's declaration index: each theorem reads only the partitions
        # of its declaration closure, never the prefix, and the new theorem from it checks.
        with tempfile.TemporaryDirectory(prefix='st9_import_indexed.') as scratch:
            lib = Path(scratch) / 'bool-int'
            code, out = run('--convert', '--out', lib, '--profile', 'classical', '--sub-bytes', 65536,
                            '--source', SOURCE_TAG, BOOL_INT)
            self.assertEqual(code, 0, out)
            code, listing = run('--list', lib)
            stmts = [s for s in lines(listing, 'STMT') if s[3] != 'profile']
            late = [s[1] for s in stmts if s[3] == '2'][-1]
            early = next(s[1] for s in stmts if s[3] == '0')
            for sid in (early, late):
                code, out = run('--import', lib, 'classical', '--sid', sid)
                self.assertEqual(code, 0, out)
                imported = lines(out, 'IMPORTED')
                self.assertTrue(imported, 'the statement-only import: ' + out)
                self.assertEqual(imported[0][6], '1', 'one partition read, not the prefix: ' + out)
                self.assertEqual(lines(out, 'RESOLVED')[0][1], sid, out)
                self.assertEqual(lines(out, 'CHECKED')[0][2:4], ['rows;', '0'], out)
            # The prefix loader on demand, for comparison: the late theorem needs all three partitions.
            code, out = run('--import', lib, 'classical', '--prefix', '--sid', late)
            self.assertEqual(code, 0, out)
            self.assertEqual(lines(out, 'LOADED')[0][1], '3', out)

    def test_import_profile_only(self):
        # A current library can have an empty declaration index. It still uses
        # statement-only import unless the caller explicitly requests a prefix.
        with tempfile.TemporaryDirectory(prefix='st9_import_profile.') as scratch:
            lib = Path(scratch) / 'profile'
            article = Path(scratch) / 'empty.art'
            article.write_text('6\nversion\n')
            code, out = run('--convert', '--out', lib, '--profile', 'classical',
                            '--source', 'Test|empty-1|test|empty', article)
            self.assertEqual(code, 0, out)
            code, listing = run('--list', lib)
            self.assertEqual(code, 0, listing)
            statements = lines(listing, 'STMT')
            self.assertTrue(statements, listing)
            self.assertTrue(all(s[3] == 'profile' for s in statements), listing)
            sid = statements[0][1]
            code, out = run('--import', lib, 'classical', '--sid', sid)
            self.assertEqual(code, 0, out)
            self.assertEqual(lines(out, 'IMPORTED')[0][1:7],
                             ['0', 'declarations', 'of', '0', 'from', '0'], out)
            self.assertFalse(lines(out, 'LOADED'), out)
            self.assertEqual(lines(out, 'RESOLVED')[0][1:3], [sid, 'profile'], out)



if __name__ == '__main__':
    unittest.main()
