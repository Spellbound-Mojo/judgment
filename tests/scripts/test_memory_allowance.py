"""Allowance qualification rejects host-size and sampled-RSS substitutes."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts' / 'store'))
from memory_allowance import DEFAULT_ALLOWANCE, finish_status, inspect_allowance, storage_filesystem


class AllowanceTests(unittest.TestCase):
    def test_spill_mount_uses_most_specific_path_and_resolves_symlinks(self):
        with tempfile.TemporaryDirectory(prefix='allowance mount ') as directory:
            root = Path(directory).resolve()
            disk = root / 'disk'
            ram = root / 'ram'
            disk.mkdir()
            ram.mkdir()
            link = root / 'link'
            link.symlink_to(ram, target_is_directory=True)
            escaped = str(ram).replace(' ', '\\040')
            mounts = f'1 0 0:1 / / rw - overlay overlay rw\n2 1 0:2 / {escaped} rw - tmpfs none rw\n'
            self.assertEqual(storage_filesystem(disk, mounts)['filesystem'], 'overlay')
            for path in [ram, link]:
                with self.subTest(path=path), self.assertRaises(ValueError):
                    storage_filesystem(path, mounts)
            ram.rmdir()
            with self.assertRaises(FileNotFoundError):
                storage_filesystem(link, mounts)

    def make_group(self, root):
        for name, value in {'memory.max': str(DEFAULT_ALLOWANCE), 'memory.swap.max': '0',
                            'cgroup.procs': '17', 'memory.peak': '65536',
                            'memory.events': 'low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\n'}.items():
            (root / name).write_text(value)

    def test_default_is_six_gib_not_host_memory(self):
        self.assertEqual(DEFAULT_ALLOWANCE, 6442450944)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_group(root)
            result = inspect_allowance(root, DEFAULT_ALLOWANCE, 17)
            self.assertTrue(result['includes_charged_filesystem_cache'])
            for limit in ['max', str(32 * 1024**3), str(3 * 1024**3)]:
                (root / 'memory.max').write_text(limit)
                with self.subTest(limit=limit), self.assertRaises(ValueError):
                    inspect_allowance(root, DEFAULT_ALLOWANCE, 17)

    def test_reject_swapping_shared_or_preused_group(self):
        cases = [('memory.swap.max', 'max'), ('memory.swap.max', '1'),
                 ('cgroup.procs', '17\n23'), ('cgroup.procs', '23'),
                 ('memory.events', 'oom_kill 1'),
                 ('memory.peak', str(DEFAULT_ALLOWANCE + 1))]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, value in cases:
                self.make_group(root)
                (root / name).write_text(value)
                with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                    inspect_allowance(root, DEFAULT_ALLOWANCE, 17)

    def test_peak_includes_cache_and_oom_is_not_success(self):
        base = {'peak_bytes': DEFAULT_ALLOWANCE, 'swap_current_bytes': 0, 'events': {}}
        self.assertEqual(finish_status(0, False, False, base, DEFAULT_ALLOWANCE), 'memory-run-passed')
        for change in [{'peak_bytes': DEFAULT_ALLOWANCE + 1}, {'swap_current_bytes': 1},
                       {'events': {'oom': 1}}, {'events': {'oom_kill': 1}}]:
            with self.subTest(change=change):
                self.assertNotEqual(finish_status(0, False, False, base | change, DEFAULT_ALLOWANCE),
                                    'memory-run-passed')
        for code, timeout, leaked in [(1, False, False), (0, True, False), (0, False, True)]:
            self.assertNotEqual(finish_status(code, timeout, leaked, base, DEFAULT_ALLOWANCE),
                                'memory-run-passed')


if __name__ == '__main__':
    unittest.main()
