"""Real child processes exercise stream preservation and deadline cleanup."""
from pathlib import Path
import os
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from commands import Deadline, cpu_jobs, run


class CommandsTests(unittest.TestCase):
    def test_separate_streams_and_nonzero_exit(self):
        result = run([sys.executable, '-c', 'import sys; print("out"); print("err", file=sys.stderr); sys.exit(7)'])
        self.assertEqual((result.returncode, result.stdout, result.stderr), (7, 'out\n', 'err\n'))
        self.assertEqual(result.output, 'out\nerr\n')

    def test_timeout_preserves_partial_streams_and_kills_descendants(self):
        with tempfile.TemporaryDirectory() as folder:
            marker = Path(folder) / 'survived'
            child = f'import time; from pathlib import Path; time.sleep(1); Path({str(marker)!r}).touch()'
            code = f'import subprocess,sys,time; subprocess.Popen([sys.executable,"-c",{child!r}]); print("ready", flush=True); print("error", file=sys.stderr, flush=True); time.sleep(20)'
            result = run([sys.executable, '-c', code], 0.3)
            self.assertIsNone(result.returncode)
            self.assertEqual((result.stdout, result.stderr), ('ready\n', 'error\n'))
            time.sleep(1)
            self.assertFalse(marker.exists())

    def test_detached_child_cannot_keep_timeout_pipes_open(self):
        import signal
        child = 'import time; time.sleep(10)'
        code = f'import subprocess,sys,time; p=subprocess.Popen([sys.executable,"-c",{child!r}], start_new_session=True); print(p.pid, flush=True); time.sleep(20)'
        start = time.monotonic()
        # Allow interpreter startup under concurrent compiler load; the child
        # holds the pipe for 10 seconds, well beyond this bounded deadline.
        result = run([sys.executable, '-c', code], 2)
        try:
            self.assertIsNone(result.returncode)
            self.assertLess(time.monotonic() - start, 4)
            self.assertTrue(result.stdout.strip().isdigit())
        finally:
            if result.stdout.strip().isdigit():
                os.kill(int(result.stdout.strip()), signal.SIGKILL)

    def test_slow_exit_after_kill_still_reports_the_timeout(self):
        import signal
        import subprocess
        original = subprocess.Popen.wait
        def slow(process, timeout=None):
            if timeout is not None:
                raise subprocess.TimeoutExpired(process.args, timeout)
            return original(process)
        child = 'import time; time.sleep(10)'
        code = f'import subprocess,sys,time; p=subprocess.Popen([sys.executable,"-c",{child!r}], start_new_session=True); print(p.pid, flush=True); time.sleep(20)'
        with patch.object(subprocess.Popen, 'wait', slow):
            result = run([sys.executable, '-c', code], 2)
        try:
            self.assertIsNone(result.returncode)
            self.assertTrue(result.stdout.strip().isdigit())
        finally:
            if result.stdout.strip().isdigit():
                os.kill(int(result.stdout.strip()), signal.SIGKILL)

    def test_shared_deadline_stops_the_next_command(self):
        deadline = Deadline(0.15)
        first = run([sys.executable, '-c', 'import time; time.sleep(0.4)'], deadline)
        self.assertIsNone(first.returncode)
        second = run([sys.executable, '-c', 'print("must not start")'], deadline)
        self.assertIsNone(second.returncode)
        self.assertEqual(second.output, '')

    def test_missing_executable_is_a_diagnostic(self):
        result = run(['/this-command-does-not-exist'])
        self.assertEqual(result.returncode, 127)
        self.assertIn('this-command-does-not-exist', result.stderr)

    def test_quota_and_affinity_both_limit_workers(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / 'cpu.max').write_text('250000 100000\n')
            with patch('commands.os.sched_getaffinity', return_value={0, 1, 2, 3, 4, 5}, create=True), patch('commands.os.cpu_count', return_value=64):
                self.assertEqual(cpu_jobs(root), 2)
                (root / 'cpu.max').write_text('max 100000\n')
                self.assertEqual(cpu_jobs(root), 6)
                (root / 'cpu.max').write_text('10000 100000\n')
                self.assertEqual(cpu_jobs(root), 1)


if __name__ == '__main__':
    unittest.main()
