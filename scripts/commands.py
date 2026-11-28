"""Command streams, process-tree timeouts, shared deadlines, and CPU budgets."""
import os
from pathlib import Path
import signal
import subprocess
import time
from typing import NamedTuple

from packages import ROOT


class Result(NamedTuple):
    """Exit status (None on timeout), separate streams, and elapsed seconds."""
    returncode: int | None
    stdout: str
    seconds: float
    stderr: str = ''

    @property
    def output(self):
        """Combined diagnostics for consumers that do not compare stdout."""
        return self.stdout + self.stderr

    def report(self):
        """The common JSON report format, retaining partial timeout output."""
        return dict(returncode=self.returncode, stdout=self.stdout, stderr=self.stderr, seconds=self.seconds)


class Deadline:
    """One monotonic deadline shared by compilation and execution."""
    def __init__(self, seconds, elapsed=0.0):
        self.end = time.monotonic() + max(0.0, seconds - elapsed)

    def constrain(self, seconds):
        """Also respect a measured stage budget (useful to callers with stage results)."""
        self.end = min(self.end, time.monotonic() + max(0.0, seconds))

    def remaining(self):
        return max(0.0, self.end - time.monotonic())


def run(cmd, timeout=None, cwd=ROOT, *, env=None):
    """Capture streams; kill the launched process group on timeout and bound pipe cleanup."""
    seconds = timeout.remaining() if isinstance(timeout, Deadline) else timeout
    if seconds is not None and seconds <= 0:
        return Result(None, '', 0.0)
    start = time.monotonic()
    try:
        proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                text=True, errors='replace', start_new_session=True,
                                env=None if env is None else {**os.environ, **env})
    except OSError as error:
        return Result(127, '', time.monotonic() - start, str(error))
    try:
        stdout, stderr = proc.communicate(timeout=seconds)
        code = proc.returncode
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass  # The group exited between the deadline and the signal.
        try:
            stdout, stderr = proc.communicate(timeout=0.2)
        except subprocess.TimeoutExpired as expired:
            # A child may deliberately detach into a new session while keeping
            # the pipes open. Do not let it defeat its parent's deadline.
            decode = lambda value: value.decode(errors='replace') if isinstance(value, bytes) else value or ''
            stdout, stderr = decode(expired.stdout), decode(expired.stderr)
            proc.stdout.close()
            proc.stderr.close()
            try:
                proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                pass  # Killed already; a large compiler can take long to exit. Report the timeout.
        code = None
    return Result(code, stdout, time.monotonic() - start, stderr)


def cpu_jobs(cgroup=Path('/sys/fs/cgroup')):
    """Conservative worker count bounded by affinity and cgroup CPU quotas.

    Inspect the mounted root and this process's cgroup ancestors; container
    mounts may already expose its cgroup as the filesystem root. Support
    both cgroup v2's cpu.max and v1's cpu controller files.
    """
    counts = [os.cpu_count() or 1]
    try:
        counts.append(len(os.sched_getaffinity(0)))
    except (AttributeError, OSError):
        pass
    directories = {cgroup, cgroup / 'cpu', cgroup / 'cpu,cpuacct'}
    try:
        for line in Path('/proc/self/cgroup').read_text().splitlines():
            _, controllers, relative = line.split(':', 2)
            bases = [cgroup] if not controllers else [cgroup / 'cpu', cgroup / 'cpu,cpuacct'] if 'cpu' in controllers.split(',') else []
            for base in bases:
                # Reject namespace paths such as /../../docker.slice/... .
                parts = Path(relative).parts[1:]
                if '..' in parts:
                    continue
                for end in range(len(parts) + 1):
                    directories.add(base.joinpath(*parts[:end]))
    except (OSError, ValueError):
        pass
    for directory in directories:
        try:
            quota, period = (directory / 'cpu.max').read_text().split()
            if quota != 'max':
                counts.append(max(1, int(quota) // int(period)))
        except (OSError, ValueError, ZeroDivisionError):
            pass
        try:
            quota = int((directory / 'cpu.cfs_quota_us').read_text())
            period = int((directory / 'cpu.cfs_period_us').read_text())
            if quota > 0:
                counts.append(max(1, quota // period))
        except (OSError, ValueError, ZeroDivisionError):
            pass
    return max(1, min(counts))
