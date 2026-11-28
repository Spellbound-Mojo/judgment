"""Measure one workload inside a fresh cgroup with an enforced RAM allowance.

Run this as the initial process of a dedicated cgroup-v2 container. The default
allowance is 6 GiB, independent of host RAM. This runner qualifies enforcement
and records memory; the workload must separately prove its live DAG exceeds the
allowance. It never substitutes RSS polling for a kernel-enforced ceiling.
"""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

DEFAULT_ALLOWANCE = 6 * 1024**3
CGROUP = Path('/sys/fs/cgroup')


def counters(path):
    return {key: int(value) for key, value in
            (line.split() for line in path.read_text().splitlines())}


def processes(root):
    return {int(pid) for pid in (root / 'cgroup.procs').read_text().split()}


def storage_filesystem(directory, mountinfo):
    """Identify the actual mount, rejecting RAM-backed spill destinations."""
    directory = directory.resolve(strict=True)
    if not directory.is_dir():
        raise ValueError('spill storage must be an existing directory')
    candidates = []
    for line in mountinfo.splitlines():
        fields = line.split()
        separator = fields.index('-')
        mountpoint = fields[4]
        for escaped, char in [('\\040', ' '), ('\\011', '\t'), ('\\012', '\n'), ('\\134', '\\')]:
            mountpoint = mountpoint.replace(escaped, char)
        mount = Path(mountpoint)
        if directory.is_relative_to(mount):
            candidates.append((len(mount.parts), str(mount), fields[separator + 1]))
    if not candidates:
        raise ValueError('cannot identify spill filesystem')
    _, mount, kind = max(candidates)
    if kind in {'tmpfs', 'ramfs', 'devtmpfs', 'hugetlbfs'}:
        raise ValueError(f'spill filesystem is RAM-backed: {kind} at {mount}')
    return {'directory': str(directory), 'mountpoint': mount, 'filesystem': kind}


def inspect_allowance(root, allowance, pid):
    """Refuse shared, unlimited, differently limited or swapping test groups."""
    if allowance <= 0:
        raise ValueError('RAM allowance must be positive')
    if (root / 'memory.max').read_text().strip() != str(allowance):
        raise ValueError('memory.max does not equal the requested RAM allowance')
    if (root / 'memory.swap.max').read_text().strip() != '0':
        raise ValueError('memory.swap.max must be zero for this RAM-only check')
    if processes(root) != {pid}:
        raise ValueError('the runner must be the only initial process in a fresh cgroup')
    if any(counters(root / 'memory.events').values()):
        raise ValueError('cgroup memory events predate the workload')
    if int((root / 'memory.peak').read_text()) > allowance:
        raise ValueError('cgroup memory peak already exceeds the allowance')
    return {'mechanism': 'cgroup-v2 memory.max', 'allowance_bytes': allowance,
            'swap_limit_bytes': 0, 'includes_charged_filesystem_cache': True}


def sample(root):
    stats = counters(root / 'memory.stat')
    rss = 0
    for pid in processes(root):
        try:
            for line in Path(f'/proc/{pid}/status').read_text().splitlines():
                if line.startswith('VmRSS:'):
                    rss += int(line.split()[1]) * 1024
        except FileNotFoundError:
            pass  # A worker may exit between the cgroup and status reads.
    return {'unix_time': time.time(), 'current_bytes': int((root / 'memory.current').read_text()),
            'peak_bytes': int((root / 'memory.peak').read_text()),
            'process_rss_sum_bytes': rss, 'anonymous_bytes': stats.get('anon', 0),
            'file_cache_bytes': stats.get('file', 0), 'kernel_bytes': stats.get('kernel', 0),
            'shmem_bytes': stats.get('shmem', 0),
            'swap_current_bytes': int((root / 'memory.swap.current').read_text()),
            'events': counters(root / 'memory.events')}


def finish_status(returncode, timed_out, leaked, final, allowance):
    """A hard ceiling alone does not make an OOM/restart workload successful."""
    if timed_out:
        return 'timed-out'
    if leaked:
        return 'leaked-workers'
    if final['events'].get('oom', 0) or final['events'].get('oom_kill', 0):
        return 'out-of-memory'
    if returncode != 0:
        return 'workload-failed'
    if final['peak_bytes'] > allowance or final['swap_current_bytes']:
        return 'allowance-exceeded'
    return 'memory-run-passed'


def kill_remaining(root, owner):
    # inspect_allowance established an initially private group. Descendants
    # remain in that group even when they detach from the workload's session.
    remaining = processes(root) - {owner}
    for pid in remaining:
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    return bool(remaining)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--allowance-bytes', type=int, default=DEFAULT_ALLOWANCE)
    parser.add_argument('--runtime-timeout', type=int, default=1200,
                        help='workload runtime limit in seconds (1..1200); compile before invoking this runner')
    parser.add_argument('--output', type=Path, required=True, help='new retained evidence directory')
    parser.add_argument('--storage-directory', type=Path,
                        help='required spill/data mount for a DAG run; refuses tmpfs/ramfs')
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if not command:
        parser.error('a workload command is required')
    if not 1 <= args.runtime_timeout <= 1200:
        parser.error('runtime timeout must be between 1 and 1200 seconds')
    args.output.mkdir(parents=True, exist_ok=False)
    report = {'schema': 1, 'command': command, 'allowance_bytes': args.allowance_bytes,
              'runtime_timeout_seconds': args.runtime_timeout, 'status': 'not-started',
              'out_of_core_dag_qualified': False}
    process = None
    owner = os.getpid()
    try:
        mount = [line.split() for line in Path('/proc/self/mountinfo').read_text().splitlines()
                 if ' - cgroup2 ' in line and line.split()[4] == str(CGROUP)]
        if len(mount) != 1 or Path('/proc/self/cgroup').read_text().strip() != '0::/':
            raise ValueError('run in a dedicated cgroup-v2 namespace with a private root')
        report['enforcement'] = inspect_allowance(CGROUP, args.allowance_bytes, owner)
        if args.storage_directory is not None:
            report['storage'] = storage_filesystem(args.storage_directory,
                                                  Path('/proc/self/mountinfo').read_text())
        env = dict(os.environ, JUDGMENT_RAM_ALLOWANCE_BYTES=str(args.allowance_bytes))
        with (args.output / 'stdout.log').open('w') as stdout, \
                (args.output / 'stderr.log').open('w') as stderr, \
                (args.output / 'memory.jsonl').open('w') as samples:
            first = sample(CGROUP)
            report['initial'] = first
            samples.write(json.dumps(first) + '\n')
            # Compilation is a separate uncapped phase. Start one monotonic
            # runtime clock here; wall-clock changes cannot extend this check.
            deadline = time.monotonic() + args.runtime_timeout
            report['runtime_start_unix'] = time.time()
            process = subprocess.Popen(command, stdout=stdout, stderr=stderr,
                                       env=env, start_new_session=True)
            timed_out = False
            while process.poll() is None:
                samples.write(json.dumps(sample(CGROUP)) + '\n')
                samples.flush()
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    timed_out = True
                    kill_remaining(CGROUP, owner)
                    break
                time.sleep(min(0.1, remaining))
            process.wait()
            leaked = kill_remaining(CGROUP, owner)
            final = sample(CGROUP)
            samples.write(json.dumps(final) + '\n')
            report.update(returncode=process.returncode, final=final,
                          status=finish_status(process.returncode, timed_out, leaked,
                                               final, args.allowance_bytes))
    except (OSError, ValueError, KeyboardInterrupt) as error:
        report.update(status='refused-or-interrupted', error=str(error))
    finally:
        if process is not None:
            kill_remaining(CGROUP, owner)
            process.wait()
        (args.output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'report': str(args.output / 'report.json')}))
    return 0 if report['status'] == 'memory-run-passed' else 1


if __name__ == '__main__':
    sys.exit(main())
