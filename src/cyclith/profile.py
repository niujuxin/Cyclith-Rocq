"""Opt-in Linux measurements for the CLI and generated clients."""

import os
import re
import resource
import signal
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, TimeoutError
from pathlib import Path


def phase(name, started, rss=None):
    if os.environ.get('CYCLITH_PROFILE') != '1':
        return
    if rss is None:
        rss = max(resource.getrusage(who).ru_maxrss for who in
                  (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    print(f'CYCLITH_PHASE {name} {time.monotonic() - started:.3f} s {rss} KiB',
          file=sys.stderr, flush=True)


def commands(log, source, initial):
    """Attribute -time rows to source sections in the *same* compilation.

    Each section reports the process RSS high-water through that section,
    not an estimate based on the change in heap size.
    """
    markers = iter(re.finditer(rb'(?m)^\(\* CYCLITH_PHASE (\w+) \*\)', source))
    marker = next(markers, None)
    current = initial
    totals = {}
    for offset, seconds, rss in re.findall(r'^Chars (\d+) .*? ([\d.]+) secs .*?\s+RSS=(\d+)$',
                                            log, re.M):
        while marker and marker.start() <= int(offset):
            current = marker[1].decode('ascii')
            marker = next(markers, None)
        elapsed, peak = totals.get(current, (0, 0))
        totals[current] = elapsed + float(seconds), max(peak, int(rss))
    for name, (elapsed, peak) in totals.items():
        print(f'CYCLITH_PHASE {name} {elapsed:.3f} s {peak} KiB', file=sys.stderr)


def record(proc, stream):
    status = Path(f'/proc/{proc.pid}/status')
    high = 0
    for line in proc.stdout:
        if line.startswith(b'Chars '):
            try:
                match = re.search(rb'VmHWM:\s+(\d+)', status.read_bytes())
                if match:
                    high = max(high, int(match[1]))
            except (FileNotFoundError, ProcessLookupError):
                pass
            line = line.rstrip() + f' RSS={high}\n'.encode()
        stream.write(line)
        stream.flush()


def measure(command, output, timeout, *, budget=None, trace=None, cwd=None, env=None):
    """Collect a fresh per-child peak rather than cumulative RUSAGE_CHILDREN."""
    def wait():
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
        return usage.ru_maxrss

    if trace is not None:
        command = [*command[:2], '-time', *command[2:]]
    with subprocess.Popen(command, stdout=subprocess.PIPE if trace is not None else output,
                          stderr=subprocess.STDOUT, preexec_fn=budget, cwd=cwd, env=env,
                          start_new_session=True) as proc, \
            ThreadPoolExecutor(2) as pool:
        reader = pool.submit(record, proc, output) if trace is not None else None
        waiter = pool.submit(wait)
        try:
            rss = waiter.result(timeout=timeout)
        except TimeoutError:
            os.killpg(proc.pid, signal.SIGKILL)
            raise subprocess.TimeoutExpired(command, timeout) from None
        if reader:
            reader.result()
        return proc.returncode, rss
