"""Wait for an idle machine before each round, and record what was seen.

A run's own cgroup shows CPU waiting inside it (`pressure-cpu-some`) but not
another process on another core sharing the last-level cache and memory
bandwidth. So before each round the harness samples the whole machine for a
second: CPU busy and steal summed over all CPUs (/proc/stat), the 1-minute
load average, and every process that used more than 2 percent of a core in
that second (/proc/<pid>/stat). The round starts only when the machine is
busy less than `IDLE_BUSY` cores and no foreign process is listed. One lock
file keeps two harness runs from overlapping.

macOS has no /proc: there the sample reads each process's CPU time from
`ps` at both ends of a two-second window. A Mac always runs some system
services and UI renderers that a user cannot stop, so its gate is looser and
stated apart (`MAC_BUSY`, `MAC_PROC`): the machine busy less than two cores
in all, and no other process above half a core. Every process above that
floor is recorded with the round either way.
"""

from __future__ import annotations

import fcntl
import os
import subprocess
import sys
import time
from collections.abc import Callable, Generator
from contextlib import contextmanager
from datetime import UTC, datetime
from pathlib import Path

from lean_perf_bench.models import IdleCheck

PROC = Path("/proc")
IDLE_BUSY = 0.10
PROC_BUSY = 0.02
WINDOW = 1.0
MAC_BUSY = 2.0
MAC_PROC = 0.5
MAC_WINDOW = 2.0
LOCK = Path(os.environ.get("XDG_RUNTIME_DIR", "/tmp")) / "lean-perf-bench.lock"


def cpu_totals(stat: str) -> tuple[int, int, int]:
    """(busy, steal, total) jiffies from the aggregate `cpu` line of /proc/stat."""
    f = [int(x) for x in stat.splitlines()[0].split()[1:]]
    idle = f[3] + (f[4] if len(f) > 4 else 0)
    steal = f[7] if len(f) > 7 else 0
    total = sum(f[:8])
    return total - idle - steal, steal, total


def proc_ticks(stat: str) -> tuple[str, int]:
    """(command, utime + stime) from one /proc/<pid>/stat line."""
    comm = stat[stat.index("(") + 1 : stat.rindex(")")]
    rest = stat[stat.rindex(")") + 2 :].split()
    return comm, int(rest[11]) + int(rest[12])


def ps_seconds(field: str) -> float:
    """Seconds from a `ps` CPU-time field: [[dd-]hh:]mm:ss.ss."""
    days, _, clock = field.rpartition("-")
    total = 0.0
    for part in clock.split(":"):
        total = total * 60 + float(part)
    return total + (int(days) * 86400 if days else 0)


def ps_processes(text: str, skip: set[int]) -> dict[int, tuple[str, int]]:
    """(command, CPU time in hundredths of a second) for each line of `ps -Ao pid=,time=,comm=`."""
    seen = {}
    for line in text.splitlines():
        fields = line.split(None, 2)
        if len(fields) < 3 or not fields[0].isdigit() or int(fields[0]) in skip:
            continue
        seen[int(fields[0])] = (Path(fields[2]).name, round(ps_seconds(fields[1]) * 100))
    return seen


def busy_processes(
    before: dict[int, tuple[str, int]],
    after: dict[int, tuple[str, int]],
    seconds: float,
    hz: int,
    floor: float = PROC_BUSY,
) -> list[str]:
    out = []
    for pid, (comm, t) in after.items():
        used = (t - before.get(pid, (comm, 0))[1]) / hz / seconds
        if used > floor:
            out.append(f"{pid} {comm} {used:.2f}")
    return sorted(out)


def _processes(skip: set[int]) -> dict[int, tuple[str, int]]:
    seen = {}
    for d in PROC.iterdir():
        if d.name.isdigit() and int(d.name) not in skip:
            try:
                seen[int(d.name)] = proc_ticks((d / "stat").read_text())
            except OSError, ValueError:
                continue
    return seen


def sample(skip: set[int], seconds: float = WINDOW) -> IdleCheck:
    hz = os.sysconf("SC_CLK_TCK")
    b0, s0, t0 = cpu_totals((PROC / "stat").read_text())
    p0 = _processes(skip)
    time.sleep(seconds)
    b1, s1, t1 = cpu_totals((PROC / "stat").read_text())
    p1 = _processes(skip)
    elapsed = (t1 - t0) / hz / (os.cpu_count() or 1)
    span = elapsed or seconds
    return IdleCheck(
        time=datetime.now(UTC).isoformat(timespec="seconds"),
        load1=os.getloadavg()[0],
        busy=(b1 - b0) / hz / span,
        steal=(s1 - s0) / hz / span,
        processes=busy_processes(p0, p1, span, hz),
    )


def _ps(skip: set[int]) -> dict[int, tuple[str, int]]:
    text = subprocess.run(
        ["ps", "-Ao", "pid=,time=,comm="], capture_output=True, text=True, check=True
    ).stdout
    return ps_processes(text, skip)


def sample_mac(skip: set[int], seconds: float = MAC_WINDOW) -> IdleCheck:
    p0 = _ps(skip)
    time.sleep(seconds)
    p1 = _ps(skip)
    busy = sum((t - p0.get(pid, (c, 0))[1]) / 100 / seconds for pid, (c, t) in p1.items())
    return IdleCheck(
        time=datetime.now(UTC).isoformat(timespec="seconds"),
        load1=os.getloadavg()[0],
        busy=busy,
        processes=busy_processes(p0, p1, seconds, 100, MAC_PROC),
    )


def wait_idle(timeout: float, log: Callable[[str], None] = print) -> IdleCheck:
    """Sample until the machine is idle; raise SystemExit after `timeout` seconds."""
    mac = sys.platform == "darwin"
    if not mac and not (PROC / "stat").exists():
        return IdleCheck(time=datetime.now(UTC).isoformat(timespec="seconds"), checked=False)
    skip = {os.getpid(), os.getppid()}
    limit = MAC_BUSY if mac else IDLE_BUSY
    deadline = time.monotonic() + timeout
    while True:
        s = sample_mac(skip) if mac else sample(skip)
        if s.busy < limit and not s.processes:
            return s
        if time.monotonic() > deadline:
            raise SystemExit(
                f"machine not idle after {timeout:.0f}s: busy {s.busy:.2f} cores, {s.processes}"
            )
        log(f"waiting for an idle machine: busy {s.busy:.2f} cores, {s.processes}")
        time.sleep(5)


@contextmanager
def exclusive(path: Path = LOCK) -> Generator[None]:
    """Hold the harness lock; refuse if another harness run holds it."""
    with path.open("w") as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit(f"another lean-perf-bench run holds {path}") from None
        yield
