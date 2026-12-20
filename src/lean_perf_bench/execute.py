"""Run one command under BenchExec's RunExecutor, with perf stat inside.

RunExecutor (Beyer, Löwe and Wendler, STTT 2019) pins the run to its cores,
puts it in its own cgroup, and reports CPU time, wall time, peak memory and
the cgroup's CPU pressure (the time some task waited for a CPU, a per-run
signal of neighbour noise). perf stat counts the user-space events; for a program whose window is
`search`, perf starts with its counters off (`--delay=-1`) and the program
switches them on and off around its timed search through two FIFOs
(`--control=fifo:CTL,ACK`, perf-stat(1)), so counters and time cover the
same window.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Generator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Protocol

from lean_perf_bench.parse import pairs, perf_csv

STANDARD = [
    "instructions:u",
    "cycles:u",
    "cache-misses:u",
    "L1-dcache-load-misses:u",
]
MLP = ["cycles:u", "instructions:u", "r5f:u", "r100005f:u"]
SLOTS = ["r76:u", "rc1:u", "r7aa:u", "r1000001a0:u"]
STALLS = ["r76:u", "r100001ea0:u", "r2d6:u", "ra2d6:u"]
EVENTS = {
    "standard": STANDARD,
    "mlp": MLP,
    "slots": SLOTS,
    "stalls": STALLS,
    "self": [],
    "none": [],
}

KEPT = ("PATH", "HOME", "LANG")

CONTROL_DIR = "/var/tmp"


@dataclass(frozen=True)
class Outcome:
    exitcode: int
    output: dict[str, str]
    counters: dict[str, float]
    executor: dict[str, float | str]


class Executor(Protocol):
    def __call__(
        self,
        argv: list[str],
        *,
        cores: list[int],
        env: dict[str, str],
        events: str,
        window: str,
    ) -> Outcome: ...


METRIC_GROUPS = {"pipeline": ["PipelineL1", "PipelineL2"]}


def uses_perf(events: str) -> bool:
    return events in METRIC_GROUPS or bool(EVENTS.get(events))


@contextmanager
def control(events: str, window: str) -> Generator[Path | None]:
    """The directory of perf's two control FIFOs, held open while the run lasts.

    perf opens the acknowledgement FIFO for writing at start, which blocks
    until it has a reader; holding both ends here (as perf-stat(1)'s example
    does with `exec {fd}<>fifo`) means neither side ever blocks on open.
    The directory is under CONTROL_DIR, outside the /tmp, /home and /run the
    container hides, so perf and the program inside it see the same FIFOs.
    None when the run has no perf events or counts its whole process.
    """
    if not uses_perf(events) or window != "search":
        yield None
        return
    with tempfile.TemporaryDirectory(dir=CONTROL_DIR) as tmp:
        d = Path(tmp)
        fds = []
        try:
            for name in ("ctl", "ack"):
                os.mkfifo(d / name)
                fds.append(os.open(d / name, os.O_RDWR | os.O_NONBLOCK))
            yield d
        finally:
            for fd in fds:
                os.close(fd)


def control_env(d: Path | None) -> dict[str, str]:
    return {} if d is None else {"LPB_PERF_CTL": str(d / "ctl"), "LPB_PERF_ACK": str(d / "ack")}


def perf_argv(argv: list[str], events: str, fifos: Path | None = None) -> list[str]:
    if not uses_perf(events):
        return argv
    perf = shutil.which("perf") or "perf"
    stat = [perf, "stat", "-x,", "--no-big-num"]
    if fifos is not None:
        stat += ["--delay=-1", f"--control=fifo:{fifos / 'ctl'},{fifos / 'ack'}"]
    if events in METRIC_GROUPS:
        return [*stat, "-M", ",".join(METRIC_GROUPS[events]), "--", *argv]
    return [*stat, "-e", ",".join(EVENTS[events]), "--", *argv]


def split(text: str, events: str) -> tuple[dict[str, str], dict[str, float]]:
    output = pairs(text)
    if events == "self":
        counters = {}
        for k, v in output.items():
            try:
                counters[k] = float(v)
            except ValueError:
                continue
        return output, counters
    return output, perf_csv(text)


def worker_argv() -> list[str]:
    """The worker's command: in its own delegated systemd scope on Linux.

    RunExecutor needs a cgroup v2 subtree it may write and that holds no
    other process; a transient scope with Delegate=yes, holding only the
    worker, is that.
    """
    argv = [sys.executable, "-m", "lean_perf_bench.worker"]
    if sys.platform != "linux":
        return argv
    return [
        "systemd-run",
        "--quiet",
        "--scope",
        "--slice=benchexec",
        "-p",
        "Delegate=yes",
        "--",
        *argv,
    ]


class Runexec:
    """The real executor: RunExecutor in a read-only container.

    RunExecutor clones its child, and a clone from a process that already
    runs threads (numpy's and Polars' pools) can hang the child (BenchExec
    issue 656). So the executor lives in a worker process that imports
    nothing but BenchExec, and this class talks to it in JSON lines.
    """

    def __init__(self) -> None:
        self.worker = subprocess.Popen(
            worker_argv(),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )

    def __call__(
        self,
        argv: list[str],
        *,
        cores: list[int],
        env: dict[str, str],
        events: str,
        window: str,
    ) -> Outcome:
        assert self.worker.stdin is not None
        assert self.worker.stdout is not None
        request = {"argv": argv, "cores": cores, "env": env, "events": events, "window": window}
        self.worker.stdin.write(json.dumps(request) + "\n")
        self.worker.stdin.flush()
        line = self.worker.stdout.readline()
        if not line:
            raise RuntimeError("the runexec worker exited")
        reply = json.loads(line)
        return Outcome(reply["exitcode"], reply["output"], reply["counters"], reply["executor"])


def runexec_once(
    executor: Any, argv: list[str], cores: list[int], env: dict[str, str], events: str, window: str
) -> Outcome:
    """One run in the worker process; `executor` is a RunExecutor."""
    with tempfile.TemporaryDirectory() as tmp, control(events, window) as fifos:
        log = Path(tmp) / "output.log"
        result = executor.execute_run(
            perf_argv(argv, events, fifos),
            str(log),
            cores=cores,
            environments={"keepEnv": dict.fromkeys(KEPT, ""), "newEnv": env | control_env(fifos)},
            workingDir=os.getcwd(),
            write_header=False,
        )
        text = log.read_text()
    output, counters = split(text, events)
    code = result.get("exitcode")
    exitcode = code.value if code is not None and code.value is not None else -1
    measured: dict[str, float | str] = {}
    for key in ("walltime", "cputime", "memory", "pressure-cpu-some", "terminationreason"):
        if key in result:
            v = result[key]
            measured[key] = v if isinstance(v, str) else float(v)
    return Outcome(exitcode, output, counters, measured)


class Plain:
    """No isolation: for a machine without delegated cgroups, and for tests.

    Records wall time only; docs/protocol.md names this as a threat to validity.
    """

    def __call__(
        self,
        argv: list[str],
        *,
        cores: list[int],
        env: dict[str, str],
        events: str,
        window: str,
    ) -> Outcome:
        import time

        with control(events, window) as fifos:
            t0 = time.perf_counter()
            p = subprocess.run(
                perf_argv(argv, events, fifos),
                env={**{k: os.environ[k] for k in KEPT if k in os.environ}, **env}
                | control_env(fifos),
                capture_output=True,
                text=True,
                check=False,
            )
            wall = time.perf_counter() - t0
        output, counters = split(p.stdout + p.stderr, events)
        return Outcome(p.returncode, output, counters, {"walltime": wall})
