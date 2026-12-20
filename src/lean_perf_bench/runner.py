"""Run one experiment: RMIT rounds, each variant once per round."""

from __future__ import annotations

import os
from collections.abc import Callable
from datetime import UTC, datetime
from pathlib import Path
from typing import Literal

from lean_perf_bench.execute import Executor
from lean_perf_bench.idle import wait_idle
from lean_perf_bench.models import Experiment, IdleCheck, Machine, Result, Run
from lean_perf_bench.plan import orders


def cores_for(k: int) -> list[int]:
    """The last k CPUs: CPU 0 takes most interrupts on a cloud guest."""
    n = os.cpu_count() or k
    return list(range(n - k, n))


def run(
    name: str,
    experiment: Experiment,
    binaries: dict[str, Path],
    machine: Machine,
    executor: Executor,
    *,
    seed: int,
    rounds: int | None = None,
    idle: Callable[[], IdleCheck] | None = None,
    windows: dict[str, Literal["search", "process"]],
) -> Result:
    """Run the plan; before each round, `idle` waits for an idle machine (default wait_idle).

    windows maps each program to what its counters cover (Program.window).
    """
    gate = idle or (lambda: wait_idle(600))
    by_label = {v.label: v for v in experiment.variants}
    plan = orders(list(by_label), rounds or experiment.rounds, seed)
    started = datetime.now(UTC).isoformat(timespec="seconds")
    runs: list[Run] = []
    checks: list[IdleCheck] = []
    for i, order in enumerate(plan, start=1):
        checks.append(gate())
        for label in order:
            v = by_label[label]
            args = v.args if v.args is not None else experiment.args
            events = v.events or experiment.events
            env: dict[str, str] = {"PAD": "x" * v.pad} if v.pad else {}
            window = windows[v.program]
            o = executor(
                [str(binaries[v.program]), *args],
                cores=cores_for(v.cores),
                env=env,
                events=events,
                window=window,
            )
            print(
                f"round {i} {label}: exit {o.exitcode} {o.output.get('ns_per_state', '')}",
                flush=True,
            )
            runs.append(
                Run(
                    round=i,
                    label=label,
                    exitcode=o.exitcode,
                    output=o.output,
                    counters=o.counters,
                    executor=o.executor,
                    window=window,
                )
            )
    return Result(
        experiment=name,
        started=started,
        machine=machine,
        seed=seed,
        orders=plan,
        runs=runs,
        idle=checks,
    )
