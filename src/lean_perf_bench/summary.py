"""Per-run metrics and per-variant summaries of a Result."""

from __future__ import annotations

import polars as pl

from lean_perf_bench.execute import uses_perf
from lean_perf_bench.models import Experiment, Result, Run, Variant
from lean_perf_bench.stats import Estimate, median

COUNTER_NAMES = {
    "instructions": ("instructions:u", "instructions"),
    "cycles": ("cycles:u", "cycles"),
    "llc": ("cache-misses:u", "llc_misses"),
    "l1d": ("L1-dcache-load-misses:u", "l1d_misses"),
    "branch": ("branch-misses:u", "branch_misses"),
    "mab": ("r5f:u", "5f:0:0"),
    "mab_busy": ("r100005f:u", "5f:0:1"),
    "not_halted": ("r76:u",),
    "ret_ops": ("rc1:u",),
    "disp_ops": ("r7aa:u",),
    "fe_slots": ("r1000001a0:u",),
    "be_slots": ("r100001ea0:u",),
    "nr_not_complete": ("r2d6:u",),
    "nr_load": ("ra2d6:u",),
}
DISPATCH_WIDTH = 8
TIMERS = ("ns_per_state", "ns_per_iter", "ns_per_load")


def units(run: Run, variant: Variant, experiment: Experiment) -> float:
    """What one counter total is divided by: states, iterations or loads."""
    args = variant.args if variant.args is not None else experiment.args
    if experiment.per == "iter":
        if "iters" in run.output:
            return float(run.output["iters"])
        return float(args[0]) * float(args[2])
    if experiment.per == "load":
        return float(run.output.get("loads", "1"))
    return float(run.output.get("states", "nan"))


def counter(run: Run, name: str) -> float | None:
    for key in COUNTER_NAMES[name]:
        if key in run.counters:
            return run.counters[key]
    return None


def metrics(run: Run, variant: Variant, experiment: Experiment) -> dict[str, float | str | None]:
    n = units(run, variant, experiment)
    ns = next((float(run.output[k]) for k in TIMERS if k in run.output), None)
    if ns is None and "walltime" in run.executor:
        ns = float(run.executor["walltime"]) * 1e9 / n
    row: dict[str, float | str | None] = {"ns": ns}
    for name in COUNTER_NAMES:
        v = counter(run, name)
        row[name] = None if v is None else v / n
    ins, cyc = row["instructions"], row["cycles"]
    row["ipc"] = ins / cyc if isinstance(ins, float) and isinstance(cyc, float) and cyc else None
    mab, busy = counter(run, "mab"), counter(run, "mab_busy")
    row["mlp"] = mab / busy if mab is not None and busy else None
    row |= topdown(run)
    row["multiplexed"] = float(
        any(v < 100.0 for k, v in run.counters.items() if k.startswith("running:"))
    )
    for key in ("states", "transitions", "bytes"):
        row[key] = float(run.output[key]) if key in run.output else None
    row["cores"] = float(variant.cores)
    row["window"] = run.window
    row["perf"] = float(uses_perf(variant.events or experiment.events))
    row["counted"] = float(any(row[name] is not None for name in COUNTER_NAMES))
    row["pressure"] = (
        float(run.executor["pressure-cpu-some"]) if "pressure-cpu-some" in run.executor else None
    )
    return row


PERF_TOPDOWN = {
    "retiring": "retiring",
    "bad_spec": "bad_speculation",
    "frontend": "frontend_bound",
    "backend": "backend_bound",
    "backend_memory": "backend_bound_memory",
    "backend_cpu": "backend_bound_cpu",
}


def topdown(run: Run) -> dict[str, float | None]:
    """Shares of dispatch slots: perf's own PipelineL1 and PipelineL2 metrics when the run
    recorded them, else the amdzen5 formulas over raw counters, which older runs need."""
    if any(k.startswith("metric:") for k in run.counters):
        return {
            key: v / 100 if (v := run.counters.get(f"metric:{name}")) is not None else None
            for key, name in PERF_TOPDOWN.items()
        }
    c = {k: counter(run, k) for k in COUNTER_NAMES}
    out: dict[str, float | None] = dict.fromkeys(
        ("retiring", "bad_spec", "frontend", "backend", "backend_memory", "backend_cpu")
    )
    if not c["not_halted"]:
        return out
    slots = DISPATCH_WIDTH * c["not_halted"]
    if c["ret_ops"] is not None and c["disp_ops"] is not None and c["fe_slots"] is not None:
        out["retiring"] = c["ret_ops"] / slots
        out["bad_spec"] = (c["disp_ops"] - c["ret_ops"]) / slots
        out["frontend"] = c["fe_slots"] / slots
    if c["be_slots"] is not None and c["nr_load"] is not None and c["nr_not_complete"]:
        backend = c["be_slots"] / slots
        memory = backend * c["nr_load"] / c["nr_not_complete"]
        out |= {"backend": backend, "backend_memory": memory, "backend_cpu": backend - memory}
    return out


def frame(result: Result, experiment: Experiment) -> pl.DataFrame:
    by_label = {v.label: v for v in experiment.variants}
    rows = [
        {"round": r.round, "label": by_label[r.label].part_of or r.label, "exitcode": r.exitcode}
        | metrics(r, by_label[r.label], experiment)
        for r in result.runs
        if r.label in by_label
    ]
    return pl.DataFrame(rows, infer_schema_length=None)


def values(df: pl.DataFrame, label: str, metric: str) -> list[float]:
    return df.filter(pl.col("label") == label)[metric].drop_nulls().to_list()


def estimates(df: pl.DataFrame, labels: list[str], metric: str) -> dict[str, Estimate]:
    return {label: median(xs) for label in labels if (xs := values(df, label, metric))}


def table(df: pl.DataFrame, labels: list[str]) -> str:
    """A Markdown table: ns median, its 95% interval and range, then counters."""
    head = "| Variant | ns | 95% CI | range | Instructions | Cycles | IPC | LLC | L1D | MLP | Pressure s |"
    lines = [head, "|" + "---|" * 11]
    ns = estimates(df, labels, "ns")
    for label in labels:
        if label not in ns:
            continue
        e = ns[label]
        cells = [
            label,
            f"{e.median:,.1f}",
            f"{e.low:,.1f} to {e.high:,.1f}",
            f"{e.min:,.1f} to {e.max:,.1f}",
        ]
        for m in ("instructions", "cycles", "ipc", "llc", "l1d", "mlp", "pressure"):
            xs = values(df, label, m)
            cells.append(f"{median(xs).median:,.2f}" if xs else "")
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines)


def clock(calibration: pl.DataFrame | None) -> float | None:
    """The core's cycles per nanosecond, from a run that counts only its timed loop.

    The hierarchy experiment's pointer chases (membench) count exactly the
    loop they time, so their cycles over their time is the clock they ran at.
    """
    if calibration is None or "cycles" not in calibration.columns:
        return None
    ratios = (
        calibration.select(pl.col("cycles") / pl.col("ns")).to_series().drop_nulls().drop_nans()
    )
    top = ratios.max()
    return float(top) if isinstance(top, int | float) else None


def over_clock(df: pl.DataFrame, ghz: float, slack: float = 1.05) -> int:
    """Runs whose counters saw more cycles than their timed window can hold.

    A run on k cores has at most k times the clock's cycles per nanosecond of
    its own time; more means the counters covered work outside the window.
    """
    if "cycles" not in df.columns:
        return 0
    per_core = pl.col("cycles") / (pl.col("ns") * pl.col("cores"))
    return df.filter(per_core.is_finite() & (per_core > ghz * slack)).height


def compilers(results: dict[str, Result]) -> dict[str, list[str]]:
    """The C compilers leanc called, each with the experiments it built."""
    out: dict[str, list[str]] = {}
    for name, r in results.items():
        out.setdefault(r.machine.toolchains.get("leanc", "absent"), []).append(name)
    return out


def uncounted(df: pl.DataFrame) -> int:
    """Runs that asked perf for events and came back with none: a window never opened."""
    return df.filter((pl.col("perf") == 1.0) & (pl.col("counted") == 0.0)).height
