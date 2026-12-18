"""Per-run metrics and per-variant summaries of a Result."""

from __future__ import annotations

import polars as pl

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


def metrics(run: Run, variant: Variant, experiment: Experiment) -> dict[str, float | None]:
    n = units(run, variant, experiment)
    ns = next((float(run.output[k]) for k in TIMERS if k in run.output), None)
    if ns is None and "walltime" in run.executor:
        ns = float(run.executor["walltime"]) * 1e9 / n
    row: dict[str, float | None] = {"ns": ns}
    for name in COUNTER_NAMES:
        v = counter(run, name)
        row[name] = None if v is None else v / n
    ins, cyc = row["instructions"], row["cycles"]
    row["ipc"] = ins / cyc if ins is not None and cyc else None
    mab, busy = counter(run, "mab"), counter(run, "mab_busy")
    row["mlp"] = mab / busy if mab is not None and busy else None
    row |= topdown(run)
    row["multiplexed"] = float(
        any(v < 100.0 for k, v in run.counters.items() if k.startswith("running:"))
    )
    for key in ("states", "transitions", "bytes"):
        row[key] = float(run.output[key]) if key in run.output else None
    row["pressure"] = (
        float(run.executor["pressure-cpu-some"]) if "pressure-cpu-some" in run.executor else None
    )
    return row


def topdown(run: Run) -> dict[str, float | None]:
    """Shares of dispatch slots, by Linux's amdzen5 PipelineL1 and PipelineL2 formulas."""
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
