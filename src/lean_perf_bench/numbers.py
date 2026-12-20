"""Every number the post may quote, computed from the pinned runs.

The post's prose refers to these by key instead of typing them, so a rerun
updates every number at once and a stale or invented one cannot exist. The
file is normalised: machines, programs, experiments, runs, measurements and
claims are each stored once and refer to one another by id (DESIGN.md).
"""

from __future__ import annotations

import hashlib
import json
import math
from collections.abc import Mapping
from pathlib import Path
from typing import Any

import polars as pl

from lean_perf_bench.claims import COUNTS
from lean_perf_bench.models import Claims, Config, Result
from lean_perf_bench.sources import sources
from lean_perf_bench.stats import STATISTIC, Estimate, median, ratio
from lean_perf_bench.summary import values

SKIP = {"round", "label", "exitcode", "cores", "window", "perf", "counted"}


def stat(e: Estimate) -> dict[str, float | int]:
    return {"median": e.median, "low": e.low, "high": e.high, "min": e.min, "max": e.max, "n": e.n}


def measurements(df: pl.DataFrame) -> dict[str, dict[str, Any]]:
    metrics = [
        c for c, t in df.schema.items() if c not in SKIP and t.is_numeric() and t != pl.Boolean
    ]
    return {
        label: {
            m: stat(e)
            for m in metrics
            if (xs := values(df, label, m)) and math.isfinite((e := median(xs)).median)
        }
        for label in df["label"].unique(maintain_order=True).to_list()
    }


def toolchain_id(versions: dict[str, str]) -> str:
    """A short id that names a set of tool versions and changes when any does."""
    blob = json.dumps(versions, sort_keys=True).encode()
    return hashlib.sha256(blob).hexdigest()[:8]


def command(experiment: str) -> str:
    return f"nix run .#bench -- run {experiment} && nix run .#bench -- check"


def collect(
    machine: str,
    runs: dict[str, str],
    frames: Mapping[str, pl.DataFrame | None],
    spec: Claims,
    results: dict[str, Result],
    config: Config,
    root: Path,
) -> dict[str, Any]:
    """The numbers file for one machine, from its pinned runs (runs: experiment to file)."""
    pinned = [n for n in runs if frames.get(n) is not None]
    used = {v.program for n in pinned for v in config.experiments[n].variants}
    m = next(iter(results.values())).machine if results else None
    out: dict[str, Any] = {
        "statistic": STATISTIC,
        "machines": {machine: {"cpu": m.cpu, "cores": m.cores, "kernel": m.kernel}} if m else {},
        "programs": {
            p: {
                "summary": config.summaries.get(p, ""),
                "sources": sources(root, config.programs[p]),
            }
            for p in sorted(used)
        },
        "experiments": {
            n: {
                "command": command(n),
                "variants": {
                    v.label: {"program": v.program, "name": config.name(n, v.label)}
                    | ({"summary": v.summary} if v.summary else {})
                    for v in config.experiments[n].variants
                    if not v.part_of
                },
            }
            for n in pinned
        },
        "toolchains": {
            toolchain_id(results[n].machine.toolchains): results[n].machine.toolchains
            for n in pinned
        },
        "runs": {
            runs[n]: {
                "experiment": n,
                "machine": machine,
                "toolchain": toolchain_id(results[n].machine.toolchains),
                "started": results[n].started,
            }
            for n in pinned
        },
        "measurements": {
            runs[n]: measurements(df) for n in pinned if (df := frames.get(n)) is not None
        },
        "claims": {},
    }
    for cid, c in spec.claims.items():
        df = frames.get(c.experiment)
        if df is None or c.kind not in ("ratio", "value"):
            continue
        a = values(df, c.of, c.metric)
        if c.kind == "ratio":
            b = values(df, c.to, c.metric)
            if not (a and b):
                continue
            e = ratio(a, b)
        elif a:
            e = median(a)
        else:
            continue
        basis = {"change": c.change} if c.change else {"compares": c.compares} if c.compares else {}
        out["claims"][cid] = {
            "kind": c.kind,
            "run": runs[c.experiment],
            "metric": c.metric,
            "of": c.of,
            **({"to": c.to} if c.kind == "ratio" else {}),
            "exact": c.metric in COUNTS,
            **basis,
            "stat": stat(e),
        }
    return out
