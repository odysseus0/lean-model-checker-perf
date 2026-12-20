"""Check each claim of the post against the pinned results on one machine."""

from __future__ import annotations

import itertools
from dataclasses import dataclass

import polars as pl

from lean_perf_bench.models import Claim
from lean_perf_bench.stats import median, ratio
from lean_perf_bench.summary import values

COUNTS = ("states", "transitions")


@dataclass(frozen=True)
class Verdict:
    status: str
    detail: str


def inside(x: float, claim: Claim) -> bool:
    assert claim.band is not None
    return claim.band.low <= x <= claim.band.high


def check(claim: Claim, df: pl.DataFrame | None) -> Verdict:
    if claim.kind == "source":
        return Verdict("SKIP", f"not reproduced here: {claim.source}")
    if df is None:
        return Verdict("MISSING", f"no results for experiment {claim.experiment}")
    if claim.kind == "ratio":
        a, b = values(df, claim.of, claim.metric), values(df, claim.to, claim.metric)
        if not a or not b:
            return Verdict("MISSING", f"no {claim.metric} for {claim.of} or {claim.to}")
        e = ratio(a, b)
        assert claim.band is not None
        return Verdict(
            "PASS" if inside(e.median, claim) else "FAIL",
            f"{claim.of}/{claim.to} {claim.metric} = {e.median:.3g} "
            f"(95% CI {e.low:.3g} to {e.high:.3g}), band {claim.band.low:g} to {claim.band.high:g}",
        )
    if claim.kind == "value":
        xs = values(df, claim.of, claim.metric)
        if not xs:
            return Verdict("MISSING", f"no {claim.metric} for {claim.of}")
        e = median(xs)
        assert claim.band is not None
        return Verdict(
            "PASS"
            if all(
                inside(x, claim)
                for x in ((e.min, e.max) if claim.metric in COUNTS else (e.median,))
            )
            else "FAIL",
            f"{claim.of} {claim.metric} median {e.median:.4g}, range {e.min:.4g} to {e.max:.4g}, "
            f"band {claim.band.low:g} to {claim.band.high:g}",
        )
    medians = []
    extremes = []
    for label in claim.series:
        xs = values(df, label, claim.metric)
        if not xs:
            return Verdict("MISSING", f"no {claim.metric} for {label}")
        medians.append(median(xs).median)
        extremes += [min(xs), max(xs)]
    shown = ", ".join(f"{s} {m:.4g}" for s, m in zip(claim.series, medians, strict=True))
    if claim.kind == "order":
        pairs = list(itertools.pairwise(medians))
        ok = (
            all(a < b for a, b in pairs)
            if claim.direction == "rising"
            else all(a > b for a, b in pairs)
        )
        return Verdict("PASS" if ok else "FAIL", f"{claim.direction}: {shown}")
    if claim.kind == "each":
        ok = all(inside(m, claim) for m in (extremes if claim.metric in COUNTS else medians))
        return Verdict("PASS" if ok else "FAIL", f"each inside the band: {shown}")
    base = medians[0]
    ok = all(inside(m / base, claim) for m in medians)
    return Verdict("PASS" if ok else "FAIL", f"each within band of the first: {shown}")
