"""Each ratio claim times one declared change: its two variants differ in exactly that factor.

A factor present in only one of the two (a Lean-only choice set against Rust)
belongs to the language and is not compared.
"""

from pathlib import Path

import pytest

from lean_perf_bench.models import Claims, Config

ROOT = Path(__file__).resolve().parents[1]
CONFIG = Config.load(ROOT / "experiments.toml")
RATIOS = {
    cid: c for cid, c in Claims.load(ROOT / "claims.toml").claims.items() if c.kind == "ratio"
}


def differences(experiment: str, of: str, to: str) -> dict[str, tuple[str, str]]:
    a = CONFIG.variant_factors(experiment, of)
    b = CONFIG.variant_factors(experiment, to)
    return {k: (a[k], b[k]) for k in a.keys() & b.keys() if a[k] != b[k]}


@pytest.mark.parametrize("cid", sorted(RATIOS))
def test_ratio_claim_isolates_its_change(cid):
    c = RATIOS[cid]
    assert bool(c.change) != bool(c.compares), f"{cid}: one of change, compares"
    if c.compares:
        assert differences(c.experiment, c.of, c.to), f"{cid}: compares identical"
        return
    d = differences(c.experiment, c.of, c.to)
    assert set(d) == {c.change}, f"{cid}: declared {c.change}, differs in {d}"


def test_factor_bases_exist():
    for name, f in CONFIG.factors.items():
        assert name in CONFIG.programs, name
        assert f.get("base", name) in CONFIG.factors, name


@pytest.mark.parametrize("experiment", sorted(CONFIG.experiments))
def test_distinct_commands_have_distinct_factors(experiment):
    seen: dict[tuple, str] = {}
    for v in CONFIG.experiments[experiment].variants:
        if v.program not in CONFIG.factors or v.part_of:
            continue
        key = tuple(sorted(CONFIG.variant_factors(experiment, v.label).items()))
        assert key not in seen, f"{v.label} and {seen[key]} share every factor"
        seen[key] = v.label
