import re
from pathlib import Path

import pytest

from lean_perf_bench.models import Claims, Config, Receipts

ROOT = Path(__file__).resolve().parents[1]
CONFIG = Config.load(ROOT / "experiments.toml")
CLAIMS = Claims.load(ROOT / "claims.toml")
NAME_MAX = 34
METRICS = {
    "ns",
    "instructions",
    "cycles",
    "llc",
    "l1d",
    "branch",
    "ipc",
    "mlp",
    "retiring",
    "bad_spec",
    "frontend",
    "backend",
    "backend_memory",
    "backend_cpu",
    "states",
    "transitions",
}


@pytest.mark.parametrize("cid", sorted(CLAIMS.claims))
def test_claim_names_a_real_measurement(cid: str):
    c = CLAIMS.claims[cid]
    if c.kind == "source":
        return
    e = CONFIG.experiments[c.experiment]
    labels = {v.label for v in e.variants}
    named = [*c.series, *(x for x in (c.of, c.to) if x)]
    assert set(named) <= labels, set(named) - labels
    assert c.metric in METRICS


def test_every_experiment_is_claimed():
    claimed = {c.experiment for c in CLAIMS.claims.values()}
    assert set(CONFIG.experiments) <= claimed


def test_programs_point_at_sources():
    for name, p in CONFIG.programs.items():
        d = ROOT / p.dir
        if p.kind == "cc":
            assert (d / p.target).is_file(), name
        elif p.kind == "ir":
            assert (d / f"{p.target}.lean").is_file(), name
        elif p.kind == "lake":
            assert any((d / f).is_file() for f in ("lakefile.lean", "lakefile.toml")), name
        else:
            assert (d / "Cargo.toml").is_file(), name


def test_every_receipt_names_real_sources():
    spec = Receipts.load(ROOT / "receipts.toml").receipts
    for rid, r in spec.items():
        if r.kind == "asm":
            assert (ROOT / r.dir / "src" / "bin" / f"{r.module}.rs").exists(), rid
        elif r.kind not in ("source", "search"):
            assert (ROOT / r.dir / (r.module.replace(".", "/") + ".lean")).exists(), rid
        assert (ROOT / "results" / "receipts" / f"{rid}.txt").exists(), rid


@pytest.mark.parametrize("experiment", sorted(CONFIG.experiments))
def test_every_variant_has_its_own_summary(experiment: str):
    summaries = [
        CONFIG.summary(experiment, v.label)
        for v in CONFIG.experiments[experiment].variants
        if not v.part_of
    ]
    assert all(summaries), experiment
    assert len(set(summaries)) == len(summaries), experiment


@pytest.mark.parametrize("experiment", sorted(CONFIG.experiments))
def test_every_variant_has_a_short_plain_name(experiment: str):
    names = [
        CONFIG.name(experiment, v.label)
        for v in CONFIG.experiments[experiment].variants
        if not v.part_of
    ]
    for n in names:
        assert 0 < len(n) <= NAME_MAX, (experiment, n)
        assert not re.search(r"[a-z][A-Z]|\d[A-Za-z]|_", n), (experiment, n)
    assert len(set(names)) == len(names), experiment


@pytest.mark.parametrize("name", sorted(CONFIG.programs))
def test_program_sources_exist(name: str):
    from lean_perf_bench.sources import sources

    for path in sources(ROOT, CONFIG.programs[name]):
        assert (ROOT / path).exists(), path
