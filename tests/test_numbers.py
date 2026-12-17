"""The committed numbers come from the pinned runs and cover every measured claim."""

import json
from pathlib import Path

from lean_perf_bench.models import Claims

ROOT = Path(__file__).resolve().parents[1]


def test_pins_name_committed_runs():
    for machine, runs in Claims.load(ROOT / "claims.toml").runs.items():
        for experiment, run in runs.items():
            assert run.startswith(f"{experiment}-"), run
            assert (ROOT / "results" / machine / run).exists(), run


def numbers_files():
    spec = Claims.load(ROOT / "claims.toml")
    for machine, runs in spec.runs.items():
        yield machine, runs, json.loads((ROOT / "results" / machine / "numbers.json").read_text())


def test_numbers_match_pins_and_cover_claims():
    spec = Claims.load(ROOT / "claims.toml")
    for _, runs, n in numbers_files():
        assert {r["experiment"]: f for f, r in n["runs"].items()} == runs
        for cid, c in spec.claims.items():
            if c.kind in ("ratio", "value") and c.experiment in runs:
                got = n["claims"][cid]
                assert got["run"] == runs[c.experiment], cid
                assert got["stat"]["low"] <= got["stat"]["median"] <= got["stat"]["high"]


def test_every_reference_resolves():
    for _, _, n in numbers_files():
        for file, r in n["runs"].items():
            assert r["machine"] in n["machines"], file
            assert r["toolchain"] in n["toolchains"], file
            assert r["experiment"] in n["experiments"], file
            assert (ROOT / "results" / r["machine"] / file).exists(), file
            assert set(n["measurements"][file]) <= set(
                n["experiments"][r["experiment"]]["variants"]
            )
        for e in n["experiments"].values():
            for v in e["variants"].values():
                assert v["program"] in n["programs"]
        for p in n["programs"].values():
            assert p["summary"], p
            assert all((ROOT / f).exists() for f in p["sources"]), p
        for cid, c in n["claims"].items():
            run = n["runs"][c["run"]]
            variants = n["experiments"][run["experiment"]]["variants"]
            assert {c["of"], c.get("to", c["of"])} <= set(variants), cid
            assert ("change" in c) != ("compares" in c) or c["kind"] == "value", cid


def test_committed_numbers_are_regenerated_from_their_runs():
    from lean_perf_bench import numbers, summary
    from lean_perf_bench.models import Config, Result

    spec = Claims.load(ROOT / "claims.toml")
    config = Config.load(ROOT / "experiments.toml")
    for machine, runs in spec.runs.items():
        pinned = {
            name: Result.model_validate_json((ROOT / "results" / machine / run).read_text())
            for name, run in runs.items()
        }
        frames = {name: summary.frame(r, config.experiments[name]) for name, r in pinned.items()}
        fresh = json.loads(
            json.dumps(numbers.collect(machine, runs, frames, spec, pinned, config, ROOT))
        )
        committed = json.loads((ROOT / "results" / machine / "numbers.json").read_text())
        assert fresh == committed, f"results/{machine}/numbers.json is stale: rerun numbers"
