"""lean-perf-bench: build, run, report and check the experiments.

lean-perf-bench build
lean-perf-bench run <experiment>... [--rounds R] [--seed S] [--plain]
lean-perf-bench report [<experiment>...]
lean-perf-bench check
lean-perf-bench numbers
"""

from __future__ import annotations

import argparse
import json
import socket
import sys
from pathlib import Path

from lean_perf_bench import build, claims, execute, idle, numbers, receipts, runner, summary
from lean_perf_bench.models import Claims, Config, Receipts, Result


def latest(results: Path, name: str) -> Result | None:
    files = sorted(results.glob(f"{name}-*.json"))
    return Result.model_validate_json(files[-1].read_text()) if files else None


def chosen(results: Path, name: str, pins: dict[str, str]) -> tuple[str, Result] | None:
    """The pinned run of an experiment if there is one, else its newest."""
    files = [results / pins[name]] if name in pins else sorted(results.glob(f"{name}-*.json"))[-1:]
    if not files:
        return None
    return files[0].name, Result.model_validate_json(files[0].read_text())


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        prog="lean-perf-bench",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("--root", type=Path, default=Path.cwd(), help="the artifact's folder")
    p.add_argument(
        "--machine", default=socket.gethostname().split(".")[0], help="results/<machine>/"
    )
    sub = p.add_subparsers(dest="command", required=True)
    sub.add_parser("build", help="build every program and check the proofs' axioms")
    r = sub.add_parser("run", help="build, then measure experiments under RMIT")
    r.add_argument("experiments", nargs="+")
    r.add_argument("--rounds", type=int)
    r.add_argument("--seed", type=int, default=20261217)
    r.add_argument("--plain", action="store_true", help="no BenchExec isolation")
    r.add_argument(
        "--idle-timeout",
        type=float,
        default=600,
        help="seconds to wait for an idle machine before a round, then stop",
    )
    rep = sub.add_parser("report", help="print each experiment's table from its newest results")
    rep.add_argument("experiments", nargs="*")
    rc = sub.add_parser(
        "receipts", help="regenerate the compiler output behind each mechanism claim"
    )
    rc.add_argument("ids", nargs="*")
    sub.add_parser("check", help="check every claim and receipt; exit 1 on any FAIL")
    sub.add_parser(
        "numbers",
        help="write every median and claim value of the pinned runs (results/<machine>/numbers.json)",
    )
    a = p.parse_args(argv)

    root = a.root.resolve()
    config = Config.load(root / "experiments.toml")
    results = root / "results" / a.machine

    if a.command == "build":
        build.build(root, config)
        return 0

    if a.command == "run":
        unknown = [e for e in a.experiments if e not in config.experiments and e != "all"]
        if unknown:
            p.error(f"unknown experiments: {unknown}; see experiments.toml")
        names = list(config.experiments) if "all" in a.experiments else a.experiments
        with idle.exclusive():
            binaries = build.build(root, config, names)
            executor = execute.Plain() if a.plain else execute.Runexec()
            machine = build.machine(root, a.machine)
            results.mkdir(parents=True, exist_ok=True)
            for name in names:
                res = runner.run(
                    name,
                    config.experiments[name],
                    binaries,
                    machine,
                    executor,
                    seed=a.seed,
                    rounds=a.rounds,
                    idle=lambda: idle.wait_idle(a.idle_timeout),
                    windows={name: prog.window for name, prog in config.programs.items()},
                )
                path = results / f"{name}-{res.started.replace(':', '')}.json"
                path.write_text(res.model_dump_json(indent=1))
                print(f"wrote {path.relative_to(root)}")
                labels = [v.label for v in config.experiments[name].variants]
                print(summary.table(summary.frame(res, config.experiments[name]), labels))
        return 0

    if a.command == "receipts":
        spec = Receipts.load(root / "receipts.toml").receipts
        out = root / "results" / "receipts"
        out.mkdir(parents=True, exist_ok=True)
        for rid in a.ids or list(spec):
            (out / f"{rid}.txt").write_text(receipts.generate(root, rid, spec[rid]))
            print(f"wrote results/receipts/{rid}.txt")
        return 0

    if a.command == "report":
        for name in a.experiments or list(config.experiments):
            res = latest(results, name)
            if res is None:
                continue
            e = config.experiments[name]
            print(
                f"\n## {e.title} ({name}, {res.machine.name}, {res.started}, {len(res.orders)} rounds)\n"
            )
            print(summary.table(summary.frame(res, e), [v.label for v in e.variants]))
        return 0

    spec = Claims.load(root / "claims.toml")
    pins = spec.runs.get(a.machine, {})
    runs: dict[str, str] = {}
    frames = {}
    pinned = {}
    for name, e in config.experiments.items():
        got = chosen(results, name, pins)
        frames[name] = summary.frame(got[1], e) if got else None
        if got:
            runs[name] = got[0]
            pinned[name] = got[1]

    if a.command == "numbers":
        out = results / "numbers.json"
        out.write_text(
            json.dumps(
                numbers.collect(a.machine, runs, frames, spec, pinned, config, root), indent=1
            )
        )
        print(f"wrote {out.relative_to(root)}")
        return 0

    failed = 0
    for name, df in frames.items():
        if df is not None and (bad := df.filter(df["exitcode"] != 0).height):
            failed += 1
            print(f"FAIL    {name}: {bad} runs exited non-zero")
        if df is not None and "multiplexed" in df.columns and (m := df["multiplexed"].sum()):
            print(f"WARN    {name}: {m} runs had multiplexed counters (scaled by perf)")
    if len(built := summary.compilers(pinned)) > 1:
        failed += 1
        print("FAIL    the runs' Lean programs were built by different compilers:")
        for leanc, names in built.items():
            print(f"          {leanc}: {', '.join(names)}")
    ghz = summary.clock(frames.get("hierarchy"))
    for name, df in frames.items():
        if df is None:
            continue
        if bad := summary.uncounted(df):
            failed += 1
            print(f"FAIL    {name}: {bad} runs asked for counters and got none")
        if ghz is not None and (bad := summary.over_clock(df, ghz)):
            failed += 1
            print(
                f"FAIL    {name}: {bad} runs counted more cycles per ns than the clock "
                f"({ghz:.2f} GHz, from hierarchy) allows: the counters cover more than the timed window"
            )
    for name, run in runs.items():
        print(f"RUN     {name}: {run}" + (" (pinned)" if name in pins else " (newest)"))
    for cid, c in spec.claims.items():
        v = claims.check(c, frames.get(c.experiment))
        failed += v.status == "FAIL"
        print(f"{v.status:7} {cid}: {v.detail}")
    for rid, r in Receipts.load(root / "receipts.toml").receipts.items():
        rv = receipts.check(root / "results" / "receipts" / f"{rid}.txt", r, root=root)
        failed += rv.status == "FAIL"
        print(f"{rv.status:7} receipt {rid}: {rv.detail}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
