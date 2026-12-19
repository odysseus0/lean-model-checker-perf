"""Build every program from source, and check the proofs' axioms."""

from __future__ import annotations

import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path

from lean_perf_bench.models import Config, Machine, Program

STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
LOOP_THEOREMS = ["TF.PLoopProof.run_sound", "TF.PLoopProof.runW_sound", "TF.PLoop.tblVSet"]
EXPECTED_THEOREMS = {
    "proved": [
        *LOOP_THEOREMS,
        "driver_sound",
        "driver_refines_runW",
        "peterson_sound",
        "packedproved_sound",
    ],
    "climb": [*LOOP_THEOREMS, "peterson_sound", "packedplain_sound"],
}


def expected_axioms(package: str) -> list[str]:
    return [f"'{t}' depends on axioms: {STANDARD_AXIOMS}" for t in EXPECTED_THEOREMS[package]]


def sh(argv: list[str], cwd: Path) -> str:
    print("+", " ".join(argv), f"(in {cwd})", flush=True)
    p = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, check=False)
    if p.returncode != 0:
        raise SystemExit(f"failed ({p.returncode}): {' '.join(argv)}\n{p.stdout}{p.stderr}")
    return p.stdout


def binary(root: Path, name: str, p: Program) -> Path:
    d = root / p.dir
    match p.kind:
        case "cargo":
            return d / "target" / "release" / p.target
        case "lake":
            return d / ".lake" / "build" / "bin" / p.target
        case "ir" | "cc":
            return root / "build" / name


def build_one(root: Path, name: str, p: Program, done: set[tuple[str, str]]) -> Path:
    d = root / p.dir
    out = binary(root, name, p)
    match p.kind:
        case "cargo":
            if ("cargo", p.dir) not in done:
                sh(["cargo", "build", "--release", "--locked"], d)
                done.add(("cargo", p.dir))
        case "lake":
            sh(["lake", "build", p.target], d)
        case "ir":
            sh(["lake", "build", f"+{p.target}:c", "+Counters:c"], d)
            c = d / ".lake" / "build" / "ir" / f"{p.target}.c"
            counters = d / "counters" / ".lake" / "build" / "ir" / "Counters.c"
            out.parent.mkdir(exist_ok=True)
            sh(["leanc", f"-O{p.opt}", "-DNDEBUG", "-o", str(out), str(c), str(counters)], d)
        case "cc":
            out.parent.mkdir(exist_ok=True)
            sh([os.environ.get("CC", "cc"), "-O2", "-o", str(out), str(d / p.target)], root)
    return out


PROVED = ("proved", "climb")


def axioms(root: Path, packages: tuple[str, ...] = PROVED) -> None:
    for package in packages:
        d = root / "lean" / package
        sh(["lake", "build"], d)
        got = sh(["lake", "env", "lean", "Axioms.lean"], d).splitlines()
        if got != expected_axioms(package):
            raise SystemExit(f"axiom check failed in lean/{package}:\n" + "\n".join(got))
        print(
            f"axioms: lean/{package}'s {len(EXPECTED_THEOREMS[package])} soundness results use only propext, Classical.choice, Quot.sound"
        )


def build(root: Path, config: Config, experiments: list[str] | None = None) -> dict[str, Path]:
    """Build the programs `experiments` use (all, if None) and check the proofs they rest on."""
    wanted = set(config.programs)
    if experiments is not None:
        wanted = {v.program for e in experiments for v in config.experiments[e].variants}
    done: set[tuple[str, str]] = set()
    built = {
        name: build_one(root, name, p, done)
        for name, p in config.programs.items()
        if name in wanted
    }
    dirs = {config.programs[name].dir for name in wanted}
    axioms(root, tuple(pk for pk in PROVED if f"lean/{pk}" in dirs))
    return built


def first_line(argv: list[str], cwd: Path) -> str:
    try:
        text = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, check=False)
    except FileNotFoundError:
        return "absent"
    return (
        (text.stdout or text.stderr).strip().splitlines()[0] if (text.stdout or text.stderr) else ""
    )


def machine(root: Path, name: str) -> Machine:
    cpu = platform.processor()
    kernel = platform.release()
    if sys.platform == "darwin":
        cpu = first_line(["sysctl", "-n", "machdep.cpu.brand_string"], root)
        kernel = f"macOS {platform.mac_ver()[0]} (Darwin {platform.release()})"
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.exists():
        cpu = next(
            (
                line.split(":", 1)[1].strip()
                for line in cpuinfo.read_text().splitlines()
                if line.startswith("model name")
            ),
            cpu,
        )
    lean = root / "lean"
    return Machine(
        name=name,
        cpu=cpu,
        cores=os.cpu_count() or 0,
        kernel=kernel,
        toolchains={
            "lean": first_line(["lean", "--version"], lean),
            "leanc": first_line(["leanc", "--version"], lean),
            "rustc": first_line(["rustc", "--version"], root / "rust"),
            "cc": first_line([os.environ.get("CC", "cc"), "--version"], root),
            "perf": first_line([shutil.which("perf") or "perf", "--version"], root),
            "python": platform.python_version(),
        },
    )
