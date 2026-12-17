"""The source files of each program, read from the build files that build it."""

from __future__ import annotations

import re
from pathlib import Path

from lean_perf_bench.models import Program


def lake_root(package: Path, exe: str) -> str | None:
    lakefile = package / "lakefile.lean"
    if not lakefile.exists():
        return None
    m = re.search(rf"lean_exe {re.escape(exe)} where\s+root := `([\w.]+)", lakefile.read_text())
    return m.group(1) if m else None


def sources(root: Path, p: Program) -> list[str]:
    """Paths, relative to root, of the files whose code the program times."""
    match p.kind:
        case "cargo":
            main = "main.rs" if p.target == "filtermc" else f"bin/{p.target}.rs"
            return [f"{p.dir}/src/{main}"]
        case "cc":
            return [p.target]
        case "ir":
            return [f"{p.dir}/{p.target}.lean"]
        case "lake":
            module = lake_root(root / p.dir, p.target)
            if module is None:
                return [p.dir]
            return [f"{p.dir}/{module.replace('.', '/')}.lean"]
