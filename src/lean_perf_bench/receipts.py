"""Regenerate the compiler output and runtime source behind each mechanism claim, and check it.

A receipt is an excerpt of what the pinned toolchain emits for a source file
(generated C, final IR, a compiler trace, release assembly) or of the
toolchain's own source, written to results/receipts/<id>.txt with a header
naming the toolchain, the source's SHA-256 and the command. `check` verifies
both the source path/SHA-256 header and the receipt's FileCheck directives, so
a compiler or source change that breaks a claim fails.
"""

from __future__ import annotations

import hashlib
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

from lean_perf_bench.build import sh
from lean_perf_bench.models import Receipt

C_DEF = re.compile(r"^(?:LEAN_EXPORT |static )?[\w\s\*]*?\b(\w+)\([^;]*\)\s*\{$")
IR_DEF = re.compile(r"^\s*def ([^\s(]+)")
ASM_LABEL = re.compile(r"^([_A-Za-z.$][\w.$]*):")
SOURCE_HEADER = re.compile(r"^source: (\S+) sha256 ([0-9a-f]{64})$", re.MULTILINE)


def braces(lines: list[str], start: int) -> list[str]:
    """The lines from `start` until its braces close, or that line alone if it opens none."""
    depth = 0
    for i in range(start, len(lines)):
        depth += lines[i].count("{") - lines[i].count("}")
        if depth <= 0:
            return lines[start : i + 1]
    return lines[start:]


def matches(name: str, patterns: list[str]) -> bool:
    return any(re.fullmatch(p, name) for p in patterns)


def c_functions(text: str, patterns: list[str]) -> str:
    lines = text.splitlines()
    out: list[str] = []
    for i, line in enumerate(lines):
        m = C_DEF.match(line)
        if m and matches(m.group(1), patterns):
            out += braces(lines, i)
    return "\n".join(out)


def ir_decls(text: str, patterns: list[str]) -> str:
    out: list[str] = []
    keep = False
    for line in text.splitlines():
        m = IR_DEF.match(line)
        if m:
            keep = matches(m.group(1), patterns)
        elif line.startswith("["):
            keep = False
        if keep:
            out.append(line)
    return "\n".join(out)


def trace_lines(text: str, patterns: list[str]) -> str:
    return "\n".join(
        line for line in text.splitlines() if any(re.search(p, line) for p in patterns)
    )


def source_lines(text: str, patterns: list[str]) -> str:
    lines = text.splitlines()
    out: list[str] = []
    for p in patterns:
        hits = [i for i, line in enumerate(lines) if re.search(p, line)]
        if not hits:
            raise SystemExit(f"no line matches {p!r}")
        out += braces(lines, hits[0])
    return "\n".join(out)


def asm_functions(text: str, patterns: list[str]) -> str:
    """Each function whose label matches, from its label to its `.cfi_endproc`."""
    out: list[str] = []
    inside = False
    for line in text.splitlines():
        m = ASM_LABEL.match(line)
        if not inside and m and matches(m.group(1), patterns):
            inside = True
        if inside:
            out.append(line)
            if line.strip() == ".cfi_endproc":
                inside = False
    return "\n".join(out)


def lean_source(root: Path, r: Receipt) -> Path:
    return root / r.dir / (r.module.replace(".", "/") + ".lean")


def receipt_source(root: Path, r: Receipt) -> Path | None:
    """The repository source file a receipt is generated from, or None for toolchain headers."""
    if r.kind == "source":
        return None
    if r.kind == "asm":
        return root / r.dir / "src" / "bin" / f"{r.module}.rs"
    return lean_source(root, r)


def verify_source_hash(text: str, root: Path, r: Receipt) -> str | None:
    """Check that the receipt's `source:` header matches the configured source and its SHA-256."""
    header = text.split("\n\n", 1)[0]
    m = SOURCE_HEADER.search(header)
    if not m:
        return "missing `source: <path> sha256 <hex>` header; run `receipts`"
    recorded_path, recorded_digest = m.groups()
    expected = receipt_source(root, r)
    if expected is None:
        if recorded_path != r.file:
            return f"source path {recorded_path} != configured {r.file}; run `receipts`"
        return None
    expected_rel = str(expected.relative_to(root))
    if recorded_path != expected_rel:
        return f"source path {recorded_path} != configured {expected_rel}; run `receipts`"
    if not expected.is_file():
        return f"source file {expected_rel} does not exist"
    current_digest = hashlib.sha256(expected.read_bytes()).hexdigest()
    if current_digest != recorded_digest:
        return (
            f"stale receipt for {expected_rel}: source sha256 {current_digest[:12]} "
            f"!= receipt {recorded_digest[:12]}; run `receipts`"
        )
    return None


def generate(root: Path, rid: str, r: Receipt) -> str:
    d = root / r.dir
    if r.kind == "asm":
        version = sh(["rustc", "-vV"], d).splitlines()
        toolchain = "; ".join(x for x in version if x.startswith(("rustc ", "host:", "LLVM")))
    else:
        toolchain = sh(["lean", "--version"], d).strip()
    match r.kind:
        case "asm":
            sh(
                [
                    "cargo",
                    "rustc",
                    "--release",
                    "--locked",
                    "--bin",
                    r.module,
                    "--",
                    "--emit",
                    "asm",
                ],
                d,
            )
            asm = max(
                (d / "target" / "release").rglob(f"{r.module}.s"), key=lambda q: q.stat().st_mtime
            )
            body = asm_functions(asm.read_text(), r.select)
            command = f"cargo rustc --release --locked --bin {r.module} -- --emit asm (in {r.dir})"
            src = d / "src" / "bin" / f"{r.module}.rs"
        case "c":
            sh(["lake", "build", f"+{r.module}:c"], d)
            c = d / ".lake" / "build" / "ir" / (r.module.replace(".", "/") + ".c")
            body = c_functions(c.read_text(), r.select)
            command = f"lake build +{r.module}:c (in {r.dir}; Lake release build)"
            src = lean_source(root, r)
        case "ir" | "trace":
            option = "trace.compiler.ir.result" if r.kind == "ir" else r.option
            sh(["lake", "build", f"+{r.module}"], d)
            src = lean_source(root, r)
            text = sh(["lake", "env", "lean", f"-D{option}=true", str(src.relative_to(d))], d)
            body = (ir_decls if r.kind == "ir" else trace_lines)(text, r.select)
            command = f"lake env lean -D{option}=true {src.relative_to(d)} (in {r.dir})"
        case "source":
            prefix = Path(sh(["lean", "--print-prefix"], d).strip())
            src = prefix / r.file
            body = source_lines(src.read_text(), r.select)
            command = f"<lean --print-prefix>/{r.file}"
    if not body.strip():
        raise SystemExit(f"receipt {rid}: nothing matched {r.select}")
    shown = r.file if r.kind == "source" else str(src.relative_to(root))
    digest = hashlib.sha256(src.read_bytes()).hexdigest()
    header = [
        f"receipt: {rid}",
        f"claim: {r.claim}",
        f"toolchain: {toolchain}",
        f"source: {shown} sha256 {digest}",
        f"command: {command}",
        f"selected: {', '.join(r.select)}",
        "",
    ]
    return "\n".join(header) + body + "\n"


@dataclass(frozen=True)
class Verdict:
    status: str
    detail: str


def check(receipt: Path, r: Receipt, *, root: Path | None = None) -> Verdict:
    if not receipt.exists():
        return Verdict("MISSING", f"no {receipt.name}; run `receipts`")
    text = receipt.read_text()
    if root is not None and (err := verify_source_hash(text, root, r)) is not None:
        return Verdict("FAIL", f"{r.claim}: {err}")
    with tempfile.NamedTemporaryFile("w", suffix=".check", delete=False) as f:
        f.write(r.check)
        check_path = Path(f.name)
    try:
        p = subprocess.run(
            [sys.executable, "-m", "filecheck", str(check_path)],
            input=text,
            capture_output=True,
            text=True,
            check=False,
        )
    finally:
        check_path.unlink(missing_ok=True)
    if p.returncode == 0:
        return Verdict("PASS", r.claim)
    first = (p.stderr or p.stdout).strip().splitlines()
    return Verdict("FAIL", f"{r.claim}: {first[0] if first else 'FileCheck failed'}")
