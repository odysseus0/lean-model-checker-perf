"""Pydantic models for every file the harness reads or writes."""

from __future__ import annotations

import tomllib
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, model_validator


class Frozen(BaseModel):
    model_config = ConfigDict(frozen=True, extra="forbid")


class Program(Frozen):
    """One binary and how to build it.

    kind: cargo (a bin of rust/), lake (an exe of a Lake package), ir (the C
    Lake emitted for a module, compiled again by leanc at `opt`), cc (one C
    file compiled by the C compiler).

    window: what its counters cover. search: only its timed search, which
    the program brackets with enable and disable on perf's control FIFO
    (lean/counters, rust/src/counters.rs, window.c) or, for membench, counts
    itself; process: the whole process, for a program that prints no time
    of its own, so its time is the run's wall time.
    """

    kind: Literal["cargo", "lake", "ir", "cc"]
    dir: str = "."
    target: str
    opt: int = 3
    window: Literal["search", "process"] = "search"


class Variant(Frozen):
    """One measured command: a program, its arguments, and what to call it."""

    label: str
    program: str
    args: list[str] | None = None
    cores: int = 1
    pad: int = 0
    events: Literal["standard", "mlp", "slots", "stalls", "pipeline", "self", "none"] | None = None
    factors: dict[str, str] = {}
    name: str = ""
    summary: str = ""
    part_of: str = ""


class Experiment(Frozen):
    """A memo table: the variants it compares, run under one protocol."""

    title: str
    memo: str
    rounds: int = Field(ge=1)
    args: list[str] = []
    events: Literal["standard", "mlp", "slots", "stalls", "pipeline", "self", "none"] = "standard"
    per: Literal["state", "iter", "load"] = "state"
    variants: list[Variant]

    @model_validator(mode="after")
    def unique_labels(self) -> Experiment:
        labels = [v.label for v in self.variants]
        if len(set(labels)) != len(labels):
            raise ValueError(f"{self.title}: duplicate variant labels")
        whole = {v.label for v in self.variants if not v.part_of}
        if any(v.part_of and v.part_of not in whole for v in self.variants):
            raise ValueError(f"{self.title}: part_of names no whole variant")
        return self


class Config(Frozen):
    """The programs, their declared factors, and the experiments that time them.

    factors describes each program as a vector of design choices, either in
    full or as `base` (another program) plus the choices that differ from it,
    so a rung of the ladder reads as its one change.
    """

    programs: dict[str, Program]
    experiments: dict[str, Experiment]
    factors: dict[str, dict[str, str]] = {}
    summaries: dict[str, str] = {}
    names: dict[str, str] = {}

    def name(self, experiment: str, label: str) -> str:
        """A variant's short name for a reader: its own, else its program's."""
        v = next(v for v in self.experiments[experiment].variants if v.label == label)
        return v.name or self.names.get(v.program, "")

    def summary(self, experiment: str, label: str) -> str:
        """What a variant is, in plain words: its own summary, else its program's."""
        v = next(v for v in self.experiments[experiment].variants if v.label == label)
        return v.summary or self.summaries.get(v.program, "")

    def program_factors(self, name: str) -> dict[str, str]:
        own = dict(self.factors.get(name, {}))
        base = own.pop("base", None)
        inherited = self.program_factors(base) if base else {}
        return {**inherited, **own}

    def variant_factors(self, experiment: str, label: str) -> dict[str, str]:
        v = next(v for v in self.experiments[experiment].variants if v.label == label)
        p = self.programs[v.program]
        implicit = {"opt": f"O{p.opt}", "threads": str(v.cores), "pad": str(v.pad)}
        return {**implicit, **self.program_factors(v.program), **v.factors}

    @model_validator(mode="after")
    def programs_exist(self) -> Config:
        for name, e in self.experiments.items():
            for v in e.variants:
                if v.program not in self.programs:
                    raise ValueError(f"{name}/{v.label}: no program {v.program}")
        return self

    @classmethod
    def load(cls, path: Path) -> Config:
        return cls.model_validate(tomllib.loads(path.read_text()))


class Band(Frozen):
    low: float
    high: float

    @model_validator(mode="after")
    def ordered(self) -> Band:
        if self.low > self.high:
            raise ValueError("band low above high")
        return self


class Claim(Frozen):
    """A sentence of the memo and the measurement that must hold for it.

    kind ratio: median(metric of `of`) / median(metric of `to`) lies in band;
    its change names the one factor in which `of` and `to` differ, or, for a
    contrast of two wholes by design, compares says what is compared.
    kind value: median(metric of `of`) lies in band.
    kind order: the medians of `series` rise (or fall) in the order given.
    kind level: every variant in `series` lies within band times the first.
    kind each: the median of every variant in `series` lies in band.
    kind source: a number taken from another artifact, not reproduced here.
    """

    text: str
    kind: Literal["ratio", "value", "order", "level", "each", "source"]
    experiment: str = ""
    metric: str = "ns"
    of: str = ""
    to: str = ""
    series: list[str] = []
    direction: Literal["rising", "falling"] = "rising"
    band: Band | None = None
    source: str = ""
    change: str = ""
    compares: str = ""

    @model_validator(mode="after")
    def complete(self) -> Claim:
        needs_band = self.kind in ("ratio", "value", "level", "each")
        if needs_band and self.band is None:
            raise ValueError(f"a {self.kind} claim needs a band")
        if self.kind == "ratio" and not (self.of and self.to):
            raise ValueError("a ratio claim needs of and to")
        if self.kind == "value" and not self.of:
            raise ValueError("a value claim needs of")
        if self.kind in ("order", "level", "each") and len(self.series) < 2:
            raise ValueError(f"an {self.kind} claim needs a series of two or more")
        if self.kind == "source" and not self.source:
            raise ValueError("a source claim names its source")
        return self


class Claims(Frozen):
    """The memo's claims, and the run each experiment's numbers come from.

    runs maps a machine to {experiment: result file}; an experiment with no
    pinned run on a machine is read from its newest result there.
    """

    runs: dict[str, dict[str, str]] = {}
    claims: dict[str, Claim]

    @classmethod
    def load(cls, path: Path) -> Claims:
        return cls.model_validate(tomllib.loads(path.read_text()))


class Machine(Frozen):
    name: str
    cpu: str
    cores: int
    kernel: str
    toolchains: dict[str, str]


class IdleCheck(Frozen):
    """The machine as sampled for one second before a round (see idle.py).

    busy and steal are in cores (summed over all CPUs); processes lists every
    other process that used more than 2 percent of a core, as "pid comm cores".
    """

    time: str
    checked: bool = True
    load1: float = 0.0
    busy: float = 0.0
    steal: float = 0.0
    processes: list[str] = Field(default_factory=list)


class Run(Frozen):
    """One execution of one variant in one round."""

    round: int
    label: str
    exitcode: int
    output: dict[str, str]
    counters: dict[str, float]
    executor: dict[str, float | str]
    window: Literal["search", "process"] = "process"
    """What the counters cover (Program.window); runs recorded before the
    field existed counted the whole process."""


class Result(Frozen):
    """Everything one experiment produced on one machine."""

    experiment: str
    started: str
    machine: Machine
    seed: int
    orders: list[list[str]]
    runs: list[Run]
    idle: list[IdleCheck] = Field(default_factory=list)


class Receipt(Frozen):
    """One memo claim that rests on compiler output or runtime source.

    kind c: the functions of a module's generated C whose names match
    `select`. kind ir: the declarations of its final IR
    (`trace.compiler.ir.result`) whose names match. kind trace: the lines of
    the trace `option` that match. kind source: the lines of `file`, a path
    under the toolchain's prefix, from each `select` match to the end of its
    braces or, for a line without a brace, that line. kind search: every line
    of the .lean files under the directory `file` that matches a `select`
    pattern, with its path and line number. kind asm: the functions of the
    Rust binary `module`'s release assembly (under `dir`, rust/) whose
    labels match. `check` holds FileCheck directives run against the receipt.
    """

    claim: str
    memo: str
    kind: Literal["c", "ir", "trace", "source", "search", "asm"]
    dir: str = "lean"
    module: str = ""
    file: str = ""
    option: str = ""
    select: list[str]
    check: str

    @model_validator(mode="after")
    def complete(self) -> Receipt:
        if self.kind in ("source", "search") and not self.file:
            raise ValueError(f"a {self.kind} receipt names a file")
        if self.kind not in ("source", "search") and not self.module:
            raise ValueError(f"a {self.kind} receipt names a module")
        if self.kind == "trace" and not self.option:
            raise ValueError("a trace receipt names its option")
        if "CHECK" not in self.check:
            raise ValueError("a receipt carries FileCheck directives")
        return self


class Receipts(Frozen):
    receipts: dict[str, Receipt]

    @classmethod
    def load(cls, path: Path) -> Receipts:
        return cls.model_validate(tomllib.loads(path.read_text()))
