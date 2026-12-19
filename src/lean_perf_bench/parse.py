"""Parsers for the benchmark binaries' output and `perf stat -x,`."""

from __future__ import annotations

import contextlib
import re

PAIR = re.compile(r"([A-Za-z0-9_][A-Za-z0-9_:]*)=(\S+)")


def pairs(text: str) -> dict[str, str]:
    """Every `key=value` token of a program's output; a later key wins."""
    return {k: v.removesuffix("s") if k == "time" else v for k, v in PAIR.findall(text)}


def perf_csv(text: str) -> dict[str, float]:
    """Counter values from `perf stat -x,` lines: value,unit,event,time,percent.

    A counter perf could not read (`<not counted>`, `<not supported>`) is left
    out, so a missing key means missing, never zero. Each event's percent of
    the run its counter was live goes under `running:<event>`; below 100,
    perf multiplexed the counters and scaled the value. A metric perf computed
    from a metric group (`-M`) goes under `metric:<name>`, as perf printed it.
    """
    out: dict[str, float] = {}
    for line in text.splitlines():
        fields = line.split(",")
        if len(fields) < 3:
            continue
        if len(fields) > 6 and (name := fields[6].replace("%", "").split()):
            with contextlib.suppress(ValueError):
                out[f"metric:{name[-1]}"] = float(fields[5])
        value, event = fields[0], fields[2]
        try:
            out[event] = float(value)
        except ValueError:
            continue
        if len(fields) > 4:
            try:
                out[f"running:{event}"] = float(fields[4])
            except ValueError:
                continue
    return out
