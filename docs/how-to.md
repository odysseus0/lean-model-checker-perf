# How-to guides

## Run on other hardware

The claims are ratios, orders and levels wherever the post allows, because
those are what should carry to another machine: a run reproduces the post if
every ratio falls in its band and every order holds. Absolute times and
per-state counters are the reference machine's; on another x86-64 CPU expect
the same ladder and the same factors within the bands, but other
nanoseconds. Cache misses depend most on the last-level cache's size (8 MB
as the reference VM reports it); a machine with much more will flatten the layout steps
of section 1. The `mlp` claims need an AMD Zen CPU and print MISSING
elsewhere. On Apple silicon with `--plain` only the time claims are checked.

On a machine without perf or delegated cgroups (macOS included), add
`--plain` to `run`: no isolation and no counters, times only. The
[requirements](protocol.md#requirements) list what the full run needs.

## Rerun one experiment

`run <experiment>` runs one experiment, `report` prints its table from the
newest results file, and `check` gives its claims' verdicts. The
[claims-to-commands table](../README.md#step-by-step-claims-to-commands)
names every experiment.

## Add a version or a model

1. Write the program so it takes its size on the command line and prints
   one line with `states=`, `transitions=` and `ns_per_state=` (every
   `key=value` pair is recorded).
2. Add it under `[programs]` in `experiments.toml`: an exe of
   `lean/lakefile.lean`, a Cargo bin, a C file, or a Lake package of its own.
3. Add it as a variant of an experiment, or a new experiment, and state
   what it should show in `claims.toml`.
4. Run `uv run pytest`: it checks that every claim names a real experiment
   and variant, every program has sources, and every experiment is claimed.
