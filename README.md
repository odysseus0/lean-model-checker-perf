# lean-model-checker-perf

What makes a Lean 4 program fast or slow, measured on one small program: the
core loop of an explicit-state model checker (breadth-first search over a
visited table) on Peterson's filter lock. Versions of the same search change
one thing at a time (data layout, uniqueness, intermediate structures,
threads, a proved table) against a Rust floor, and every version must report
the same state and transition counts. It is the artifact behind a post on
Lean performance, *Making Lean fast without trusting more*.

The harness is one Python program. It builds every version from source,
runs each table of the post as an experiment under one protocol, writes the
raw measurements as JSON, and checks each claim of the post against them.

## Getting started (about 15 minutes)

Needs Nix with flakes, on Linux x86-64 for the full run (see Requirements).

```sh
nix develop                              # Python, uv, elan, rustup, clang, perf
nix run .#bench -- build                 # every program, and the proofs' axioms
nix run .#bench -- run ladder --rounds 1
nix run .#bench -- check
```

`build` fetches the pinned Lean and Rust toolchains (`lean/lean-toolchain`,
`rust/rust-toolchain.toml`), builds the Lean versions with Lake in release
mode (`-O3 -DNDEBUG`), the Rust ones with Cargo, and checks that the three
soundness results of the proved table depend only on `propext`,
`Classical.choice` and `Quot.sound`. One round of the ladder takes under a
minute and prints a table like the post's. `check` then reports PASS or
FAIL for each ladder claim and MISSING for experiments not yet run.

On a machine without perf or delegated cgroups (macOS included), add
`--plain` to `run`: no isolation and no counters, times only.

`run all` takes about 15 minutes on the reference machine once the programs
are built, and `check` then prints one line per claim:

```
PASS    presize: Natural/NaturalSized ns = 1.72 (95% CI 1.66 to 1.78), band 1.5 to 1.9
PASS    plainstep_lean_vs_rust_readahead: climb plain/Rust plain read-ahead ns = 0.954 (95% CI 0.923 to 0.981), band 0.8 to 1
SKIP    tokenizer: not reproduced here: LambdaClass, blog.lambdaclass.com, 2026-12-13 (their measurement)
```

## Step by step: claims to commands

[`experiments.toml`](experiments.toml) declares every table of the post: its
programs, arguments, rounds and the counters it reads.
[`claims.toml`](claims.toml) states each sentence of the post that carries a
number, the experiment that measures it and the band it must fall in (a
ratio, a value, an order or a level). `check` evaluates every claim against
the newest results on this machine; claims taken from other work print
SKIP, "not reproduced here".

| Experiment | Section of the post | Command |
|---|---|---|
| `ladder` | The example; Waiting on memory | `run ladder` |
| `backend` | Waiting on memory, the backend suspect | `run backend` |
| `mlp` | Waiting on memory, misses in flight | `run mlp` |
| `hierarchy` | Waiting on memory, load latency at each cache level | `run hierarchy` |
| `topdown` | Waiting on memory, where the cycles go | `run topdown` |
| `boxing` | Waiting on memory, a boxed state | `run boxing` |
| `silent_copy` | An update that copies | `run silent_copy` |
| `pull` | A collection built only to be read once | `run pull` |
| `atomics`, `parallel`, `shared_read` | Threads that write what they only read | `run atomics parallel shared_read` |
| `plainstep` | Against Rust: the step written field by field, batched and not | `run plainstep` |
| `climb`, `climb_n4`, `climb_n5` | Against Rust, with word-level tricks | `run climb climb_n4 climb_n5` |
| `headline` | Against Rust on a second architecture (Apple silicon), timing only | `--machine <name> run headline --plain` |
| `steelman` | the methods page, the baseline's check | `run steelman` |
| `env_padding` | the methods page, threats to validity | `run env_padding` |
| receipts | the mechanism in each section | `receipts` |

`run all` runs every experiment; the results files record how long each
took. Results land in `results/<machine>/<experiment>-<time>.json`;
`report` prints each table from the newest file, `check` the verdicts. The
results the post cites are committed under `results/`.

## Receipts: claims about compiler output

Some claims rest not on a timing but on what the compiler emits or what the
runtime's source says: that a one-field structure compiles to a raw
`uint64_t`, that a bounds check on `Nat` calls the runtime's big-number
arithmetic, that the owned loop writes the table's count and the borrowed
one does not. [`receipts.toml`](receipts.toml) lists each such claim with
the module and functions it rests on. `receipts` regenerates each one from
the pinned toolchain into `results/receipts/<id>.txt` (an excerpt of the
generated C, the final IR, a compiler trace, or the toolchain's own source),
with a header naming the toolchain, the source's SHA-256 and the command.
`check` runs each receipt's FileCheck directives against it, so a compiler
change that breaks a claim fails like a number out of its band. The
directives use LLVM's FileCheck language (`CHECK`, `CHECK-NEXT`,
`CHECK-NOT`, `CHECK-LABEL`), run by the `filecheck` Python port, which
comes with the harness's locked dependencies and so needs no LLVM build to
check the committed receipts.

## Rules every version follows

The versions are comparable only if they do the same work, so each one keeps
to these rules, after the identical-and-idiomatic rules of Are We Fast Yet
(Marr, Daloze and Mössenböck 2016):

- **Same search.** Breadth-first search of Peterson's filter lock for N
  processes from the all-idle state, with the same successor relation, so
  every version must print the same counts: 4,752 states and 13,080
  transitions at N = 4, 88,560 and 286,985 at N = 5, 1,827,936 and 6,803,688
  at N = 6, and no state with two processes in the critical section. The
  harness records the counts of every run and `check` compares them.
- **Same table size.** The second argument is the visited table's capacity
  as a power of two, 22 at N = 6 in every experiment, so no version rehashes
  where another does not.
- **Same timer.** Each program times its own search, from allocating the
  table to the end of the search; process start, argument parsing and
  printing are outside.
- **One change a rung.** Each version of the ladder differs from the one
  before it in one named respect (layout, width of the read, uniqueness,
  genericity); the post's tables name it. `experiments.toml`'s `[factors]`
  declares each program as the one it is built from plus that change, every
  ratio claim names its `change`, and `tests/test_changes.py` fails unless
  the claim's two variants differ in exactly that factor. A contrast of two
  wholes by design (Lean against the fastest Rust) says so in `compares`
  instead, and its prose credits the ratio to no single cause.
- **Idiomatic, and no added trust.** Lean versions use only Lean: no
  `@[extern]`, no hand-written C, no `unsafe` (one exception: `SharedRead.lean`'s
  `persistent` mode calls `Runtime.markPersistent`, which is the point of
  that experiment). Rust is safe Rust
  (no `unsafe` block anywhere in `rust/`), built with the pinned toolchain
  by a release profile with the usual benchmark settings: `opt-level = 3`,
  `codegen-units = 1`, `lto = "fat"`, `panic = "abort"`; no PGO and no
  `target-cpu`, as Lean's C gets neither.
- **Rust with the tricks, and references.** The Rust with the word-level
  tricks is `filtermc4`: native
  safe Rust given the same representation as the fastest Lean versions
  (all-ones empty slots, one-multiply hash, branchless successors written
  into a batch of 256, a pass reading each batched key's first probe slot,
  then a tight insert loop), with every hot index masked by its slice's own
  length so that the compiler drops the bounds checks, as a Rust reviewer
  would ask (the proved Lean table needs none: its indices carry proofs).
  `parallel3` is the same for the threads comparison. Neither is the
  fastest Rust possible. The receipts `rust_bounds_free` and
  `rust_parallel_bounds_free` show their release assembly has no bounds
  check in the search loop, and `rust_bounds_checked` and
  `rust_parallel_bounds_checked` show the check biting on their
  predecessors; the receipts are generated on the M4 Max (aarch64). The
  references: `filtermc`, Rust as first written from the specification, and
  `parallel`; `filtermc2`, the representation without the read-ahead;
  `filtermc3` and `parallel2`, with the read-ahead but indexed through a
  separate mask field, which keeps a bounds check per probe. Dropping it
  makes Rust about 15 percent faster on the M4 Max and no faster on the AMD
  reference machine, where the loop waits on memory rather than on
  branches.
- **Rust built the same way.** The post's headline comparison leaves out
  word-level tricks on both sides. `filtermc6` writes the successor step
  field by field and inserts one state at a time, as `packedproved` does;
  `filtermc5` adds batching and `filtermc7` the read-ahead pass, as the
  climb's `packedplain` does. All three keep a bounds check per probe
  through a stored mask, and none uses unchecked indexing, SIMD or explicit
  prefetching.
- **Executor.** Each run goes through BenchExec's `RunExecutor` (Beyer,
  Löwe and Wendler 2019), in a container with `/` read-only, pinned to one
  core (the last; CPU 0 takes most interrupts on a cloud guest), or to `k`
  cores for a `k`-thread run, in its own cgroup v2. From it the harness
  records CPU time, wall time, peak memory and `pressure-cpu-some`, the time
  some task of the run waited for a CPU. Every run gets the same small
  environment (`PATH`, `HOME`, `LANG`), not the harness's. The runs go through a worker process that
  imports only BenchExec, started in its own systemd scope with
  `Delegate=yes` so that `RunExecutor` may create its cgroups. Started
  from the harness process itself, which runs numpy's and Polars' thread
  pools, `RunExecutor`'s child hung (BenchExec issue 656).
- **Idle machine.** A run's cgroup shows CPU waiting inside it, not another
  process on another core sharing the last-level cache and memory bandwidth.
  So before each round the harness samples the whole machine for one second
  (busy and steal time over all CPUs, the load average, and any process using
  over 2 percent of a core) and starts the round only when no other process is
  busy; otherwise it waits, and stops after `--idle-timeout` seconds. Every
  sample is in the results file. A lock file keeps two harness runs from
  overlapping. macOS has no /proc, cgroups or BenchExec: there `--plain`
  runs each program as an ordinary process, with no pinning and no
  counters, and the gate reads per-process CPU time from `ps` over two
  seconds. A Mac always runs system services and UI renderers its user
  cannot stop, so its gate is looser: under two cores busy in all, and no
  other process above half a core (`MAC_BUSY`, `MAC_PROC` in `idle.py`).
  The `headline` run on an M4 Max (`results/m4max-mac/`) saw 1 to 1.9
  cores busy before its rounds; interleaving spreads that noise across the
  variants rather than onto one.
- **Counters.** `perf stat -x,` inside the run counts user-space
  instructions, cycles, last-level misses (`cache-misses`) and L1 data load
  misses: four events, because the reference VM exposes four counters and a
  fifth makes perf multiplex them (each live about 80 percent of the run,
  then scaled). The results record each event's live percentage, and
  `check` warns on any run below 100. The `mlp` experiment reads AMD's raw event 0x5F
  (`ls_alloc_mab_count`, L1 data misses in flight each cycle) with counter
  mask 0 and 1; their ratio is the average number of misses in flight while
  any is. `membench.c` calibrates that ratio with a pure pointer chase
  (expected 1.0) and independent loads, counting only its timed loop.
- **Top-down.** The `topdown` experiment splits the core's dispatch slots
  by Yasin's top-down method (ISPASS 2014) as AMD implements it, with the
  formulas of Linux's `amdzen5` PipelineL1 and PipelineL2 metrics:
  retiring, bad speculation, frontend and backend bound, and backend split
  into memory and CPU bound by `ex_no_retire.load_not_complete` over
  `ex_no_retire.not_complete`. The VM reports CPU family 23, so perf offers
  none of these metric groups; the events are read raw. The slots add up to
  one only at eight a cycle, Zen 5's dispatch width, so the host is a Zen 5
  part behind QEMU's EPYC-v4 model. The seven events need two runs of four
  counters, so each program runs twice (`slots`, `stalls`); the second is a
  variant with `part_of` naming the first, and its rows join the first's.
- **Time.** Each checker times its own search (`ns_per_state`, excluding
  process start and exit); the steelman prints no time, so its time is the
  run's wall time over its states.
- **Order.** Randomized multiple interleaved trials (Abedi and Brecht 2017):
  each round runs every variant once, in an order drawn from a seeded numpy
  generator. The seed and every round's order are in the results file.
- **Statistics.** Per variant, the median and its 95 percent bootstrap
  interval (`scipy.stats.bootstrap`, percentile method), beside the minimum
  and maximum. Each claimed ratio is a ratio of medians with its own
  bootstrap interval, following Kalibera and Jones (2013) for comparing two
  versions and Laaber, Scheuner and Leitner (2019) for cloud measurements.
- **Correctness.** Every run's state and transition counts are recorded;
  the `counts` claims require 1,827,936 states at N = 6 in every version,
  and `check` fails any experiment with a non-zero exit.

BenchExec's benchmark definitions and `table-generator` are not used: they
run all runs of one tool before the next, so versions are never interleaved
within a round, and they read no hardware counters. Only its run executor
is.

## On other hardware

The claims are ratios, orders and levels wherever the post allows, because
those are what should carry to another machine: a run reproduces the post if
every ratio falls in its band and every order holds. Absolute times and
per-state counters are the reference machine's; on another x86-64 CPU expect
the same ladder and the same factors within the bands, but other
nanoseconds. Cache misses depend most on the last-level cache's size (8 MB
as the reference VM reports it); a machine with much more will flatten the layout steps
of section 1. The `mlp` claims need an AMD Zen CPU and print MISSING
elsewhere. On Apple silicon with `--plain` only the time claims are checked.

## Requirements

- Nix with flakes; everything else comes from [`flake.nix`](flake.nix)
  (nixpkgs pinned in `flake.lock`) and the toolchain files. Disk: about
  6 GB (two Lean toolchains, Rust, the builds).
- Linux with `perf_event_paranoid` at most 2 for the counters, and cgroup
  v2 with systemd for BenchExec (controllers `cpuset`, `cpu`, `memory`,
  `pids`). Root, or a user allowed to create delegated scopes.
- An AMD Zen CPU for the `mlp` experiment (raw event 0x5F); elsewhere its
  runs report no `mlp` and those claims print MISSING.
- At least 4 cores for `parallel` and `shared_read`, and 2 GB of memory.

The post's numbers come from the machine `max-memo-pmu`, a cloud KVM
guest: AMD EPYC-v4, 4 vCPU, 12 GB, Linux 6.12, Ubuntu 24.04, with a virtual PMU.

## Where the misses come from: a tally from the code

A check that the counters measure what the post says they measure: count,
from the code alone (the sources, `lean.h`, `Std.DHashMap` on the pinned
nightly), the cache lines each version touches a state, and compare with
the measured last-level misses at N=6 (the ladder run in `results/`). Not
measured per term. Inputs: 3.72 transitions a state, 27% of them new and
73% hits on a stored state; an `AssocList` node stores no hash, so every
node in a chain is compared by dereferencing its key; the map doubles past
load factor 0.75. Rust touches about one random line of its 32 MB table a
transition and measures 2.26 misses a state, so about 61% of random lines
in a 32 MB working set miss the last-level cache on this machine; the
tally's line counts are scaled by that.

| Version | Tally, misses a state | Measured | Dominant term |
|---|---|---|---|
| Natural (hash set grows) | about 38 to 57 | 47.6 | the hit check (bucket, chain node, stored record, its three arrays), about 19 to 28, plus the rehash on each doubling |
| NaturalSized (final size given) | about 19 to 28 | 26.4 | the hit check alone |
| PackedHash | about 11.4 to 12 | 12.7 | bucket, node and boxed key a lookup |
| Packed | about 6.1 to 7.2 | 6.8 | table slot plus the box it points to |
| PackedBytes, PackedU64 | about 2.3 | 2.15, 2.41 | one table line a transition, as Rust |

Growth costs more than the tally predicted: giving the set its final size
removes 21 misses a state, against 6 to 10 estimated, so each rehash touches
more lines than one pass over the entries. Unverified: adjacent-line
prefetch for 72-byte arrays, and whether a state's four objects share lines.

The first version of this tally (2026-12-17) was calibrated on 1.78 misses a state for Rust, from an earlier perf wrapper
that undercounted; the harness's counts replace it.

## Threats to validity

- **A shared cloud host.** The reference machine is a VM, and other tenants'
  load changes cache and memory bandwidth. Randomized interleaving spreads
  periodic interference across versions, the bootstrap intervals show the
  remaining spread, and each run's `pressure-cpu-some` records the CPU
  contention the run itself saw; a run with high pressure is suspect.
  Cache and memory-bandwidth interference from other VMs is invisible to
  the guest.
- **Virtual counters.** The PMU is virtualised; counts are user-space only.
  Instructions vary under 1 percent between runs, cache misses more.
- **Layout and environment.** Code and stack alignment can move a time by
  several percent (Mytkowicz et al. 2009). The `env_padding` experiment
  varies the environment's size; link order is fixed by the build.
- **One program.** All versions solve one model. The mechanisms measured
  (boxing, reference counts, the uniqueness check) are general to Lean's
  runtime, but the magnitudes are this program's.
- **Toolchain drift.** Lean is a nightly (`nightly-2026-12-15`, for the
  64-bit `ByteArray` read of lean4 PR 17030). A later Lean may move any
  number; the toolchain files pin it, and each results file records every
  tool's version.

## Adding a version or a model

1. Write the program so it takes its size on the command line and prints
   one line with `states=`, `transitions=` and `ns_per_state=` (every
   `key=value` pair is recorded).
2. Add it under `[programs]` in `experiments.toml`: an exe of
   `lean/lakefile.lean`, a Cargo bin, a C file, or a Lake package of its own.
3. Add it as a variant of an experiment, or a new experiment, and state
   what it should show in `claims.toml`.
4. Run `uv run pytest`: it checks that every claim names a real experiment
   and variant, every program has sources, and every experiment is claimed.

## Numbers

The post types no measurement. `claims.toml` pins, per machine, the run
each experiment's numbers come from (`[runs.<machine>]`), and
`lean-perf-bench numbers` writes `results/<machine>/numbers.json` from those
runs: every variant's median and 95 percent interval for every metric, and
the value of every ratio and value claim, each with its run. The file is
a normalised model of the evidence (machines, toolchains, programs,
experiments, runs, measurements, claims), each fact stored once and
referred to by id; [DESIGN.md](DESIGN.md) describes it. The post's
prose refers to these by key and its build fills them in, formatted once,
so a rerun changes no number until its run is pinned, and then changes all
of them; `check` reads the same pinned runs.

The method is the reproducible-document tradition's (Knuth's literate
programming; Sweave and knitr's inline values; Jupyter Book's glue;
showyourwork!, Luger et al. 2021), held to four rules:

1. **Every number has one source.** A measurement is computed once, from a
   named run, by the code that checks it; prose only refers to it.
2. **Nothing is calculated in prose.** Ratios, percentages and differences
   are values in `numbers.json`, with their intervals, not arithmetic in
   a sentence.
3. **One formatter.** The article's build renders every number with the
   same rules (units, percent, times, rounding), and shows its interval and
   run on demand.
4. **Stale or invented numbers fail the build.** The committed file is
   regenerated and compared by a test; an unknown key, or a measurement
   typed into the prose, fails the article's build.

## Layout

- `lean/`: the Lean versions, one file each, built by `lean/lakefile.lean`.
- `lean/proved/`: the proved checkers, a Lake package whose `Axioms.lean`
  checks at build that each theorem depends only on `propext`,
  `Classical.choice` and `Quot.sound`. `PackedDriverProof.lean` proves
  `driver_sound` for a generic search driver; `PetersonRefine.lean` proves
  `peterson_sound`, that a finished batched search over packed words proves
  mutual exclusion for every reachable state of the plain model; and
  `PackedProvedSound.lean` proves `packedproved_sound`, that the program
  that runs reports exactly the reachable states. All hold for N other than
  1, up to 8.
- `lean/climb/`: the proved checker after an agent's tuning search.
  `packedplain` batches and reads ahead with the step written field by
  field, and `PackedPlainSound.lean` proves `packedplain_sound` for it.
  `packedproved` there adds word-level tricks and is not proved.
  `ParallelClimb.lean` is the sharded parallel checker on the climb's
  table: each task owns one shard's table, inserts its incoming states in
  blocks of 256 after the read-ahead pass, and routes its successors
  through the climb's branchless batch, as `parallel2` does in Rust.
- `lean/proved-table/`: veil-fast's proved table as it was copied, the
  source `proved/` started from.
- `lean/PackedPair.lean`: `PackedU64` with one change, the state carried
  through the search as a two-field structure (the word and its BFS depth)
  instead of one word, so it is boxed: the `boxing` experiment times the
  two against each other. The ladder's packing rung changes the state's
  representation, the successor function and the property check at once,
  so it does not isolate boxing; this pair does.
- `rust/`: the Rust floor: `filtermc` as first written, `filtermc2` with
  the proved Lean table's tricks ported (branchless expansion into a batch,
  then a tight insert loop; all-ones empty slots; safe Rust throughout),
  `filtermc3` with the climb's read-ahead pass as well, `filtermc4` with
  bounds-free indexing, `filtermc5` to `filtermc7` with the plain step, the
  parallel version as first written, and `parallel2` and `parallel3`, the
  parallel version on `filtermc3`'s and `filtermc4`'s tables.
- `steelman/`: a checker another model wrote from the specification alone,
  and three variants of it.
- `membench.c`: the calibration for misses in flight.
- `src/lean_perf_bench/`: the harness; `tests/`: its tests; `results/`: raw
  results by machine.

The harness's own gate:
`uv run ruff format --check && uv run ruff check && uv check && uv run pytest`.

## References

- Abedi, A. and Brecht, T. Conducting Repeatable Experiments in Highly
  Variable Cloud Computing Environments. ICPE 2017.
- Beyer, D., Löwe, S. and Wendler, P. Reliable Benchmarking: Requirements
  and Solutions. STTT 21, 2019.
- Marr, S., Daloze, B. and Mössenböck, H. Cross-Language Compiler
  Benchmarking: Are We Fast Yet? DLS 2016.
- Kalibera, T. and Jones, R. Rigorous Benchmarking in Reasonable Time.
  ISMM 2013.
- Laaber, C., Scheuner, J. and Leitner, P. Software Microbenchmarking in the
  Cloud. How Bad is it Really? EMSE 24, 2019.
- Mytkowicz, T., Diwan, A., Hauswirth, M. and Sweeney, P. F. Producing Wrong
  Data Without Doing Anything Obviously Wrong! ASPLOS 2009.
- Berger, E. et al. SIGPLAN Empirical Evaluation Guidelines, 2018.
- ACM. Artifact Review and Badging, version 1.1, 2020.
- Reinking, A., Xie, N., de Moura, L. and Leijen, D. Perceus: Garbage Free
  Reference Counting with Reuse. PLDI 2021; its artifact is the model for
  this one's form.

## Licence

Code is under the Apache License 2.0 ([LICENSE](LICENSE)). The results
(`results/`) and the prose (every `*.md` file) are under Creative Commons
Attribution 4.0 ([LICENSES/CC-BY-4.0.txt](LICENSES/CC-BY-4.0.txt)).
[REUSE.toml](REUSE.toml) states the same per path. To cite the benchmark,
use [CITATION.cff](CITATION.cff).
