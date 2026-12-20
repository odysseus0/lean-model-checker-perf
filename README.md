# lean-model-checker-perf

What makes a Lean 4 program fast or slow, measured on one small program: the
core loop of an explicit-state model checker on Peterson's filter lock.
Versions of the same search change one thing at a time against Rust of the
same design, and every version must find the same states. This is the
artifact for the post *Making Lean fast without trusting more*.

**The result.** On x86, a Lean checker proved correct down to the loops
that run is on par with safe Rust of the same design, and slightly faster in
every run we made there.

This README follows the artifact-evaluation format of POPL and PLDI:
getting started, the list of claims, evaluation instructions, and a
description of the artifact.

## 1. Getting started (about 30 minutes)

Needs Nix with flakes. The full run needs Linux on x86-64 with perf and
cgroup v2 ([requirements](docs/protocol.md#requirements)); elsewhere, add
`--plain` to `run` for times only, with no isolation and no counters.

```sh
nix develop                     # Python, uv, elan, rustup, clang, perf
nix run .#bench -- build        # every program; checks the proofs' axioms
nix run .#bench -- run plainstep
nix run .#bench -- check
```

`build` fetches the pinned Lean and Rust toolchains and builds everything,
which takes most of the half hour. `run plainstep` measures the headline in
about a minute and writes `results/<machine>/plainstep-<time>.json`.
`check` prints one verdict per claim: PASS or FAIL against the claim's
band, MISSING for experiments not yet run, SKIP for numbers taken from
other work. Expect, among others:

```
PASS    counts: ...
PASS    plainstep_lean_vs_rust_readahead: climb plain/Rust plain read-ahead ns = ...
```

## 2. List of claims

By section of the post (and its companion methods page). Each claim names its
id in [`claims.toml`](claims.toml), which holds its band, and the step in
section 3 that checks it. Every version must report the same state and
transition counts (`counts`).

| Section | Claim | Id | Step |
|---|---|---|---|
| Waiting on memory | The baseline spends about half its slots stalled on memory; L1 loads take ~1 ns and DRAM loads ~120 ns | `topdown_baseline_memory`, `hierarchy_l1`, `hierarchy_dram` | 2 |
| Waiting on memory | The core's instruction window holds between 416 and 464 instructions; independent loads overlap (~39 in flight) while pointer chasing does not (~1) | `window_edge`, `mlp_chase`, `mlp_independent` | 2 |
| Waiting on memory | Packing, flattening, and unboxing into 64-bit reads cut time severalfold; a two-field boxed state slows the search | `packing_whole`, `flatten_instructions`, `ipc_packed_hash`, `boxed_field` | 1, 2 |
| Waiting on memory | Batching with a read-ahead pass doubles misses in flight and cuts time by about a fifth | `batch_overlap`, `batch_time_lean` | 2, 5 |
| An update that copies | Losing uniqueness turns an in-place update into a copy | `silent_copy` | 3 |
| A collection built only to be read once | Returning an `Array` of successors allocates on every state; yielding through `ForIn` matches the direct loop | `generic_array`, `specialize_small`, `forin_level`, `forin_instructions` | 1 |
| Threads that write what they only read | An owned read of a shared table slows as threads are added; borrowing (`@&`) stays flat | `owned_read_threads`, `shared_read_k4`, `shared_read_flat` | 4 |
| Threads that write what they only read | Passing tables between tasks slows down; thread-local owned shards scale with threads | `task_k4_worse`, `owned_scaling` | 4 |
| Changing the data costs one proof | The proved checkers (`packedproved`, `climb plain`) are verified end to end and beat the unproved bounds-checked ladder rungs | `proved_fastest`, theorems in section 4 | 1, 6 |
| Against Rust | Proved batched Lean is on par with safe Rust of the same design, and unbatched stays close | `plainstep_lean_vs_rust_readahead`, `plainstep_unbatched` | 5 |
| Against Rust | Word-level tricks speed up both sides about alike | `plainstep_tricks_lean`, `plainstep_tricks_rust` | 5 |
| Methods | Eliminating Rust's bounds check is within noise on x86 and ~15% faster on Apple silicon; environment padding is within noise | `tight_x86`, `headline_tight`, `headline_climb_vs_tight`, `env_padding` | 2, 5 |
| Methods | Rewriting `do`-block loops as tail-recursive functions speeds up an independently written Lean checker | `steelman_loops`, `steelman_instructions` | 7 |

**Not supported here.** Numbers the post cites from other work, such as
LambdaClass's tokenizer, print SKIP. The `mlp` claims need an AMD Zen CPU
and print MISSING elsewhere. On macOS, or with `--plain`, only the time
claims are checked, so the Apple silicon comparison (`headline`) is timing
only. Absolute nanoseconds are the reference machine's; on other hardware
the ratios and orders should hold within their bands
([other hardware](docs/how-to.md#run-on-other-hardware)).

## 3. Evaluation instructions

Each step is `nix run .#bench -- run <experiments>`, then `check`. Each
experiment writes `results/<machine>/<experiment>-<time>.json`, and
`report` prints its table in the post's form. Times are on the reference
machine.

1. `run ladder`: the versions from first-written Lean to packed, generic,
   and proved, plus the Rust references. A few minutes.
2. `run mlp hierarchy topdown boxing window env_padding`: misses in flight,
   cache latency, where the cycles go, two-field boxing, the instruction
   window's size, and environment padding. `mlp` needs an AMD Zen CPU.
   About ten minutes.
3. `run silent_copy`: the copy on lost uniqueness (`PackedProvedShared` vs
   `PackedProvedInPlace`). A minute.
4. `run parallel shared_read`: threads (tasks vs owned shards, and owned vs
   borrowed reads). Needs 4 cores. A few minutes.
5. `run plainstep batching climb`: proved Lean against safe Rust of the same
   design, batching in isolation, and the word-level bit-trick / bounds-check
   variants (`run headline --plain` on Apple silicon). A few minutes.
6. The proofs are checked by `build`, which fails unless each theorem
   depends only on `propext`, `Classical.choice` and `Quot.sound`.
7. `run steelman`: a checker another model wrote from the specification
   alone, and its loop-rewritten variant. A few minutes.

`run all` runs everything in about 15 minutes once built. `receipts`
regenerates the [claims about compiler output](docs/protocol.md#receipts-claims-about-compiler-output),
which `check` verifies (both FileCheck directives and source SHA-256 hashes)
like any number. The results the post cites are committed under `results/`,
pinned per machine in `claims.toml`.

**Reference machine.** `epyc-zen5-vm`: a cloud KVM guest, AMD EPYC-v4
(Zen 5 host), 4 vCPU, Linux 6.12, Ubuntu 24.04, with a virtual PMU.

## 4. Artifact description

- `lean/`: the ladder Lean versions, one file each.
- `lean/common/`: shared proof library (`PackedState`, `PackedLoopProof`,
  `PetersonModel`) imported by both `lean/proved/` and `lean/climb/`.
- `lean/proved/` and `lean/climb/`: the proved checkers, Lake packages
  whose `Axioms.lean` checks each theorem's axioms at build.
- `rust/`: the Rust versions, safe Rust throughout.
- `steelman/`: the checker written from the specification alone, plus its
  loop-rewritten variant under `steelman/variants/loops/`.
- `experiments.toml`, `claims.toml`, `receipts.toml`: what runs, and what
  each run must show.
- `src/lean_perf_bench/`: the harness; `tests/`: its tests.
- `results/`: pinned raw results by machine (`epyc-zen5-vm/`, `m4max-mac/`),
  their derived `numbers.json`, and the compiler receipts (`receipts/`).

The proofs hold for N other than 1, up to 8:

| Theorem | File | What it says |
|---|---|---|
| `driver_sound` | `lean/proved/PackedDriverProof.lean` | the generic search driver finds exactly the reachable states |
| `peterson_sound` | `lean/proved/PetersonRefine.lean` | a finished search over packed words proves mutual exclusion for every reachable state of the plain model |
| `packedproved_sound` | `lean/proved/PackedProvedSound.lean` | the unbatched program reports exactly the reachable states |
| `packedplain_sound` | `lean/climb/PackedPlainSound.lean` | the batched program with read-ahead, the headline's Lean, finds exactly the reachable states |

`lean/climb/`'s `packedproved` (`climb 2`) adds word-level bit tricks and is
not proved end to end.

To try your own inputs, every program takes N and the table's size as
arguments, and [adding a version or a model](docs/how-to.md#add-a-version-or-a-model)
takes four steps. The [protocol](docs/protocol.md) gives the rules every
version follows, how runs are isolated and counted, the statistics and the
threats to validity; [DESIGN.md](DESIGN.md) describes the numbers file the
post reads.

## Licence

Code is under the Apache License 2.0 ([LICENSE](LICENSE)). The results
(`results/`) and the prose (every `*.md` file) are under Creative Commons
Attribution 4.0 ([LICENSES/CC-BY-4.0.txt](LICENSES/CC-BY-4.0.txt)).
[REUSE.toml](REUSE.toml) states the same per path. To cite the artifact,
use [CITATION.cff](CITATION.cff).
