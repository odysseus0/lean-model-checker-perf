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

By section of the post. Each claim names its id in
[`claims.toml`](claims.toml), which holds its band, and the step in
section 3 that checks it. Every version must report the same state and
transition counts (`counts`).

| Section | Claim | Id | Step |
|---|---|---|---|
| The example | Lean as first written is far slower than Rust | `baseline_vs_rust_ported` | 1 |
| The example | With the compiler and flags fixed, the plainest layout alone is much slower than one machine word | `layout_at_o3` | 2 |
| Waiting on memory | Flattening the table runs more instructions but misses less, so it takes less time | `flatten_instructions`, `ipc_packed_hash` | 1, 2 |
| Waiting on memory | Packing the state into one word, with its table, cuts the time severalfold | `packing_whole` | 1 |
| Waiting on memory | Independent loads keep many misses in flight at once | `mlp_independent` | 2 |
| Waiting on memory | The core's out-of-order window holds between 416 and 464 instructions | `window_edge` | 2 |
| An update that copies | Losing uniqueness turns an in-place update into a copy | `silent_copy` | 3 |
| Threads that write what they only read | An owned read of a shared table slows as threads are added; borrowing it does not | `owned_read_threads`, `shared_read_k4` | 4 |
| Threads that write what they only read | The sharded checker scales with threads | `owned_scaling` | 4 |
| Changing the data costs one proof | The checkers that run are proved | theorems in section 4 | 6 |
| Against Rust | Proved Lean is on par with Rust of the same design, with batching and read-ahead | `plainstep_lean_vs_rust_readahead` | 5 |
| Against Rust | Without batching the two stay close | `plainstep_unbatched` | 5 |
| Against Rust | Word-level tricks speed up both sides about alike | `plainstep_tricks_lean`, `plainstep_tricks_rust` | 5 |
| What Lean could do | Boxing the state slows the search | `boxed_field` | 2 |
| What Lean could do | Rewriting loops as tail-recursive functions speeds up a checker written independently | `steelman_loops` | 7 |

**Not supported here.** Numbers the post cites from other work, such as
LambdaClass's tokenizer, print SKIP. The `mlp` claims need an AMD Zen CPU
and print MISSING elsewhere. On macOS, or with `--plain`, only the time
claims are checked, so the Apple silicon comparison (`headline`) is timing
only. Absolute nanoseconds are the reference
machine's; on other hardware the ratios and orders should hold within
their bands ([other hardware](docs/how-to.md#run-on-other-hardware)).

## 3. Evaluation instructions

Each step is `nix run .#bench -- run <experiments>`, then `check`. Each
experiment writes `results/<machine>/<experiment>-<time>.json`, and
`report` prints its table in the post's form. Times are on the reference
machine.

1. `run ladder`: the versions from first-written Lean to packed, and the
   Rust references. A few minutes.
2. `run backend mlp hierarchy topdown boxing window`: compiler levels,
   misses in flight, cache latency, where the cycles go, and the
   out-of-order window's size. `mlp` needs an AMD Zen
   CPU. About ten minutes.
3. `run silent_copy`: the copy on a lost uniqueness. A minute.
4. `run atomics parallel shared_read`: threads. Needs 4 cores. A few
   minutes.
5. `run plainstep`: Lean and Rust of the same design. About a minute.
6. The proofs are checked by `build`, which fails unless each theorem
   depends only on `propext`, `Classical.choice` and `Quot.sound`.
7. `run steelman`: a checker another model wrote from the specification
   alone, and its variants. A few minutes.

`run all` runs everything in about 15 minutes once built. `receipts`
regenerates the [claims about compiler output](docs/protocol.md#receipts-claims-about-compiler-output),
which `check` verifies like any number. The results the post cites are
committed under `results/`, pinned per machine in `claims.toml`.

**Reference machine.** `max-memo-pmu`: a cloud KVM guest, AMD EPYC-v4,
4 vCPU, 12 GB, Linux 6.12, Ubuntu 24.04, with a virtual PMU.

## 4. Artifact description

- `lean/`: the Lean versions, one file each.
- `lean/proved/` and `lean/climb/`: the proved checkers, Lake packages
  whose `Axioms.lean` checks each theorem's axioms at build.
- `rust/`: the Rust versions, safe Rust throughout.
- `steelman/`: the checker written from the specification alone.
- `experiments.toml`, `claims.toml`, `receipts.toml`: what runs, and what
  each run must show.
- `src/lean_perf_bench/`: the harness; `tests/`: its tests.
- `results/`: raw results by machine, and the receipts.

The proofs hold for N other than 1, up to 8:

| Theorem | File | What it says |
|---|---|---|
| `driver_sound` | `lean/proved/PackedDriverProof.lean` | the generic search driver finds exactly the reachable states |
| `peterson_sound` | `lean/proved/PetersonRefine.lean` | a finished search over packed words proves mutual exclusion for every reachable state of the plain model |
| `packedproved_sound` | `lean/proved/PackedProvedSound.lean` | the unbatched program reports exactly the reachable states |
| `packedplain_sound` | `lean/climb/PackedPlainSound.lean` | the batched program with read-ahead, the headline's Lean, finds exactly the reachable states |

`lean/climb/`'s `packedproved` adds word-level tricks and is not proved.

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
