# lean-model-checker-perf

What makes a Lean 4 program fast or slow, measured on one small program: the
core loop of an explicit-state model checker on Peterson's filter lock.
Versions of the same search change one thing at a time against Rust of the
same design, and every version must find the same states. It is the
artifact behind the post *Making Lean fast without trusting more*.

**The result.** On x86, a Lean checker proved correct down to the loops
that run is on par with safe Rust of the same design, and slightly faster in
every run we made there.

## Getting started (about 15 minutes)

Needs Nix with flakes, on Linux x86-64 for the full run (see [requirements](docs/protocol.md#requirements)).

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
`--plain` to `run`: no isolation and no counters, times only. See
[other hardware](docs/how-to.md#run-on-other-hardware).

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

The headline is one experiment:

```sh
nix run .#bench -- run plainstep
nix run .#bench -- check
```

<details>
<summary>Every experiment, by section of the post</summary>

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

</details>

`run all` runs every experiment; the results files record how long each
took. Results land in `results/<machine>/<experiment>-<time>.json`;
`report` prints each table from the newest file, `check` the verdicts. The
results the post cites are committed under `results/`.

Claims about what the compiler emits, rather than timings, are
[receipts](docs/protocol.md#receipts-claims-about-compiler-output),
regenerated from the pinned toolchain and checked by `check` like any
number.

## The proofs

`lean/proved/` and `lean/climb/` are Lake packages whose `Axioms.lean`
checks at build that each theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. All hold for N other than 1, up to 8.

| Theorem | File | What it says |
|---|---|---|
| `driver_sound` | `lean/proved/PackedDriverProof.lean` | the generic search driver finds exactly the reachable states |
| `peterson_sound` | `lean/proved/PetersonRefine.lean` | a finished search over packed words proves mutual exclusion for every reachable state of the plain model |
| `packedproved_sound` | `lean/proved/PackedProvedSound.lean` | the unbatched program reports exactly the reachable states |
| `packedplain_sound` | `lean/climb/PackedPlainSound.lean` | the batched program with read-ahead, the headline's Lean, finds exactly the reachable states |

`lean/climb/`'s `packedproved` adds word-level tricks and is not proved.

## Layout

- `lean/`: the Lean versions, one file each; `lean/proved/` and
  `lean/climb/`, the proved checkers.
- `rust/`: the Rust versions, safe Rust throughout.
- `steelman/`: a checker another model wrote from the specification alone.
- `src/lean_perf_bench/`: the harness; `tests/`: its tests.
- `experiments.toml`, `claims.toml`, `receipts.toml`: what is run and what
  each run must show.
- `results/`: raw results by machine, and the receipts.

## Going further

- [How-to guides](docs/how-to.md): run on other hardware, rerun one
  experiment, add a version or a model.
- [Protocol](docs/protocol.md): the rules every version follows, how runs
  are isolated and counted, the statistics, requirements and threats to
  validity.
- [Design](DESIGN.md): the numbers file the post reads.

## Licence

Code is under the Apache License 2.0 ([LICENSE](LICENSE)). The results
(`results/`) and the prose (every `*.md` file) are under Creative Commons
Attribution 4.0 ([LICENSES/CC-BY-4.0.txt](LICENSES/CC-BY-4.0.txt)).
[REUSE.toml](REUSE.toml) states the same per path. To cite the benchmark,
use [CITATION.cff](CITATION.cff).
