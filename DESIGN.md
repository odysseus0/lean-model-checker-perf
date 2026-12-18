# lean-perf-bench: design

## The numbers file is a normalised model of the evidence

`lean-perf-bench numbers` writes `results/<machine>/numbers.json`, the one
file the article and its evidence cards read. Each fact is stored once, in
the entity that owns it, and other entities refer to it by id; a card is a
consumer that follows references and copies nothing. Everything is generated
from `experiments.toml`, `claims.toml` and the pinned runs, and a test
regenerates the file and checks that every reference resolves.

- **Machine** (`machines`, by label such as `max-memo-pmu`): the CPU, core
  count and kernel a run was measured on.
- **Program** (`programs`, by its name in `experiments.toml`): one built
  executable, with a plain-words summary for a reader who knows C or Rust
  and its source files, read from the build files.
- **Experiment** (`experiments`, by name): one table of the post, the command
  that reruns it, and its variants. A variant is a program under a label
  (the benchmark's own handle) with a `name` for a reader: a few plain words,
  unique within the experiment, that a card shows as the row's title. Name
  and summary come from the program (`[names]`, `[summaries]`) unless the
  variant's arguments change what it means (four threads, an owned
  parameter); then the variant carries its own. The name is written into
  every variant, resolved, so a consumer never falls back to the program.
  A variant that only adds counters to another (`part_of`) is measured
  separately but listed and reported under that variant's label.
- **Toolchain** (`toolchains`, by a short hash of its versions): the
  versions of Lean, its C compiler, rustc, cc, perf and Python a run
  recorded. It is a pinned fact of the benchmark (`lean-toolchain`,
  `rust-toolchain.toml`, `flake.lock`), shared by every run built with it;
  machine and toolchain together are a run's environment.
- **Run** (`runs`, by result file): one pinned execution of an experiment,
  in an environment (a machine and a toolchain), and when it started. A
  run is a sequence of rounds, each running every variant once in a fresh
  random order; the rounds stay in the raw result file at
  `results/<machine>/<id>`, not in the numbers file.
- **Measurement** (`measurements`, by run, then variant label, then metric):
  a statistic over the run's rounds: the median, its interval, minimum,
  maximum and the number of rounds `n` (a stat). How it is computed is
  stated once, in the file's top-level `statistic`.
- **Claim** (`claims`, by id from `claims.toml`): one sentence's number, the
  run it is computed from, the metric and the variant (`of`) or pair (`of`
  over `to`) it reads, its stat, and for a ratio the one `change` it
  isolates or what it `compares`.

```mermaid
erDiagram
    MACHINE ||--o{ RUN : "measured on"
    TOOLCHAIN ||--o{ RUN : "built with"
    EXPERIMENT ||--o{ RUN : "executed as"
    EXPERIMENT ||--|{ VARIANT : has
    PROGRAM ||--o{ VARIANT : "runs as"
    RUN ||--|{ MEASUREMENT : records
    VARIANT ||--o{ MEASUREMENT : "measured in"
    RUN ||--o{ CLAIM : "computed from"
    VARIANT ||--o{ CLAIM : "of / to"
```
