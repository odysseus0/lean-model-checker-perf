# Steelman: a Lean checker written without seeing ours

The check that the benchmark's Natural version is no straw man. Gemini Neon
(`gemini-4-neon-xhigh`, Antigravity CLI) got an empty directory holding only
[SPEC.md](SPEC.md) and [PROMPT.txt](PROMPT.txt), and one run, 2026-12-16 on
an M4 Max MacBook. Its log shows it read only `SPEC.md` and ran only `ls`,
`elan toolchain list`, `lake build` and the binary. Its first version that
matched the counts at N = 4, 5 and 6 is committed here unedited. Not timed
here; timing is on the x86 machine (`max-memo-pmu`).

What it wrote, against [Natural.lean](../lean/Natural.lean):

- **General path** (`Peterson/Model.lean`, `Checker.lean`, used only for
  N >= 8): the same shape as Natural. A structure of three `Array Nat`
  deriving `BEq, Hashable`, `Std.HashSet` from capacity 1024, a successor
  function returning an `Array` of states.
- **Fast path** (`Peterson/Packed.lean`, `CompactSet.lean`, used for
  N <= 7, so for every benchmarked N): the state packed into one word, an
  open-addressing table of linear probing at load at most one half, sized
  ahead, with SplitMix64 hashing, and successors fed straight into the table
  inside the loop with no successor array. Its table is an `Array Nat`
  holding each state plus one as a `Nat` below 2^63, so every slot is an
  unboxed scalar, a trick that avoids the boxing of `Array UInt64`.
- No `@[specialize]`, `unsafe` or `@[extern]`.

## Timing on the x86 machine (2026-12-17)

Built with `lake build` on the rerun machine (`max-memo-pmu`, nightly-2026-12-15)
and timed against our versions as whole processes, since the steelman has no
internal timer: N = 6, ten interleaved rounds, ns per state (median, range).

| Version | ns per state | Instructions per state |
|---|---|---|
| Steelman (fast path) | 415 (403 to 476) | 7,287 |
| NaturalSized | 1,074 (1,055 to 1,318) | |
| PackedU64 | 130 (126 to 149) | 1,195 |
| packedproved | 123 (119 to 130) | |
| Rust | 96 (90 to 140) | |

The whole-process numbers include setup and teardown, which is why
NaturalSized reads 1,074 here against 760 from its internal timer. The
steelman's fast path is 2.6 times faster than NaturalSized and 3.2 times
slower than PackedU64, at about six times its instructions. Two causes
suspected, not yet measured: it starts its table at 2^20 slots and rehashes
twice at N = 6, and its step's `for` loops carry several mutable variables.
