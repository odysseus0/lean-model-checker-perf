# Steelman variants: where its extra instructions go

Neon's fast path ran at 415 ns a state on the x86 machine against `PackedU64`'s 130,
with about 7,300 instructions a state against 1,200. Two suspects, each
changed alone and then together; every variant reproduces the counts at
N = 4, 5 and 6, and only `Peterson/Packed.lean` differs from
[the original](../).

- `presize/`: the table starts at 2^22 slots for N >= 6 instead of 2^20, so
  it never rehashes. Nothing else changed.
- `loops/`: the two inner `for _ in [:n]` loops of `checkBFS`, which carry
  several mutable `UInt64` variables inside `Id.run do`, rewritten as two
  tail-recursive functions over `UInt64` arguments (`maxLevelLoop`,
  `stepLoop`). Same rules, same table, same initial size.
- `both/`: `loops/` with the table presized.

**Evidence from the emitted C** (`.lake/build/ir/Peterson/Packed.c`). In the
original, each inner loop compiles to
`Std.Legacy.Range.forIn'.loop` specialised to `checkBFS`. It returns a
`lean_object*`, and its state is a nested `MProd` tuple whose `UInt64`
fields are boxed: per iteration it unpacks with `lean_ctor_get` and
`lean_unbox_uint64` and repacks with `lean_box_uint64` (which always
allocates, `lean.h`) and `lean_alloc_ctor`. Its loop counter is a `Nat`
(`lean_nat_dec_lt`, `lean_nat_add`). The pass-1 loop has 3
`lean_box_uint64` and the pass-2 loop 4 per body, run n = 6 times a state.
In `loops/`, `maxLevelLoop` takes and passes only `uint64_t`, and allocates
once, for its result pair, at exit.

**Local check** (MacBook M4 Max, N = 6, whole process, five interleaved
runs, seconds): original 0.98 to 1.17, `presize` 0.96 to 1.01, `loops` 0.36
to 0.39, `both` 0.36 to 0.39. The cost is suspect 2, the tuple-carrying
`for` loops: about 2.7 times. Rehashing is within noise. x86 timing with
counters is the record.

## Timing on the x86 machine (2026-12-17)

`max-memo-pmu`, nightly-2026-12-15, N = 6, whole process, ten interleaved
rounds, ns per state (median, range); counters from one run with `rcount` (a perf wrapper, since replaced by the harness).

| Version | ns per state | Instructions per state | Cycles per state |
|---|---|---|---|
| original | 432 (415 to 464) | 7,287 | 2,267 |
| presize | 446 (436 to 475) | 7,157 | 2,296 |
| loops | 185 (176 to 202) | 2,296 | 972 |
| both | 188 (182 to 202) | 2,166 | 996 |
| PackedU64 (ours) | 146 (143 to 186) | | |

The loop rewrite removes about 5,000 instructions per state and makes the
step 2.3 times faster; presizing is within noise. What remains between
`loops` and PackedU64 is about 1.3 times.
