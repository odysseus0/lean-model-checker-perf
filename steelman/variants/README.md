# Steelman variant: where its extra instructions go

Gemini 4 Neon's fast path ran at 418 ns a state on the x86 machine against
`PackedU64`'s 130, with about 7,300 instructions a state against 1,200.
`loops/` isolates the dominant cause; it reproduces the counts at N = 4, 5
and 6, and only `Peterson/Packed.lean` differs from [the original](../).

- `loops/`: the two inner `for _ in [:n]` loops of `checkBFS`, which carry
  several mutable `UInt64` variables inside `Id.run do`, rewritten as two
  tail-recursive functions over `UInt64` arguments (`maxLevelLoop`,
  `stepLoop`). Same rules, same table, same initial size.

**Evidence from the emitted C** (`.lake/build/ir/Peterson/Packed.c`, verified
by receipts `tuple_loop_boxes` and `recursive_loop_raw`). In the original,
each inner loop compiles to `Std.Legacy.Range.forIn'.loop` specialised to
`checkBFS`. It returns a `lean_object*`, and its state is a nested `MProd`
tuple whose `UInt64` fields are boxed: per iteration it unpacks with
`lean_ctor_get` and `lean_unbox_uint64` and repacks with `lean_box_uint64`
(which always allocates, `lean.h`) and `lean_alloc_ctor`. Its loop counter is
a `Nat` (`lean_nat_dec_lt`, `lean_nat_add`). In `loops/`, `maxLevelLoop`
takes and passes only `uint64_t`, and allocates once, for its result pair, at
exit.

The loop rewrite removes about 5,000 instructions per state and cuts the
whole-process time by more than half on `epyc-zen5-vm` (`run steelman`).
