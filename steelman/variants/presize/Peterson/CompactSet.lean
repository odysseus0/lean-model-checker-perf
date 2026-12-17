namespace Peterson

/-- SplitMix64 avalanche mixer for hashing bit-packed 64-bit states. -/
@[inline] def mix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

/--
Compact open-addressing hash set for packed states fitting in 62 bits.

Each stored value `s : UInt64` (with `s < 2^62`) is encoded as `s.toNat + 1`,
which stays within Lean's unboxed 63-bit scalar `Nat` range and reserves `0`
for empty slots. Because `slots.size` is always a power of two and load factor
is kept at most 50%, linear probing is fast and allocation-free per state.
-/
structure FlatStateSet where
  slots : Array Nat
  count : Nat

namespace FlatStateSet

private def nextPow2 (n : Nat) : Nat :=
  let rec go (p : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => p
    | fuel + 1 => if p >= n then p else go (p * 2) fuel
  go 16 64

/-- Create an empty `FlatStateSet` with at least `minCap` slots (rounded up to a power of two). -/
def empty (minCap : Nat := 1024) : FlatStateSet :=
  let cap := nextPow2 minCap
  { slots := Array.replicate cap 0, count := 0 }

private def probeRehash (slots : Array Nat) (mask : USize) (encoded : Nat)
    (idx : USize) (fuel : Nat) : Array Nat :=
  match fuel with
  | 0 => slots
  | fuel + 1 =>
    if h : idx.toNat < slots.size then
      if slots.uget idx h == 0 then
        slots.uset idx encoded h
      else
        probeRehash slots mask encoded ((idx + 1) &&& mask) fuel
    else
      slots

private def rehash (oldSlots : Array Nat) (newCap : Nat) : Array Nat := Id.run do
  let mut newSlots := Array.replicate newCap 0
  let mask : USize := (newCap - 1).toUSize
  for entry in oldSlots do
    if entry != 0 then
      let state : UInt64 := (entry - 1).toUInt64
      let idx : USize := (mix64 state).toUSize &&& mask
      newSlots := probeRehash newSlots mask entry idx newCap
  return newSlots

private def probeInsert (slots : Array Nat) (mask : USize) (encoded : Nat)
    (idx : USize) (fuel : Nat) : Array Nat × Bool :=
  match fuel with
  | 0 => (slots, false)
  | fuel + 1 =>
    if h : idx.toNat < slots.size then
      let cur := slots.uget idx h
      if cur == 0 then
        (slots.uset idx encoded h, true)
      else if cur == encoded then
        (slots, false)
      else
        probeInsert slots mask encoded ((idx + 1) &&& mask) fuel
    else
      (slots, false)

/--
Insert `state` into `set` if not already present.
Returns the updated set and `true` iff `state` was newly inserted.
-/
@[inline] def insertNew (set : FlatStateSet) (state : UInt64) : FlatStateSet × Bool :=
  let ⟨slots, count⟩ := set
  let cap := slots.size
  let slots :=
    if (count + 1) * 2 > cap then
      rehash slots (cap * 2)
    else
      slots
  let cap := slots.size
  let mask : USize := (cap - 1).toUSize
  let encoded : Nat := state.toNat + 1
  let idx : USize := (mix64 state).toUSize &&& mask
  let (slots, inserted) := probeInsert slots mask encoded idx cap
  let count := if inserted then count + 1 else count
  (⟨slots, count⟩, inserted)

end FlatStateSet

end Peterson
