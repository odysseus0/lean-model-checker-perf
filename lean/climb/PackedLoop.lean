import Counters
import Std

structure PackedState where
  bits : UInt64

instance : Inhabited PackedState := ⟨⟨0⟩⟩

/-! # Packed BFS loop (prototype, UNPROVED, plain Lean; docs/packed-loop.md design)

Level-synchronous BFS over fixed-width records `K`. Expansion: one task per frontier chunk (a
pure function of its chunk), successors bucketed by record hash into shards. Merge: one task per
shard inserts its buckets into that shard's visited set; the new keys are the shard's slice of the
next frontier. Two visited sets: V1 `Std.HashMap ByteArray Unit`, V2 a flat open-addressing table
over one `ByteArray` with the records inline. Nothing here is proved or feeds a verdict. -/

namespace TF.PLoop

@[inline] def hstep (h w : UInt64) : UInt64 :=
  let h := (h ^^^ w) * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

@[inline] def hfin (h : UInt64) : UInt64 :=
  let h := (h ^^^ (h >>> 32)) * 0xBF58476D1CE4E5B9
  h ^^^ (h >>> 29)

/-- What the loop needs of a record: its width in words, and word-wise hash, bytes and compare,
at an offset in a flat table. Instances: `UInt64`, `W2`..`W8` and `W8 × B`, which cover every
`TF.WStep.WordPack n`. -/
class PRec (K : Type) where
  nw : Nat
  hacc : K → UInt64 → UInt64
  haccAt : ByteArray → Nat → UInt64 → UInt64
  readAt : ByteArray → Nat → K
  pushTo : K → ByteArray → ByteArray
  writeAt : K → ByteArray → Nat → ByteArray
  eqAt : K → ByteArray → Nat → Bool
  readAtU : (t : ByteArray) → (o : USize) → o.toNat + 8 * nw ≤ t.size → K
  writeAtU : K → (t : ByteArray) → (o : USize) → o.toNat + 8 * nw ≤ t.size → ByteArray
  eqAtU : K → (t : ByteArray) → (o : USize) → o.toNat + 8 * nw ≤ t.size → Bool
  sent : K
  isSent : K → Bool
  isEmptyAt : ByteArray → Nat → Bool
  isEmptyAtU : (t : ByteArray) → (o : USize) → o.toNat + 8 * nw ≤ t.size → Bool
  probeSlotU : K → (t : ByteArray) → (o : USize) → o.toNat + 8 * nw ≤ t.size → UInt8
  hash : K → UInt64 := fun k => hfin (hacc k 0xcbf29ce484222325)
  size_writeAtU : ∀ (k : K) (t : ByteArray) (o : USize) (h : o.toNat + 8 * nw ≤ t.size),
    (writeAtU k t o h).size = t.size

@[inline] def rd (t : ByteArray) (o : Nat) : UInt64 :=
  (t.get! o).toUInt64 ||| ((t.get! (o + 1)).toUInt64 <<< 8) ||| ((t.get! (o + 2)).toUInt64 <<< 16) |||
  ((t.get! (o + 3)).toUInt64 <<< 24) ||| ((t.get! (o + 4)).toUInt64 <<< 32) |||
  ((t.get! (o + 5)).toUInt64 <<< 40) ||| ((t.get! (o + 6)).toUInt64 <<< 48) ||| ((t.get! (o + 7)).toUInt64 <<< 56)

@[inline] def wr (t : ByteArray) (o : Nat) (w : UInt64) : ByteArray :=
  (((((((t.set! o w.toUInt8).set! (o + 1) (w >>> 8).toUInt8).set! (o + 2) (w >>> 16).toUInt8).set! (o + 3)
    (w >>> 24).toUInt8).set! (o + 4) (w >>> 32).toUInt8).set! (o + 5) (w >>> 40).toUInt8).set! (o + 6)
    (w >>> 48).toUInt8).set! (o + 7) (w >>> 56).toUInt8

@[inline] def pushW (t : ByteArray) (w : UInt64) : ByteArray :=
  (((((((t.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push
    (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push (w >>> 48).toUInt8).push (w >>> 56).toUInt8

/-- `n` zero bytes, by doubling (no boxed temporary). -/
def zeros (n : Nat) : ByteArray :=
  if n ≤ 1 then (if n = 0 then ByteArray.empty else ByteArray.empty.push 0)
  else
    let a := zeros (n / 2)
    let b := a ++ a
    if n % 2 = 1 then b.push 0 else b
termination_by n
decreasing_by omega

theorem zeros_size (n : Nat) : (zeros n).size = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [zeros]
    split
    · split
      · rename_i h0; subst h0; rfl
      · rename_i h0
        have hn : n = 1 := by omega
        subst hn; simp
    · rename_i h
      have hs := ih (n / 2) (by omega)
      split <;> simp [hs] <;> omega

/-- `n` all-ones (`0xFF`) bytes, by doubling (no boxed temporary). -/
def ones (n : Nat) : ByteArray :=
  if n ≤ 1 then (if n = 0 then ByteArray.empty else ByteArray.empty.push 0xFF)
  else
    let a := ones (n / 2)
    let b := a ++ a
    if n % 2 = 1 then b.push 0xFF else b
termination_by n
decreasing_by omega

theorem ones_size (n : Nat) : (ones n).size = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [ones]
    split
    · split
      · rename_i h0; subst h0; rfl
      · rename_i h0
        have hn : n = 1 := by omega
        subst hn; simp
    · rename_i h
      have hs := ih (n / 2) (by omega)
      split <;> simp [hs] <;> omega

def onesChunk : ByteArray := ones 65536

def fillOnes (chunk : ByteArray) : Nat → ByteArray → ByteArray
  | 0, acc => acc
  | k + 1, acc => fillOnes chunk k (acc ++ chunk)

theorem fillOnes_size (chunk : ByteArray) (k : Nat) (acc : ByteArray) :
    (fillOnes chunk k acc).size = acc.size + k * chunk.size := by
  induction k generalizing acc with
  | zero => simp [fillOnes]
  | succ k ih =>
    simp only [fillOnes, ih, ByteArray.size_append]
    rw [Nat.succ_mul]
    omega

/-- `n` all-ones (`0xFF`) bytes via a single pre-sized allocation and L1-resident chunk copies. -/
def onesFast (n : Nat) : ByteArray :=
  let acc := fillOnes onesChunk (n / 65536) (ByteArray.emptyWithCapacity n)
  acc ++ ones (n % 65536)

theorem onesFast_size (n : Nat) : (onesFast n).size = n := by
  unfold onesFast
  rw [ByteArray.size_append, fillOnes_size, ones_size]
  have hc : onesChunk.size = 65536 := ones_size 65536
  have he : (ByteArray.emptyWithCapacity n).size = 0 := rfl
  rw [hc, he]
  omega

instance : PRec UInt64 where
  nw := 1
  hacc k h := (hstep h k)
  haccAt t o h := (hstep h (rd t (o + 0)))
  readAt t o := rd t (o + 0)
  pushTo k t := (pushW t k)
  writeAt k t o := (wr t (o + 0) k)
  eqAt k t o := rd t (o + 0) == k
  readAtU t o h := t.ugetUInt64LE o h
  writeAtU k t o h := t.usetUInt64LE o k h
  eqAtU k t o h := t.ugetUInt64LE o h == k
  sent := 0xFFFFFFFFFFFFFFFF
  isSent k := k == 0xFFFFFFFFFFFFFFFF
  isEmptyAt t o := rd t (o + 0) == 0xFFFFFFFFFFFFFFFF
  isEmptyAtU t o h := t.ugetUInt64LE o h == 0xFFFFFFFFFFFFFFFF
  probeSlotU k t o h :=
    let v := t.ugetUInt64LE o h
    if v == k then 1
    else if v == 0xFFFFFFFFFFFFFFFF then 0
    else 2
  hash k :=
    let h := k * 0x9E3779B97F4A7C15
    h ^^^ (h >>> 29)
  size_writeAtU k t o h := Lean.Runtime.Big.BigNat.size_usetUInt64LE t o k h

instance : PRec PackedState where
  nw := 1
  hacc k h := (hstep h k.bits)
  haccAt t o h := (hstep h (rd t (o + 0)))
  readAt t o := ⟨rd t (o + 0)⟩
  pushTo k t := (pushW t k.bits)
  writeAt k t o := (wr t (o + 0) k.bits)
  eqAt k t o := rd t (o + 0) == k.bits
  readAtU t o h := ⟨t.ugetUInt64LE o h⟩
  writeAtU k t o h := t.usetUInt64LE o k.bits h
  eqAtU k t o h := t.ugetUInt64LE o h == k.bits
  sent := ⟨0xFFFFFFFFFFFFFFFF⟩
  isSent k := k.bits == 0xFFFFFFFFFFFFFFFF
  isEmptyAt t o := rd t (o + 0) == 0xFFFFFFFFFFFFFFFF
  isEmptyAtU t o h := t.ugetUInt64LE o h == 0xFFFFFFFFFFFFFFFF
  probeSlotU k t o h :=
    let v := t.ugetUInt64LE o h
    if v == k.bits then 1
    else if v == 0xFFFFFFFFFFFFFFFF then 0
    else 2
  hash k :=
    let h := k.bits * 0x9E3779B97F4A7C15
    h ^^^ (h >>> 29)
  size_writeAtU k t o h := Lean.Runtime.Big.BigNat.size_usetUInt64LE t o k.bits h

namespace PRec
@[inline] def hashAt (K : Type) [PRec K] (t : ByteArray) (o : Nat) : UInt64 := hfin (haccAt (K := K) t o 0xcbf29ce484222325)
@[inline] def toBytes {K : Type} [PRec K] (k : K) : ByteArray := pushTo k (ByteArray.emptyWithCapacity (8 * nw K))
end PRec

/-! ## Masked `USize` offset helpers -/

theorem and_le (x m : USize) : (x &&& m).toNat ≤ m.toNat := by
  rw [USize.toNat_and]; exact Nat.and_le_right

theorem size_uset_ba (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  cases a; simp [ByteArray.uset, ByteArray.size]

theorem offUsed {u : ByteArray} {m : USize} (husz : m.toNat + 1 ≤ u.size) (x : USize) :
    (x &&& m).toNat < u.size := by
  have h1 := and_le x m; omega

theorem offUsed_le {u : ByteArray} {m : USize} (husz : m.toNat + 1 ≤ u.size) {j : USize}
    (hj : j.toNat ≤ m.toNat) : j.toNat < u.size := by
  omega

@[inline] def slotOff (nw : Nat) (j : USize) : USize :=
  if nw == 1 then j <<< 3 else j * USize.ofNat (8 * nw)

theorem slotOff_toNat {nw : Nat} {j m : USize} (hj : j.toNat ≤ m.toNat)
    (hcap : (m.toNat + 1) * (8 * nw) ≤ 2 ^ 32) (hnw : 0 < nw ∧ 8 * nw < 2 ^ 32) :
    (slotOff nw j).toNat = j.toNat * (8 * nw) := by
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  unfold slotOff
  split
  · rename_i h1
    have hnw1 : nw = 1 := by simpa using h1
    subst hnw1
    simpa using Lean.Runtime.Big.BigNat.shiftLeft_toNat j (by omega)
  · have hmul : (j.toNat + 1) * (8 * nw) ≤ (m.toNat + 1) * (8 * nw) :=
      Nat.mul_le_mul_right (8 * nw) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hlt1 : 8 * nw < USize.size := by omega
    have hlt2 : j.toNat * (8 * nw) < USize.size := by omega
    rw [USize.toNat_mul, USize.toNat_ofNat_of_lt' hlt1]
    exact Nat.mod_eq_of_lt hlt2

theorem offSlot {b : ByteArray} {m : USize} {nw : Nat}
    (hsz : (m.toNat + 1) * (8 * nw) ≤ b.size)
    (hcap : (m.toNat + 1) * (8 * nw) ≤ 2 ^ 32)
    (hnw : 0 < nw ∧ 8 * nw < 2 ^ 32)
    {j : USize} (hj : j.toNat ≤ m.toNat) :
    (slotOff nw j).toNat + 8 * nw ≤ b.size := by
  rw [slotOff_toNat hj hcap hnw]
  have hmul : (j.toNat + 1) * (8 * nw) ≤ (m.toNat + 1) * (8 * nw) :=
    Nat.mul_le_mul_right (8 * nw) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem usize_sub_one_toNat_lt {f : USize} (h : (f == 0) = false) : (f - 1).toNat < f.toNat := by
  have hne : f ≠ 0 := by intro heq; subst heq; simp at h
  have hpos : 0 < f.toNat := Nat.pos_of_ne_zero (fun h0 => hne (USize.toNat_inj.mp h0))
  have h1 : (1 : USize) ≤ f := USize.le_iff_toNat_le.mpr (by simp; omega)
  rw [USize.toNat_sub_of_le f 1 h1]
  simp; omega

/-- V2: flat open addressing, records inline, all-ones sentinel word marks empty slots,
with a `Bool` flag for the sentinel key itself. `USize` masked bounds carried inline. -/
structure Tbl where
  data : ByteArray
  mask : USize
  count : USize
  hasSent : Bool
  hsz : (mask.toNat + 1) * 8 ≤ data.size
  hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32

def Tbl.cap (t : Tbl) : Nat := t.mask.toNat + 1

theorem off (t : Tbl) (x : USize) : ((x &&& t.mask) <<< 3).toNat + 8 ≤ t.data.size := by
  have h1 := and_le x t.mask
  have h2 := t.hcap
  have h3 := t.hsz
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  rw [Lean.Runtime.Big.BigNat.shiftLeft_toNat _ (by omega)]
  omega

def Tbl.empty (recB cap : Nat) : Tbl :=
  let r := if 8 ≤ recB ∧ recB < 2 ^ 32 then recB else 8
  let c := if 0 < cap ∧ cap * r ≤ 2 ^ 32 then cap else 1
  have hr : 8 ≤ r ∧ r < 2 ^ 32 := by dsimp [r]; split <;> omega
  have hc : 0 < c ∧ c * r ≤ 2 ^ 32 := by
    dsimp [c]; split
    · assumption
    · exact ⟨by omega, by omega⟩
  have hlt : c - 1 < USize.size := by
    have := USize.le_size
    have : c * 8 ≤ c * r := Nat.mul_le_mul_left c hr.1
    omega
  let mask : USize := USize.ofNat (c - 1)
  have hm : mask.toNat + 1 = c := by
    have := USize.toNat_ofNat_of_lt' hlt
    dsimp [mask]; omega
  { data := onesFast (c * r)
    mask
    count := 0
    hasSent := false
    hsz := by
      rw [onesFast_size, hm]
      exact Nat.mul_le_mul_left c hr.1
    hcap := by
      rw [hm]
      have : c * 8 ≤ c * r := Nat.mul_le_mul_left c hr.1
      omega }

instance : Inhabited Tbl :=
  ⟨{ data := ones 8, mask := 0, count := 0, hasSent := false,
     hsz := by rw [ones_size]; simp,
     hcap := by simp }⟩

/-- First slot from `i` that is free (holds the sentinel), within `fuel` probes; returns `j ≤ mask`
if free, else `mask + 1`. -/
@[specialize] def freeSlotU (K : Type) [PRec K] (data : ByteArray) (mask : USize)
    (hsz : (mask.toNat + 1) * (8 * PRec.nw K) ≤ data.size)
    (hcap : (mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32)
    (fuel i : USize) : USize :=
  if h : fuel == 0 then mask + 1
  else
    let j := i &&& mask
    if PRec.isEmptyAtU (K := K) data (slotOff (PRec.nw K) j) (offSlot hsz hcap hnw (and_le i mask)) then j
    else freeSlotU K data mask hsz hcap hnw (fuel - 1) (i + 1)
termination_by fuel.toNat
decreasing_by exact usize_sub_one_toNat_lt (by simpa using h)

/-- Rehash the first `n` old slots into the new data array; `none` if a probe finds no free slot. -/
@[specialize] def growGo (K : Type) [PRec K] (old : Tbl)
    (hszO : (old.mask.toNat + 1) * (8 * PRec.nw K) ≤ old.data.size)
    (hcapO : (old.mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32)
    (mask' : USize) (hcap' : (mask'.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32) :
    (n : Nat) → n ≤ old.mask.toNat + 1 →
    (data : ByteArray) → (mask'.toNat + 1) * (8 * PRec.nw K) ≤ data.size →
    Option ByteArray
  | 0, _, data, _ => some data
  | n + 1, hn, data, hsz' =>
    have hltO : n < USize.size := by
      have hs := USize.le_size
      have := old.hcap
      omega
    let nu : USize := USize.ofNat n
    have hnu : nu.toNat ≤ old.mask.toNat := by
      dsimp [nu]; rw [USize.toNat_ofNat_of_lt' hltO]; omega
    if PRec.isEmptyAtU (K := K) old.data (slotOff (PRec.nw K) nu) (offSlot hszO hcapO hnw hnu) then
      growGo K old hszO hcapO hnw mask' hcap' n (by omega) data hsz'
    else
      let k : K := PRec.readAtU old.data (slotOff (PRec.nw K) nu) (offSlot hszO hcapO hnw hnu)
      let j := freeSlotU K data mask' hsz' hcap' hnw (mask' + 1) (PRec.hash k).toUSize
      if hle : j ≤ mask' then
        have hj : j.toNat ≤ mask'.toNat := USize.le_iff_toNat_le.mp hle
        let data1 := PRec.writeAtU k data (slotOff (PRec.nw K) j) (offSlot hsz' hcap' hnw hj)
        growGo K old hszO hcapO hnw mask' hcap' n (by omega)
          data1 (by rw [PRec.size_writeAtU]; exact hsz')
      else none

@[noinline, specialize] def Tbl.grow {K : Type} [PRec K] (t : Tbl) : Option Tbl :=
  let recB := 8 * PRec.nw K
  let cap := t.mask.toNat + 1
  let cap' := cap * 2
  if h : cap * recB ≤ t.data.size ∧ cap' * recB ≤ 2 ^ 32 ∧ 0 < PRec.nw K ∧ recB < 2 ^ 32 then
    have hlt' : cap' - 1 < USize.size := by
      have hs := USize.le_size
      have h1 : cap' * 8 ≤ cap' * recB := Nat.mul_le_mul_left cap' (by omega)
      omega
    let mask' : USize := USize.ofNat (cap' - 1)
    have hm' : mask'.toNat + 1 = cap' := by
      dsimp [mask']; rw [USize.toNat_ofNat_of_lt' hlt']; omega
    have hcapO : (t.mask.toNat + 1) * recB ≤ 2 ^ 32 := by
      have : cap * recB ≤ cap' * recB := Nat.mul_le_mul_right recB (by omega)
      exact Nat.le_trans this h.2.1
    have hcap' : (mask'.toNat + 1) * recB ≤ 2 ^ 32 := by rw [hm']; exact h.2.1
    let d0 := onesFast (cap' * recB)
    have hd0 : (mask'.toNat + 1) * recB ≤ d0.size := by rw [hm', onesFast_size]; exact Nat.le_refl _
    match growGo K t h.1 hcapO h.2.2 mask' hcap' cap (Nat.le_refl _) d0 hd0 with
    | none => none
    | some data =>
      if hsz : (mask'.toNat + 1) * 8 ≤ data.size then
        some { data, mask := mask', count := t.count, hasSent := t.hasSent, hsz,
               hcap := by
                 have : (mask'.toNat + 1) * 8 ≤ (mask'.toNat + 1) * recB :=
                   Nat.mul_le_mul_left _ (by omega)
                 omega }
      else none
  else none

/-- Where non-sentinel `k` is or would go: returns `j ≤ mask` if slot `j` is free, `mask + 1` if `k`
was found, `mask + 2` if `fuel` ran out after `fuel + 1` probes. Single-array unboxed `USize` loop. -/
@[specialize] def probeU {K : Type} [PRec K] (k : K) (data : ByteArray) (mask : USize)
    (hsz : (mask.toNat + 1) * (8 * PRec.nw K) ≤ data.size)
    (hcap : (mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32)
    (fuel i : USize) : USize :=
  let j := i &&& mask
  let st := PRec.probeSlotU k data (slotOff (PRec.nw K) j) (offSlot hsz hcap hnw (and_le i mask))
  if st == 1 then mask + 1
  else if st == 0 then j
  else if h : fuel == 0 then mask + 2
  else probeU k data mask hsz hcap hnw (fuel - 1) (i + 1)
termination_by fuel.toNat
decreasing_by exact usize_sub_one_toNat_lt (by simpa using h)

/-- Cold path for inserting the sentinel key into `t.hasSent`. -/
@[noinline] def Tbl.placeSent (t : Tbl) : Option (Tbl × Bool) :=
  if t.hasSent then some (t, false)
  else
    let ⟨data, mask, count, _, hsz0, hcap0⟩ := t
    some ({ data, mask, count := count + 1, hasSent := true, hsz := hsz0, hcap := hcap0 }, true)

/-- Put `k` in the table if it is not there, given the record-width bounds. -/
@[inline] def Tbl.placeWith {K : Type} [PRec K] (t : Tbl) (k : K)
    (hsz : (t.mask.toNat + 1) * (8 * PRec.nw K) ≤ t.data.size)
    (hcap : (t.mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32) : Option (Tbl × Bool) :=
  let ⟨data, mask, count, hasSent, hsz0, hcap0⟩ := t
  if PRec.isSent k then
    Tbl.placeSent { data, mask, count, hasSent, hsz := hsz0, hcap := hcap0 }
  else
    let r := probeU k data mask hsz hcap hnw mask (PRec.hash k).toUSize
    if r == mask + 1 then
      some ({ data, mask, count, hasSent, hsz := hsz0, hcap := hcap0 }, false)
    else if hle : r ≤ mask then
      have hr : r.toNat ≤ mask.toNat := USize.le_iff_toNat_le.mp hle
      let data' := PRec.writeAtU k data (slotOff (PRec.nw K) r) (offSlot hsz hcap hnw hr)
      some ({ data := data', mask, count := count + 1, hasSent,
              hsz := by rw [PRec.size_writeAtU]; exact hsz0,
              hcap := hcap0 }, true)
    else none

/-- Put `k` in the table if it is not there; `true` when it was new, `none` when a probe found neither
the key nor a free slot. -/
@[inline] def Tbl.place {K : Type} [PRec K] (t : Tbl) (k : K) : Option (Tbl × Bool) :=
  let ⟨data, mask, count, hasSent, hsz0, hcap0⟩ := t
  if h1 : PRec.nw K = 1 then
    Tbl.placeWith { data, mask, count, hasSent, hsz := hsz0, hcap := hcap0 } k
      (by rw [h1]; exact hsz0)
      (by rw [h1]; exact hcap0)
      (by omega)
  else if h : (mask.toNat + 1) * (8 * PRec.nw K) ≤ data.size ∧
      (mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32 ∧
      0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32 then
    Tbl.placeWith { data, mask, count, hasSent, hsz := hsz0, hcap := hcap0 } k h.1 h.2.1 h.2.2
  else none

/-- Cold path: grow the table and place `k`. -/
@[noinline, specialize] def Tbl.growAndPlace {K : Type} [PRec K] (t : Tbl) (k : K) : Option (Tbl × Bool) :=
  match Tbl.grow (K := K) t with
  | none => none
  | some t' => Tbl.place t' k

/-- Insert `k`, growing first when the table is half full. -/
@[inline] def Tbl.insert {K : Type} [PRec K] (t : Tbl) (k : K) : Option (Tbl × Bool) :=
  let ⟨data, mask, count, hasSent, hsz, hcap⟩ := t
  if count ≥ (mask + 1) >>> 1 then
    Tbl.growAndPlace { data, mask, count, hasSent, hsz, hcap } k
  else
    Tbl.place { data, mask, count, hasSent, hsz, hcap } k

/-- Insert every record of every bucket into one table; the records that were new, in order.
`none`: an insert found no free slot. -/
@[specialize] def insertAll {K : Type} [PRec K] (t : Tbl) (buckets : Array (Array K)) : Option (Tbl × Array K) :=
  buckets.foldl (fun st b => b.foldl (fun st k =>
    match st with
    | none => none
    | some (t, fresh) =>
      match Tbl.insert (K := K) t k with
      | none => none
      | some (t', isNew) => some (t', if isNew then fresh.push k else fresh)) st) (some (t, #[]))

/-- The shard (table) a record lives in. -/
@[inline] def shardOf {K : Type} [PRec K] (nSh : Nat) (k : K) : Nat := ((PRec.hash k >>> 40).toNat) % nSh

structure Result where
  distinct : Nat
  levels : Nat
  ok : Bool
  /-- the search ran out of fuel or of table: no verdict at all -/
  unknown : Bool
  totalNs : Nat
  expandNs : Nat
  mergeNs : Nat
  succs : Nat

/-- Check and expand `f` records of the frontier from `j` on: whether all passed, and the buckets. -/
@[specialize] def runRange {K : Type} [Inhabited K] (step : K → Array (Array K) → Bool × Array (Array K))
    (frontier : Array K) : Nat → Nat → Bool → Array (Array K) → Bool × Array (Array K)
  | 0, _, g, acc => (g, acc)
  | f + 1, j, g, acc =>
    let r := step frontier[j]! acc
    runRange step frontier f (j + 1) (g && r.1) r.2

/-- The chunk `c` of the batch `[lo, hi)`, cut into pieces of `size` records. -/
@[specialize] def runChunk {K : Type} [Inhabited K] (nSh : Nat) (step : K → Array (Array K) → Bool × Array (Array K))
    (frontier : Array K) (lo hi size c : Nat) : Bool × Array (Array K) :=
  runRange step frontier (min hi (lo + (c + 1) * size) - (lo + c * size)) (lo + c * size) true
    (Array.replicate nSh #[])

/-- One expanded batch: for each chunk of the frontier slice `[lo, hi)`, whether every record passed
its check, and the successors, in the bucket of their shard. -/
@[specialize] def expandBatch {K : Type} [PRec K] [Inhabited K] (threads nSh : Nat)
    (step : K → Array (Array K) → Bool × Array (Array K)) (frontier : Array K) (lo hi : Nat) :
    Array (Bool × Array (Array K)) :=
  let nChunks := if threads ≤ 1 then 1 else threads * 4
  let size := (hi - lo + nChunks - 1) / nChunks
  if threads ≤ 1 then #[runChunk nSh step frontier lo hi size 0]
  else ((Array.range nChunks).map fun c => Task.spawn (prio := .dedicated) fun _ => runChunk nSh step frontier lo hi size c).map Task.get

/-- Collect the shards' results in order; any failed shard fails the batch. -/
def comb {K : Type} (st : Option (Array Tbl × Array K)) (r : Option (Tbl × Array K)) : Option (Array Tbl × Array K) :=
  match st, r with
  | some (ts, fr), some (t, f) => some (ts.push t, fr ++ f)
  | _, _ => none

/-- Merge one expanded batch: shard `i` takes the records every chunk put in bucket `i`; the new records
are collected shard by shard. -/
@[specialize] def mergeBatch {K : Type} [PRec K] (threads : Nat) (shards : Array Tbl)
    (outs : Array (Bool × Array (Array K))) : Option (Array Tbl × Array K) :=
  -- each table is handed to its merge by value, so it is updated in place
  let rs : Array (Option (Tbl × Array K)) :=
    if threads ≤ 1 then shards.mapIdx fun i t => insertAll t (outs.map fun o => o.2[i]!)
    else (shards.mapIdx fun i t => Task.spawn (prio := .dedicated) fun _ => insertAll t (outs.map fun o => o.2[i]!)).map Task.get
  rs.foldl comb (some (#[], #[]))

/-- The answer of the pure loop. -/
inductive Verdict | done | violation | unknown

/-- The loop, pure. `fuel` bounds the number of batches; running out of it is `unknown`. -/
@[specialize] def core {K : Type} [PRec K] [Inhabited K] (threads nSh batch : Nat)
    (step : K → Array (Array K) → Bool × Array (Array K)) :
    Nat → Array Tbl → Array K → Nat → Array K → Nat → Verdict × Array Tbl × Nat
  | 0, shards, front, lo, next, levels =>
    if lo ≥ front.size && next.isEmpty then (.done, shards, levels) else (.unknown, shards, levels)
  | n + 1, shards, front, lo, next, levels =>
    if lo ≥ front.size then
      if next.isEmpty then (.done, shards, levels) else core threads nSh batch step n shards next 0 #[] (levels + 1)
    else
      let hi := min front.size (lo + batch)
      let outs := expandBatch threads nSh step front lo hi
      if outs.any (fun o => !o.1) then (.violation, shards, levels)
      else match mergeBatch threads shards outs with
        | none => (.unknown, #[], levels)
        | some (shards', fresh) => core threads nSh batch step n shards' front hi (next ++ fresh) levels

/-- The start: the initial records merged into fresh tables. -/
@[specialize] def startShards {K : Type} [PRec K] (nSh cap0 : Nat) (init : Array K) :
    Option (Array Tbl × Array K) :=
  let empty : Array (Array K) := Array.replicate nSh #[]
  let b0 := init.foldl (fun a k => a.modify (shardOf nSh k) (·.push k)) empty
  let shards : Array Tbl := Array.replicate nSh (Tbl.empty (8 * PRec.nw K) cap0)
  mergeBatch 1 shards #[(true, b0)]

/-- The whole search, pure: `none` when the start failed. -/
@[specialize] def search {K : Type} [PRec K] [Inhabited K] (threads nSh batch cap0 fuel : Nat)
    (step : K → Array (Array K) → Bool × Array (Array K)) (init : Array K) :
    Option (Verdict × Array Tbl × Nat) :=
  match startShards nSh cap0 init with
  | none => none
  | some (shards, front) => some (core threads nSh batch step fuel shards front 0 #[] 0)

/-- The successors of one expansion that count: the packed outcomes `outs` of a record, each read by
`succOf` as a successor record or `none` (an error or an overflow), and `keep` the state
constraints. The count and the buckets, as the loop's step accumulates them. -/
@[inline] def keptFold {K α : Type} [PRec K] (nSh : Nat) (succOf : α → Option K) (keep : K → Bool)
    (outs : List α) (acc : Array (Array K)) : Nat × Array (Array K) :=
  outs.foldl (fun r p => match succOf p with
    | some k' => if keep k' then (r.1 + 1, r.2.modify (shardOf nSh k') (·.push k')) else r
    | none => r) (0, acc)

/-- The step of a packed model. `outs k0` are the packed outcomes of all its actions. A record whose
outcomes include an error or an overflow fails its check; otherwise it passes when its state is
fine (`sOk`) and it has a kept successor or is allowed to end (`term`). -/
@[inline] def mkStep {K α : Type} [PRec K] (nSh : Nat) (outs : K → List α) (succOf : α → Option K)
    (keep : K → Bool) (sOk : K → Bool) (term : K → Bool) (k0 : K) (acc : Array (Array K)) :
    Bool × Array (Array K) :=
  let os := outs k0
  if os.any (fun p => (succOf p).isNone) then (false, acc)
  else
    let r := keptFold nSh succOf keep os acc
    (sOk k0 && (r.1 > 0 || term k0), r.2)

/-- The loop. `step k acc` checks `k`, and pushes its successors into the per-shard buckets `acc`;
its `Bool` is false on a violation. Everything but the clock is the pure `search`. -/
@[specialize] def bfs {K : Type} [PRec K] [Inhabited K] (threads nSh : Nat)
    (step : K → Array (Array K) → Bool × Array (Array K)) (init : Array K) (cap0 : Nat := 1024)
    (batch : Nat := 262144) (fuel : Nat := 1 <<< 62) : IO Result := do
  let t0 ← Counters.start
  let r ← IO.lazyPure fun _ => search threads nSh batch cap0 fuel step init
  let t1 ← Counters.stop
  match r with
  | some (v, shards, levels) =>
    let distinct := shards.foldl (fun a s => a + s.count.toNat) 0
    return { distinct, levels, ok := (match v with | .done => true | _ => false),
             unknown := (match v with | .unknown => true | _ => false), totalNs := t1 - t0,
             expandNs := 0, mergeNs := 0, succs := 0 }
  | none => return { distinct := 0, levels := 0, ok := false, unknown := true, totalNs := t1 - t0, expandNs := 0, mergeNs := 0, succs := 0 }

end TF.PLoop
