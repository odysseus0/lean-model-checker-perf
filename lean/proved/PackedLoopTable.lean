import PackedLoop
import PackedLoopProof

/-! # The packed table is a visited set (milestone E2)

`Tbl` (open addressing, one flag byte per slot, records inline) and the 64-shard array of them are
instances of `TF.PLoopProof.VSet`. Membership is "some occupied slot holds the key", so what is
proved is: every occupied slot holds an inserted key, after `insert k` some slot holds `k`, and a
rehash (growth) keeps the set of held keys. There is no probe-chain invariant and no count: a
lookup that missed a present key would only insert it twice, which the loop's soundness does not
depend on (`PackedLoopProof`). A probe that finds neither the key nor a free slot answers `none`. -/

set_option linter.deprecated false

namespace TF.PLoop

open ByteArray

theorem word_rt (w : UInt64) :
    w.toUInt8.toUInt64 ||| ((w >>> 8).toUInt8.toUInt64 <<< 8) ||| ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt64 <<< 24) ||| ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((w >>> 40).toUInt8.toUInt64 <<< 40) ||| ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h8 : ∀ (x : BitVec 64) (j : Nat) (hj : j < 64), (x % 256#64)[j] = (decide (j < 8) && x[j]) := by
    intro x j hj
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_umod, show (256#64).toNat = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, BitVec.getElem_eq_testBit_toNat]
  simp [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getElem_or, BitVec.getElem_shiftLeft, h8, BitVec.getElem_ushiftRight]
  rcases (by omega : (0 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · simp [decide_eq_true (show i < 8 from by omega), decide_eq_true (show i < 16 from by omega), decide_eq_true (show i < 24 from by omega), decide_eq_true (show i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_true (show i - 8 < 8 from by omega), decide_eq_true (show i - 16 < 8 from by omega), decide_eq_true (show i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega)]
  · have e : 8 + (i - 8) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_true (show i < 16 from by omega), decide_eq_true (show i < 24 from by omega), decide_eq_true (show i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_true (show i - 8 < 8 from by omega), decide_eq_true (show i - 16 < 8 from by omega), decide_eq_true (show i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 16 + (i - 16) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_true (show i < 24 from by omega), decide_eq_true (show i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_true (show i - 16 < 8 from by omega), decide_eq_true (show i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 24 + (i - 24) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_true (show i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_true (show i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 32 + (i - 32) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_false (show ¬ i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_false (show ¬ i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 40 + (i - 40) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_false (show ¬ i < 32 from by omega), decide_eq_false (show ¬ i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_false (show ¬ i - 24 < 8 from by omega), decide_eq_false (show ¬ i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 48 + (i - 48) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_false (show ¬ i < 32 from by omega), decide_eq_false (show ¬ i < 40 from by omega), decide_eq_false (show ¬ i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_false (show ¬ i - 24 < 8 from by omega), decide_eq_false (show ¬ i - 32 < 8 from by omega), decide_eq_false (show ¬ i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 56 + (i - 56) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_false (show ¬ i < 32 from by omega), decide_eq_false (show ¬ i < 40 from by omega), decide_eq_false (show ¬ i < 48 from by omega), decide_eq_false (show ¬ i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_false (show ¬ i - 24 < 8 from by omega), decide_eq_false (show ¬ i - 32 < 8 from by omega), decide_eq_false (show ¬ i - 40 < 8 from by omega), decide_eq_false (show ¬ i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]

theorem get!_eq (t : ByteArray) (i : Nat) : t.get! i = t[i]! := by
  show t.data[i]! = t[i]!
  by_cases h : i < t.size
  · rw [getElem!_pos t i h, getElem!_pos t.data i h]; rfl
  · rw [getElem!_neg t i h, getElem!_neg t.data i h]

theorem ba_uget_eq (a : ByteArray) (i : USize) (h : i.toNat < a.size) :
    a.uget i h = a.get! i.toNat := by
  cases a with | mk data =>
  change data[i.toNat]'h = data[i.toNat]!
  exact (getElem!_pos data i.toNat h).symm

theorem ba_uset_eq (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    a.uset i v h = a.set! i.toNat v := by
  cases a with | mk data =>
  simp only [ByteArray.uset, ByteArray.set!, Array.uset]
  congr 1
  simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, show i.toNat < data.size from h]

theorem ugetUInt64LE_eq_rd (t : ByteArray) (o : USize) (h : o.toNat + 8 ≤ t.size) :
    t.ugetUInt64LE o h = rd t o.toNat := by
  simp only [ByteArray.ugetUInt64LE, rd]
  have g : ∀ k (hk : o.toNat + k < t.size), t.get! (o.toNat + k) = t[o.toNat + k] := by
    intro k hk
    show t.data[o.toNat + k]! = t.data[o.toNat + k]'hk
    exact getElem!_pos t.data (o.toNat + k) hk
  rw [show t.get! o.toNat = t.get! (o.toNat + 0) from rfl,
    g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega),
    g 4 (by omega), g 5 (by omega), g 6 (by omega), g 7 (by omega)]

theorem usetUInt64LE_eq_wr (t : ByteArray) (o : USize) (w : UInt64) (h : o.toNat + 8 ≤ t.size) :
    t.usetUInt64LE o w h = wr t o.toNat w := rfl

theorem size_wr (t : ByteArray) (o : Nat) (w : UInt64) : (wr t o w).size = t.size := by
  simp [wr]

theorem get!_wr (t : ByteArray) (o : Nat) (w : UInt64) (h : o + 8 ≤ t.size) (j : Nat) :
    (wr t o w).get! j =
      if j = o then w.toUInt8 else if j = o + 1 then (w >>> 8).toUInt8 else if j = o + 2 then (w >>> 16).toUInt8
      else if j = o + 3 then (w >>> 24).toUInt8 else if j = o + 4 then (w >>> 32).toUInt8
      else if j = o + 5 then (w >>> 40).toUInt8 else if j = o + 6 then (w >>> 48).toUInt8
      else if j = o + 7 then (w >>> 56).toUInt8 else t.get! j := by
  simp only [wr, get!_eq]
  simp (disch := (simp only [size_set!]; omega)) only [getElem!_set!]
  rcases (by omega : j < o ∨ j = o ∨ j = o + 1 ∨ j = o + 2 ∨ j = o + 3 ∨ j = o + 4 ∨ j = o + 5 ∨ j = o + 6 ∨
      j = o + 7 ∨ o + 8 ≤ j) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · simp [show o ≠ j by omega, show o + 1 ≠ j by omega, show o + 2 ≠ j by omega, show o + 3 ≠ j by omega, show o + 4 ≠ j by omega, show o + 5 ≠ j by omega, show o + 6 ≠ j by omega, show o + 7 ≠ j by omega, show j ≠ o by omega, show j ≠ o + 1 by omega, show j ≠ o + 2 by omega, show j ≠ o + 3 by omega, show j ≠ o + 4 by omega, show j ≠ o + 5 by omega, show j ≠ o + 6 by omega, show j ≠ o + 7 by omega]
  · subst h0; simp (disch := first | omega | (simp only [size_wr]; omega)) [getElem!_set!_self]
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · simp [show o ≠ j by omega, show o + 1 ≠ j by omega, show o + 2 ≠ j by omega, show o + 3 ≠ j by omega, show o + 4 ≠ j by omega, show o + 5 ≠ j by omega, show o + 6 ≠ j by omega, show o + 7 ≠ j by omega, show j ≠ o by omega, show j ≠ o + 1 by omega, show j ≠ o + 2 by omega, show j ≠ o + 3 by omega, show j ≠ o + 4 by omega, show j ≠ o + 5 by omega, show j ≠ o + 6 by omega, show j ≠ o + 7 by omega]

theorem rd_wr_same (t : ByteArray) (o : Nat) (w : UInt64) (h : o + 8 ≤ t.size) : rd (wr t o w) o = w := by
  simp only [rd, get!_wr t o w h]
  simp
  exact word_rt w

theorem rd_wr_ne (t : ByteArray) (o o' : Nat) (w : UInt64) (h : o + 8 ≤ t.size) (hd : o' + 8 ≤ o ∨ o + 8 ≤ o') :
    rd (wr t o w) o' = rd t o' := by
  simp only [rd, get!_wr t o w h]
  simp (disch := first | omega | (simp only [size_wr]; omega)) [if_neg]

theorem get!_wr_out (t : ByteArray) (o : Nat) (w : UInt64) (h : o + 8 ≤ t.size) (j : Nat)
    (hj : j < o ∨ o + 8 ≤ j) : (wr t o w).get! j = t.get! j := by
  rw [get!_wr t o w h j]
  simp (disch := omega) [if_neg]

theorem rd_congr (t t' : ByteArray) (o : Nat) (h : ∀ j, o ≤ j → j < o + 8 → t.get! j = t'.get! j) :
    rd t o = rd t' o := by
  simp only [rd]
  rw [h o (by omega) (by omega), h (o + 1) (by omega) (by omega), h (o + 2) (by omega) (by omega),
    h (o + 3) (by omega) (by omega), h (o + 4) (by omega) (by omega), h (o + 5) (by omega) (by omega),
    h (o + 6) (by omega) (by omega), h (o + 7) (by omega) (by omega)]

/-- Reading a word after later writes elsewhere, then the write that put it there. -/
macro "rdw" : tactic =>
  `(tactic| (repeat rw [rd_wr_ne _ _ _ _ (by first | omega | (simp only [size_wr]; omega)) (by omega)]
             rw [rd_wr_same _ _ _ (by first | omega | (simp only [size_wr]; omega))]))

/-- Reading a word after writes that are all elsewhere. -/
macro "rdn" : tactic =>
  `(tactic| (repeat rw [rd_wr_ne _ _ _ _ (by first | omega | (simp only [size_wr]; omega)) (by omega)]))

macro "gout" : tactic =>
  `(tactic| (repeat rw [get!_wr_out _ _ _ (by first | omega | (simp only [size_wr]; omega)) _ (by omega)]))

/-- What a record layout must satisfy for the table: reading is the inverse of writing, a write
touches only its own bytes, a read looks only at its own bytes, and the key test is equality with
the key read. -/
class PRecLaws (K : Type) [PRec K] : Prop where
  nw_pos : 0 < PRec.nw K
  nw_bound : 8 * PRec.nw K < 2 ^ 32
  eqAt_iff : ∀ (k : K) d o, PRec.eqAt k d o = true ↔ PRec.readAt (K := K) d o = k
  readAt_write : ∀ (k : K) d o, o + 8 * PRec.nw K ≤ d.size → PRec.readAt (K := K) (PRec.writeAt k d o) o = k
  frame_write : ∀ (k : K) d o j, o + 8 * PRec.nw K ≤ d.size → (j < o ∨ o + 8 * PRec.nw K ≤ j) →
    (PRec.writeAt k d o).get! j = d.get! j
  readAt_congr : ∀ d d' o, (∀ j, o ≤ j → j < o + 8 * PRec.nw K → d.get! j = d'.get! j) →
    PRec.readAt (K := K) d o = PRec.readAt (K := K) d' o
  size_write : ∀ (k : K) d o, (PRec.writeAt k d o).size = d.size
  readAtU_eq : ∀ d o h, PRec.readAtU (K := K) d o h = PRec.readAt (K := K) d o.toNat
  writeAtU_eq : ∀ (k : K) d o h, PRec.writeAtU k d o h = PRec.writeAt k d o.toNat
  eqAtU_eq : ∀ (k : K) d o h, PRec.eqAtU k d o h = PRec.eqAt k d o.toNat

instance : PRecLaws UInt64 where
  nw_pos := by simp [PRec.nw]
  nw_bound := by simp [PRec.nw]
  eqAt_iff := by intro k d o; simp [PRec.eqAt, PRec.readAt]
  readAt_write := by
    intro k d o h; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; rdw
  frame_write := by
    intro k d o j h hj; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    exact rd_congr _ _ _ (fun j h1 h2 => h j h1 (by omega))
  size_write := by intro k d o; simp [PRec.writeAt, size_wr]
  readAtU_eq := by
    intro d o h
    simp only [PRec.readAtU, PRec.readAt, Nat.add_zero]
    exact ugetUInt64LE_eq_rd d o h
  writeAtU_eq := by
    intro k d o h
    simp only [PRec.writeAtU, PRec.writeAt, Nat.add_zero]
    exact usetUInt64LE_eq_wr d o k h
  eqAtU_eq := by
    intro k d o h
    simp only [PRec.eqAtU, PRec.eqAt, Nat.add_zero]
    rw [ugetUInt64LE_eq_rd d o h]

instance : PRecLaws PackedState where
  nw_pos := by simp [PRec.nw]
  nw_bound := by simp [PRec.nw]
  eqAt_iff := by intro ⟨b⟩ d o; simp [PRec.eqAt, PRec.readAt]
  readAt_write := by
    intro ⟨b⟩ d o h; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; congr 1; rdw
  frame_write := by
    intro ⟨b⟩ d o j h hj; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    simp only [PRec.readAt]; congr 1
    exact rd_congr _ _ _ (fun j h1 h2 => h j h1 (by omega))
  size_write := by intro ⟨b⟩ d o; simp [PRec.writeAt, size_wr]
  readAtU_eq := by
    intro d o h
    simp only [PRec.readAtU, PRec.readAt, Nat.add_zero]
    rw [ugetUInt64LE_eq_rd d o h]
  writeAtU_eq := by
    intro ⟨b⟩ d o h
    simp only [PRec.writeAtU, PRec.writeAt, Nat.add_zero]
    exact usetUInt64LE_eq_wr d o b h
  eqAtU_eq := by
    intro ⟨b⟩ d o h
    simp only [PRec.eqAtU, PRec.eqAt, Nat.add_zero]
    rw [ugetUInt64LE_eq_rd d o h]


/-! ## The table -/

theorem get!_oob (t : ByteArray) (i : Nat) (h : t.size ≤ i) : t.get! i = 0 := by
  rw [get!_eq, getElem!_neg t i (by omega)]; rfl

theorem get!_append_zero (a : ByteArray) (ha : ∀ i, a.get! i = 0) (i : Nat) : (a ++ a).get! i = 0 := by
  by_cases h : i < (a ++ a).size
  · rw [get!_eq, getElem!_pos (a ++ a) i h]
    by_cases h1 : i < a.size
    · rw [getElem_append_left h1, ← getElem!_pos a i h1, ← get!_eq, ha]
    · have h2 : i - a.size < a.size := by rw [size_append] at h; omega
      rw [getElem_append_right (by omega), ← getElem!_pos a (i - a.size) h2, ← get!_eq, ha]
  · exact get!_oob _ _ (by omega)

theorem zeros_spec (n : Nat) : (zeros n).size = n ∧ ∀ i, (zeros n).get! i = 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [zeros]
    split
    · split
      · rename_i h0; subst h0; exact ⟨rfl, fun i => get!_oob _ _ (by simp)⟩
      · rename_i h0
        have : n = 1 := by omega
        subst this
        refine ⟨by simp, fun i => ?_⟩
        rw [get!_eq, getElem!_push]
        split <;> simp_all [getElem!_neg] <;> rfl
    · rename_i h
      obtain ⟨hs, hz⟩ := ih (n / 2) (by omega)
      have hb : ∀ i, (zeros (n / 2) ++ zeros (n / 2)).get! i = 0 := get!_append_zero _ hz
      have hbs : (zeros (n / 2) ++ zeros (n / 2)).size = n / 2 + n / 2 := by rw [size_append, hs]
      split
      · refine ⟨by rw [size_push, hbs]; omega, fun i => ?_⟩
        rw [get!_eq, getElem!_push]
        split
        · rfl
        · rw [← get!_eq, hb]
      · exact ⟨by rw [hbs]; omega, hb⟩

/-- The table is well formed: the arrays are as long as the capacity says and fit in 32-bit offsets. -/
def Tbl.WF (K : Type) [PRec K] (t : Tbl) : Prop :=
  t.data.size = (t.mask.toNat + 1) * (8 * PRec.nw K) ∧
  t.used.size = t.mask.toNat + 1 ∧
  (t.mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32

/-- `k` is held by an occupied slot of the arrays. -/
def AMem (K : Type) [PRec K] (cap : Nat) (d u : ByteArray) (k : K) : Prop :=
  ∃ i, i < cap ∧ u.get! i ≠ 0 ∧ PRec.readAt (K := K) d (i * (8 * PRec.nw K)) = k

def Tbl.Mem (K : Type) [PRec K] (t : Tbl) (k : K) : Prop := AMem K (t.mask.toNat + 1) t.data t.used k

section table
variable {K : Type} [PRec K] [PRecLaws K]

theorem slot_disj (R m j : Nat) (h : m ≠ j) : m * R + R ≤ j * R ∨ j * R + R ≤ m * R := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; have := Nat.mul_le_mul_right R (show m + 1 ≤ j by omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this
  · right; have := Nat.mul_le_mul_right R (show j + 1 ≤ m by omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this

theorem set1_get (u : ByteArray) (j m : Nat) (h : j < u.size) :
    (u.set! j 1).get! m = if j = m then 1 else u.get! m := by
  rw [get!_eq, getElem!_set! _ _ _ _ h, get!_eq]

/-- Writing `k` into a free slot of a well-sized pair of arrays adds exactly `k`. -/
theorem amem_place {cap : Nat} {d u : ByteArray} (hd : d.size = cap * (8 * PRec.nw K)) (hu : u.size = cap)
    {j : Nat} (hj : j < cap) (hfree : u.get! j = 0) (k : K) (x : K) :
    AMem K cap (PRec.writeAt k d (j * (8 * PRec.nw K))) (u.set! j 1) x ↔ AMem K cap d u x ∨ x = k := by
  have hR := PRecLaws.nw_pos (K := K)
  have hjd : j * (8 * PRec.nw K) + 8 * PRec.nw K ≤ d.size := by
    have := Nat.mul_le_mul_right (8 * PRec.nw K) (show j + 1 ≤ cap by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have frame : ∀ m, m ≠ j → PRec.readAt (K := K) (PRec.writeAt k d (j * (8 * PRec.nw K))) (m * (8 * PRec.nw K)) =
      PRec.readAt (K := K) d (m * (8 * PRec.nw K)) := by
    intro m hmj
    have hd2 := slot_disj (8 * PRec.nw K) m j hmj
    exact PRecLaws.readAt_congr _ _ _ (fun j' h1 h2 => PRecLaws.frame_write k d _ j' hjd (by omega))
  constructor
  · rintro ⟨m, hm, hum, hr⟩
    by_cases hmj : m = j
    · subst hmj
      right; rw [← hr]; exact PRecLaws.readAt_write k d _ hjd
    · left
      rw [set1_get u j m (by omega), if_neg (fun h => hmj h.symm)] at hum
      exact ⟨m, hm, hum, by rw [← frame m hmj]; exact hr⟩
  · rintro (⟨m, hm, hum, hr⟩ | rfl)
    · have hmj : m ≠ j := by rintro rfl; exact hum hfree
      refine ⟨m, hm, ?_, by rw [frame m hmj]; exact hr⟩
      rw [set1_get u j m (by omega), if_neg (fun h => hmj h.symm)]; exact hum
    · exact ⟨j, hj, by rw [set1_get u j j (by omega), if_pos rfl]; decide, PRecLaws.readAt_write x d _ hjd⟩

theorem mask_add1_toNat {m : USize} (hcap : (m.toNat + 1) * 8 ≤ 2 ^ 32) :
    (m + 1).toNat = m.toNat + 1 := by
  have hs : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  rw [USize.toNat_add]; simp
  exact Nat.mod_eq_of_lt (by omega)

theorem mask_add2_toNat {m : USize} (hcap : (m.toNat + 1) * 8 ≤ 2 ^ 32) :
    (m + 2).toNat = m.toNat + 2 := by
  have hs : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  rw [USize.toNat_add]; simp
  exact Nat.mod_eq_of_lt (by omega)

theorem freeSlotU_spec (used : ByteArray) (mask : USize) (husz : mask.toNat + 1 ≤ used.size)
    (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32) :
    ∀ n (fuel i : USize), fuel.toNat = n →
      freeSlotU used mask husz fuel i ≤ mask →
      (freeSlotU used mask husz fuel i).toNat < mask.toNat + 1 ∧
      used.get! (freeSlotU used mask husz fuel i).toNat = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fuel i hfn
    rw [freeSlotU]
    dsimp only
    split
    · intro hle
      have h1 := USize.le_iff_toNat_le.mp hle
      rw [mask_add1_toNat hcap] at h1
      omega
    · rename_i h0
      split
      · rename_i hz
        intro _
        have hj : (i &&& mask).toNat ≤ mask.toNat := and_le i mask
        refine ⟨by omega, ?_⟩
        rw [← ba_uget_eq used (i &&& mask) (offUsed husz i)]
        simpa using hz
      · have hlt : (fuel - 1).toNat < n := by
          rw [← hfn]; exact usize_sub_one_toNat_lt (by simpa using h0)
        exact ih (fuel - 1).toNat hlt (fuel - 1) (i + 1) rfl

theorem probeU_spec (k : K) (data used : ByteArray) (mask : USize)
    (hsz : (mask.toNat + 1) * (8 * PRec.nw K) ≤ data.size)
    (husz : mask.toNat + 1 ≤ used.size)
    (hcap : (mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32) :
    ∀ n (fuel i : USize), fuel.toNat = n →
      (probeU k data used mask hsz husz hcap hnw fuel i = mask + 1 →
        ∃ j, j < mask.toNat + 1 ∧ used.get! j ≠ 0 ∧ PRec.eqAt k data (j * (8 * PRec.nw K)) = true) ∧
      (probeU k data used mask hsz husz hcap hnw fuel i ≤ mask →
        (probeU k data used mask hsz husz hcap hnw fuel i).toNat < mask.toNat + 1 ∧
        used.get! (probeU k data used mask hsz husz hcap hnw fuel i).toNat = 0) := by
  have hcap8 : (mask.toNat + 1) * 8 ≤ 2 ^ 32 := by
    have : (mask.toNat + 1) * 8 ≤ (mask.toNat + 1) * (8 * PRec.nw K) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fuel i hfn
    rw [probeU]
    dsimp only
    split
    · rename_i h0
      constructor
      · intro heq
        have := congrArg USize.toNat heq
        rw [mask_add2_toNat hcap8, mask_add1_toNat hcap8] at this
        omega
      · intro hle
        have := USize.le_iff_toNat_le.mp hle
        rw [mask_add2_toNat hcap8] at this
        omega
    · rename_i h0
      split
      · rename_i hz
        have hj : (i &&& mask).toNat ≤ mask.toNat := and_le i mask
        constructor
        · intro heq
          have := congrArg USize.toNat heq
          rw [mask_add1_toNat hcap8] at this
          omega
        · intro _
          refine ⟨by omega, ?_⟩
          rw [← ba_uget_eq used (i &&& mask) (offUsed husz i)]
          simpa using hz
      · rename_i hnz
        split
        · rename_i heq
          have hj : (i &&& mask).toNat ≤ mask.toNat := and_le i mask
          constructor
          · intro _
            refine ⟨(i &&& mask).toNat, by omega, ?_, ?_⟩
            · rw [← ba_uget_eq used (i &&& mask) (offUsed husz i)]
              simpa using hnz
            · rw [PRecLaws.eqAtU_eq, slotOff_toNat hj hcap hnw] at heq
              exact heq
          · intro hle
            have := USize.le_iff_toNat_le.mp hle
            rw [mask_add1_toNat hcap8] at this
            omega
        · have hlt : (fuel - 1).toNat < n := by
            rw [← hfn]; exact usize_sub_one_toNat_lt (by simpa using h0)
          exact ih (fuel - 1).toNat hlt (fuel - 1) (i + 1) rfl

/-- Rehashing the first `n` old slots adds exactly their keys. -/
theorem growGo_spec (old : Tbl)
    (hszO : (old.mask.toNat + 1) * (8 * PRec.nw K) ≤ old.data.size)
    (hcapO : (old.mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32)
    (mask' : USize) (hcap' : (mask'.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32) :
    ∀ n (hn : n ≤ old.mask.toNat + 1) d hsz' u husz' d' u',
      d.size = (mask'.toNat + 1) * (8 * PRec.nw K) → u.size = mask'.toNat + 1 →
      growGo K old hszO hcapO hnw mask' hcap' n hn d hsz' u husz' = some (d', u') →
      d'.size = (mask'.toNat + 1) * (8 * PRec.nw K) ∧ u'.size = mask'.toNat + 1 ∧
      ∀ x, AMem K (mask'.toNat + 1) d' u' x ↔ AMem K (mask'.toNat + 1) d u x ∨
        ∃ i, i < n ∧ old.used.get! i ≠ 0 ∧ PRec.readAt (K := K) old.data (i * (8 * PRec.nw K)) = x := by
  have hcap'8 : (mask'.toNat + 1) * 8 ≤ 2 ^ 32 := by
    have : (mask'.toNat + 1) * 8 ≤ (mask'.toNat + 1) * (8 * PRec.nw K) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  intro n
  induction n with
  | zero =>
    intro hn d hsz' u husz' d' u' hd hu h
    simp only [growGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hd, hu, fun x => by simp⟩
  | succ n ih =>
    intro hn d hsz' u husz' d' u' hd hu h
    simp only [growGo] at h
    have hltO : n < USize.size := by
      have hs := USize.le_size; have := old.hcap; omega
    have hnuEq : (USize.ofNat n).toNat = n := USize.toNat_ofNat_of_lt' hltO
    split at h
    · rename_i h0
      have h0' : old.used.get! n = 0 := by
        rw [ba_uget_eq, hnuEq] at h0
        simpa using h0
      obtain ⟨a, b, c⟩ := ih (by omega) d hsz' u husz' d' u' hd hu h
      refine ⟨a, b, fun x => (c x).trans ?_⟩
      constructor
      · rintro (h1 | ⟨i, hi, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨i, by omega, h2⟩
      · rintro (h1 | ⟨i, hi, h2, h3⟩)
        · exact Or.inl h1
        · have : i ≠ n := by rintro rfl; exact h2 h0'
          exact Or.inr ⟨i, by omega, h2, h3⟩
    · rename_i h0
      have h0' : old.used.get! n ≠ 0 := by
        rw [ba_uget_eq, hnuEq] at h0
        simpa using h0
      split at h
      · rename_i hle
        have hnu : (USize.ofNat n).toNat ≤ old.mask.toNat := by rw [hnuEq]; omega
        let k : K := PRec.readAtU old.data (slotOff (PRec.nw K) (USize.ofNat n)) (offSlot hszO hcapO hnw hnu)
        have hkEq : k = PRec.readAt (K := K) old.data (n * (8 * PRec.nw K)) := by
          dsimp [k]
          rw [PRecLaws.readAtU_eq, slotOff_toNat hnu hcapO hnw, hnuEq]
        let j : USize := freeSlotU u mask' husz' (mask' + 1) (PRec.hash k).toUSize
        obtain ⟨hjc, hjf⟩ := freeSlotU_spec u mask' husz' hcap'8 _ (mask' + 1) (PRec.hash k).toUSize rfl hle
        have hjd : (slotOff (PRec.nw K) j).toNat = j.toNat * (8 * PRec.nw K) :=
          slotOff_toNat (USize.le_iff_toNat_le.mp hle) hcap' hnw
        have hd1Eq : PRec.writeAtU k d (slotOff (PRec.nw K) j) (offSlot hsz' hcap' hnw (USize.le_iff_toNat_le.mp hle)) =
            PRec.writeAt k d (j.toNat * (8 * PRec.nw K)) := by
          rw [PRecLaws.writeAtU_eq, hjd]
        have hu1Eq : u.uset j 1 (offUsed_le husz' (USize.le_iff_toNat_le.mp hle)) = u.set! j.toNat 1 :=
          ba_uset_eq u j 1 _
        have hd1 : (PRec.writeAtU k d (slotOff (PRec.nw K) j) (offSlot hsz' hcap' hnw (USize.le_iff_toNat_le.mp hle))).size =
            (mask'.toNat + 1) * (8 * PRec.nw K) := by rw [PRec.size_writeAtU]; exact hd
        have hu1 : (u.uset j 1 (offUsed_le husz' (USize.le_iff_toNat_le.mp hle))).size = mask'.toNat + 1 := by
          rw [size_uset_ba]; exact hu
        obtain ⟨a, b, c⟩ := ih (by omega) _ _ _ _ d' u' hd1 hu1 h
        refine ⟨a, b, fun x => (c x).trans ?_⟩
        rw [hd1Eq, hu1Eq, amem_place hd hu hjc hjf, hkEq]
        constructor
        · rintro ((h1 | h1) | ⟨i, hi, h2⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨n, by omega, h0', h1.symm⟩
          · exact Or.inr ⟨i, by omega, h2⟩
        · rintro (h1 | ⟨i, hi, h2, h3⟩)
          · exact Or.inl (Or.inl h1)
          · by_cases hin : i = n
            · subst hin; exact Or.inl (Or.inr h3.symm)
            · exact Or.inr ⟨i, by omega, h2, h3⟩
      · cases h

theorem grow_spec (t : Tbl) (hw : Tbl.WF K t) (t1 : Tbl) (h : Tbl.grow (K := K) t = some t1) :
    Tbl.WF K t1 ∧ ∀ x, Tbl.Mem K t1 x ↔ Tbl.Mem K t x := by
  obtain ⟨hd, hu, hcap⟩ := hw
  unfold Tbl.grow at h
  dsimp only at h
  split at h
  · rename_i hcnd
    split at h
    · cases h
    · rename_i d u hg
      split at h
      · rename_i hsz'
        cases h
        have hlt' : (t.mask.toNat + 1) * 2 - 1 < USize.size := by
          have hs := USize.le_size
          have h1 : (t.mask.toNat + 1) * 2 * 8 ≤ (t.mask.toNat + 1) * 2 * (8 * PRec.nw K) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hm' : (USize.ofNat ((t.mask.toNat + 1) * 2 - 1)).toNat + 1 = (t.mask.toNat + 1) * 2 := by
          rw [USize.toNat_ofNat_of_lt' hlt']; omega
        obtain ⟨a, b, c⟩ := growGo_spec t hcnd.1 _ hcnd.2.2 (USize.ofNat ((t.mask.toNat + 1) * 2 - 1)) _ (t.mask.toNat + 1) (Nat.le_refl _)
          (zeros ((t.mask.toNat + 1) * 2 * (8 * PRec.nw K))) _ (zeros ((t.mask.toNat + 1) * 2)) _ d u
          (by rw [(zeros_spec _).1, hm']) (by rw [(zeros_spec _).1, hm']) hg
        refine ⟨⟨a, b, by rw [hm']; exact hcnd.2.1⟩, fun x => ?_⟩
        simp only [Tbl.Mem]
        rw [c x]
        have hz : ¬ AMem K ((USize.ofNat ((t.mask.toNat + 1) * 2 - 1)).toNat + 1) (zeros ((t.mask.toNat + 1) * 2 * (8 * PRec.nw K))) (zeros ((t.mask.toNat + 1) * 2)) x := by
          rintro ⟨i, _, h1, _⟩; exact h1 ((zeros_spec _).2 i)
        constructor
        · rintro (h1 | ⟨i, hi, h2, h3⟩)
          · exact absurd h1 hz
          · exact ⟨i, hi, h2, h3⟩
        · rintro ⟨i, hi, h2, h3⟩; exact Or.inr ⟨i, hi, h2, h3⟩
      · cases h
  · cases h

theorem placeWith_spec (t : Tbl) (hw : Tbl.WF K t) (k : K)
    (hsz : (t.mask.toNat + 1) * (8 * PRec.nw K) ≤ t.data.size)
    (hcap : (t.mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32)
    (t' : Tbl) (b : Bool)
    (h : Tbl.placeWith t k hsz hcap hnw = some (t', b)) :
    Tbl.WF K t' ∧ (∀ x, Tbl.Mem K t' x ↔ Tbl.Mem K t x ∨ x = k) ∧ (¬ Tbl.Mem K t k → b = true) := by
  obtain ⟨hd, hu, hcapW⟩ := hw
  unfold Tbl.placeWith at h
  dsimp only at h
  let r := probeU k t.data t.used t.mask hsz t.husz hcap hnw (t.mask + 1) (PRec.hash k).toUSize
  obtain ⟨hfound, hfree⟩ := probeU_spec k t.data t.used t.mask hsz t.husz hcap hnw _ (t.mask + 1) (PRec.hash k).toUSize rfl
  change (if r == t.mask + 1 then some (t, false)
    else if hle : r ≤ t.mask then
      some ({ data := PRec.writeAtU k t.data (slotOff (PRec.nw K) r) (offSlot hsz hcap hnw (USize.le_iff_toNat_le.mp hle)),
              used := t.used.uset r 1 (offUsed_le t.husz (USize.le_iff_toNat_le.mp hle)),
              mask := t.mask, count := t.count + 1,
              hsz := by rw [PRec.size_writeAtU]; exact t.hsz,
              husz := by rw [size_uset_ba]; exact t.husz,
              hcap := t.hcap }, true)
    else none) = some (t', b) at h
  split at h
  · rename_i heq
    have hr1 : r = t.mask + 1 := by simpa using heq
    obtain ⟨j, hjc, hocc, hjeq⟩ := hfound hr1
    cases h
    have hk : Tbl.Mem K t k := ⟨j, hjc, hocc, (PRecLaws.eqAt_iff _ _ _).1 hjeq⟩
    exact ⟨⟨hd, hu, hcapW⟩, fun x => ⟨fun hx => Or.inl hx, fun hx => hx.elim id (fun e => e ▸ hk)⟩,
      fun hn => absurd hk hn⟩
  · split at h
    · rename_i hle
      obtain ⟨hrc, hrf⟩ := hfree hle
      cases h
      have hrd : (slotOff (PRec.nw K) r).toNat = r.toNat * (8 * PRec.nw K) :=
        slotOff_toNat (USize.le_iff_toNat_le.mp hle) hcap hnw
      have hdEq : PRec.writeAtU k t.data (slotOff (PRec.nw K) r) (offSlot hsz hcap hnw (USize.le_iff_toNat_le.mp hle)) =
          PRec.writeAt k t.data (r.toNat * (8 * PRec.nw K)) := by
        rw [PRecLaws.writeAtU_eq, hrd]
      have huEq : t.used.uset r 1 (offUsed_le t.husz (USize.le_iff_toNat_le.mp hle)) = t.used.set! r.toNat 1 :=
        ba_uset_eq t.used r 1 _
      refine ⟨⟨by simp only [PRec.size_writeAtU]; exact hd,
               by simp only [size_uset_ba]; exact hu, hcapW⟩,
              fun x => ?_, fun _ => rfl⟩
      simp only [Tbl.Mem]
      rw [hdEq, huEq]
      exact amem_place hd hu hrc hrf k x
    · cases h

theorem place_spec (t : Tbl) (hw : Tbl.WF K t) (k : K) (t' : Tbl) (b : Bool)
    (h : Tbl.place t k = some (t', b)) :
    Tbl.WF K t' ∧ (∀ x, Tbl.Mem K t' x ↔ Tbl.Mem K t x ∨ x = k) ∧ (¬ Tbl.Mem K t k → b = true) := by
  unfold Tbl.place at h
  split at h
  · exact placeWith_spec t hw k _ _ _ t' b h
  · split at h
    · exact placeWith_spec t hw k _ _ _ t' b h
    · cases h

theorem insert_spec (t : Tbl) (hw : Tbl.WF K t) (k : K) (t' : Tbl) (b : Bool)
    (h : Tbl.insert t k = some (t', b)) :
    Tbl.WF K t' ∧ (∀ x, Tbl.Mem K t' x ↔ Tbl.Mem K t x ∨ x = k) ∧ (¬ Tbl.Mem K t k → b = true) := by
  unfold Tbl.insert at h
  split at h
  · rcases hg : Tbl.grow (K := K) t with _ | t1
    · rw [hg] at h; cases h
    · rw [hg] at h
      obtain ⟨w1, m1⟩ := grow_spec t hw t1 hg
      obtain ⟨a, b', c⟩ := place_spec t1 w1 k t' b h
      exact ⟨a, fun x => (b' x).trans (by rw [m1 x]), fun hn => c (fun hm => hn ((m1 k).1 hm))⟩
  · exact place_spec t hw k t' b h

theorem empty_wf (cap0 : Nat) (h0 : 0 < cap0) : Tbl.WF K (Tbl.empty (8 * PRec.nw K) cap0) := by
  have hpos := PRecLaws.nw_pos (K := K)
  have hbnd := PRecLaws.nw_bound (K := K)
  unfold Tbl.WF Tbl.empty
  dsimp only
  have hr : 8 ≤ 8 * PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32 := ⟨by omega, hbnd⟩
  simp only [if_pos hr]
  split
  · rename_i hc
    have hlt : cap0 - 1 < USize.size := by
      have hs := USize.le_size
      have h1 : cap0 * 8 ≤ cap0 * (8 * PRec.nw K) := Nat.mul_le_mul_left cap0 (by omega)
      omega
    have hm : (USize.ofNat (cap0 - 1)).toNat + 1 = cap0 := by
      rw [USize.toNat_ofNat_of_lt' hlt]; omega
    exact ⟨by rw [(zeros_spec _).1, hm], by rw [(zeros_spec _).1, hm], by rw [hm]; exact hc.2⟩
  · have hlt : 1 - 1 < USize.size := by have hs := USize.le_size; omega
    have hm : (USize.ofNat (1 - 1)).toNat + 1 = 1 := by
      rw [USize.toNat_ofNat_of_lt' hlt]
    exact ⟨by rw [(zeros_spec _).1, hm], by rw [(zeros_spec _).1, hm], by rw [hm]; omega⟩

omit [PRecLaws K] in
theorem not_mem_empty (cap0 : Nat) (x : K) : ¬ Tbl.Mem K (Tbl.empty (8 * PRec.nw K) cap0) x := by
  rintro ⟨i, _, h1, _⟩
  exact h1 ((zeros_spec _).2 i)

end table

/-! ## The table, and the 64-shard array of tables, as visited sets -/

open TF.PLoopProof

/-- Insert into a well-formed table, keeping the well-formedness. -/
def insertWF (K : Type) [PRec K] [PRecLaws K] (s : {t : Tbl // Tbl.WF K t}) (k : K) :
    Option ({t : Tbl // Tbl.WF K t} × Bool) :=
  match hI : Tbl.insert s.1 k with
  | none => none
  | some (t', b) => some (⟨t', (insert_spec s.1 s.2 k t' b hI).1⟩, b)

theorem insertWF_spec {K : Type} [PRec K] [PRecLaws K] (s : {t : Tbl // Tbl.WF K t}) (k : K) (s' : {t : Tbl // Tbl.WF K t})
    (b : Bool) (h : insertWF K s k = some (s', b)) : Tbl.insert s.1 k = some (s'.1, b) := by
  unfold insertWF at h
  split at h
  · cases h
  · rename_i t' b' hI
    cases h
    exact hI

/-- One table is a visited set. -/
def tblVSet (K : Type) [PRec K] [PRecLaws K] (cap0 : Nat) (h0 : 0 < cap0) : VSet {t : Tbl // Tbl.WF K t} K where
  empty := ⟨Tbl.empty (8 * PRec.nw K) cap0, empty_wf cap0 h0⟩
  abs s k := Tbl.Mem K s.1 k
  insert := insertWF K
  abs_empty := funext fun k => propext ⟨fun h => not_mem_empty cap0 k h, False.elim⟩
  abs_insert := by
    intro s k s' b h
    funext j
    exact propext ((insert_spec s.1 s.2 k s'.1 b (insertWF_spec s k s' b h)).2.1 j)
  new_of_not_mem := by
    intro s k s' b h hn
    exact (insert_spec s.1 s.2 k s'.1 b (insertWF_spec s k s' b h)).2.2 hn

/-- The array of `nSh` tables, each well formed; a key lives in the table `shardOf` names. -/
def ShardArr (K : Type) [PRec K] (nSh : Nat) : Type :=
  {a : Array Tbl // a.size = nSh ∧ ∀ i, i < nSh → Tbl.WF K a[i]!}

theorem shardOf_lt {K : Type} [PRec K] (nSh : Nat) (h : 0 < nSh) (k : K) : shardOf nSh k < nSh :=
  Nat.mod_lt _ h

theorem setWF {K : Type} [PRec K] {nSh : Nat} (s : ShardArr K nSh) (i : Nat) (t : {t : Tbl // Tbl.WF K t}) :
    (s.1.set! i t.1).size = nSh ∧ ∀ m, m < nSh → Tbl.WF K (s.1.set! i t.1)[m]! := by
  refine ⟨by rw [Array.size_set!]; exact s.2.1, fun m hm => ?_⟩
  by_cases hmk : i = m
  · subst hmk
    rw [Array.getElem!_set!_self _ _ _ (by rw [s.2.1]; exact hm)]; exact t.2
  · rw [Array.getElem!_set!_ne _ _ _ _ hmk]; exact s.2.2 m hm

def shardInsert (K : Type) [PRec K] [PRecLaws K] (nSh : Nat) (h : 0 < nSh) (s : ShardArr K nSh) (k : K) :
    Option (ShardArr K nSh × Bool) :=
  (insertWF K ⟨s.1[shardOf nSh k]!, s.2.2 _ (shardOf_lt nSh h k)⟩ k).bind fun p =>
    some (⟨s.1.set! (shardOf nSh k) p.1.1, setWF s _ p.1⟩, p.2)

theorem shardInsert_spec {K : Type} [PRec K] [PRecLaws K] {nSh : Nat} (h : 0 < nSh) (s s' : ShardArr K nSh) (k : K)
    (b : Bool) (hI : shardInsert K nSh h s k = some (s', b)) :
    ∃ t' : {t : Tbl // Tbl.WF K t}, Tbl.insert s.1[shardOf nSh k]! k = some (t'.1, b) ∧
      s'.1 = s.1.set! (shardOf nSh k) t'.1 := by
  unfold shardInsert at hI
  cases hi : insertWF K ⟨s.1[shardOf nSh k]!, s.2.2 _ (shardOf_lt nSh h k)⟩ k with
  | none => rw [hi] at hI; cases hI
  | some p =>
    obtain ⟨t', b'⟩ := p
    rw [hi] at hI
    simp only [Option.bind_some, Option.some.injEq] at hI
    obtain ⟨rfl, rfl⟩ := hI
    have hT := insertWF_spec _ _ _ _ hi
    exact ⟨t', hT, rfl⟩

/-- The 64-shard partition is a visited set: membership is membership in the shard of the key. -/
def shardVSet (K : Type) [PRec K] [PRecLaws K] (nSh cap0 : Nat) (h : 0 < nSh) (h0 : 0 < cap0) :
    VSet (ShardArr K nSh) K where
  empty := ⟨Array.replicate nSh (Tbl.empty (8 * PRec.nw K) cap0), by
    refine ⟨Array.size_replicate .., fun i hi => ?_⟩
    rw [getElem!_pos _ _ (by rw [Array.size_replicate]; exact hi), Array.getElem_replicate]
    exact empty_wf cap0 h0⟩
  abs s k := Tbl.Mem K s.1[shardOf nSh k]! k
  insert := shardInsert K nSh h
  abs_empty := by
    funext k
    apply propext
    refine ⟨fun hm => ?_, False.elim⟩
    revert hm
    show ¬ Tbl.Mem K (Array.replicate nSh (Tbl.empty (8 * PRec.nw K) cap0))[shardOf nSh k]! k
    rw [getElem!_pos _ _ (by rw [Array.size_replicate]; exact shardOf_lt nSh h k), Array.getElem_replicate]
    exact not_mem_empty cap0 k
  abs_insert := by
    intro s k s' b hI
    funext j
    apply propext
    obtain ⟨t', hT, hs'⟩ := shardInsert_spec h s s' k b hI
    have hs := insert_spec _ (s.2.2 _ (shardOf_lt nSh h k)) k t'.1 b hT
    show Tbl.Mem K s'.1[shardOf nSh j]! j ↔ Tbl.Mem K s.1[shardOf nSh j]! j ∨ j = k
    rw [hs']
    by_cases hjk : shardOf nSh k = shardOf nSh j
    · rw [← hjk, Array.getElem!_set!_self _ _ _ (by rw [s.2.1]; exact shardOf_lt nSh h k)]
      exact hs.2.1 j
    · rw [Array.getElem!_set!_ne _ _ _ _ hjk]
      exact ⟨Or.inl, fun h1 => h1.elim id (fun e => absurd (by rw [e]) hjk)⟩
  new_of_not_mem := by
    intro s k s' b hI hn
    obtain ⟨t', hT, _⟩ := shardInsert_spec h s s' k b hI
    exact (insert_spec _ (s.2.2 _ (shardOf_lt nSh h k)) k t'.1 b hT).2.2 hn

end TF.PLoop
